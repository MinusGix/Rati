/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.FirmCheck
import Rati.LogicalInduction.Complete

/-!
# A rational logical inductor with a learned proposal

Day zero starts with an empty history. Each day a model can use the published
history to propose prices. We clip to the unit interval and keep the result
whenever it passes the budgeted firm's test. Otherwise we search through
rational quotes until one passes. Replacing just the finitely many active
coordinates suffices, so the search terminates even for infinite claim types.

The algorithm is executable given executable projections, strategy enumeration,
claim codes and proposer. Only the termination proof needs the fixed-point
existence theorem. This is exhaustive search with no efficiency guarantee.
-/

namespace Rati.LogicalInduction.Proposer

open Existence

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}

abbrev Quote (Φ : Type*) := {V : Φ → ℚ // ∀ φ, 0 ≤ V φ ∧ V φ ≤ 1}

def clip (V : Φ → ℚ) : Quote Φ :=
  ⟨fun φ => max 0 (min 1 (V φ)), fun _ =>
    ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩⟩

theorem clip_eq {V : Φ → ℚ} (h : ∀ φ, 0 ≤ V φ ∧ V φ ≤ 1) : (clip V).val = V := by
  funext φ
  simp only [clip, min_eq_right (h φ).2, max_eq_right (h φ).1]

variable [DecidableEq Φ]

/-- A change outside the active claims affects neither the firm's orders nor
the check. This uses the Lipschitz estimate with zero distance on the support. -/
theorem passes_congr (fp : FiniteProjectionStream W eval)
    (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (enum : ℕ → ExprStrategy Φ ℚ) (hist : Market Φ ℚ)
    (hh : ∀ d φ, 0 ≤ hist d φ ∧ hist d φ ≤ 1) (n : ℕ) (u v : Quote Φ)
    (h : ∀ φ ∈ tradingFirmClaims enum n, u.val φ = v.val φ) :
    passes fp enum hist n u.val = passes fp enum hist n v.val := by
  obtain ⟨L, _, lip⟩ := tradingFirmDay_lipschitz fp h01 enum hist hh n
  have eq : tradingFirmDay fp enum hist n u.val = tradingFirmDay fp enum hist n v.val := by
    ext φ
    by_cases hm : φ ∈ tradingFirmClaims enum n
    · have hx := lip u.val v.val u.property v.property 0 le_rfl
        (fun ψ hψ => by simp [h ψ hψ]) φ hm
      simpa [sub_eq_zero] using hx
    · have hz (q : Quote Φ) : tradingFirmDay fp enum hist n q.val φ = 0 :=
        Finsupp.notMem_support_iff.mp
          (fun hφ => hm (tradingFirmDay_support_subset fp enum hist n q.val hφ))
      rw [hz u, hz v]
  apply Bool.eq_iff_iff.mpr
  rw [passes_iff, passes_iff, eq]
  have same (w : World) :
      portfolioProfit (fun _ => u.val) eval (tradingFirmDay fp enum hist n v.val) w n =
      portfolioProfit (fun _ => v.val) eval (tradingFirmDay fp enum hist n v.val) w n := by
    unfold portfolioProfit Finsupp.sum
    refine Finset.sum_congr rfl fun φ hφ => ?_
    dsimp only
    rw [h φ (tradingFirmDay_support_subset fp enum hist n v.val hφ)]
  simp only [same]

variable [Encodable Φ]

/-- The clipped proposal is tried first. Three simple constant quotes precede
the exhaustive fallback, which enumerates finite modifications of the proposal. -/
def trial (base : Φ → ℚ) : ℕ → Quote Φ
  | 0 => clip base
  | 1 => clip (fun _ => 1/2)
  | 2 => clip (fun _ => 1)
  | 3 => clip (fun _ => 0)
  | i+4 =>
    let changes := (Encodable.decode (α := List (Φ × ℚ)) i).getD []
    clip fun φ => (changes.lookup φ).getD (base φ)

omit [Encodable Φ] in
private theorem lookup_map (v : Φ → ℚ) (l : List Φ) (φ : Φ) (h : φ ∈ l) :
    (l.map (fun ψ => (ψ, v ψ))).lookup φ = some (v φ) := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : φ = a
    · simp [ha]
    · have hn : (φ == a) = false := beq_eq_false_iff_ne.mpr ha
      simp [List.lookup_cons, hn, ih ((List.mem_cons.mp h).resolve_left ha)]

theorem trial_covers (base : Φ → ℚ) (S : Finset Φ) (v : Quote Φ) :
    ∃ i, ∀ φ ∈ S, (trial base i).val φ = v.val φ := by
  obtain ⟨i, hi⟩ := Encodable.surjective_decode_getD (List (Φ × ℚ)) []
    (S.toList.map fun φ => (φ, v.val φ))
  refine ⟨i+4, fun φ hφ => ?_⟩
  simp only [trial, hi, clip, lookup_map v.val S.toList φ (Finset.mem_toList.mpr hφ),
    Option.getD_some, min_eq_right (v.property φ).2, max_eq_right (v.property φ).1]

variable (fp : FiniteProjectionStream W eval)
  (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
  (enum : ℕ → ExprStrategy Φ ℚ)

include h01 in
/-- Totality of the search. The existence witness is used only in this proof. -/
theorem exists_trial (hist : Market Φ ℚ) (hh : ∀ d φ, 0 ≤ hist d φ ∧ hist d φ ≤ 1)
    (n : ℕ) (base : Φ → ℚ) : ∃ i, passes fp enum hist n (trial base i).val = true := by
  obtain ⟨V, hv, ok⟩ := exists_lia_step fp h01 enum hist hh n
  obtain ⟨i, hi⟩ := trial_covers base (tradingFirmClaims enum n) ⟨V, hv⟩
  refine ⟨i, ?_⟩
  rw [passes_congr fp h01 enum hist hh n (trial base i) ⟨V, hv⟩ hi, passes_iff]
  exact fun w hw => ok w (h01 w (W.anti (Nat.zero_le n) hw))

/-- Zero indicates that no fallback was needed. -/
def attempts (hist : Market Φ ℚ) (hh : ∀ d φ, 0 ≤ hist d φ ∧ hist d φ ≤ 1)
    (n : ℕ) (base : Φ → ℚ) : ℕ :=
  Nat.find (exists_trial fp h01 enum hist hh n base)

/-- Apply the first passing quote only to claims traded or queried today.
Other coordinates always keep their clipped proposals. -/
def select (hist : Market Φ ℚ) (hh : ∀ d φ, 0 ≤ hist d φ ∧ hist d φ ≤ 1)
    (n : ℕ) (base : Φ → ℚ) : Quote Φ :=
  let q := trial base (attempts fp h01 enum hist hh n base)
  let active := tradingFirmClaims enum n
  ⟨fun φ => if φ ∈ active then q.val φ else (clip base).val φ, fun φ => by
    dsimp only
    split
    · exact q.property φ
    · exact (clip base).property φ⟩

theorem select_passes (hist : Market Φ ℚ) (hh : ∀ d φ, 0 ≤ hist d φ ∧ hist d φ ≤ 1)
    (n : ℕ) (base : Φ → ℚ) :
    passes fp enum hist n (select fp h01 enum hist hh n base).val = true := by
  rw [passes_congr fp h01 enum hist hh n _ (trial base (attempts fp h01 enum hist hh n base))
    (fun φ hφ => by simp only [select, hφ, ↓reduceIte])]
  exact Nat.find_spec (exists_trial fp h01 enum hist hh n base)

/-- A valid in-range proposal passes through without any modification. -/
theorem select_eq (hist : Market Φ ℚ) (hh : ∀ d φ, 0 ≤ hist d φ ∧ hist d φ ≤ 1)
    (n : ℕ) (base : Φ → ℚ) (hb : ∀ φ, 0 ≤ base φ ∧ base φ ≤ 1)
    (ok : passes fp enum hist n base = true) :
    (select fp h01 enum hist hh n base).val = base := by
  have h : attempts fp h01 enum hist hh n base = 0 :=
    (Nat.find_eq_zero _).mpr (by rw [trial, clip_eq hb]; exact ok)
  simp only [select, h, trial, clip_eq hb, ite_self]

variable (propose : ℕ → Market Φ ℚ → Φ → ℚ)

-- Force the search once at insertion. Inlining into the closure can rerun
-- the search every time the budgeter looks up an earlier price.
@[noinline] private def extend (hist : Market Φ ℚ) (n : ℕ) (out : Φ → ℚ) : Market Φ ℚ :=
  fun d => if d = n then out else hist d

/-- Previously published prices and zeros at all later dates. No assumptions
about the internal state, training procedure or output range of the proposer. -/
def history : ℕ → {P : Market Φ ℚ // ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1}
  | 0 => ⟨fun _ _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  | n+1 =>
    let h := history n
    let out := select fp h01 enum h.val h.property n (propose n h.val)
    ⟨extend h.val n out.val, fun d φ => by
      unfold extend
      split
      · exact out.property φ
      · exact h.property d φ⟩

/-- The published vector on day n. -/
def market : Market Φ ℚ := fun n => (history fp h01 enum propose (n+1)).val n

theorem market_unit (n : ℕ) (φ : Φ) :
    0 ≤ market fp h01 enum propose n φ ∧ market fp h01 enum propose n φ ≤ 1 :=
  (history fp h01 enum propose (n+1)).property n φ

theorem history_past (n d : ℕ) (hd : d < n) :
    (history fp h01 enum propose n).val d = market fp h01 enum propose d := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : d = n
    · subst d
      rfl
    · rw [history]
      simpa only [extend, h, ↓reduceIte] using ih (by omega)

theorem history_future (n d : ℕ) (hd : n ≤ d) :
    (history fp h01 enum propose n).val d = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history]
    have h : d ≠ n := by omega
    simpa only [extend, h, ↓reduceIte] using ih (by omega)

theorem market_eq_select (n : ℕ) :
    let h := history fp h01 enum propose n
    market fp h01 enum propose n =
      (select fp h01 enum h.val h.property n (propose n h.val)).val := by
  simp only [market, history, extend, ↓reduceIte]

theorem market_passes (n : ℕ) :
    passes fp enum (history fp h01 enum propose n).val n (market fp h01 enum propose n) = true := by
  rw [market_eq_select]
  exact select_passes fp h01 enum _ _ _ _

/-- Even on fallback days a claim neither traded nor queried by today's
firm receives exactly the proposer's estimate, clipped to the unit interval. -/
theorem market_inactive (n : ℕ) (φ : Φ) (inactive : φ ∉ tradingFirmClaims enum n) :
    market fp h01 enum propose n φ =
      (clip (propose n (history fp h01 enum propose n).val)).val φ := by
  rw [market_eq_select]
  simp only [select, inactive, ↓reduceIte]

/-- If the actual proposal is valid under the published history, it is used verbatim. -/
theorem market_eq_proposal (n : ℕ) :
    let hist := (history fp h01 enum propose n).val
    (∀ φ, 0 ≤ propose n hist φ ∧ propose n hist φ ≤ 1) →
    passes fp enum hist n (propose n hist) = true →
    market fp h01 enum propose n = propose n hist := by
  intro hist hb ok
  rw [market_eq_select]
  exact select_eq fp h01 enum _ _ _ _ hb ok

include h01 in
omit [Encodable Φ] in
/-- Any price stream passing the check against its own published past is a
logical inductor for the covered class. This also permits other solvers. -/
theorem li_of_passes (E : EfficiencyClass Φ ℚ) (covers : ∀ S ∈ E.strategies, ∃ k, enum k = S)
    (P : Market Φ ℚ) (hp : ∀ n φ, 0 ≤ P n φ ∧ P n φ ≤ 1)
    (hist : ℕ → Market Φ ℚ) (past : ∀ n d, d < n → hist n d = P d)
    (ok : ∀ n, passes fp enum (hist n) n (P n) = true) :
    IsLogicalInductorStream W eval (E.toTraderClass P) P := by
  let B : ℕ → ℕ → Trader Φ ℚ :=
    fun k b => budgeterTrader fp (enum k) k ((b + 1 : ℕ) : ℚ) P
  refine E.lia_is_logical_inductor_of_efficiencyClass_clean enum covers hp h01 B
    (fun k b => budgeter_isBudgeted fp (enum k) k (by positivity) P)
    (fun k b n hnk => budgeterTrader_zero_of_lt fp (enum k) k ((b + 1 : ℕ) : ℚ) P hnk) ?_
  intro n w hw
  have eq := tradingFirmTrader_eq_tradingFirmDay fp enum P (hist n) n (past n)
  unfold dayProfit B
  rw [eq]
  exact (passes_iff fp enum (hist n) n (P n)).mp (ok n) w hw

/-- A proposer with no assumptions about calibration or convergence preserves
the full non-exploitation guarantee when wrapped in the search protocol. -/
theorem market_li (E : EfficiencyClass Φ ℚ) (covers : ∀ S ∈ E.strategies, ∃ k, enum k = S) :
    IsLogicalInductorStream W eval (E.toTraderClass (market fp h01 enum propose))
      (market fp h01 enum propose) :=
  li_of_passes fp h01 enum E covers _ (market_unit fp h01 enum propose)
    (fun n => (history fp h01 enum propose n).val) (history_past fp h01 enum propose)
    (market_passes fp h01 enum propose)

open Complete

private abbrev WitnessCode (Φ : Type*) :=
  (List (Φ × ℚ) × ℚ × ℚ × ℕ) ⊕ (List (Φ × ℚ) × ℚ × ℚ × ℕ) ⊕ (Φ × ℚ × ℚ) ⊕ Φ ⊕ Φ

private def readWitness : WitnessCode Φ → CoreWitnessIdx Φ
  | .inl (l, b, ε, t) => .linearShort l b ε t
  | .inr (.inl (l, b, ε, t)) => .linearLong l b ε t
  | .inr (.inr (.inl (φ, a, b))) => .ctsOsc φ a b
  | .inr (.inr (.inr (.inl φ))) => .nonDogBuy φ
  | .inr (.inr (.inr (.inr φ))) => .nonDogSell φ

omit [DecidableEq Φ] [Encodable Φ] in
private theorem readWitness_surjective : Function.Surjective (@readWitness Φ)
  | .linearShort l b ε t => ⟨.inl (l, b, ε, t), rfl⟩
  | .linearLong l b ε t => ⟨.inr (.inl (l, b, ε, t)), rfl⟩
  | .ctsOsc φ a b => ⟨.inr (.inr (.inl (φ, a, b))), rfl⟩
  | .nonDogBuy φ => ⟨.inr (.inr (.inr (.inl φ))), rfl⟩
  | .nonDogSell φ => ⟨.inr (.inr (.inr (.inr φ))), rfl⟩

/-- An executable enumeration of the strategies witnessing the ten properties
in `Complete`. Invalid codes give the empty short strategy. -/
def coreEnum (n : ℕ) : ExprStrategy Φ ℚ :=
  (readWitness ((Encodable.decode (α := WitnessCode Φ) n).getD (.inl ([], 0, 1, 0)))).toStrategy

omit [DecidableEq Φ] in
theorem coreEnum_covers :
    ∀ S ∈ (completeEfficiencyClass (Φ := Φ)).strategies, ∃ k, coreEnum k = S := by
  rintro S ⟨idx, rfl⟩
  obtain ⟨z, rfl⟩ := readWitness_surjective idx
  obtain ⟨k, hk⟩ := Encodable.surjective_decode_getD (WitnessCode Φ) (.inl ([], 0, 1, 0)) z
  exact ⟨k, by simp only [coreEnum, hk]⟩

/-- With the core enumeration, the prices published by this algorithm satisfy
all ten core properties, for any proposer and any surviving world. -/
theorem core_properties (live : W.limit.Nonempty) :
    SatisfiesCompleteLIA W eval (market fp h01 coreEnum propose) :=
  satisfiesCompleteLIA_of_isLI live h01 (market_unit fp h01 coreEnum propose)
    (market_li fp h01 coreEnum propose completeEfficiencyClass coreEnum_covers)

end Rati.LogicalInduction.Proposer
