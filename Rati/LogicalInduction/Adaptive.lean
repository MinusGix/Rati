/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.AdaptiveReplay

/-!
# A logical inductor for adaptive policies

Fix an enumeration of policies before constructing the market. Every day the
market maker freezes their choices along the published history, then checks
the proposed prices and falls back to search if necessary. Replay transports
each check to one enumeration frozen along the completed run. This is how
one market protects against all the original policies simultaneously.

`exists_market` needs finite projections and bounded payoffs. With claim codes,
`market` implements the construction given executable projections, enumeration
and proposer. The search has no runtime bound here.
-/

namespace Rati.LogicalInduction.Adaptive

open Existence

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}

/-- Any implementation may supply the checked quotes. At day n, only the
policy choices determined by the prices strictly before n are needed. -/
theorem li_of_passes [DecidableEq Φ] (fp : FiniteProjectionStream W eval)
    (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (enum : ℕ → Policy Φ) (P : Market Φ ℚ) (hp : ∀ n φ, 0 ≤ P n φ ∧ P n φ ≤ 1)
    (hist : ℕ → Market Φ ℚ) (past : ∀ n d, d < n → hist n d = P d)
    (ok : ∀ n, Proposer.passes fp (freeze enum (hist n)) (hist n) n (P n) = true) :
    IsLogicalInductorStream W eval (Set.range (fun k => (enum k).toTrader P)) P := by
  rw [← frozenClass_eq]
  apply Proposer.li_of_passes fp h01 (freeze enum P) _ (fun _ h => h) P hp hist past
  intro n
  rw [← (freeze_replay enum (past n)).check fp (hist n) (P n)]
  exact ok n

/-- A bounded history. Unpublished prices contain zero. -/
abbrev History (Φ : Type*) := {P : Market Φ ℚ // ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1}

/-- A selection rule only sees the history supplied to it. -/
abbrev Rule (Φ : Type*) := ℕ → History Φ → Proposer.Quote Φ

namespace Rule

variable (rule : Rule Φ)

-- Keep the result of the search outside the closure, so that repeated
-- queries of a past coordinate do not repeat the whole price search.
@[noinline] private def extend (hist : Market Φ ℚ) (n : ℕ) (out : Φ → ℚ) : Market Φ ℚ :=
  fun d => if d = n then out else hist d

def history : ℕ → History Φ
  | 0 => ⟨fun _ _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  | n+1 =>
    let h := history n
    let out := rule n h
    ⟨extend h.val n out.val, fun d φ => by
      unfold extend
      split
      · exact out.property φ
      · exact h.property d φ⟩

def market : Market Φ ℚ := fun n => (history rule (n+1)).val n

theorem unit (n : ℕ) (φ : Φ) : 0 ≤ market rule n φ ∧ market rule n φ ≤ 1 :=
  (history rule (n+1)).property n φ

theorem past (n d : ℕ) (hd : d < n) : (history rule n).val d = market rule d := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : d = n
    · subst d
      rfl
    · rw [history]
      simpa only [extend, h, ↓reduceIte] using ih (by omega)

theorem future (n d : ℕ) (hd : n ≤ d) : (history rule n).val d = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history]
    have h : d ≠ n := by omega
    simpa only [extend, h, ↓reduceIte] using ih (by omega)

theorem market_eq (n : ℕ) : market rule n = (rule n (history rule n)).val := by
  simp only [market, history, extend, ↓reduceIte]

theorem li [DecidableEq Φ] (fp : FiniteProjectionStream W eval)
    (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (enum : ℕ → Policy Φ)
    (ok : ∀ n (h : History Φ), Proposer.passes fp (freeze enum h.val) h.val n (rule n h).val) :
    IsLogicalInductorStream W eval (Set.range (fun k => (enum k).toTrader (market rule)))
      (market rule) := by
  apply li_of_passes fp h01 enum _ (unit rule) (fun n => (history rule n).val) (past rule)
  intro n
  rw [market_eq]
  exact ok n _

end Rule

variable (fp : FiniteProjectionStream W eval)
  (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
  (enum : ℕ → Policy Φ)

include fp h01 in
/-- No countability or decidability assumption on the claim type is needed
for existence. The fixed enumeration indexes policies, not possible runs. -/
theorem exists_market :
    ∃ P : Market Φ ℚ, (∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1) ∧
      IsLogicalInductorStream W eval (Set.range (fun k => (enum k).toTrader P)) P := by
  classical
  have step (n : ℕ) (h : History Φ) :
      ∃ q : Proposer.Quote Φ, Proposer.passes fp (freeze enum h.val) h.val n q.val = true := by
    obtain ⟨q, hq, cap⟩ := exists_lia_step fp h01 (freeze enum h.val) h.val h.property n
    refine ⟨⟨q, hq⟩, (Proposer.passes_iff ..).mpr ?_⟩
    exact fun w hw => cap w (h01 w (W.anti (Nat.zero_le n) hw))
  choose rule ok using step
  exact ⟨Rule.market rule, Rule.unit rule, Rule.li rule fp h01 enum ok⟩

variable [DecidableEq Φ] [Encodable Φ] (propose : ℕ → Market Φ ℚ → Φ → ℚ)

/-- The checked rule reruns past policy choices using their actual prefixes.
The proposer and the policies see no unpublished prices. -/
def checked : Rule Φ := fun n h =>
  Proposer.select fp h01 (freeze enum h.val) h.val h.property n (propose n h.val)

def history (n : ℕ) : History Φ := Rule.history (checked fp h01 enum propose) n

/-- The published market, defined by finite recursion on the date. -/
def market : Market Φ ℚ := Rule.market (checked fp h01 enum propose)

theorem market_unit (n : ℕ) (φ : Φ) :
    0 ≤ market fp h01 enum propose n φ ∧ market fp h01 enum propose n φ ≤ 1 :=
  Rule.unit _ n φ

theorem history_past (n d : ℕ) (hd : d < n) :
    (history fp h01 enum propose n).val d = market fp h01 enum propose d :=
  Rule.past _ n d hd

theorem history_future (n d : ℕ) (hd : n ≤ d) :
    (history fp h01 enum propose n).val d = fun _ => 0 :=
  Rule.future _ n d hd

theorem market_eq_select (n : ℕ) :
    let h := history fp h01 enum propose n
    market fp h01 enum propose n =
      (Proposer.select fp h01 (freeze enum h.val) h.val h.property n (propose n h.val)).val :=
  Rule.market_eq _ n

theorem market_passes (n : ℕ) :
    let hist := (history fp h01 enum propose n).val
    Proposer.passes fp (freeze enum hist) hist n (market fp h01 enum propose n) = true := by
  rw [market_eq_select]
  exact Proposer.select_passes fp h01 _ _ _ _ _

/-- A passing proposal inside the unit cube is left untouched. -/
theorem market_eq_proposal (n : ℕ) :
    let hist := (history fp h01 enum propose n).val
    (∀ φ, 0 ≤ propose n hist φ ∧ propose n hist φ ≤ 1) →
    Proposer.passes fp (freeze enum hist) hist n (propose n hist) = true →
    market fp h01 enum propose n = propose n hist := by
  intro hist hb ok
  rw [market_eq_select]
  exact Proposer.select_eq fp h01 _ _ _ _ _ hb ok

theorem market_inactive (n : ℕ) (φ : Φ)
    (inactive : φ ∉ tradingFirmClaims (freeze enum (history fp h01 enum propose n).val) n) :
    market fp h01 enum propose n φ =
      (Proposer.clip (propose n (history fp h01 enum propose n).val)).val φ := by
  rw [market_eq_select]
  simp only [Proposer.select, inactive, ↓reduceIte]

/-- Simultaneous protection for every policy, irrespective of the proposer. -/
theorem market_li :
    let P := market fp h01 enum propose
    IsLogicalInductorStream W eval (Set.range (fun k => (enum k).toTrader P)) P :=
  Rule.li (checked fp h01 enum propose) fp h01 enum (fun _ _ => Proposer.select_passes ..)

omit [DecidableEq Φ] [Encodable Φ] in
/-- Static strategies keep their guarantees when included in the enumeration. -/
theorem li_of_static_cover {P : Market Φ ℚ}
    (li : IsLogicalInductorStream W eval (Set.range (fun k => (enum k).toTrader P)) P)
    (E : EfficiencyClass Φ ℚ)
    (covers : ∀ s ∈ E.strategies, ∃ k, enum k = Policy.ofStrategy s) :
    IsLogicalInductorStream W eval (E.toTraderClass P) P := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨k, hk⟩ := covers s hs
  apply li
  exact ⟨k, by simp only [hk]; rfl⟩

/-- Including the static core witnesses alongside the adaptive policies
preserves the ten core properties whenever a world survives. -/
theorem core_properties (live : W.limit.Nonempty)
    (covers : ∀ s ∈ Complete.completeEfficiencyClass.strategies,
      ∃ k, enum k = Policy.ofStrategy s) :
    Complete.SatisfiesCompleteLIA W eval (market fp h01 enum propose) :=
  Complete.satisfiesCompleteLIA_of_isLI live h01 (market_unit fp h01 enum propose)
    (li_of_static_cover enum (market_li fp h01 enum propose) _ covers)

end Rati.LogicalInduction.Adaptive
