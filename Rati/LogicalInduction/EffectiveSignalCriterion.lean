/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSignalExistence
import Rati.LogicalInduction.EffectiveSignalGate
import Rati.LogicalInduction.EffectiveReaderFrontier
import Rati.LogicalInduction.EffectiveReaderKnown

/-!
# Which signals are safe when confirmation can take arbitrarily long?

Use the same sparse clock for every value of the signal. In the other
direction, pin already known prices and choose a later open claim to
stand in for the observed claim on those dates. The simulated policy
ignores that auxiliary signal whenever the price is pinned.
-/

namespace Rati.LogicalInduction.Universal.Effective.Signal

open Adaptive Reader

variable {σ Φ World : Type*} {signal : ℚ → σ} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {P Q : Market Φ ℚ} {p : Φ → ℚ} {c : ℚ}

section Delay

variable {t : ℕ → ℕ}

open Reader.Clock

noncomputable def delayed (inc : StrictMono t) (r : σ → Policy Φ) (b : σ) : Policy Φ where
  day n h := (Clock.delay inc (ofPolicy Unit (r b))).orders n h ∅
  causal n h := Reader.rank _ n h ∅

theorem delayed_trade (inc : StrictMono t) (r : σ → Policy Φ) (b : σ)
    (P : Market Φ ℚ) :
    (delayed inc r b).toTrader P =
      (Clock.delay inc (ofPolicy Unit (r b))).trade (fun _ _ => false) claim P := by
  funext n
  simp [Policy.toTrader, delayed, trade, choose, pattern]

theorem exploits_delayed (inc : StrictMono t) (r : σ → Policy Φ) (P : Market Φ ℚ) :
    ExploitsStream W eval P (execute signal claim (delayed inc r) P) ↔
      ExploitsStream (stream W inc) eval (P ∘ t) (execute signal (claim ∘ t) r (P ∘ t)) := by
  apply exploits_on_clock inc
  · intro k
    rw [execute, delayed_trade (claim := claim), at_tick, ofPolicy_trade]
    rfl
  intro n miss
  rw [execute, delayed_trade (claim := claim), between inc _ _ _ _ miss]

end Delay

theorem exploits_when_open (openDay : Unresolved W eval claim)
    (proof : Confirmed W eval claim)
    (unit : ∀ n, ∀ w ∈ W.atDay n, 0 ≤ eval w (claim n) ∧ eval w (claim n) ≤ 1)
    (lack : ¬ Interior signal) :
    ∃ r : σ → Policy Φ, ∀ P : Market Φ ℚ, (∀ n, 0 ≤ P n (claim n) ∧ P n (claim n) ≤ 1) →
      ExploitsStream W eval P (execute signal claim r P) := by
  obtain ⟨t, inc, fresh⟩ := openDay.select proof
  obtain ⟨r, force⟩ := fresh_exploits_on fresh (fun n => unit (t n)) lack
  exact ⟨delayed inc r, fun P prices =>
    (exploits_delayed inc r P).mpr (force _ fun n => prices (t n))⟩

section Pin

open Reader.Known

variable [DecidableEq Φ] (pin : ℕ → Bool) (claim : ℕ → Φ) (signal : ℚ → σ)
  {alt : ℕ → Φ}

def pinned (r : σ → Policy Φ) (b : σ) : Policy Φ where
  day n h :=
    let k := fun i : Fin n => quote pin claim (fun _ => 1) i.val (h i)
    Known.day pin claim (fun _ => 1) n ((r (if pin n then signal 0 else b)).day n k)
  causal _ _ := (Known.day_rank ..).trans (Policy.causal ..)

theorem pinned_profit (same : ∀ n, pin n = false → alt n = claim n)
    (r : σ → Policy Φ) (P : Market Φ ℚ) (n : ℕ)
    {w : World} (known : pin n → eval w (claim n) = 1) :
    dayProfit P eval (execute signal alt (pinned pin claim signal r) P) w n =
      dayProfit (publish pin claim (fun _ => 1) P) eval
        (execute signal claim r (publish pin claim (fun _ => 1) P)) w n := by
  let Q := publish pin claim (fun _ => 1) P
  let b := signal (1 - P n (alt n))
  have eq : (if pin n then signal 0 else b) = signal (1 - Q n (claim n)) := by
    cases h : pin n <;> simp [Q, publish, quote, h, b, same n]
  change portfolioProfit P eval ((Known.day pin claim (fun _ => 1) n
    ((r (if pin n then signal 0 else b)).day n (fun i => Q i.val))).toPortfolio P) w n = _
  rw [eq]
  exact Known.day_profit pin claim _ P n _ known

theorem pinned_market (same : ∀ n, pin n = false → alt n = claim n)
    (known : ∀ n, pin n → ∀ w ∈ W.atDay n, eval w (claim n) = 1)
    {C : Set (σ → Policy Φ)}
    (base : ∃ P : Market Φ ℚ, UnitPrices P ∧ IsLogicalInductorStream W eval
      ((fun r => execute signal alt r P) '' (pinned pin claim signal '' C)) P) :
    ∃ P : Market Φ ℚ, UnitPrices P ∧ IsLogicalInductorStream W eval
      ((fun r => execute signal claim r P) '' C) P := by
  obtain ⟨P, prices, safe⟩ := base
  let Q := publish pin claim (fun _ => 1) P
  refine ⟨Q, ?_, ?_⟩
  · intro n j
    unfold Q publish quote
    split
    · exact ⟨zero_le_one, le_rfl⟩
    exact prices n j
  rintro _ ⟨r, hr, rfl⟩
  have eq (n) (w) (hw : w ∈ W.atDay n) :
      worldProfit Q eval (execute signal claim r Q) w n =
        worldProfit P eval (execute signal alt (pinned pin claim signal r) P) w n := by
    apply Finset.sum_congr rfl
    intro i hi
    exact (pinned_profit pin claim signal same r P i
      (fun h => known i h w (W.anti (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hw))).symm
  apply fun ex => safe _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩ (exploits_of_gap (M := 0) ex ?_)
  intro n w hw
  rw [eq n w hw]
  simp

omit [DecidableEq Φ] in
theorem protects_of_pinned (same : ∀ n, pin n = false → alt n = claim n)
    (known : ∀ n, pin n → ∀ w ∈ W.atDay n, eval w (claim n) = 1)
    (can : Signal.Protects W eval signal alt) : Signal.Protects W eval signal claim := by
  classical
  intro C count
  exact pinned_market pin claim signal same known (can _ (count.image _))

end Pin

theorem known (signal : ℚ → σ)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (late : ∃ m, ∀ n ≥ m, ∀ w ∈ W.atDay n, eval w (claim n) = 1) :
    Signal.Protects W eval signal claim := by
  intro C count
  let a := fun r : σ → Policy Φ => ofPolicy Unit (r (signal 0))
  obtain ⟨P, prices, eq, safe⟩ := known_prices (fun _ _ => false) unit (fun _ => 1)
    (fun _ => ⟨zero_le_one, le_rfl⟩) late (count.image a)
  refine ⟨P, prices, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  apply safe
  refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
  funext n
  simp [a, execute, eq]

/-- On each date either zero is possible, or the payoff is already one
in every world. Intermediate payoffs may coexist with zero. -/
def Endpoints (W : WorldStream World) (eval : World → Φ → ℚ) (claim : ℕ → Φ) : Prop :=
  ∀ n, (∃ w ∈ W.atDay n, eval w (claim n) = 0) ∨
    (∀ w ∈ W.atDay n, eval w (claim n) = 1)

theorem Endpoints.of_boolean
    (bit : ∀ n, ∀ w ∈ W.atDay n, eval w (claim n) = 0 ∨ eval w (claim n) = 1) :
    Endpoints W eval claim := by
  intro n
  by_cases h : ∃ w ∈ W.atDay n, eval w (claim n) = 0
  · exact .inl h
  exact .inr fun w hw => (bit n w hw).resolve_left fun eq => h ⟨w, hw, eq⟩

/-- On known dates use a later open observation instead. The choice
depends only on the stream of worlds. -/
theorem Endpoints.select (ends : Endpoints W eval claim)
    (unresolved : Unresolved W eval claim) :
    ∃ (pin : ℕ → Bool) (t : ℕ → ℕ),
      (∀ n, pin n = false → (claim ∘ t) n = claim n) ∧
      (∀ n, pin n → ∀ w ∈ W.atDay n, eval w (claim n) = 1) ∧
      ∀ n, ∃ w ∈ W.atDay n, eval w ((claim ∘ t) n) = 0 := by
  classical
  choose next late zero using unresolved
  let pin := fun n => decide (∀ w ∈ W.atDay n, eval w (claim n) = 1)
  let t := fun n => if pin n then next n else n
  refine ⟨pin, t, fun n h => by simp [t, h], fun n h => of_decide_eq_true h, fun n => ?_⟩
  simp only [Function.comp_apply, t]
  split
  · obtain ⟨w, hw, hz⟩ := zero n
    exact ⟨w, W.anti (late n) hw, hz⟩
  next h => exact (ends n).resolve_right (fun known => h (decide_eq_true known))

theorem Interior.protects (dense : Interior signal) (ends : Endpoints W eval claim)
    (unresolved : Unresolved W eval claim) (proof : Confirmed W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) : Signal.Protects W eval signal claim := by
  classical
  obtain ⟨v, hv⟩ := live
  obtain ⟨pin, t, same, known, zero⟩ := ends.select unresolved
  exact protects_of_pinned pin claim signal same known (dense.exists_market unit
    (p := eval v) (fun n _ _ lo _ => lo v (Set.mem_iInter.mp hv n))
    (unit v (Set.mem_iInter.mp hv 0)) (fun n => proof.top hv (t n)) zero)

theorem protects_iff_open (ends : Endpoints W eval claim)
    (unresolved : Unresolved W eval claim) (proof : Confirmed W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) :
    Signal.Protects W eval signal claim ↔ Interior signal := by
  refine ⟨fun can => ?_, fun dense => dense.protects ends unresolved proof unit live⟩
  by_contra lack
  obtain ⟨r, win⟩ := exploits_when_open unresolved proof
    (fun n w hw => unit w (W.anti (Nat.zero_le _) hw) _) lack
  obtain ⟨P, prices, safe⟩ := can _ (Set.countable_singleton r)
  exact safe _ ⟨r, Set.mem_singleton r, rfl⟩ (win P (fun n => prices n _))

theorem Endpoints.alternative (ends : Endpoints W eval claim) :
    Unresolved W eval claim ∨ ∃ m, ∀ n ≥ m, ∀ w ∈ W.atDay n, eval w (claim n) = 1 := by
  by_cases h : Unresolved W eval claim
  · exact .inl h
  unfold Unresolved at h
  push Not at h
  obtain ⟨m, late⟩ := h
  refine .inr ⟨m, fun n le => (ends n).resolve_left ?_⟩
  rintro ⟨w, hw, eq⟩
  exact late n le w hw eq

/-- The exact criterion includes the case where observations eventually
report a known payoff, and the probes may take infinitely many values. -/
theorem protects_iff (ends : Endpoints W eval claim) (proof : Confirmed W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) :
    Signal.Protects W eval signal claim ↔
      Interior signal ∨ ∃ m, ∀ n ≥ m, ∀ w ∈ W.atDay n, eval w (claim n) = 1 := by
  rcases ends.alternative with ongoing | late
  · rw [protects_iff_open ends ongoing proof unit live]
    refine or_iff_left ?_ |>.symm
    rintro ⟨m, known⟩
    obtain ⟨n, le, w, hw, eq⟩ := ongoing m
    exact zero_ne_one (eq.symm.trans (known n le w hw))
  exact iff_of_true (known _ unit late) (.inr late)

theorem fresh_iff (fresh : Fresh W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) :
    Signal.Protects W eval signal claim ↔ Interior signal :=
  protects_iff_open (fun n => .inl (fresh.zero n)) (fun m => ⟨m, le_rfl, fresh.zero m⟩)
    (fun n => ⟨n+1, fresh.one n⟩) unit live

open OpenFrontier

theorem bits_iff : Signal.Protects bits bitPayoff signal id ↔ Interior signal := by
  apply fresh_iff
  · exact ⟨fun n => ⟨fun i => decide (i < n), fun i hi => by simp [hi],
      by simp [bitPayoff]⟩, fun n w hw => by simp [bitPayoff, hw n (Nat.lt_succ_self _)]⟩
  · exact fun w _ j => by unfold bitPayoff; split <;> simp
  exact ⟨fun _ => true, Set.mem_iInter.mpr (fun _ _ _ => rfl)⟩

end Rati.LogicalInduction.Universal.Effective.Signal
