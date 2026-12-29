/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveReaderExistence

/-!
# Arbitrary tests on a claim with a known payoff

Publish a prescribed rational price for the observed claim on each
date. The reader's test answers can then be determined before seeing
the remaining prices. Replace each reference to a prescribed price in
the order expressions and set orders on today's observed claim to zero.
This preserves profits exactly once the prescribed payoffs are known.
The finitely many earlier dates contribute a bounded discrepancy.
-/

namespace Rati.LogicalInduction.Universal.Effective.Reader

variable {ι Φ World : Type*} {claim : ℕ → Φ} {W : WorldStream World}
  {eval : World → Φ → ℚ}

namespace Known

/- On selected dates, pin only the designated coordinate. -/
section Pin

open Compile (Feature)

variable [DecidableEq Φ] (pin : ℕ → Bool) (claim : ℕ → Φ) (v : ℕ → ℚ)

def quote (n : ℕ) (p : Φ → ℚ) (j : Φ) : ℚ := if pin n ∧ j = claim n then v n else p j

def publish (P : Market Φ ℚ) : Market Φ ℚ := fun n => quote pin claim v n (P n)

def feature : Feature Φ → Feature Φ
  | .const x => .const x
  | .price i j => if pin i ∧ j = claim i then .const (v i) else .price i j
  | .add f g => .add (feature f) (feature g)
  | .mul f g => .mul (feature f) (feature g)
  | .max f g => .max (feature f) (feature g)
  | .safeInv f => .safeInv (feature f)

theorem feature_rank (f : Feature Φ) : (feature pin claim v f).rank ≤ f.rank := by
  induction f with
  | const => exact le_rfl
  | price => rw [feature]; split <;> simp [ExpressibleFeature.rank]
  | add _ _ h g | mul _ _ h g | max _ _ h g => exact max_le_max h g
  | safeInv _ h => exact h

theorem feature_eval (P : Market Φ ℚ) (f : Feature Φ) :
    (feature pin claim v f).eval P = f.eval (publish pin claim v P) := by
  induction f with
  | price i j =>
    by_cases eq : pin i ∧ j = claim i <;>
      simp [feature, ExpressibleFeature.eval, publish, quote, eq]
  | _ => simp only [feature, ExpressibleFeature.eval, *]

def day (n : ℕ) (s : DayStrategy Φ ℚ) : DayStrategy Φ ℚ :=
  ⟨s.orders.map fun o =>
    (o.1, if pin n ∧ o.1 = claim n then .const 0 else feature pin claim v o.2)⟩

theorem day_rank (n : ℕ) (s : DayStrategy Φ ℚ) : (day pin claim v n s).rank ≤ s.rank := by
  obtain ⟨l⟩ := s
  unfold DayStrategy.rank day
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    refine max_le_max ?_ ih
    split
    · exact Nat.zero_le _
    exact feature_rank ..

theorem day_profit (P : Market Φ ℚ) (n : ℕ) (s : DayStrategy Φ ℚ)
    {w : World} (known : pin n → eval w (claim n) = v n) :
    portfolioProfit P eval ((day pin claim v n s).toPortfolio P) w n =
      portfolioProfit (publish pin claim v P) eval (s.toPortfolio (publish pin claim v P)) w n := by
  obtain ⟨l⟩ := s
  unfold day DayStrategy.toPortfolio
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, portfolioProfit_add, portfolioProfit_single, ih]
    by_cases eq : pin n ∧ a.1 = claim n
    · simp [eq.1, eq.2, publish, quote, known, ExpressibleFeature.eval]
    rw [ite_eq_right eq, feature_eval]
    simp only [publish, quote, ite_eq_right eq]

end Pin

variable [DecidableEq Φ] (claim : ℕ → Φ) (v : ℕ → ℚ)

def policy (test : ι → ℚ → Bool) (r : Reader ι Φ) : Adaptive.Policy Φ where
  day n h :=
    let k := fun i : Fin n => quote (fun _ => true) claim v i.val (h i)
    Known.day (fun _ => true) claim v n (r.orders n k (pattern test (r.ask n k) (1 - v n)))
  causal n _ := (day_rank ..).trans (r.rank n _ _)

theorem profit (test : ι → ℚ → Bool) (r : Reader ι Φ) (P : Market Φ ℚ) (n : ℕ)
    {w : World} (known : eval w (claim n) = v n) :
    dayProfit P eval ((policy claim v test r).toTrader P) w n =
      dayProfit (publish (fun _ => true) claim v P) eval
        (r.trade test claim (publish (fun _ => true) claim v P)) w n := by
  have same : (policy claim v test r).day n (fun i => P i.val) =
      day (fun _ => true) claim v n
        (r.choose test claim (publish (fun _ => true) claim v P) n) := by
    simp [policy, choose, publish, quote]
  change portfolioProfit P eval
      (((policy claim v test r).day n (fun i => P i.val)).toPortfolio P) w n = _
  rw [same]
  exact day_profit (fun _ => true) claim v P n _ (fun _ => known)

theorem safe (test : ι → ℚ → Bool) (r : Reader ι Φ) (P : Market Φ ℚ)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (known : ∃ m, ∀ n ≥ m, ∀ w ∈ W.atDay n, eval w (claim n) = v n)
    (guard : ¬ ExploitsStream W eval P ((policy claim v test r).toTrader P)) :
    ¬ ExploitsStream W eval (publish (fun _ => true) claim v P)
      (r.trade test claim (publish (fun _ => true) claim v P)) := by
  have bounded (j) : ∃ b : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ b :=
    ⟨1, fun w hw => (abs_of_nonneg (unit w hw j).1).trans_le (unit w hw j).2⟩
  have cost : FiniteCost (fun _ => (0 : ℚ)) := ⟨fun _ => le_rfl, 0, fun _ => by simp⟩
  obtain ⟨m, late⟩ := known
  have close (n : ℕ) (le : m ≤ n) (w : World) (hw : w ∈ W.atDay n) :
      |dayProfit (publish (fun _ => true) claim v P) eval
        (r.trade test claim (publish (fun _ => true) claim v P)) w n -
        dayProfit P eval ((policy claim v test r).toTrader P) w n| ≤ 0 := by
    rw [profit claim v test r P n (late n le w hw), sub_self, abs_zero]
  obtain ⟨M, _, bound⟩ := close_of_tail bounded cost ⟨m, close⟩
  exact fun exploit => guard (exploits_of_gap (M := M) exploit
    (fun n w hw => (le_abs_self _).trans (bound n w hw)))

end Known

/-- The prescribed price can be published on every date, including
the finite prefix before the observed claims have known payoffs. -/
theorem known_prices (test : ι → ℚ → Bool)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (v : ℕ → ℚ) (unitV : ∀ n, 0 ≤ v n ∧ v n ≤ 1)
    (known : ∃ m, ∀ n ≥ m, ∀ w ∈ W.atDay n, eval w (claim n) = v n)
    {C : Set (Reader ι Φ)} (count : C.Countable) :
    ∃ P : Market Φ ℚ, UnitPrices P ∧ (∀ n, P n (claim n) = v n) ∧
      IsLogicalInductorStream W eval (family test claim C P) P := by
  classical
  let zero : Reader ι Φ := ofPolicy ι (fixedPolicy 0)
  let readers := Set.enumerateCountable count zero
  have cover : C ⊆ Set.range readers := Set.subset_range_enumerate count zero
  obtain ⟨P, prices, safe⟩ := AdaptiveGraded.exists_market
    (fun i => Known.policy claim v test (readers i)) unit
  refine ⟨Known.publish (fun _ => true) claim v P, ?_, by simp [Known.publish, Known.quote], ?_⟩
  · intro n j
    unfold Known.publish Known.quote
    split
    · exact unitV n
    exact prices n j
  rintro _ ⟨r, mem, rfl⟩
  obtain ⟨i, rfl⟩ := cover mem
  exact Known.safe claim v test (readers i) P unit known (safe _ ⟨i, rfl⟩)

/-- Every test language is admissible once the claim's payoff is
known on its observation date. The known value may vary with the date. -/
theorem known_at (test : ι → ℚ → Bool)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (v : ℕ → ℚ) (unitV : ∀ n, 0 ≤ v n ∧ v n ≤ 1)
    (known : ∃ m, ∀ n ≥ m, ∀ w ∈ W.atDay n, eval w (claim n) = v n)
    {C : Set (Reader ι Φ)} (count : C.Countable) :
    ∃ P : Market Φ ℚ, UnitPrices P ∧
      IsLogicalInductorStream W eval (family test claim C P) P := by
  obtain ⟨P, prices, _, safe⟩ := known_prices test unit v unitV known count
  exact ⟨P, prices, safe⟩

theorem known_exists (test : ι → ℚ → Bool)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (known : ∃ m, ∀ n ≥ m, ∀ w ∈ W.atDay n, eval w (claim n) = 1)
    {C : Set (Reader ι Φ)} (count : C.Countable) :
    ∃ P : Market Φ ℚ, UnitPrices P ∧
      IsLogicalInductorStream W eval (family test claim C P) P :=
  known_at test unit (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) known count

end Rati.LogicalInduction.Universal.Effective.Reader
