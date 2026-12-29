/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.ActivationRecord
import Rati.Bridge.ActivationMarket
import Rati.LogicalInduction.OnlineCalibration

/-!
# Trading the complete family of setup-fee constraints

Consider just the trigger quotes for one workload. They fit an abstract
activation table with an offset exactly when every recovered coefficient
of order at least two is nonpositive. This allows arbitrary blocks and
gross gains. It does not require compatibility with a specified support,
a proposed prior, or the other claims in a market.

The tests below are finite linear portfolios. Given a common sequence of
workloads chosen from published history, protection against a critic for
each mask bounds even the total squared cost of correcting all trigger
quotes simultaneously. The corrected table is a diagnostic calculation.
No market-maker or logical induction property is asserted for it.
-/

namespace Rati.Bridge.ActivationAudit

open Finset Activation ActivationRecord ActivationMarket
open Rati.LogicalInduction Adaptive AdaptiveTests MovingClaims

variable {S B I : Type} [DecidableEq S] [Fintype S]

/-- A nonnegative scale is absorbed into the gains and fees. The quote
for the empty trigger is the common offset. -/
def Fits (v : Finset S → ℚ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (seen : A → Finset S) (p : S → ℚ) (fee : A → ℚ),
    (∀ a, 0 ≤ fee a) ∧ ∀ T, v T = v ∅ + net seen p fee T

private theorem identify (v c : Finset S → ℚ)
    (sums : ∀ T, v univ - v (univ \ T) = ∑ U ∈ T.powerset, c U) :
    recover v = c := by
  funext M
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    have mem : M ∈ M.powerset := mem_powerset.mpr Subset.rfl
    have h := (recover_spec v M).symm.trans (sums M)
    rw [← sum_erase_add _ (recover v) mem, ← sum_erase_add _ c mem] at h
    have eq : ∑ U ∈ M.powerset.erase M, recover v U = ∑ U ∈ M.powerset.erase M, c U := by
      refine sum_congr rfl fun U hu => ?_
      obtain ⟨ne, sub⟩ := mem_erase.mp hu
      exact ih U (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp sub, ne⟩)
    exact add_left_cancel (eq ▸ h)

theorem fits_iff (v : Finset S → ℚ) :
    Fits v ↔ ∀ M, 1 < M.card → recover v M ≤ 0 := by
  let centered := fun T => v T - v ∅
  have shift : recover centered = recover v := by
    apply identify
    intro T
    rw [← recover_spec]
    unfold centered
    ring
  have test := representable_iff centered
  rw [shift, and_iff_right (show centered ∅ = 0 from sub_self _)] at test
  rw [← test]
  constructor
  · rintro ⟨A, inst, seen, p, fee, pos, h⟩
    exact ⟨A, inst, seen, p, fee, pos, funext fun T => sub_eq_iff_eq_add'.mpr (h T)⟩
  · rintro ⟨A, inst, seen, p, fee, pos, h⟩
    exact ⟨A, inst, seen, p, fee, pos, fun T => sub_eq_iff_eq_add'.mp (congrFun h T)⟩

omit [Fintype S] in
theorem sheet_fits [Fintype B] (t : Sheet B S) : Fits t.value := by
  refine ⟨B, inferInstance, t.seen, fun s => t.scale * t.gross s, fun b => t.scale * t.fee b,
    fun b => mul_nonneg t.scale_nonneg (t.nonneg b), fun T => ?_⟩
  simp only [Sheet.value, net_empty, mul_zero, add_zero]
  simp only [net, mul_sub, mul_sum]

/-- A signed test on a mask. The empty set and singletons impose no
constraint, so the corresponding portfolios have zero value. -/
def score (v : Finset S → ℚ) (M : Finset S) := if 1 < M.card then recover v M else 0

def violation (v : Finset S → ℚ) (M : Finset S) := max 0 (score v M)

section Correction

variable (v : Finset S → ℚ)

def total := ∑ M, violation v M

theorem total_nonneg : 0 ≤ total v := sum_nonneg fun _ _ => le_max_left _ _

private theorem removed_bounds (T : Finset S) :
    0 ≤ rebuild (violation v) T ∧ rebuild (violation v) T ≤ total v := by
  have nn (M) : 0 ≤ violation v M := le_max_left _ _
  have full : (univ : Finset S).powerset = univ := by ext; simp
  rw [rebuild, full]
  exact ⟨sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun M _ _ => nn M),
    sub_le_self _ (sum_nonneg fun M _ => nn M)⟩

/-- Clip positive higher-order entries to zero. Then translate and shrink
the resulting table to preserve the unit interval when the input is bounded. -/
def repair (T : Finset S) := (v T - rebuild (violation v) T + total v) / (1 + total v)

theorem recover_repair :
    recover (repair v) = fun M => (recover v M - violation v M) / (1 + total v) := by
  refine identify _ _ fun T => ?_
  have empty : violation v ∅ = 0 := by simp [violation, score]
  have eq : (univ : Finset S) \ (univ \ T) = T := by ext; simp
  rw [← sum_div, sum_sub_distrib, ← recover_spec]
  simp only [repair, rebuild, eq, sdiff_self, show (⊥ : Finset S) = ∅ from rfl,
    powerset_empty, sum_singleton, empty]
  ring

theorem repair_fits : Fits (repair v) := by
  apply (fits_iff _).mpr
  intro M h
  rw [recover_repair]
  apply div_nonpos_of_nonpos_of_nonneg _ (add_nonneg zero_le_one (total_nonneg v))
  simp only [violation, score, h, ↓reduceIte]
  exact sub_nonpos.mpr (le_max_right _ _)

theorem repair_unit (h : ∀ T, 0 ≤ v T ∧ v T ≤ 1) (T : Finset S) :
    0 ≤ repair v T ∧ repair v T ≤ 1 := by
  obtain ⟨a, b⟩ := removed_bounds v T
  have pos := add_pos_of_pos_of_nonneg (show (0 : ℚ) < 1 by norm_num) (total_nonneg v)
  rw [repair, le_div_iff₀ pos, div_le_iff₀ pos]
  constructor <;> linarith [(h T).1, (h T).2]

theorem repair_error (h : ∀ T, 0 ≤ v T ∧ v T ≤ 1) (T : Finset S) :
    |repair v T - v T| ≤ total v / (1 + total v) := by
  obtain ⟨a, b⟩ := removed_bounds v T
  have pos := add_pos_of_pos_of_nonneg (show (0 : ℚ) < 1 by norm_num) (total_nonneg v)
  rw [repair, div_sub' pos.ne', abs_div, abs_of_pos pos,
    div_le_div_iff_of_pos_right pos, abs_le]
  constructor <;> linarith [mul_nonneg (h T).1 (total_nonneg v),
    mul_le_mul_of_nonneg_right (h T).2 (total_nonneg v)]

end Correction

/-- The coefficient on trigger T is the test score of the coordinate
vector at T. It depends only on the chosen mask and the signal set. -/
def weight (M T : Finset S) := score (fun U => if T = U then 1 else 0) M

theorem portfolio (v : Finset S → ℚ) (M : Finset S) :
    ∑ T, weight M T * v T = score v M := by
  let e (T U : Finset S) : ℚ := if T = U then 1 else 0
  have lin : recover v = fun U => ∑ T, recover (e T) U * v T := by
    refine identify _ _ fun U => ?_
    rw [sum_comm]
    simp_rw [← sum_mul, ← recover_spec]
    simp [e, sub_mul, sum_sub_distrib]
  by_cases h : 1 < M.card
  · simpa only [weight, score, h, ↓reduceIte, e] using (congrFun lin M).symm
  · simp [weight, score, h]

/-- A listing keeps the tests executable without ordering the signal
type. Repeated listings of a trigger are discarded. -/
abbrev Catalog (S : Type) [DecidableEq S] [Fintype S] :=
  {rows : List (Finset S) // rows.toFinset = univ}

variable (catalog : Catalog S)

def test (i : I) (M : Finset S) : Test (Claim I S) :=
  ⟨catalog.val.dedup.map (fun T => (trigger i T, weight M T)), 0, 1, zero_le_one⟩

def quotes (p : Claim I S → ℚ) (i : I) (T : Finset S) := p (trigger i T)

theorem test_quote (i : I) (M : Finset S) (p : Claim I S → ℚ) :
    (test catalog i M).quote p = score (quotes p i) M := by
  have full : catalog.val.dedup.toFinset = univ := by simp [catalog.property]
  rw [← portfolio, ← full, List.sum_toFinset _ (List.nodup_dedup catalog.val)]
  simp [test, Test.quote, Function.comp_def, quotes]

theorem all_tests (i : I) (p : Claim I S → ℚ) :
    (∀ M, (test catalog i M).quote p ≤ (test catalog i M).upper) ↔ Fits (quotes p i) := by
  rw [fits_iff]
  simp only [test_quote, score]
  constructor
  · intro h M hm
    simpa [hm, test] using h M
  · intro h M
    split
    · exact h M ‹_›
    · exact le_rfl

/-- Independent information can fix gross gains as well as net prices.
The gains already include any common rescaling of payoffs. -/
def FitsGiven (v : Finset S → ℚ) (g : S → ℚ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (seen : A → Finset S) (fee : A → ℚ),
    (∀ a, 0 ≤ fee a) ∧ ∀ T, v T = v ∅ + net seen g fee T

theorem singleton_entry (v : Finset S → ℚ) (s : S) :
    recover v {s} = v univ - v (univ.erase s) := by
  have empty : recover v ∅ = 0 := by simpa using (recover_spec v ∅).symm
  have h : (univ : Finset S) \ {s} = univ.erase s := by ext; simp
  have sets : ({s} : Finset S).powerset = {∅, {s}} := by
    ext T
    simp [subset_singleton_iff]
  rw [← h, recover_spec, sets]
  simp [empty]

/-- Dropping a single signal from the full trigger measures the smallest
gross gain for that signal compatible with a nonnegative fee table. -/
theorem given_iff (v : Finset S → ℚ) (g : S → ℚ) :
    FitsGiven v g ↔ Fits v ∧ ∀ s, v univ - v (univ.erase s) ≤ g s := by
  let centered := fun T => v T - v ∅
  have shift : recover centered = recover v := by
    apply identify
    intro T
    rw [← recover_spec]
    unfold centered
    ring
  constructor
  · rintro ⟨A, inst, masks, fees, pos, h⟩
    refine ⟨⟨A, inst, masks, g, fees, pos, h⟩, fun s => ?_⟩
    have heq : centered = net masks g fees :=
      funext fun T => sub_eq_iff_eq_add'.mpr (h T)
    rw [← singleton_entry, ← shift, heq, recover_net, coeff_singleton]
    exact sub_le_self _ (sum_nonneg fun a _ => pos a)
  · rintro ⟨fit, le⟩
    let fees (M : Finset S) : ℚ := (∑ s with ({s} : Finset S) = M, g s) - recover v M
    have empty : recover v ∅ = 0 := by simpa using (recover_spec v ∅).symm
    refine ⟨Finset S, inferInstance, id, fees, fun M => ?_, fun T => ?_⟩
    · rcases lt_trichotomy M.card 1 with small | single | large
      · have eq : M = ∅ := card_eq_zero.mp (by omega)
        simp [eq, fees, empty]
      · obtain ⟨s, rfl⟩ := card_eq_one.mp single
        simpa [fees, sum_filter, singleton_entry] using sub_nonneg.mpr (le s)
      · have no (s : S) : ({s} : Finset S) ≠ M := by
          rintro rfl
          simp at large
        simpa [fees, no] using neg_nonneg.mpr ((fits_iff _).mp fit M large)
    · have eq : coeff id g fees = recover v := by
        funext M
        by_cases hm : M = ∅
        · simp [hm, empty]
        have h (N : Finset S) : (N ≠ ∅ ∧ N = M) ↔ N = M := by grind
        simp [coeff, h, fees, sum_filter]
      rw [← rebuild_coeff, eq, ← shift, rebuild_recover (show centered ∅ = 0 from sub_self _)]
      unfold centered
      ring

/-- Two quotes suffice to test the extra condition for a specified signal. -/
def grossTest (i : I) (s : S) (g : ℚ) : Test (Claim I S) :=
  ⟨[(trigger i univ, 1), (trigger i (univ.erase s), -1)], g, 1, zero_le_one⟩

theorem given_tests (i : I) (p : Claim I S → ℚ) (g : S → ℚ) :
    ((∀ M, (test catalog i M).quote p ≤ (test catalog i M).upper) ∧
      ∀ s, (grossTest i s (g s)).quote p ≤ g s) ↔ FitsGiven (quotes p i) g := by
  rw [all_tests, given_iff]
  simp [grossTest, Test.quote, quotes, sub_eq_add_neg]

theorem test_loss (i : I) (M : Finset S) (p : Claim I S → ℚ) :
    (test catalog i M).loss p = violation (quotes p i) M ^ 2 := by
  rw [Test.loss, Test.excess, test_quote]
  simp [test, violation]

/-- A registered rule may change both workload and mask from past prices. -/
abbrev Pick (I S : Type) := (n : ℕ) → (Fin n → Claim I S → ℚ) → I × Finset S

def audit (pick : Pick I S) : Audit (Claim I S) := fun n h =>
  test catalog (pick n h).1 (pick n h).2

def error (pick : Pick I S) (P : Market (Claim I S) ℚ) (n : ℕ) :=
  let q := pick n (fun d => P d.val)
  violation (quotes (P n) q.1) q.2

variable {World : Type*} [Fintype B] [DecidableEq B] {W : WorldStream World}
    {sheets : World → I → Sheet B S} {P : Market (Claim I S) ℚ}
    (base : ℕ → Policy (Claim I S)) (pool : ℕ → Audit (Claim I S))

theorem bounded_violations (live : ∀ n, (W.atDay n).Nonempty)
    (li : Protected base pool W (payout sheets) P)
    (pick : Pick I S) (registered : ∃ k, pool k = audit catalog pick) :
    ∃ C : ℚ, ∀ N, ∑ n ∈ range (N+1), error pick P n ^ 2 ≤ C := by
  obtain ⟨k, hk⟩ := registered
  have valid (n : ℕ) (w : World) (_ : w ∈ W.atDay n) :
      (selected (pool k) P n).quote (payout sheets w) ≤ (selected (pool k) P n).upper := by
    rw [hk, selected, audit]
    exact (all_tests catalog _ (payout sheets w)).mpr (sheet_fits (sheets w _)) _
  simpa only [hk, selected, audit, test_loss, error] using bounded base pool live li k valid

/-- In addition to selecting a workload, a critic can select a single
signal and a certified upper bound on its gross. Only the inequalities
on the actual history and the then-plausible worlds matter. -/
abbrev Cap (I S : Type) := (n : ℕ) → (Fin n → Claim I S → ℚ) → I × S × ℚ

def grossAudit (cap : Cap I S) : Audit (Claim I S) := fun n h =>
  let (i, s, g) := cap n h
  grossTest i s g

theorem bounded_gross (live : ∀ n, (W.atDay n).Nonempty)
    (li : Protected base pool W (payout sheets) P) (cap : Cap I S)
    (registered : ∃ k, pool k = grossAudit cap)
    (cover : ∀ n, ∀ w ∈ W.atDay n, let q := cap n (fun d => P d.val)
      (sheets w q.1).scale * (sheets w q.1).gross q.2.1 ≤ q.2.2) :
    ∃ C : ℚ, ∀ N, ∑ n ∈ range (N+1), (selected (grossAudit cap) P n).loss (P n) ≤ C := by
  obtain ⟨k, hk⟩ := registered
  rw [← hk]
  apply bounded base pool live li k
  intro n w hw
  let q := cap n (fun d => P d.val)
  let t := sheets w q.1
  have given : FitsGiven t.value (fun s => t.scale * t.gross s) := by
    refine ⟨B, inferInstance, t.seen, fun b => t.scale * t.fee b,
      fun b => mul_nonneg t.scale_nonneg (t.nonneg b), fun T => ?_⟩
    simp only [Sheet.value, net_empty, mul_zero, add_zero]
    simp only [net, mul_sub, mul_sum]
  have estimate := ((given_iff _ _).mp given).2 q.2.1
  rw [hk]
  change (grossTest q.1 q.2.1 q.2.2).quote (payout sheets w) ≤ q.2.2
  simpa [Test.quote, grossTest, payout, trigger, t, sub_eq_add_neg] using
    estimate.trans (cover n w hw)

abbrev Workload (I S : Type) := (n : ℕ) → (Fin n → Claim I S → ℚ) → I

def scan (path : Workload I S) (M : Finset S) : Pick I S := fun n h => (path n h, M)

def observed (path : Workload I S) (P : Market (Claim I S) ℚ) (n : ℕ) :=
  quotes (P n) (path n (fun d => P d.val))

/-- Register one critic per mask on the same workload path. These critics
suffice to bound squared corrections even if a different trigger is picked
*after* seeing each day's quotes. -/
theorem bounded_repair (live : ∀ n, (W.atDay n).Nonempty)
    (li : Protected base pool W (payout sheets) P)
    (hp : ∀ n φ, 0 ≤ P n φ ∧ P n φ ≤ 1) (path : Workload I S)
    (cover : ∀ M, ∃ k, pool k = audit catalog (scan path M)) :
    ∃ C : ℚ, ∀ N (T : ℕ → Finset S), ∑ n ∈ range (N+1),
      (repair (observed path P n) (T n) - observed path P n (T n)) ^ 2 ≤ C := by
  choose C cap using fun M =>
    bounded_violations catalog base pool live li (scan path M) (cover M)
  refine ⟨(univ : Finset (Finset S)).card * ∑ M, C M, fun N T => ?_⟩
  let v := observed path P
  have point (n : ℕ) : (repair (v n) (T n) - v n (T n)) ^ 2 ≤
      (univ : Finset (Finset S)).card * ∑ M, violation (v n) M ^ 2 := by
    have unit (U) : 0 ≤ v n U ∧ v n U ≤ 1 := hp n _
    have small := (repair_error (v n) unit (T n)).trans
      (div_le_self (total_nonneg _) (le_add_of_nonneg_right (total_nonneg _)))
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) small 2).trans
      (OnlineCalibration.sq_sum_le_card_mul_sum_sq univ (violation (v n)))
  refine le_trans (sum_le_sum fun n _ => point n) ?_
  rw [← mul_sum, sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun M _ => cap M N) (Nat.cast_nonneg _)

/-- Affordable world tables admit a protected market with the full bank
for any specified adaptive workload path. -/
theorem protected_exists (W : WorldStream World) (tables : World → I → Sheet B S)
    (h : ∀ w ∈ W.atDay 0, ∀ i, (tables w i).Affordable) (path : Workload I S) :
    ∃ (critics : ℕ → Audit (Claim I S)) (Q : Market (Claim I S) ℚ),
      (∀ M, ∃ k, critics k = audit catalog (scan path M)) ∧
      (∀ n φ, 0 ≤ Q n φ ∧ Q n φ ≤ 1) ∧ Protected base critics W (payout tables) Q := by
  obtain ⟨f, hf⟩ := exists_surjective_nat (Finset S)
  let critics := fun k => audit catalog (scan path (f k))
  obtain ⟨Q, unit, li⟩ := AdaptiveGraded.exists_market (bank base critics)
    (W := W) (eval := payout tables) (fun w hw => payout_unit (h w hw))
  refine ⟨critics, Q, fun M => ?_, unit, li⟩
  obtain ⟨k, rfl⟩ := hf M
  exact ⟨k, rfl⟩

end Rati.Bridge.ActivationAudit
