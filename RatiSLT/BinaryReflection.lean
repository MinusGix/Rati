/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryWaiting

/-!
# Waiting under an alternative by reflecting a suffix

Fair continuations are symmetric. If there is any positive chance
of never stopping on a fair stream, one can freeze a long enough
prefix that late stops cannot use up both halves of that symmetry.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.Waiting

open Rati.Learning Classification BinaryRegression DiscountProbe MeasureTheory Filter Set

variable {u : ℕ → ℝ} {n k : ℕ} {E : Events}

def turn (k n : ℕ) : Row n ≃ Row n where
  toFun a i := if i.val < k then a i else !(a i)
  invFun a i := if i.val < k then a i else !(a i)
  left_inv a := by funext i; by_cases hi : i.val < k <;> simp [hi]
  right_inv a := by funext i; by_cases hi : i.val < k <;> simp [hi]

theorem turn_initial (h : k ≤ n) (a : Row n) :
    initial h (turn k n a) = initial h a := by
  funext i
  simp [turn, initial, i.isLt]

theorem fair_equal (a b : Row n) : truth 0 n a = truth 0 n b := by
  simp [truth, law, ProbDist.pi_apply, choice_zero, ProbDist.uniform_apply]

def prefixCost (u : ℕ → ℝ) (k : ℕ) := ∑ i ∈ Finset.range k, |u i|

theorem turn_sum (u : ℕ → ℝ) (h : k ≤ n) (a : Row n) :
    -(2 * prefixCost u k) ≤ total u n a + total u n (turn k n a) := by
  have he : prefixCost u k = ∑ i : Fin n, if i.val < k then |u i| else 0 := by
    have hs : (Finset.range n).filter (fun i => i < k) = Finset.range k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      exact fun hi => hi.trans_le h
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then |u i| else 0) n,
      ← Finset.sum_filter, hs]
    rfl
  rw [he, Finset.mul_sum, ← Finset.sum_neg_distrib, total, total, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i.val < k
  · simp only [turn, Equiv.coe_fn_mk, hi, ite_true, sign]
    split <;> linarith only [le_abs_self (u i), neg_le_abs (u i)]
  cases ha : a i <;> simp [turn, hi, sign, ha]

theorem turn_pair (u : ℕ → ℝ) (h : k ≤ n) (a : Row n) :
    truth 0 n a ≤ Real.exp (prefixCost u k + cost u n) *
        (truth u n a + truth u n (turn k n a)) := by
  have he (b : Row n) (hb : -prefixCost u k ≤ total u n b) :
      truth 0 n a ≤ Real.exp (prefixCost u k + cost u n) * truth u n b := by
    rw [fair_equal a b, ← Real.log_le_log_iff (show 0 < truth 0 n b from law_pos _ _)
      (mul_pos (Real.exp_pos _) (show 0 < truth u n b from law_pos _ _)),
      Real.log_mul (Real.exp_pos _).ne' (show 0 < truth u n b from law_pos _ _).ne',
      Real.log_exp]
    linarith only [total_log u b, hb]
  rw [mul_add]
  by_cases ha : -prefixCost u k ≤ total u n a
  · exact (he a ha).trans (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le
      ((truth u n).nonneg _)))
  have hb : -prefixCost u k ≤ total u n (turn k n a) := by
    linarith only [ha,turn_sum u h a]
  exact (he _ hb).trans (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le
    ((truth u n).nonneg _)))

open Classical in
def waitingMass (u : ℕ → ℝ) (E : Events) (n : ℕ) (a : Row n) :=
  if PrefixEvent.byTime E n a then 0 else truth u n a

theorem tail_sum (u : ℕ → ℝ) (E : Events) (n : ℕ) :
    tail u E n = ∑ a, waitingMass u E n a := by
  classical
  rw [tail_eq, ProbDist.chance, ProbDist.expect]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : PrefixEvent.byTime E n a <;> simp [waitingMass,ha]

open Classical in
def earlyMass (E : Events) (h : k ≤ n) (a : Row n) :=
  if PrefixEvent.byTime E k (initial h a) then 0 else truth 0 n a

theorem early_sum (E : Events) (h : k ≤ n) : tail 0 E k = ∑ a : Row n, earlyMass E h a := by
  classical
  let A := {a : Row n | ¬ PrefixEvent.byTime E k (initial h a)}
  have he : {s | (k : WithTop ℕ) < PrefixEvent.first E s} = ProbDist.samplePrefix n ⁻¹' A := by
    ext s
    exact not_le.symm.trans (not_congr (PrefixEvent.first_le E s k))
  rw [tail, he, stream_chance, ProbDist.chance, ProbDist.expect]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : PrefixEvent.byTime E k (initial h a) <;> simp [earlyMass,A,ha]

theorem earlier (E : Events) (h : k ≤ n) (a : Row n)
    (ha : PrefixEvent.byTime E k (initial h a)) : PrefixEvent.byTime E n a := by
  obtain ⟨i,hi,hp⟩ := ha
  exact ⟨i,hi.trans h,hp⟩

theorem paired_mass (u : ℕ → ℝ) (E : Events) (h : k ≤ n) (a : Row n) :
    waitingMass 0 E n a + waitingMass 0 E n (turn k n a) ≤ earlyMass E h a +
      Real.exp (prefixCost u k + cost u n) *
        (waitingMass u E n a + waitingMass u E n (turn k n a)) := by
  by_cases hi : PrefixEvent.byTime E k (initial h a)
  · have ht := earlier E h (turn k n a) (by rwa [turn_initial h])
    simp [waitingMass, earlyMass, hi, ht, earlier E h a hi]
  have hp := Real.exp_pos (prefixCost u k + cost u n)
  by_cases ha : PrefixEvent.byTime E n a <;>
    by_cases hb : PrefixEvent.byTime E n (turn k n a) <;>
    simp only [waitingMass, earlyMass, hi, ha, hb, ite_false, ite_true, zero_add,
      add_zero, mul_zero, fair_equal (turn k n a) a]
  · exact (truth 0 n).nonneg a
  · exact le_add_of_nonneg_right (mul_nonneg hp.le ((truth u n).nonneg _))
  · exact le_add_of_nonneg_right (mul_nonneg hp.le ((truth u n).nonneg _))
  exact add_le_add_right (turn_pair u h a) _

theorem tail_pair (u : ℕ → ℝ) (E : Events) (h : k ≤ n) :
    2 * tail 0 E n ≤ tail 0 E k +
      Real.exp (prefixCost u k + cost u n) * (2 * tail u E n) := by
  have he := Finset.sum_le_sum (s := Finset.univ) (fun a _ => paired_mass u E h a)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, (turn k n).sum_comp,
    ← early_sum, ← tail_sum, ← two_mul] at he
  exact he

/-- No regularity or boundedness of the alternative is needed. -/
theorem tail_lower (u : ℕ → ℝ) (he : (streamLaw 0).real (PrefixEvent.ever E) < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * Real.exp (-cost u n) ≤ tail u E n := by
  let r := 1 - (streamLaw 0).real (PrefixEvent.ever E)
  have hr : 0 < r := sub_pos.mpr he
  obtain ⟨k,hk⟩ := ((tail_limit 0 E).eventually
    (gt_mem_nhds (show r < r + r / 2 from lt_add_of_pos_right _ (half_pos hr)))).exists
  refine ⟨r / 4 * Real.exp (-prefixCost u k), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  have hn' : r ≤ tail 0 E n := by
    rw [tail_deadline]
    exact sub_le_sub_left (measureReal_mono (PrefixEvent.deadline_subset E n)) _
  have hw := tail_pair u E hn
  rw [mul_assoc, ← Real.exp_add, ← neg_add, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  change tail 0 E k < r + r / 2 at hk
  linarith only [hw, hk, hn']

end Rati.SLT.BinaryEvidence.Waiting
