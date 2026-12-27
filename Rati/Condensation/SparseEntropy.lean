/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ReferenceEntropy
import Rati.Condensation.RefinementGain

/-!
# Conditional entropy with a small number of extra atoms

Given the coarse value, only the extra atoms beyond one per fibre
can cost entropy. A cap on the mass lets us count those atoms while
paying for unusually heavy fibres separately.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E B : Type} [Fintype E] [DecidableEq B]
    {μ : Law E} {b : E → B} {L : ℕ} {p : ℝ}

private theorem capped_sum (small : Fintype.card E ≤ (Finset.univ.image b).card + L)
    (d : 0 < p) :
    ∑ i, min (μ.mass b (b i)) p ≤ 1 + L * p := by
  have h := Finset.sum_image_le_of_nonneg (s := Finset.univ) (g := b)
    (f := fun u => p - min (μ.mass b u) p)
    (fun _ _ => sub_nonneg.mpr (min_le_right _ _))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at h
  have t : ∑ u ∈ Finset.univ.image b, μ.mass b u = 1 := by
    simpa only [mul_one,μ.p.sum_eq_one] using μ.group_on b _ (fun i =>
      Finset.mem_image_of_mem b (Finset.mem_univ i)) (fun _ => 1)
  have a : (Fintype.card E : ℝ) ≤ (Finset.univ.image b).card + (L : ℝ) := by exact_mod_cast small
  have z : ∑ u ∈ Finset.univ.image b, min (μ.mass b u) p ≤ 1 :=
    (Finset.sum_le_sum (fun _ _ => min_le_left _ _)).trans_eq t
  linarith only [h,z,mul_le_mul_of_nonneg_right a d.le]

/-- Each atom in excess of one per fibre costs at most `p` nats,
apart from a correction involving only the coarse distribution. -/
theorem sparse_entropy (μ : Law E) (small : Fintype.card E ≤ (Finset.univ.image b).card + L)
    (d : 0 < p) :
    μ.given id b ≤ L * p + μ.p.expect (fun i => max (log (μ.mass b (b i)) - log p) 0) := by
  let m := fun i => μ.mass b (b i)
  have one (i : E) :
      μ.p i * (-log (μ.mass id (id i))) - μ.p i * (-log (m i)) ≤
        min (m i) p - μ.p i + μ.p i * max (log (m i) - log p) 0 := by
    have u : 0 < m i := μ.mass_pos b i
    have a := μ.pos i
    have v := lt_min u d
    have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos v a)) a.le
    rw [log_div v.ne' a.ne',sub_mul,sub_mul,div_mul_cancel₀ _ a.ne',one_mul] at h
    rw [id_eq,μ.push_id i]
    rcases le_total (m i) p with g|g
    · rw [min_eq_left g] at h ⊢
      rw [max_eq_right (sub_nonpos.mpr (log_le_log u g))]
      linarith only [h]
    rw [min_eq_right g] at h ⊢
    rw [max_eq_left (sub_nonneg.mpr (log_le_log d g))]
    linarith only [h]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => one i)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ProbDist.sum_eq_one] at h
  rw [μ.given_of_factor (show Function.FactorsThrough b id from fun _ _ e => congrArg b e)]
  exact h.trans (add_le_add (by
    unfold m; linarith only [capped_sum (μ := μ) small d]) le_rfl)

/-- Expected shortfall of the realized surprise below `B` nats. -/
def shortfall {X : Type} (μ : Law E) (f : E → X) (B : ℝ) :=
  μ.p.expect (fun i => max (B + log (μ.mass f (f i))) 0)

omit [DecidableEq B] in
theorem SameLaw.shortfall {F : Type} [Fintype F] {ν : Law F} {t : F → B}
    (h : μ.SameLaw b ν t) (B : ℝ) : μ.shortfall b B = ν.shortfall t B := by
  unfold Law.shortfall
  rw [funext h]
  exact h.expect (fun x => max (B + log (ν.mass t x)) 0)

theorem sparse_shortfall (μ : Law E) (small : Fintype.card E ≤ (Finset.univ.image b).card + L)
    (B : ℝ) :
    μ.given id b ≤ L * exp (-B) + μ.shortfall b B := by
  have a := μ.sparse_entropy small (exp_pos (-B))
  simp only [log_exp,sub_neg_eq_add,add_comm _ B] at a
  exact a

end Rati.Condensation.Law
