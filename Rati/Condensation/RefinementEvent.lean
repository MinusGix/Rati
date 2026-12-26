/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ConditionalCharge

/-!
# How much can a refinement change the probability of a label?

Suppose a label has conditional probability at least w at every
coarse report. On a set of refined reports of mass u it must still
appear with mass at least wu/2 minus the information gained by
refining. The estimate works even when the label disappears on a
refined report.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Rati.Learning

private theorem marked_log {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hd : 0 < d) (supp : 0 < a → 0 < b)
    {u : ℝ} (hu : u = 0 ∨ u = 1) :
    a - c * b / d + u * (c * b / d / 2) ≤
      a * (log d - log b - (log c - log a) + u) := by
  rcases ha.eq_or_lt with eq | pos
  · have t := div_nonneg (mul_nonneg hc.le hb) hd.le
    rcases hu with rfl|rfl <;> rw [← eq] <;> linarith only [t]
  have p := supp pos
  have t := div_pos (mul_pos hc p) hd
  have l : log (a / (c * b / d)) = log a - (log c + log b - log d) := by
    rw [log_div pos.ne' t.ne',log_div (mul_pos hc p).ne' hd.ne',log_mul hc.ne' p.ne']
  rcases hu with rfl|rfl
  · have h := sub_le_mul_log_div pos.le t.le (fun _ => t.ne')
    rw [l] at h
    linarith only [h]
  have h := sub_le_mul_log_div (show 0 ≤ 2 * a by positivity) t.le (fun _ => t.ne')
  rw [mul_div_assoc 2 a, log_mul (by norm_num) (div_pos pos t).ne', l] at h
  linarith only [h,mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)) pos.le]

variable {E X Y S : Type} [Fintype E] (μ : Law E)

private theorem sum_fiber (s : E → S) (x : E → X) (i : X)
    (A : Finset S) (covers : ∀ t, s t ∈ A) :
    ∑ a ∈ A, μ.mass (fun t => (s t,x t)) (a,i) = μ.mass x i := by
  classical
  simp only [mass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : x t = i <;> simp [h,covers]

open Classical in
/-- An unlikely label after refining a report must have been unlikely
before refinement, unless the refinement saves conditional entropy.
The test on the refined reports is arbitrary. -/
theorem refinement_event (s : E → S) (z : S)
    {x : E → X} {y : E → Y} (reads : Function.FactorsThrough x y)
    (onto : Function.Surjective y) (test : Y → ℝ) (binary : ∀ i, test i = 0 ∨ test i = 1)
    {w : ℝ} (floor : ∀ e, w * μ.mass x (x e) ≤ μ.mass (fun t => (s t, x t)) (z, x e)) :
    w / 2 * μ.p.expect (test ∘ y) ≤
      μ.given s x - μ.given s y +
      μ.p.expect (fun t => if s t = z then test (y t) else 0) := by
  classical
  let := Fintype.ofSurjective y onto
  let A := insert z (Finset.univ.image s)
  have covers (t) : s t ∈ A := by simp [A]
  have mem : z ∈ A := Finset.mem_insert_self _ _
  have ne : Nonempty E := by
    by_contra! h
    simpa using μ.p.sum_eq_one
  have : Nonempty X := ne.map x
  obtain ⟨g,hg⟩ := (Function.factorsThrough_iff x).mp reads
  have at_x (t : E) : g (y t) = x t := (congrFun hg t).symm
  let a := fun u : S × Y => μ.mass (fun t => (s t,y t)) u
  let b := fun u : S × Y => μ.mass (fun t => (s t,x t)) (u.1,g u.2)
  let c := μ.mass y
  let d := fun i => μ.mass x (g i)
  let flag := fun u : S × Y => if u.1 = z then test u.2 else 0
  let charge := fun u : S × Y =>
    log (d u.2) - log (b u) - (log (c u.2) - log (a u)) + flag u
  have row (i : Y) : w / 2 * (c i * test i) ≤ ∑ r ∈ A, a (r,i) * charge (r,i) := by
    obtain ⟨e,rfl⟩ := onto i
    have dc : 0 < d (y e) := by unfold d; rw [at_x]; exact μ.mass_pos x e
    let j := y e
    let ref := fun r => c j * b (r,j) / d j
    have sa : ∑ r ∈ A, a (r,j) = c j := μ.sum_fiber s y j A covers
    have sb : ∑ r ∈ A, ref r = c j := by
      unfold ref
      rw [← Finset.sum_div, ← Finset.mul_sum]
      have h : (∑ r ∈ A, b (r,j)) = d j := μ.sum_fiber s x (g j) A covers
      rw [h,mul_div_cancel_right₀ _ dc.ne']
    have lo : w * c j ≤ ref z := by
      have h : w * d j ≤ b (z,j) := by simp only [b,d,j,at_x]; exact floor e
      rw [le_div_iff₀ dc]
      linarith only [mul_le_mul_of_nonneg_left h (μ.mass_nonneg y j)]
    have total : ∑ r ∈ A, flag (r,j) * (ref r / 2) = test j * (ref z / 2) := by
      simp [flag,ite_mul,mem]
    calc
      _ ≤ ∑ r ∈ A, (a (r,j) - ref r + flag (r,j) * (ref r / 2)) := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,sa,sb,total]
        change w / 2 * (c j * test j) ≤ _
        rcases binary j with h|h <;> rw [h] <;> linarith only [lo]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro r _
        apply marked_log (μ.mass_nonneg _ _) (μ.mass_nonneg _ _) (μ.mass_pos y e) dc
        · intro pos
          obtain ⟨t,h⟩ := (μ.mass_pos_iff _ _).mp pos
          obtain ⟨l,k⟩ := Prod.mk.inj h
          exact (μ.mass_pos_iff _ _).mpr ⟨t,Prod.ext l ((at_x t).symm.trans (congrArg g k))⟩
        unfold flag
        split
        · exact binary _
        exact Or.inl rfl
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => row i
  rw [← Finset.mul_sum, Finset.sum_comm (f := fun i r => a (r,i) * charge (r,i)),
    ← Finset.sum_product (f := fun u => a u * charge u)] at h
  have e1 := μ.group_on y Finset.univ (fun _ => Finset.mem_univ _) test
  have e2 := μ.group_on (fun t => (s t,y t)) (A ×ˢ Finset.univ)
    (fun t => Finset.mem_product.mpr ⟨covers t,Finset.mem_univ _⟩) charge
  change w / 2 * (∑ i, μ.mass y i * test i) ≤
    ∑ u ∈ A ×ˢ Finset.univ, μ.mass (fun t => (s t,y t)) u * charge u at h
  rw [e1,e2] at h
  rw [← μ.expect_charge s x,← μ.expect_charge s y,← ProbDist.expect_sub,← ProbDist.expect_add]
  simpa only [charge,flag,a,b,c,d,at_x,Law.charge,ProbDist.expect,Function.comp_def] using h

end Rati.Condensation.Law
