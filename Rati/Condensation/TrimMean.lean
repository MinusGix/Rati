/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TrimScores

/-!
# Keeping a positive proportion of useful letters

The same balancing operation can be used for the public labels
and, independently in each retained word, for the states.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F J : Type} [Fintype E] [Fintype F] [Fintype J] {n r : ℕ}
    {p : Fin n → Law E} {f : J → Fin n → E → ℝ} {η B C D : ℝ}

theorem balanced_mean (w : Law F) (v : F → ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {n r : ℕ} {η : ℝ}, Scale n r η →
      ∃ a : (Fin n → F) → ℝ, Share w r (1 - η) a ∧ (∀ y, a y ≤ 1 - η / 2) ∧
        ∀ y, 0 < a y → n * w.p.expect v - n * D * √(modulus η) ≤ ∑ i, v (y i) := by
  let g := fun (_ _ : Unit) x => w.p.expect v - v x
  obtain ⟨D,o,z⟩ := balance_family (fun _ => w) g
    (fun _ _ => by simp [g,ProbDist.expect_sub,ProbDist.expect_const])
  refine ⟨D,o,?_⟩
  intro n r η s
  obtain ⟨a,h,j⟩ := z s (fun _ => ())
  refine ⟨a,⟨fun y => ⟨(h.range y).1,(h.range y).2.trans
    (sub_le_self _ (half_pos s.mem.1).le)⟩,h.moments⟩,fun y => (h.range y).2,fun y b => ?_⟩
  have e := j y b ()
  simp only [g,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at e
  linarith only [e]

def Normalized (p : Fin n → Law E) (r : ℕ) (η : ℝ) (a : (Fin n → E) → ℝ) :=
  (∀ x, a x ∈ Icc 0 2 ∧ (1 - η) * a x ≤ 1) ∧
    Agree r (fun x => (tensor p).p x * a x) (tensor p).p.prob

theorem Balanced.normalize {a : (Fin n → E) → ℝ} (h : Balanced p r η a)
    (s : Scale n r η) :
    Normalized p r η (fun x => a x / (1 - η)) := by
  have v : 0 < 1 - η := by linarith only [s.mem.2]
  refine ⟨fun x => ⟨⟨div_nonneg (h.range x).1 v.le,(div_le_iff₀ v).mpr
    (by linarith only [(h.range x).2,s.mem.2])⟩,
    (mul_div_cancel₀ _ v.ne').trans_le ((h.range x).2.trans
      (sub_le_self _ (half_pos s.mem.1).le))⟩,fun l b f u => ?_⟩
  apply mul_left_cancel₀ v.ne'
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Eq.trans ?_ ((h.moments b f u).trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc,mul_left_comm (1 - η),mul_div_cancel₀ _ v.ne']
  exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _

omit [Fintype F] [Fintype J] in
theorem normalized_family [Finite F] [Finite J] [Nonempty J]
    (q : F → Law E) (g : J → F → E → ℝ) (h : ∀ j i, (q i).p.expect (g j i) = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ {n r : ℕ} {η : ℝ}, Scale n r η → ∀ y : Fin n → F,
      ∃ a, Normalized (q ∘ y) r η a ∧ ∀ x, 0 < a x → ∀ j, ∑ i, g j (y i) (x i) ≤
        n * D * √(modulus η) := by
  obtain ⟨D,o,b⟩ := balance_family q g h
  refine ⟨D,o,?_⟩
  intro n r η s y
  obtain ⟨a,m,l⟩ := b s y
  have e : 0 < 1 - η := by linarith only [s.mem.2]
  exact ⟨_,m.normalize s,fun x j => l x ((div_pos_iff_of_pos_right e).mp j)⟩

theorem small_scale (D : ℝ) {ε : ℝ} (h : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η ∈ Ioc (0 : ℝ) δ, D * √(modulus η) < ε := by
  have c : Continuous (fun η => D * √(modulus η)) := by fun_prop
  obtain ⟨t,o,a⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x := 0)) ε h
  refine ⟨t / 2,half_pos o,fun η b => ?_⟩
  have m : dist η 0 < t := by
    rw [Real.dist_eq,sub_zero,abs_of_pos b.1]
    exact b.2.trans_lt (half_lt_self o)
  have u := a m
  simp only [Real.dist_eq,modulus_zero,sqrt_zero,mul_zero,sub_zero] at u
  exact (le_abs_self _).trans_lt u

end Rati.Condensation.Law.Marginal
