/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFast
import Rati.Learning.Coordinate

/-!
# A family of parity experiments with unknown local bit conventions

One reader reports an index and a bit. Its convention for the bit
can vary by index. The second reader reports just a bit. Learning
the two partitions up to simultaneous reversal is enough to learn
the whole vector of conventions.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit.Indexed
open Real Set TwoReader Masks Words Law Rati.Learning Rati.Learning.Coordinate

variable {I : Type} [Fintype I] (n : Noise) (α : Law I) (o : I) (θ : I → Bool)

abbrev Datum (I : Type) := I × Bool × Bool

/-- Conditional on the sampled index, observe two signs whose relative
orientation carries a noisy reading of its unknown bit. -/
def channel : Channel Bool (Bool × Bool) ℝ where
  kernel k := {
    prob := fun z => cell n (z.1 ^^ k) z.2
    nonneg := fun z => (square n).p.nonneg (z.1 ^^ k,z.2)
    sum_eq_one := by
      cases k <;> norm_num [Fintype.sum_prod_type,Fintype.sum_bool,cell] <;> ring }

theorem affinity : retention (channel n) = 1 - (1 - 2 * n.p)^2 := by
  have h : 0 ≤ (1-n.p)/2 * (n.p/2) :=
    mul_nonneg (by linarith [n.small]) (by linarith [n.pos])
  norm_num [retention,bhattacharyya,channel,Fintype.sum_prod_type,Fintype.sum_bool,cell]
  rw [mul_comm (n.p / 2)]
  nlinarith only [sq_sqrt h]

theorem factor_eq (i : I) :
    factor α.p (channel n) i = 1 - α.p i * (1 - 2 * n.p)^2 := by
  rw [factor,affinity]
  ring

def law : Law (Datum I) where
  p := sample α.p (channel n) θ
  pos w := mul_pos (α.pos w.1) ((square n).pos (w.2.1 ^^ θ w.1,w.2.2))

theorem law_apply (w : Datum I) :
    (law n α θ).p w = α.p w.1 * cell n (w.2.1 ^^ θ w.1) w.2.2 := rfl

def view (i : Bool) (w : Datum I) : I × Bool :=
  if i then (o,w.2.2) else (w.1,w.2.1)

def truth (w : Datum I) := (w.2.1 ^^ θ w.1,w.2.2)

theorem left_mass (i : I) (l : Bool) :
    (law n α θ).mass (view o false) (i,l) = α.p i / 2 := by
  classical
  rw [Law.mass,Fintype.sum_prod_type,Finset.sum_eq_single i]
  · cases l <;> cases h : θ i <;>
      norm_num [law_apply,view,Fintype.sum_prod_type,Fintype.sum_bool,cell,h] <;> ring
  · intro j _ ne
    simp [view,ne]
  simp

theorem right_mass (r : Bool) :
    (law n α θ).mass (view o true) (o,r) = 1/2 := by
  classical
  have h : (1 : ℝ) / 2 = ∑ i, α.p i * (1/2) := by
    rw [← Finset.sum_mul,α.p.sum_eq_one,one_mul]
  rw [Law.mass,Fintype.sum_prod_type,h]
  apply Finset.sum_congr rfl
  intro i _
  cases r <;> cases h : θ i <;>
    norm_num [law_apply,view,Fintype.sum_prod_type,Fintype.sum_bool,cell,h] <;> ring

theorem joint_mass (w v : Datum I) :
    (law n α θ).mass (reports (view o)) (view o false w,view o true v) =
      α.p w.1 * cell n (w.2.1 ^^ θ w.1) v.2.2 := by
  rw [Law.mass,Finset.sum_eq_single (w.1,w.2.1,v.2.2)]
  · rw [ite_eq_left (by rfl),law_apply]
  · intro j _ ne
    apply ite_eq_right
    intro eq
    simp only [reports,view,ite_true,Bool.false_eq_true,ite_false,Prod.mk.injEq] at eq
    exact ne (Prod.ext eq.1.1 (Prod.ext eq.1.2 eq.2.2))
  simp

/-- These estimation problems are genuine parity experiments. -/
theorem experiment : Experiment n (law n α θ) (view o) (truth θ) := by
  have reads (i) : Function.FactorsThrough (Words.read i ∘ truth θ) (view o i) := by
    intro u v h
    cases i <;> simp only [view,ite_true,Bool.false_eq_true,ite_false,
      Prod.mk.injEq,eq_self,true_and] at h
    · simp [Words.read,truth,h.1,h.2]
    exact h
  apply (experiment_iff_likelihood reads).mpr
  intro w v
  rw [likelihood]
  erw [joint_mass n α o θ w v]
  change _ / ((law n α θ).mass (view o false) (w.1,w.2.1) *
    (law n α θ).mass (view o true) (o,v.2.2)) = _
  rw [left_mass,right_mass,div_eq_iff (by have := α.pos w.1; positivity)]
  unfold truth
  ring

end Rati.Condensation.NoisyParity.Refined.Fit.Indexed
