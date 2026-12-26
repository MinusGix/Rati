/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityIndexed

/-!
# Learning the two partitions forces learning every convention

Read both estimated signs on a common displayed bit and compare
them. Simultaneously reversing both signs has no effect on this
estimate of the hidden vector.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit.Indexed
open Real Set TwoReader Masks Words Law Rati.Learning Rati.Learning.Coordinate

variable {I : Type} [Fintype I] (n : Noise) (α : Law I) (o : I) (θ : I → Bool)

abbrev Labeling (I : Type) := Rule (I × Bool)

def decode (l : Bool) (c : Labeling I) (i : I) :=
  c false (i,l) ^^ c true (o,l)

def totalError (c : Labeling I) (k : Bool) :=
  errors (law n α θ) (truth θ) (orientBy k ∘ applyRule c (view o))

/-- The orientation is chosen once for both reports. -/
def error (c : Labeling I) := min (totalError n α o θ c false) (totalError n α o θ c true)

private theorem decode_step (u v k l z : Bool)
    (a : decide (u = k) = (l ^^ z)) (b : decide (v = k) = l) : (u ^^ v) = z := by
  cases u <;> cases v <;> cases k <;> cases l <;> cases z <;> simp at a b ⊢

omit [Fintype I] in
theorem exact (c : Labeling I) {k : Bool}
    (h : orientBy k ∘ applyRule c (view o) = truth θ) (l : Bool) :
    decode o l c = θ := by
  funext i
  have eq := congrFun h (i,l,l)
  simp only [Function.comp_apply,applyRule,view,orientBy,truth,ite_true,Bool.false_eq_true,
    ite_false,Prod.mk.injEq] at eq
  unfold decode
  exact decode_step _ _ k l _ eq.1 eq.2

private def left (c : Labeling I) (k : Bool) (i : I) (l : Bool) :=
  miss (l ^^ θ i) (decide (c false (i,l) = k))

private def right (c : Labeling I) (k l : Bool) :=
  miss l (decide (c true (o,l) = k))

private theorem row (c : Labeling I) (k) :
    err (law n α θ) (truth θ) (orientBy k ∘ applyRule c (view o)) false =
      ∑ i, α.p i * (left θ c k i false + left θ c k i true) / 2 := by
  have h := (law n α θ).group_on (view o false) Finset.univ (fun _ => Finset.mem_univ _)
    (fun z => left θ c k z.1 z.2)
  rw [err,ProbDist.expect]
  refine Eq.trans h.symm ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,left_mass,left_mass]
  ring

private theorem column (c : Labeling I) (k) :
    err (law n α θ) (truth θ) (orientBy k ∘ applyRule c (view o)) true =
      (right o c k false + right o c k true) / 2 := by
  have h := (law n α θ).group_on (fun w => w.2.2) Finset.univ (fun _ => Finset.mem_univ _)
    (right o c k)
  have mass (r) : (law n α θ).mass (fun w => w.2.2) r = 1/2 := by
    refine Eq.trans ?_ (right_mass n α o θ r)
    apply Law.mass_congr
    simp [view]
  rw [err,ProbDist.expect]
  refine Eq.trans h.symm ?_
  rw [Fintype.sum_bool,mass,mass]
  ring

omit [Fintype I] in
private theorem miss_le (c : Labeling I) (k l : Bool) (i : I) :
    (if decode o l c i = θ i then (0 : ℝ) else 1) ≤ left θ c k i l + right o c k l := by
  unfold left right miss
  by_cases h : (l ^^ θ i) = decide (c false (i,l) = k)
  · by_cases t : l = decide (c true (o,l) = k)
    · have e : decode o l c i = θ i := decode_step _ _ k l _ h.symm t.symm
      rw [ite_eq_left e,ite_eq_left h,ite_eq_left t,zero_add]
    simp only [ite_eq_left h,ite_eq_right t]
    split <;> norm_num
  rw [ite_eq_right h]
  split_ifs <;> norm_num

/-- Averaging the two direct convention estimates costs at most the
combined errors after the best simultaneous reversal. -/
theorem reduce (c : Labeling I) :
    (loss α.p θ (decode o false c) + loss α.p θ (decode o true c)) / 2 ≤
      error n α o θ c := by
  have step (k) :
      (loss α.p θ (decode o false c) + loss α.p θ (decode o true c)) / 2 ≤
        totalError n α o θ c k := by
    have avg := α.p.expect_const ((right o c k false + right o c k true) / 2)
    rw [ProbDist.expect] at avg
    rw [totalError,errors,row,column,← avg,← Finset.sum_add_distrib,loss,loss,
      ← Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (miss_le o θ c k false i) (α.p.nonneg i),
      mul_le_mul_of_nonneg_left (miss_le o θ c k true i) (α.p.nonneg i)]
  exact le_min (step _) (step _)

end Rati.Condensation.NoisyParity.Refined.Fit.Indexed
