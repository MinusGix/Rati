/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordLayout
import Rati.Condensation.LetterCover

/-!
# Sampling one position of a word arranged in groups
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open TwoReader

variable {F E B R D : Type} [Fintype F] [Fintype R] (ν : Law F) {k l : ℕ}
  (x : F → Fin l → E) (s : (Fin k → F) → Fin k → B)

def grouped (k : ℕ) := flatten E k l ∘ word k x

omit [Fintype F] in
@[simp] theorem grouped_apply (a : Fin k → F) (i : Fin k) (j : Fin l) :
    grouped x k a (finProdFinEquiv (i,j)) = x (a i) j :=
  flatten_apply _ _ _

def decodeGroup (d : Fin l → B → D) (w : (Fin k → B) × Fin (k * l)) :=
  d (finProdFinEquiv.symm w.2).2 (w.1 (finProdFinEquiv.symm w.2).1)

variable [NeZero k] [NeZero l]

theorem grouped_given :
    l * ((ν.iid k).prod (position (k * l))).given
        (fun w => grouped x k w.1 w.2) (fun w => (s w.1,w.2)) =
      ∑ j : Fin l, (ν.indexed k).given (fun w => x (pick w) j) (packet s) := by
  apply mul_left_cancel₀ (show (k:ℝ) ≠ 0 by exact_mod_cast NeZero.ne k)
  rw [← mul_assoc,← Nat.cast_mul,sampled_given,Finset.mul_sum]
  unfold indexed packet
  simp_rw [sampled_given]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l)))]
  symm
  refine (Fintype.sum_prod_type
    (fun a : Fin k × Fin l => (ν.iid k).given (fun w => x (w a.1) a.2) s)).symm.trans ?_
  exact Fintype.sum_equiv finProdFinEquiv _ _ (by rintro ⟨i,j⟩; simp)

theorem grouped_same (d : Fin l → B → D) {ρ : Law R} {p : R → E} {t : R → D}
    (h : ∀ j : Fin l, (ν.indexed k).SameLaw
      (fun w => (x (pick w) j, d j (pick (packet s w)))) ρ (fun a => (p a, t a))) :
    ((ν.iid k).prod (position (k * l))).SameLaw
      (fun w => (grouped x k w.1 w.2, decodeGroup d (s w.1,w.2))) ρ
      (fun a => (p a, t a)) := by
  apply SameLaw.of_expect
  intro u
  let A := ρ.p.expect (fun a => u (p a,t a))
  let g := fun (a : Fin k → F) i => u (grouped x k a i,decodeGroup d (s a,i))
  let f := fun (j : Fin l) (a : Fin k → F) (i : Fin k) => u (x (a i) j,d j (s a i))
  have e (a) : (∑ i, g a i) = ∑ j, ∑ i, f j a i := by
    rw [Finset.sum_comm]
    refine (Fintype.sum_equiv finProdFinEquiv.symm _ (fun v => f v.2 a v.1) ?_).trans
      (Fintype.sum_prod_type _)
    intro i
    obtain ⟨⟨r,v⟩,rfl⟩ := finProdFinEquiv.surjective i
    simp only [f,g,decodeGroup,grouped_apply,Equiv.symm_apply_apply]
  have b (j) : (ν.iid k).p.expect (fun a => ∑ i, f j a i) = k * A :=
    (sampled_expect (ν.iid k) (f j)).symm.trans (congrArg ((k:ℝ) * ·) ((h j).expect u))
  apply mul_left_cancel₀ (show ((k * l:ℕ):ℝ) ≠ 0 by exact_mod_cast NeZero.ne (k * l))
  refine (sampled_expect (ν.iid k) g).trans ?_
  change _ = (k * l:ℕ)*A
  simp_rw [e]
  simp only [ProbDist.expect] at b ⊢
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,b]
  simp
  ring

end Rati.Condensation.Law
