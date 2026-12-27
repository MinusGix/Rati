/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityShellModel

/-!
# The source in agreement and orientation coordinates
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Counts
open Real Set TwoReader Masks Rati.Learning Law Law.Shell Words.Order

variable (p : Noise) {n : ℕ}

def agree (w : Fin n → State) (i : Fin n) : Bool := (w i).1 == (w i).2

def favor (h : Fin n → Bool) (w : Fin n → State) (i : Fin n) : Bool := (w i).1 == h i

def make (h z x : Fin n → Bool) (i : Fin n) := letter (h i) (z i) (x i)

theorem agree_make (h z x : Fin n → Bool) : agree (make h z x) = z := by
  funext i
  unfold agree make
  cases h i <;> cases z i <;> cases x i <;> rfl

theorem favor_make (h z x : Fin n → Bool) : favor h (make h z x) = x := by
  funext i
  unfold favor make
  cases h i <;> cases z i <;> cases x i <;> rfl

def coordinates (h : Fin n → Bool) :
    (Fin n → Bool) × (Fin n → Bool) ≃ (Fin n → State) where
  toFun j := make h j.1 j.2
  invFun w := (agree w,favor h w)
  left_inv j := Prod.ext (agree_make h j.1 j.2) (favor_make h j.1 j.2)
  right_inv w := by
    funext i
    dsimp only [make,agree,favor]
    obtain ⟨a,b⟩ := w i
    cases a <;> cases b <;> cases h i <;> rfl

theorem letter_law (b z x : Bool) :
    (flag p).p z * (uniform Bool).p x = (square p).p (letter b z x) := by
  rw [fair]
  cases z <;> cases b <;> cases x <;> simp [letter,flag_true,flag_false,square,cell] <;> ring

theorem coordinate_law (h : Fin n → Bool) :
    (((flag p).iid n).prod ((uniform Bool).iid n)).Push ((square p).iid n) (coordinates h) := by
  apply push_equiv
  rintro ⟨z,x⟩
  simp only [Law.prod_apply,iid_apply,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => letter_law p (h i) (z i) (x i)

theorem square_mean (h : Fin n → Bool) (g : (Fin n → State) → ℝ) :
    ((square p).iid n).p.expect g =
      ((flag p).iid n).p.expect (fun z =>
        ((uniform Bool).iid n).p.expect (fun x => g (make h z x))) := by
  refine ((coordinate_law p h).expect g).symm.trans ?_
  simp only [ProbDist.expect,Fintype.sum_prod_type,Law.prod_apply,Finset.mul_sum,mul_assoc]
  rfl

def relabel (w : Fin n → State) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun h := favor h w
  invFun h := favor h w
  left_inv h := by
    funext i
    dsimp only [favor]
    cases (w i).1 <;> cases h i <;> rfl
  right_inv h := by
    funext i
    dsimp only [favor]
    cases (w i).1 <;> cases h i <;> rfl

theorem favor_law (w : Fin n → State) :
    ((uniform Bool).iid n).Push ((uniform Bool).iid n) (fun h => favor h w) :=
  push_equiv _ (relabel w) (fun h => by simp only [iid_apply,fair])

end Rati.Condensation.NoisyParity.Words.Counts
