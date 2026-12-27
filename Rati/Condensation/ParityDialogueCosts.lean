/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueRow

/-!
# Conditional prices for two successive messages
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local Parallel TwoReader

/-- The entire transcript of one message followed by one reply.
The second function sees the first message and its own report. -/
def talk {I J A B : Type} (f : I → A) (g : A → J → B) (w : I × J) :=
  (f w.1, g (f w.1) w.2)

variable {I J A B : Type} [Fintype I] [Fintype J]
  (n : Noise) (x : Axis I) (y : Axis J) (f : I → A) (g : A → J → B)

theorem second_cost :
    (tableCosts n x y (talk f g)).2.1 = charge n x y f := by
  unfold tableCosts charge Law.given
  dsimp
  apply congrArg (· - (Axis.table n x y).H Prod.snd)
  apply Law.H_congr
  intro w z
  simp only [talk,Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by rw [h.1,h.2]⟩,h.2⟩⟩

section
variable [Fintype B]

/-- Conditional on the first report, only the reply carries a charge.
Each first label can use its own reply channel. -/
theorem first_cost :
    (tableCosts n x y (talk f g)).1 =
      ∑ i, x.marginal.p i * rowPrice n y (g (f i)) (x.bit i) := by
  let v := fun w : I × J => g (f w.1) w.2
  have e : (Axis.table n x y).given (talk f g) Prod.fst =
      (Axis.table n x y).given v Prod.fst := by
    unfold Law.given
    apply congrArg (· - (Axis.table n x y).H Prod.fst)
    apply Law.H_congr
    intro w z
    simp only [talk,v,Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨congrArg f h.2,h.1⟩,h.2⟩⟩
  have m (i : I) := Axis.fst n x y i
  have pos (i : I) : 0 < (Axis.table n x y).mass Prod.fst i :=
    (m i).symm ▸ x.marginal.pos i
  have h (i : I) (z : B) :
      (Axis.table n x y).mass (fun w => (v w,w.1)) (z,i) =
        x.marginal.p i * Local.chance n y (hit (g (f i)) z) (x.bit i) := by
    rw [← message_row]
    unfold Law.mass
    apply Finset.sum_congr rfl
    rintro ⟨k,j⟩ _
    by_cases u : k = i
    · subst i
      rfl
    simp [u]
  change (Axis.table n x y).given (talk f g) Prod.fst = _
  rw [e,Cells.conditional _ _ _ pos]
  simp only [m,h,mul_div_cancel_left₀ _ (x.marginal.pos _).ne',rowPrice]

end

variable [Finite B]

theorem first_nonneg : 0 ≤ (tableCosts n x y (talk f g)).1 := by
  let _ := Fintype.ofFinite B
  rw [first_cost]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (x.marginal.pos i).le (row_nonneg _ _ _ _)

/-- If the reply after one label has no majority, sending the entire
second bit after that label is already affordable. -/
theorem full_after (a : A) (h : ∀ z, y.marginal.mass (g a) z ≤ 1 / 2) :
    Priority.left n.p (width x (miss f a)) 1 ≤
      (tableCosts n x y (talk f g)).1 := by
  let _ := Fintype.ofFinite B
  have e : Priority.left n.p (width x (miss f a)) 1 =
      x.marginal.mass f a * binEntropy n.p := by
    rw [miss_mass,Priority.left,mul_one,mul_one,binEntropy_one_sub]
    ring
  rw [e,first_cost,Law.mass,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases k : f i = a
  · simp only [k,↓reduceIte]
    exact mul_le_mul_of_nonneg_left (row_floor n y (g a) h _) (x.marginal.pos i).le
  simp only [k,↓reduceIte,zero_mul]
  exact mul_nonneg (x.marginal.pos i).le (row_nonneg _ _ _ _)

end Rati.Condensation.NoisyParity.Masks.Dialogue
