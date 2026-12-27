/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelExact

/-!
# Full disclosure as an endpoint of separate marking

An affordable mark of width one reveals the entire source bit.
All joint excess vanishes even if the other reader still speaks.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local

variable {I J A B : Type} [Fintype I] [Fintype J]
  (n : Noise) (x : Axis I) (y : Axis J)
  {f : I → A} {g : J → B} {u : I → Bool} {a : A} {d : Bool}

/-- The partition of one entire bit. -/
def Bit (x : Axis I) (f : I → A) : Prop := ∀ i j, f i = f j ↔ x.bit i = x.bit j

theorem rate_zero : rate x u d = 0 ↔ ∀ i, x.bit i = d → u i = false := by
  rw [rate,mul_eq_zero,or_iff_right two_ne_zero]
  have h := x.marginal.mass_nonneg (fun i => (x.bit i,u i)) (d,true)
  have z {w : ℝ} (hw : 0 ≤ w) : w = 0 ↔ ¬0 < w := by
    constructor <;> intro <;> linarith
  rw [z h,Law.mass_pos_iff]
  simp

theorem rate_one : rate x u d = 1 ↔ ∀ i, x.bit i = d → u i = true := by
  rw [eq_comm,← sub_eq_zero,← rate_compl,rate_zero]
  simp

theorem Pure.bit (p : Pure x u 1) : Bit x u := by
  have step {c d : Bool} (l : rate x u c = 0) (r : rate x u d = 1)
      (sep : c ≠ d) : Bit x u := by
    have h (i) : u i = decide (x.bit i = d) := by
      by_cases e : x.bit i = d
      · simp [e,(rate_one x).mp r i e]
      have b : x.bit i = c := by revert e sep; cases x.bit i <;> cases c <;> cases d <;> decide
      simp [e,(rate_zero x).mp l i b]
    intro i j
    rw [h,h]
    cases x.bit i <;> cases x.bit j <;> cases d <;> decide
  rcases p with ⟨l,r⟩|⟨l,r⟩ <;> exact step l r (by decide)

theorem full_width (w : width x (miss f a) = 1) (cheap : charge n x y f ≤ binEntropy n.p) :
    Bit x f := by
  obtain ⟨p,same⟩ := exact_charge n x y w le_rfl (cheap.trans_eq (side_one n.p).symm)
  exact fun i j => (same i j).trans (p.bit x i j)

theorem Bit.price (h : Bit x f) : charge n x y f = binEntropy n.p := by
  rw [charge_congr n x y h,charge_flag,
    (rate_zero x).mpr (fun _ e => e),(rate_one x).mpr (fun _ e => e),single_pure,side_one]

theorem Bit.pure (h : Bit x f) (a : A) :
    rate x (hit f a) false = 0 ∨ rate x (hit f a) true = 0 := by
  rw [rate_zero,rate_zero]
  by_cases e : ∃ i, x.bit i = false ∧ f i = a
  · obtain ⟨i,hi,p⟩ := e
    refine Or.inr fun j hj => ?_
    have ne : f j ≠ a := fun k => Bool.noConfusion
      (hj.symm.trans (((h j i).mp (k.trans p.symm)).trans hi))
    simp [hit,ne]
  refine Or.inl fun i hi => ?_
  have ne : f i ≠ a := fun k => e ⟨i,hi,k⟩
  simp [hit,ne]

variable [Finite A] [Finite B]

theorem bit_joint (h : Bit x f ∨ Bit y g) :
    (tableCosts n x y (send f g)).2.2 = 0 := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  rw [joint_sum]
  apply Finset.sum_eq_zero
  intro z _
  rcases h with a|b
  · exact pure_row _ _ _ _ _ (a.pure x z.1)
  rw [term,rect_swap]
  exact pure_row _ _ _ _ _ (b.pure y z.2)

end Rati.Condensation.NoisyParity.Masks.Parallel
