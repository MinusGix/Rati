/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelMix

/-!
# How the price of each local message changes with noise
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local

variable {n m : Noise} {I J U V A : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]

/-- The saving against full disclosure differs from a conditional
entropy by a constant. This allows a direct comparison under mixing. -/
theorem remaining_price (n : Noise) (x : Axis I) (y : Axis J) (f : I → A) :
    (Axis.table n x y).given Prod.fst (fun w => (f w.1,w.2)) =
      x.marginal.H id - log 2 + binEntropy n.p - charge n x y f := by
  let α := Axis.table n x y
  have a : α.H (fun w => (w.1,f w.1,w.2)) = α.H id := by
    apply α.H_congr
    rintro ⟨i,j⟩ ⟨k,l⟩
    simp only [id_eq,Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,congrArg f h.1,h.2⟩⟩
  have b := Cells.table_info n x y
  have c : α.H Prod.fst = x.marginal.H id := (Axis.fst n x y).H id
  unfold charge Law.given
  simp only [Function.comp_apply]
  linarith only [a,b,c]

variable (μ : Law U) (ν : Law V) (f : Bool × U → A)

/-- Flip just the second parity. -/
def toggle (U V : Type) : World U V ≃ World U V where
  toFun w := (w.1,!w.2.1,w.2.2)
  invFun w := (w.1,!w.2.1,w.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem flip_table (n m : Noise) (w : World U V) :
    let x := Axis.ofMask μ
    let y := Axis.ofMask ν
    (Axis.table m x y).p w =
      (1 - refresh n m / 2) * (Axis.table n x y).p w +
        refresh n m / 2 * (Axis.table n x y).p ((toggle U V).symm w) := by
  have eq (k : Noise) (z : World U V) :
      (Axis.table k (Axis.ofMask μ) (Axis.ofMask ν)).p z = (law k μ ν).p z := by
    exact (Law.push_id _ z).symm.trans (Axis.ofMask_push k μ ν z)
  dsimp only
  rw [eq,eq,eq,law_apply,law_apply,law_apply,cell,cell,cell,refresh_eq n m]
  rcases w with ⟨⟨_|_,i⟩,⟨_|_,j⟩⟩ <;> simp [toggle] <;> ring

/-- The ratio between noise levels distinguishes every agreement
cell from every disagreement cell. -/
theorem follows_of_ratio (x : Axis I) (y : Axis J) (u : I → A) (up : n.p < m.p)
    (ratio : ∀ i j : I × J, (u i.1,i.2) = (u j.1,j.2) →
      (Axis.table n x y).p i * (Axis.table m x y).p j =
      (Axis.table n x y).p j * (Axis.table m x y).p i) :
    Function.FactorsThrough x.bit u := by
  intro i j e
  obtain ⟨k,hk⟩ := (y.marginal.mass_pos_iff y.bit (x.bit i)).mp
    (by rw [y.fair]; norm_num)
  by_contra ne
  have r := ratio (i,k) (j,k) (Prod.ext e rfl)
  simp only [Axis.table_apply,cell,hk,Ne.symm ne,↓reduceIte] at r
  have h := mul_pos (mul_pos (mul_pos (x.marginal.pos i) (x.marginal.pos j))
    (mul_pos (y.marginal.pos k) (y.marginal.pos k))) (sub_pos.mpr up)
  linarith only [h,r]

/-- With the message held fixed, its saving relative to sending a
whole parity can only increase as the noise rises. -/
theorem charge_change (up : n.p < m.p) :
    let x := Axis.ofMask μ
    let y := Axis.ofMask ν
    charge m x y f - binEntropy m.p ≤ charge n x y f - binEntropy n.p ∧
    (charge n x y f - binEntropy n.p ≤ charge m x y f - binEntropy m.p →
      Function.FactorsThrough x.bit f) := by
  intro x y
  let α := Axis.table n x y
  let b (w : World U V) := (f w.1,w.2)
  let e := toggle U V
  have same : α.given Prod.fst b = α.given (Prod.fst ∘ e) (b ∘ e) := by
    unfold Law.given
    apply congrArg₂ (· - ·) <;> apply α.H_congr <;>
      rintro ⟨⟨i,u⟩,⟨j,v⟩⟩ ⟨⟨k,u'⟩,⟨l,v'⟩⟩ <;> simp [b,e,toggle]
  have t : refresh n m / 2 ∈ Ioo (0:ℝ) 1 := by
    have z := refresh_mem up
    constructor <;> linarith only [z.1,z.2]
  have h := Law.given_blend (e := e) t (flip_table μ ν n m) same.le
  have a := h.1
  dsimp only [α,b] at a
  rw [remaining_price,remaining_price] at a
  refine ⟨by linarith only [a],fun eq => ?_⟩
  apply follows_of_ratio x y f up
  have ident : Function.Injective (fun w => (w.1,b w)) :=
    fun _ _ k => Prod.ext (Prod.mk.inj k).1 (Prod.mk.inj (Prod.mk.inj k).2).2
  apply Law.cross_ratio _ _ (s := Prod.fst) (x := b) ident
  apply h.2
  dsimp only [α,b]
  rw [remaining_price,remaining_price]
  linarith only [eq]

theorem charge_growth (up : n.p < m.p) :
    let x := Axis.ofMask μ
    let y := Axis.ofMask ν
    charge m x y f - binEntropy m.p ≤ charge n x y f - binEntropy n.p :=
  (charge_change μ ν f up).1

end Rati.Condensation.NoisyParity.Masks.Parallel
