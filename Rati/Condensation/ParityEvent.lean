/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLarge

/-!
# Event probabilities on a noisy-parity extension

Volume means four times the probability. Each complete row and column has
volume one, so the volume in a row is already a conditional probability.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Converse
open Real

variable {E S : Type} [Fintype E] {μ : Law E} {n : Noise} {proj : E → World}
  {P Q : E → Prop} {X Y : E → Report}

open Classical in
def volume (μ : Law E) (P : E → Prop) := ∑ e, if P e then 4 * μ.p e else 0

theorem volume_fibre (μ : Law E) (s : E → S) (z : S) :
    volume μ (fun e => s e = z) = 4 * μ.mass s z := by
  classical
  simp [volume, Law.mass, Finset.mul_sum, mul_ite]

theorem volume_nonneg (μ : Law E) (P : E → Prop) : 0 ≤ volume μ P := by
  apply Finset.sum_nonneg
  intro e _
  split <;> simp [μ.p.nonneg]

theorem volume_pos (μ : Law E) {e : E} (he : P e) : 0 < volume μ P := by
  apply Finset.sum_pos'
  · intro w _
    split <;> simp [μ.p.nonneg]
  exact ⟨e, Finset.mem_univ _, by simp [he, μ.pos]⟩

theorem volume_mono (μ : Law E) (h : ∀ e, P e → Q e) : volume μ P ≤ volume μ Q := by
  apply Finset.sum_le_sum
  intro e _
  by_cases hp : P e
  · simp [hp, h e hp]
  · by_cases hq : Q e <;> simp [hp, hq, μ.p.nonneg]

theorem volume_exact (h : ∀ e, P e → Q e) (le : volume μ Q ≤ volume μ P) :
    ∀ e, Q e → P e := by
  intro e hq
  by_contra hp
  apply le.not_gt
  apply Finset.sum_lt_sum
  · intro w _
    by_cases hw : P w
    · simp [hw, h w hw]
    · by_cases hq : Q w <;> simp [hw, hq, μ.p.nonneg]
  exact ⟨e, Finset.mem_univ _, by simp [hp, hq, μ.pos]⟩

theorem volume_compl (μ : Law E) (P : E → Prop) :
    volume μ (fun e => ¬ P e) = 4 - volume μ P := by
  rw [eq_sub_iff_add_eq, volume, volume, ← Finset.sum_add_distrib]
  apply Eq.trans _ (show ∑ e, 4 * μ.p e = (4 : ℝ) by rw [← Finset.mul_sum, μ.p.sum_eq_one, mul_one])
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : P e <;> simp [h]

theorem volume_or (μ : Law E) (dis : ∀ e, P e → Q e → False) :
    volume μ (fun e => P e ∨ Q e) = volume μ P + volume μ Q := by
  simp only [volume, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : P e
  · simp [h, show ¬ Q e from dis e h]
  · by_cases hq : Q e <;> simp [h, hq]

theorem overlap (μ : Law E) (P A B : E → Prop) :
    volume μ (fun e => P e ∧ A e) + volume μ (fun e => P e ∧ B e) ≤
      volume μ P + volume μ (fun e => A e ∧ B e) := by
  simp only [volume, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  by_cases h : P e <;> by_cases a : A e <;> by_cases b : B e <;> simp [h, a, b, μ.p.nonneg]

def row (μ : Law E) (P : E → Prop) (X : E → Report) (i : Report) :=
  volume μ (fun e => P e ∧ X e = i)

def Uniform (μ : Law E) (X : E → Report) : Prop := ∀ i, μ.mass X i = 1 / 4

theorem Uniform.volume_eq (hx : Uniform μ X) (i : Report) :
    volume μ (fun e => X e = i) = 1 := by rw [volume_fibre, hx]; norm_num

/-- Exactly the base-law data used in the binary event test. -/
structure Table (n : Noise) (μ : Law E) (X Y : E → Report) : Prop where
  first : Uniform μ X
  second : Uniform μ Y
  cell : ∀ i j, volume μ (fun e => X e = i ∧ Y e = j) =
    if bit i = bit j then (1 - n.p) / 2 else n.p / 2

theorem table (push : μ.Push n.law proj) : Table n μ (obs false ∘ proj) (obs true ∘ proj) := by
  refine ⟨fun i => by rw [push.mass]; exact n.left_mass i,
    fun i => by rw [push.mass]; exact n.right_mass i, ?_⟩
  intro i j
  have eq : (fun e => obs false (proj e) = i ∧ obs true (proj e) = j) =
      (fun e => proj e = (i, j)) := by ext; simp [obs, Prod.ext_iff]
  simp only [Function.comp_apply, eq, volume_fibre, push (i, j)]
  change 4 * n.weight (i, j) = _
  unfold Noise.weight left right
  simp only
  split <;> ring

namespace Table

theorem swap (h : Table n μ X Y) : Table n μ Y X := by
  refine ⟨h.second, h.first, ?_⟩
  intro i j
  simp only [and_comm (a := Y _ = i), h.cell, eq_comm (a := bit j)]

theorem cap (h : Table n μ X Y) (i j : Report) :
    volume μ (fun e => X e = i ∧ Y e = j) ≤ (1 - n.p) / 2 := by
  rw [h.cell]
  split <;> linarith [n.small]

end Table

/-- The permutation records which two reports form the leading pair. -/
structure Rows (μ : Law E) (P : E → Prop) (X : E → Report) extends Side (volume μ P) where
  order : Fin 4 ≃ Report
  first : a = row μ P X (order 0)
  second : b = row μ P X (order 1)
  third : c = row μ P X (order 2)
  fourth : d = row μ P X (order 3)

theorem sorted (P : E → Prop) (hx : Uniform μ X) : Nonempty (Rows μ P X) := by
  have total : ∑ i, row μ P X i = volume μ P := by
    unfold row volume
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : P e <;> simp [h]
  have top (i : Report) : row μ P X i ≤ 1 :=
    (volume_mono μ (fun _ h => h.2)).trans_eq (hx.volume_eq i)
  obtain ⟨r, σ, a, b, c, d⟩ := Side.sorted (by decide) (row μ P X)
    (fun _ => volume_nonneg μ _) top total
  exact ⟨⟨r, σ, a, b, c, d⟩⟩

open Classical in
def event (P : E → Prop) (e : E) := decide (P e)

omit [Fintype E] in
@[simp] theorem event_true (P : E → Prop) (e : E) : event P e = true ↔ P e := by
  simp [event]

namespace Rows

theorem sum_eq (r : Rows μ P X) (f : ℝ → ℝ) :
    r.sum f = ∑ i, f (row μ P X i) := by
  rw [← r.order.sum_comp (fun i => f (row μ P X i)), Fin.sum_univ_four,
    Side.sum, r.first, r.second, r.third, r.fourth]

theorem entropy (r : Rows μ P X) (hx : Uniform μ X) :
    r.sum binEntropy = 4 * μ.given (event P) X := by
  have rate (i : Report) : μ.mass (fun w => (event P w, X w)) (true, i) =
      μ.mass X i * row μ P X i := by
    have h := volume_fibre μ (fun w => (event P w, X w)) (true, i)
    simp only [Prod.mk.injEq, event_true] at h
    rw [hx, row, h]
    ring
  rw [r.sum_eq, μ.given_binary _ _ _ rate, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hx]; ring

end Rows
end Rati.Condensation.NoisyParity.Converse
