/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MixedAlphabet
import Rati.Condensation.HiddenDigits
import Rati.Condensation.BitUniform

/-!
# Removing the uniform index

If a fixed uniform draw is available, pay for the corresponding
table directly. Otherwise two table sizes, with radices two and
three, can share a block of mixed letters.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Table
open Finset Function Rati.Learning

open Polynomial BitPoly
open Consensus (Bias)
variable {E D : Type} [Fintype E] [Fintype D] {σ : Law E} {κ : Law D} {n m r b L N : ℕ}

def cost (A : ℝ) (L s : ℕ) : ℝ := A + L * (1 + A) * s

theorem cost_pos {A : ℝ} (a : 0 < A) (L s : ℕ) : 0 < cost A L s := by
  unfold cost
  positivity

theorem pay {A : ℝ} (a : 1 ≤ r) (l : r ≤ n)
    (w : ((m + b : ℕ) : ℝ) ≤ A * inspectionSize n r) (L s : ℕ) :
    ((m + L*(r+b)*s : ℕ) : ℝ) ≤ cost A L s * inspectionSize n r := by
  have p : (m:ℝ) ≤ A * inspectionSize n r := (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans w
  have q : (b:ℝ) ≤ A * inspectionSize n r := (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans w
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_add]
  refine (add_le_add p (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (le_inspectionSize a l) q) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))).trans_eq ?_
  unfold cost
  ring

theorem ShortTables.direct [NeZero N] (t : ShortTables σ κ N) (h : Hidden σ N) :
    ShortSeeds σ κ := by
  obtain ⟨A,p,c⟩ := t
  obtain ⟨L,_,e⟩ := h
  refine ⟨_,cost_pos p L 1,fun {n r} a l => ?_⟩
  obtain ⟨m,b,w,j⟩ := c a l
  obtain ⟨f,g⟩ := j.digits_plan
  obtain ⟨z,hz⟩ := e b r a
  refine ⟨_,?_,g.supply hz⟩
  simpa only [mul_one] using pay a l w L 1

theorem ShortTables.mixed {μ : Law Mixed} (g : EqualGroups μ)
    {s : ℕ} {d : (Fin s → E) → Mixed} (e : (σ.iid s).Push μ d)
    (u : ShortTables σ κ 2) (v : ShortTables σ κ 3) : ShortSeeds σ κ := by
  obtain ⟨A,p,c⟩ := u
  obtain ⟨B,z,y⟩ := v
  obtain ⟨L,_,f⟩ := hidden_uniform 2
  obtain ⟨M,_,h⟩ := hidden_uniform 3
  refine ⟨_,add_pos (cost_pos p L s) (cost_pos z M s),fun {n r} a l => ?_⟩
  obtain ⟨m,b,w,t⟩ := c a l
  obtain ⟨k,j,i,q⟩ := y a l
  obtain ⟨_,t'⟩ := t.digits_plan
  obtain ⟨_,q'⟩ := q.digits_plan
  obtain ⟨_,r₂⟩ := f b r a
  obtain ⟨_,r₃⟩ := h j r a
  obtain ⟨_,_,_,x₀,x₁⟩ := choose_index g.two g.three (fun _ => rfl) r₂ r₃
  refine ⟨_,?_,t'.choose q' (x₀.draw e) (x₁.draw e)⟩
  have bnd : max m k + (L*(r+b)+M*(r+j))*s ≤ m + L*(r+b)*s + (k + M*(r+j)*s) := by
    rw [add_mul]
    omega
  conv_rhs => rw [add_mul]
  refine ((Nat.cast_le (α := ℝ)).mpr bnd).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (pay a l w L s) (pay a l i M s)

/-- Every repeatable full-support law on a shared bit admits short
seeds, whether or not that bit yields a uniform draw. -/
theorem repeatable_short {σ : Law Bool} {Q : ℤ[X]} (h : Bias Q (σ.p true))
    (v : ∀ d, RepeatValue Q (σ.p true) (κ.p d)) : ShortSeeds σ κ := by
  obtain ⟨P⟩ := h.profiles v
  obtain ⟨g,l,e,t⟩ := P.product_grid
  have w (N : ℕ) (n : 1 < N) (d : g ∣ N) := short n (t N n d)
  rcases (show g = 1 ∨ 1 < g by omega) with rfl|k
  · obtain ⟨_,x,_,_,u⟩ := mixed_alphabet h
    exact ShortTables.mixed x u (w 2 (by decide) (one_dvd _)) (w 3 (by decide) (one_dvd _))
  let : NeZero g := ⟨l.ne'⟩
  exact (w g k dvd_rfl).direct (hidden_draw (uniform_of_den l h.irred h.root h.left h.right e))

end Rati.Condensation.Law.Marginal.Table
