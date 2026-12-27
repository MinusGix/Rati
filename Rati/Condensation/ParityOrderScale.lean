/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderSharp
import Rati.Condensation.ParityOrderLogGap

/-!
# The finite price scale for every inspection size

The jump from one position to two separates the logarithmic and
square-root regimes. The lower constant depends only on the source.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Order
open Real Set TwoReader Masks Rati.Learning Law Law.Local

open Shell Experiment

variable (p : Noise) {F S : Type} [Fintype F] {ν : Law F} {n r : ℕ}
    {z : F → Fin n → Bool × Bool} {s : F → S}
    {D Y : Type} [Fintype S] [Fintype D] {K : Channel State D ℝ}
    {h : ν.Push ((square p).iid n) z} {d : F → Fin n → D} {y : Bool → F → Y}

/-- Extra price per pair, up to constants independent of both lengths. -/
def overhead (n r : ℕ) :=
  if r = 1 then (1 + log n) / n else √((r:ℝ)/n)

theorem overhead_pos (k : 1 ≤ r) (l : r ≤ n) : 0 < overhead n r := by
  have u : 0 < n := k.trans l
  have v : 0 < r := k
  have t : 0 < 1 + log n := zero_lt_one.trans_le (logSize_one u)
  unfold overhead
  split <;> positivity

def Lower (c : ℝ) :=
  ∀ n : ℕ, 0 < n → c * logSize n ≤
    max (gap p n) (logSlope p * (log n - 2 * logLoss p))

theorem bound_constant :
    ∃ c : ℝ, 0 < c ∧ Lower p c ∧ c ≤ lower p := by
  obtain ⟨c,j,v⟩ := log_constant p
  exact ⟨min c (lower p),lt_min j (lower_pos p),fun n u =>
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (zero_le_one.trans (logSize_one u))).trans
      (v n u),min_le_right _ _⟩

theorem finite_lower {c : ℝ} (j : Lower p c) (t : c ≤ lower p)
    (e : K.decisions = (bitChannel p).decisions)
    (a : h.ExactViews s d K r) (k : 1 ≤ r) (l : r ≤ n)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) :
    n * (binaryRate p.p + c * overhead n r) ≤ objective ν y s := by
  have u : 0 < n := k.trans l
  have v : (0:ℝ) < n := Nat.cast_pos.mpr u
  rw [mul_add,mul_left_comm (n:ℝ) c,overhead]
  split
  · rw [mul_div_cancel₀ _ v.ne']
    refine le_trans (add_le_add le_rfl (j n u)) ?_
    rw [add_max]
    exact max_le (gap_bound p h u f g s) (log_lower p e a k u f g)
  rw [Marginal.root_ratio v]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right t (sqrt_nonneg _))).trans
    (root_lower p e a (by omega) l f g)

theorem finite_le_on {c v : ℝ} (j : Lower p c) (t : c ≤ lower p)
    (e : K.decisions = (bitChannel p).decisions)
    (a : ExactCodeOn h y K r v) (k : 1 ≤ r) (l : r ≤ n)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) :
    binaryRate p.p + c * overhead n r ≤ v := by
  obtain ⟨G,S,i,b,ρ,x,t',d,w,u,m⟩ := a
  have q := finite_lower p j t e m k l (y := fun i => y i ∘ x)
    (fun i _ _ b => f i b) ((info_pull w _).trans_le g)
  exact le_of_mul_le_mul_left (q.trans u) (Nat.cast_pos.mpr (k.trans l))

theorem finite_le {c v : ℝ} (j : Lower p c) (t : c ≤ lower p)
    (e : K.decisions = (bitChannel p).decisions)
    (a : ExactCode (square p) read K n r v) (k : 1 ≤ r) (l : r ≤ n) :
    binaryRate p.p + c * overhead n r ≤ v := by
  obtain ⟨F,S,i,b,ρ,z,s,d,h,u,m⟩ := a
  have q := finite_lower p j t e m k l (y := fun i => words n read i ∘ z)
    (fun _ _ _ b => b) (info_pull h _).le
  exact le_of_mul_le_mul_left (q.trans u) (Nat.cast_pos.mpr (k.trans l))

end Rati.Condensation.NoisyParity.Words.Order
