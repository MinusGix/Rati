/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PairMoment
import Rati.Condensation.MomentPosterior

/-!
# A global entropy gap from a single shared statistic

The source itself fixes the unconditional fourth moment of the
statistic. Each message need only reproduce the prescribed first
and second moments. All constants are independent of the length.
-/

noncomputable section
namespace Rati.Condensation.Law.Local
open Real Set Function Rati.Learning

open Marginal

variable {E F S : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {μ : Law E} {ν : Law F} {z : F → Fin n → E} {s : F → S}
    {A : Finset (Fin n)} {i : Fin n}
    {k : ℕ} {v : F} {p : Fin n → Law E}
    {f : E → ℝ} {I V Z γ C : ℝ}

theorem source_fourth (c : 0 ≤ C) (m : ∀ x, 1 ≤ C * μ.p x)
    (l : μ.p.expect f = 0) (o : μ.p.expect (fun x => f x ^ 2) = V) (n : ℕ) :
    (μ.iid n).p.expect (fun x => (linearScore (fun _ => f) x ^ 2)^2) ≤
      (n:ℝ)^2 * (spreadFactor C * V)^2 := by
  let y : Fin n → E → ℝ := fun _ => f
  have t : (μ.iid n).p.expect (fun x => linearScore y x ^ 2) = n * V := by
    have e := linear_pair (p := fun _ => μ) (f := y) (fun _ => l) y
    simpa only [← sq,y,o,tensor_const,Finset.sum_const,nsmul_eq_mul,
      Finset.card_univ,Fintype.card_fin] using e
  have u := ((linear_degree y).fourth (p := fun _ => μ) c (fun _ => m)).sq
  rw [tensor_const,t,pow_one] at u
  exact u.trans_eq (by ring)

theorem Independent.pair_at (a : Independent ν z s r) (b : 2 ≤ r)
    (h : ν.Push (μ.iid n) z) (v : F)
    (w : ∀ i, post ν z s v i = (p i).p.prob) (g : ∀ i, PairScore μ (p i) f I V Z γ) (L : ℝ) :
    4 * L * (n:ℝ) ^ 2 * γ ≤
      2 * √n * (n * (L ^ 2 + V)) * (-log (ν.mass s (s v)) - n * I) +
      (n:ℝ) ^ 2 * Z +
        ∑ x, ν.posterior z s (s v) x * (linearScore (fun _ => f) x ^ 2)^2 := by
  have u : ∑ x, ν.posterior z s (s v) x = 1 := by
    obtain ⟨G,j,σ,t,_,l⟩ := ν.slice_at s v
    rw [l,σ.mass_sum]
  let q : ProbDist (Fin n → E) ℝ :=
    ⟨ν.posterior z s (s v),fun x => ν.posterior_nonneg z x s (s v),u⟩
  exact Agree.pair_estimate (q := q) (a.moments w) b (ν.mass_pos s v)
    (posterior_cap h s v) g L

theorem Independent.pair_mean (a : Independent ν z s r) (b : 2 ≤ r)
    (h : ν.Push (μ.iid n) z) (c : 0 ≤ C) (m : ∀ x, 1 ≤ C * μ.p x)
    (l : μ.p.expect f = 0) (o : μ.p.expect (fun x => f x ^ 2) = V)
    (g : ∀ v i, ∃ ρ : Law E, post ν z s v i = ρ.p.prob ∧ PairScore μ ρ f I V Z γ)
    (L : ℝ) :
    4 * L * (n:ℝ) ^ 2 * γ ≤
      2 * √n * (n * (L ^ 2 + V)) * (ν.H s - n * I) +
      (n:ℝ) ^ 2 * Z + (n:ℝ) ^ 2 * (spreadFactor C * V)^2 := by
  choose ρ w t using g
  have y := ν.p.expect_mono fun v => a.pair_at b h v (w v) (t v) L
  rw [ProbDist.expect_const,ProbDist.expect_add,ProbDist.expect_add,ProbDist.expect_const_mul,
    ProbDist.expect_sub,ProbDist.expect_const,ProbDist.expect_const,
    ν.posterior_score z s (fun x => (linearScore (fun _ => f) x ^ 2)^2)] at y
  exact y.trans (add_le_add le_rfl
    ((h.expect (fun x => (linearScore (fun _ => f) x ^ 2)^2)).trans_le (source_fourth c m l o n)))

def offsetSize (C V Z γ : ℝ) := (Z + (spreadFactor C * V)^2 + 1) / (4 * γ)

def pairGain (C V Z γ : ℝ) := 1 / (2 * (offsetSize C V Z γ ^ 2 + V))

theorem pairGain_pos (C Z γ : ℝ) (u : 0 < V) : 0 < pairGain C V Z γ := by
  unfold pairGain
  positivity

theorem Independent.pair_entropy (a : Independent ν z s r) (b : 2 ≤ r) (d : r ≤ n)
    (h : ν.Push (μ.iid n) z) (c : 0 ≤ C) (m : ∀ x, 1 ≤ C * μ.p x)
    (l : μ.p.expect f = 0) (o : μ.p.expect (fun x => f x ^ 2) = V)
    (u : 0 < V) (y : 0 < γ)
    (g : ∀ v i, ∃ ρ : Law E, post ν z s v i = ρ.p.prob ∧ PairScore μ ρ f I V Z γ) :
    n * I + pairGain C V Z γ * √n ≤ ν.H s := by
  let L := offsetSize C V Z γ
  have e : L * (4 * γ) = Z + (spreadFactor C * V)^2 + 1 := div_mul_cancel₀ _ (by positivity)
  have w := a.pair_mean b h c m l o g L
  have t : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have j : 0 < 2 * (L ^ 2 + V) := by positivity
  rw [add_comm,← le_sub_iff_add_le,pairGain,div_mul_eq_mul_div,one_mul]
  apply (div_le_iff₀' j).mpr
  apply le_of_mul_le_mul_left _ (show 0 < √n * (n:ℝ) by positivity)
  linarith only [w,congrArg (· * (n:ℝ)^2) e,congrArg (· * (n:ℝ)) (sq_sqrt t.le)]

end Rati.Condensation.Law.Local
