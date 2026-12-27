/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderSlope
import Rati.Condensation.MomentPosterior

/-!
# A square-root price gap for exact copies of the distinguished bit

Three-position tests already require overhead of order at least √n.
The argument applies to any experiment having the same decision sets
and to every information-preserving refinement of the readers.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Order
open Real Set TwoReader Masks Rati.Learning Law Law.Local

open Marginal

variable (p : Noise) {F S : Type} [Fintype F] {ν : Law F} {n r : ℕ}
    {z : F → Fin n → Bool × Bool} {s : F → S} {i : Fin n} {A B : Finset (Fin n)}
    {D Y : Type} [Fintype S] [Fintype D] {K : Channel State D ℝ}
    {h : ν.Push ((square p).iid n) z} {d : F → Fin n → D} {y : Bool → F → Y}

theorem top_density (b : Bool) :
    log ((raised p b).p (b,b) / (square p).p (b,b)) = maxInfo p := by
  change log (spike p b (b,b) / cell p b b) = _
  simp only [maxInfo,spike,cell,↓reduceIte]
  congr 1
  have w : 0 < 1 - p.p := by linarith only [p.small]
  field_simp

omit [Fintype S] in
theorem bit_surprise (h : ν.Push ((square p).iid n) z)
    (a : Local.Independent ν z s r) (e : ∀ i, Extremal p ν (fresh z i) s)
    (l : 3 ≤ r) (t : r ≤ n) (v : F) :
    n * common p + √((n:ℝ) * r / 8) * ((1 - 3 * p.p / 2) * (maxInfo p - common p)) ≤
      -log (ν.mass s (s v)) := by
  choose f g using fun i => e i v
  have u (i) : post ν z s v i = (raised p (f i)).p.prob := g i
  have w := a.point u h l t (fun i => (f i,f i))
  have m (i) : klDiv (raised p i).p (square p).p = common p :=
    (mean_law _ _).symm.trans (raised_mean p i)
  have b (i) : (raised p i).p (i,i) = 1 - 3 * p.p / 2 := by simp [raised,spike]
  simp only [m,top_density] at w
  simp only [b,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at w
  rw [mul_add,← mul_assoc,stepSize_eq (show 0 < n by omega)] at w
  exact w

theorem local_extremal (u : 1 ≤ r) (a : h.ExactViews s d K r)
    (e : K.decisions = (bitChannel p).decisions) (i : Fin n) :
    Extremal p ν (fresh z i) s := by
  have f := Push.posterior_law ((a.letter_decisions u i).trans e)
  intro w
  obtain ⟨v,k⟩ := f.realize w
  obtain ⟨b,m⟩ := triple_extremal p v
  exact ⟨b,k.symm.trans m⟩

/-- A pointwise bound on the mass of every realized message
implies the same lower bound on its entropy. -/
theorem bit_entropy (a : h.ExactViews s d K r) (u : 3 ≤ r) (b : r ≤ n)
    (e : K.decisions = (bitChannel p).decisions) :
    n * common p + √((n:ℝ) * r / 8) * ((1 - 3 * p.p / 2) * (maxInfo p - common p)) ≤
      ν.H s := by
  have l : 1 ≤ r := by omega
  have w := ν.p.expect_mono (bit_surprise p h (a.independent l) (local_extremal p l a e) u b)
  rw [ProbDist.expect_const] at w
  exact w

theorem bit_root (e : K.decisions = (bitChannel p).decisions)
    (a : h.ExactViews s d K r) (u : 3 ≤ r) (b : r ≤ n)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) :
    n * binaryRate p.p + √((n:ℝ) * r / 8) * (1 - 3 * p.p / 2) * bitSlope p ≤
      objective ν y s := by
  have v := bit_entropy p a u b e
  have w := (bills p h f g s).2
  have j := total_nonneg p (ν := ν) (z := z) (s := s)
  rw [add_comm,← le_sub_iff_add_le,bitSlope,← mul_div_assoc]
  apply (div_le_iff₀' (mul_pos zero_lt_two (price_pos p))).mpr
  linarith only [j,w,mul_le_mul_of_nonneg_left v (coeff_pos p).le]

end Rati.Condensation.NoisyParity.Words.Order
