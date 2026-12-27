/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderPair
import Rati.Condensation.PeakPosterior

/-!
# A logarithmic lower bound even for exact singleton observations

The likelihood peak is attained with fixed positive probability.
Control each message mass using only its one-letter posteriors.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Order
open Real Set TwoReader Masks Rati.Learning Law Law.Local

open Marginal Rati.Math

variable (p : Noise) {F S : Type} [Fintype F] {ν : Law F} {n r : ℕ}
    {z : F → Fin n → Bool × Bool} {s : F → S}
    {D Y : Type} [Fintype S] [Fintype D] {K : Channel State D ℝ}
    {h : ν.Push ((square p).iid n) z} {d : F → Fin n → D} {y : Bool → F → Y}

def lowInfo := log (p.p / (1 - p.p))

theorem density_bounds (i : Bool) (x : State) :
    log ((raised p i).p x / (square p).p x) ∈ Icc (lowInfo p) (maxInfo p) := by
  constructor
  · have t : 0 < 1 - p.p := by linarith only [p.small]
    apply log_le_log (div_pos p.pos t)
    apply (div_le_div_iff₀ t ((square p).pos x)).mpr
    change p.p * cell p x.1 x.2 ≤ spike p i x * (1 - p.p)
    have l : p.p / 2 ≤ spike p i x := by
      unfold spike
      split <;> linarith only [p.small]
    have h : cell p x.1 x.2 ≤ (1-p.p) / 2 := by
      unfold cell
      split <;> linarith only [p.small]
    linarith only [mul_le_mul_of_nonneg_left h p.pos.le,mul_le_mul_of_nonneg_right l t.le]
  rw [← peak_eq p i]
  exact log_le_log (div_pos ((raised p i).pos _) ((square p).pos _))
    ((le_finMax (fun z => (raised p i).p z / (square p).p z) x).trans (le_max_right _ _))

theorem peak_score (i : Bool) :
    Peak (raised p i) (fun x => log ((raised p i).p x / (square p).p x) - common p)
      (maxInfo p - common p) (common p - lowInfo p) (1 - 3 * p.p / 2) (boundLog p) := by
  refine ⟨?_,(counts p i).variance,fun x => ?_,(i,i),by rw [top_density],by simp [raised,spike]⟩
  · rw [ProbDist.expect_sub,ProbDist.expect_const,sub_eq_zero]
    exact (counts p i).info
  obtain ⟨l,h⟩ := density_bounds p i x
  exact ⟨by linarith only [l],sub_le_sub h le_rfl⟩

def logLoss := log (peakFactor (maxInfo p - common p) (common p - lowInfo p)
  (1 - 3 * p.p / 2) (boundLog p))

omit [Fintype S] in
theorem log_surprise (h : ν.Push ((square p).iid n) z)
    (a : Local.Independent ν z s r) (e : ∀ i, Extremal p ν (fresh z i) s)
    (k : 1 ≤ r) (l : 0 < n) (v : F) :
    n * common p + log n / 2 - logLoss p ≤ -log (ν.mass s (s v)) := by
  choose f g using fun i => e i v
  have u (i) : post ν z s v i = (raised p (f i)).p.prob := g i
  exact a.logarithmic u h k l (fun i => peak_score p (f i))
    (sub_pos.mpr (common_lt_maxInfo p)) (by linarith only [p.small])

theorem log_entropy (a : h.ExactViews s d K r) (k : 1 ≤ r) (l : 0 < n)
    (e : K.decisions = (bitChannel p).decisions) :
    n * common p + log n / 2 - logLoss p ≤ ν.H s := by
  have w := ν.p.expect_mono (log_surprise p h (a.independent k) (local_extremal p k a e) k l)
  rw [ProbDist.expect_const] at w
  exact w

def logSlope := (2 * price p - 1) / (4 * price p)

theorem logSlope_pos : 0 < logSlope p :=
  div_pos (coeff_pos p) (mul_pos (by norm_num) (price_pos p))

theorem log_lower (e : K.decisions = (bitChannel p).decisions)
    (a : h.ExactViews s d K r) (k : 1 ≤ r) (l : 0 < n)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) :
    n * binaryRate p.p + logSlope p * (log n - 2 * logLoss p) ≤ objective ν y s := by
  have v := log_entropy p a k l e
  have w := (bills p h f g s).2
  have j := total_nonneg p (ν := ν) (z := z) (s := s)
  rw [add_comm,← le_sub_iff_add_le,logSlope,div_mul_eq_mul_div]
  apply (div_le_iff₀' (mul_pos (by norm_num) (price_pos p))).mpr
  linarith only [j,w,mul_le_mul_of_nonneg_left v (coeff_pos p).le]

end Rati.Condensation.NoisyParity.Words.Order
