/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordVolume
import Rati.Condensation.InspectionSize

/-!
# The minimum surprise of a word with exact r-wise marginals

The bound applies uniformly across word lengths and orders from two
to the whole word. The size term is the same modulus as in the
compression estimates.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset
variable {D E : Type} [Fintype D] [Fintype E] {κ : Law D} {ν : Law E}
    {n r m t : ℕ}

namespace WordKernel

/-- A comparison with the tangent line at 1 + b x. -/
theorem log_scale {x b : ℝ} (p : 0 ≤ x) (a : b ∈ Ioc (0 : ℝ) 1) :
    b * log (1 + x) ≤ log (1 + b*x) := by
  have v : 0 < 1 + b*x := add_pos_of_pos_of_nonneg one_pos (mul_nonneg a.1.le p)
  have q := log_le_sub_one_of_pos (div_pos (show 0 < 1 + x by positivity) v)
  have z := log_le_sub_one_of_pos (inv_pos.mpr v)
  rw [log_div (by positivity) v.ne'] at q
  rw [log_inv] at z
  rw [div_eq_mul_inv] at q
  linarith only [mul_le_mul_of_nonneg_left q a.1.le,
    mul_le_mul_of_nonneg_left z (sub_nonneg.mpr a.2),mul_inv_cancel₀ v.ne']

theorem log_volume (a : 2 ≤ r) (l : r ≤ n) {b : ℝ} (g : b ∈ Ioc (0 : ℝ) 1)
    (x : Fin n → D) (h : ∀ i, b ≤ weight κ (x i)) :
    b * log 2 / 3 * inspectionSize n r ≤ log (volume κ x (r/2)) := by
  let t := r / 2
  have k : 0 < t := by unfold t; omega
  have d : 0 < (t:ℝ) := Nat.cast_pos.mpr k
  have e : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  have z : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have f : 2*(t:ℝ) ≤ r := by exact_mod_cast (show 2*t ≤ r by unfold t; omega)
  have v : (r:ℝ) ≤ 3*t := by exact_mod_cast (show r ≤ 3*t by unfold t; omega)
  have u : 0 ≤ log (n / (r:ℝ)) := log_nonneg ((one_le_div e).mpr (Nat.cast_le.mpr l))
  have m : log 2 * (1 + log (n/(r:ℝ))) ≤ log (1 + n/(t:ℝ)) := by
    have y : 2 * (n/(r:ℝ)) ≤ 1 + n/(t:ℝ) := by
      apply le_trans _ (le_add_of_nonneg_left zero_le_one)
      rw [← mul_div_assoc,div_le_div_iff₀ e d]
      linarith only [mul_le_mul_of_nonneg_left f z.le]
    have j := log_le_log (by positivity) y
    rw [log_mul two_ne_zero (by positivity)] at j
    linarith only [j,mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos zero_lt_two) u]
  have s := g.1
  have c : 0 < log 2 := log_pos (by norm_num)
  have w := log_le_log (by positivity)
    (volume_growth κ x k (by unfold t; omega) s.le h)
  rw [log_pow] at w
  have q := (mul_le_mul_of_nonneg_left m s.le).trans (log_scale (by positivity) g)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left q d.le).trans w)
  unfold inspectionSize
  linarith only [mul_le_mul_of_nonneg_right v
    (show 0 ≤ b * log 2 * (1 + log (n/(r:ℝ))) by positivity)]

theorem lower [Nontrivial D] (κ : Law D) :
    ∃ b ∈ Ioc (0 : ℝ) 1, ∀ a, b ≤ weight κ a := by
  obtain ⟨i,_,u⟩ := exists_min_image univ κ.p.prob univ_nonempty
  refine ⟨κ.p i,⟨κ.pos _,κ.p.le_one _⟩,fun a => ?_⟩
  obtain ⟨j,h⟩ := exists_ne a
  classical
  have v := sum_le_sum_of_subset_of_nonneg (f := κ.p.prob) (subset_univ {a,j})
    (fun y _ _ => κ.p.nonneg y)
  rw [sum_pair h.symm,κ.p.sum_eq_one] at v
  have b : κ.p i ≤ 1 - κ.p a := by linarith only [u j (Finset.mem_univ _),v]
  rw [weight,le_sub_iff_add_le,← one_div,le_div_iff₀ (κ.pos _)]
  linarith only [mul_le_mul_of_nonneg_left (κ.p.le_one a) (κ.p.nonneg i),b]

end WordKernel

/-- Uniform over the size and weights of the seed. In particular,
the lower bound is on min-entropy as well as Shannon entropy. -/
theorem word_surprise [Nontrivial D] (κ : Law D) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n →
      ∀ {E : Type} [Fintype E] {ν : Law E} {f : E → Fin n → D},
        Tuples ν f κ id r → ∀ w, c * inspectionSize n r ≤ -log (ν.mass f (f w)) := by
  obtain ⟨b,g,p⟩ := WordKernel.lower κ
  have l := g.1
  have u : 0 < log 2 := log_pos (by norm_num)
  refine ⟨b * log 2 / 3,by positivity,fun {n r} a h {E} _ {ν f} e w => ?_⟩
  have v := e.word_bound (t := r/2) (by omega) (f w)
  have m := ν.mass_pos f w
  have j := log_le_log (mul_pos m (WordKernel.volume_pos _ _ _)) v
  rw [log_mul m.ne' (WordKernel.volume_pos _ _ _).ne',log_one] at j
  exact (WordKernel.log_volume a h g (f w) (fun i => p (f w i))).trans
    (by linarith only [j])

theorem word_entropy [Nontrivial D] (κ : Law D) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n →
      ∀ {E : Type} [Fintype E] {ν : Law E} {f : E → Fin n → D},
        Tuples ν f κ id r → c * inspectionSize n r ≤ ν.H f := by
  obtain ⟨c,b,u⟩ := word_surprise κ
  refine ⟨c,b,fun {n r} a l {E} _ {ν f} h => ?_⟩
  have e := ν.p.expect_mono (u a l h)
  rw [ProbDist.expect_const] at e
  exact e

/-- A deterministic source must pay at least this many letters.
The input law is arbitrary and can differ from the target. -/
theorem seed_lower [Nontrivial D] (κ : Law D) (ν : Law E) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r m : ℕ}, 2 ≤ r → r ≤ n →
      ∀ {f : (Fin m → E) → Fin n → D}, Tuples (ν.iid m) f κ id r →
        c * inspectionSize n r ≤ m := by
  obtain ⟨c,b,u⟩ := word_entropy κ
  have v : 0 ≤ ν.H id := ν.H_nonneg id
  refine ⟨c/(ν.H id + 1),by positivity,fun {n r m} a l {f} h => ?_⟩
  have e := (u a l h).trans ((ν.iid m).H_mono (f := f) (g := word m id)
    (fun _ _ i => congrArg f i))
  rw [ν.iid_H] at e
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [e,Nat.cast_nonneg (α := ℝ) m]

end Rati.Condensation.Law.Marginal
