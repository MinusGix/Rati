/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearchIteration
import Rati.Condensation.ParitySearchLoss

/-!
# Integer cutoffs for a prescribed supply of randomness

An event in a uniform mask with N outcomes can have any mass
i/N. Round both lower endpoints to that grid. This loses at most
one grid step on top of the remaining search uncertainty.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set Rati.Condensation.Bracket

/-- Width of one mask cell. -/
def mesh (N : ℕ) : ℝ := 1 / N

def rate (N i : ℕ) : ℚ := i / (N : ℚ)

def cut (N : ℕ) (t : ℚ) : ℕ := ⌊t * N⌋₊

/-- Take the binary length of the mask size plus one guard bit. -/
def steps (N : ℕ) := rounds (N.log2 + 2)

variable {N : ℕ} {t e : ℚ} {a : ℝ}

theorem mesh_pos (h : 0 < N) : 0 < mesh N := by unfold mesh; positivity

theorem fine_grid (p : ℚ) (h : 0 < N) :
    2 * ((run p (steps N)).e : ℝ) ≤ mesh N / 6 := by
  have l : N < 2 ^ (N.log2 + 1) := (Nat.log2_lt h.ne').mp (Nat.lt_succ_self _)
  have m : (N : ℝ) < 2 ^ (N.log2 + 1) := by exact_mod_cast l
  have k := one_div_le_one_div_of_le (by positivity) m.le
  have w := width p (N.log2+2)
  rw [unitError,pow_succ,div_mul_eq_div_div] at w
  unfold steps mesh
  linarith only [w,k]

theorem cut_le (h : 0 < N) (ht : 0 ≤ t) : rate N (cut N t) ≤ t :=
  (div_le_iff₀ (by positivity : (0 : ℚ) < N)).mpr (Nat.floor_le (by positivity))

theorem cut_error (h : 0 < N) (t : ℚ) : (t : ℝ) - rate N (cut N t) ≤ mesh N := by
  have l : t * N ≤ (cut N t : ℚ) + 1 := (Nat.lt_floor_add_one _).le
  have u : t ≤ rate N (cut N t) + 1 / (N : ℚ) := by
    rw [rate,← add_div,le_div_iff₀ (by positivity : (0:ℚ) < N)]
    exact l
  rw [mesh,sub_le_iff_le_add']
  simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_one]
    using (Rat.cast_le (K := ℝ)).mpr u

theorem Span.round_down (s : Span t e a) (h : 0 < N) :
    let r := rate N (cut N (t-e))
    (r : ℝ) ∈ Icc 0 a ∧ a - (r : ℝ) ≤ 2*e + mesh N := by
  have l := s.lower_spec
  have u := (Rat.cast_le (K := ℝ)).mpr (cut_le h s.lower.1)
  refine ⟨⟨Rat.cast_nonneg.mpr (by unfold rate; positivity),u.trans (sub_nonneg.mp l.1)⟩,?_⟩
  linarith only [l.2,cut_error h (t-e)]

/-- Every rate in the search interval uses strictly fewer than N faces. -/
theorem lt_size (h : 0 < N) {i : ℕ} (hx : (rate N i : ℝ) ∈ domain) : i < N := by
  have w : rate N i < 1 :=
    Rat.cast_lt (K := ℝ) |>.mp (by rw [Rat.cast_one]; linarith only [hx.2])
  rw [rate,div_lt_iff₀ (by positivity : (0:ℚ) < N),one_mul] at w
  exact_mod_cast w

theorem rate_inside {i : ℕ} (hx : (rate N i : ℝ) ∈ domain) :
    rate N i ∈ Icc (0 : ℚ) (1 / 6) := by
  exact ⟨Rat.cast_nonneg.mp hx.1,Rat.cast_le (K := ℝ) |>.mp (by simpa using hx.2)⟩

end Rati.Condensation.NoisyParity.Masks.Priority.Search
