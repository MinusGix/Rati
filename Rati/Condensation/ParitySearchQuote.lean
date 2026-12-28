/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearchGrid
import Rati.Condensation.ParitySearchChoice

/-!
# A price interval on an integer grid

Report one integer in units of 1/(8N) nats. The available slack
covers six ticks below the quote and two above. Clip the lower
endpoint at zero.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set Rati.Condensation.Bracket

/-- A gate switch, the two cutoff counts and a price in ticks. -/
structure Plan (N : ℕ) where
  useGate : Bool
  i : ℕ
  j : ℕ
  tick : ℕ
  deriving Repr, DecidableEq

variable {N : ℕ} (o : Plan N)

def Plan.x := rate N o.i
def Plan.y := rate N o.j
def Plan.lo := rate (8*N) (o.tick - 6)
def Plan.hi := rate (8*N) (o.tick + 2)
def Plan.price (n : Noise) := score n o.x o.y o.useGate

theorem Plan.width (h : 0 < N) : o.hi - o.lo ≤ 1 / (N : ℚ) := by
  have l : o.tick + 2 ≤ o.tick - 6 + 8 := by omega
  rw [Plan.hi,Plan.lo,rate,rate, ← sub_div]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have a : (o.tick : ℚ) + 2 ≤ ((o.tick - 6 : ℕ) : ℚ) + 8 := by exact_mod_cast l
  linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℚ) N)]

variable {n : Noise} {i j : ℕ} {c : Prices}

/-- Round to ticks only after selecting the cheaper prescription. -/
def quote (N i j : ℕ) (c : Prices) : Plan N :=
  ⟨c.useGate,i,j,cut (8*N) (max 0 c.best)⟩

theorem quote_lo (h : 0 < N)
    (near : (c.best : ℝ) ≤ optimum n + 3 / 4 * mesh N) :
    ((quote N i j c).lo : ℝ) ≤ optimum n := by
  have t := (Rat.cast_le (K := ℝ)).mpr (cut_le (show 0 < 8*N by omega)
    (le_max_left 0 c.best))
  rw [Rat.cast_max,Rat.cast_zero] at t
  have d := t.trans (max_le (add_nonneg (budget n).1
    (mul_nonneg (by norm_num) (mesh_pos h).le)) near)
  let a := cut (8*N) (max 0 c.best)
  change (rate (8*N) (a-6) : ℝ) ≤ _
  rcases le_total 6 a with e|e
  · change (rate (8*N) a : ℝ) ≤ _ at d
    rw [rate,mesh] at d
    rw [rate]
    push_cast [Nat.cast_sub e] at d ⊢
    field_simp at d ⊢
    linarith only [d]
  rw [Nat.sub_eq_zero_of_le e]
  simpa [rate] using (budget n).1

theorem quote_hi (h : 0 < N)
    (upper : score n (rate N i) (rate N j) c.useGate ≤ c.best + mesh N / 8) :
    (quote N i j c).price n ≤ (quote N i j c).hi := by
  refine upper.trans ?_
  have u := cut_error (show 0 < 8*N by omega) (max 0 c.best)
  rw [Rat.cast_max,Rat.cast_zero] at u
  change _ ≤ (rate (8*N) (cut (8*N) (max 0 c.best) + 2) : ℝ)
  unfold rate mesh at u ⊢
  push_cast at u ⊢
  field_simp at u ⊢
  nlinarith only [u,le_max_right 0 (c.best : ℝ),Nat.cast_nonneg (α := ℝ) N]

end Rati.Condensation.NoisyParity.Masks.Priority.Search
