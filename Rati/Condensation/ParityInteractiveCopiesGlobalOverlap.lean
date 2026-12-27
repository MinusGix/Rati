/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalRows

/-!
# Simulating an opposite opening using only the absence of marks
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

/-- Any common submass, even a signed lower bound, certifies a
total variation estimate. -/
theorem overlap_le {I : Type} [Fintype I] {P Q : ProbDist I ℝ}
    (f : I → ℝ) (x : ∀ i, f i ≤ P i) (y : ∀ i, f i ≤ Q i) :
    tvDist P Q ≤ 1 - ∑ i, f i := by
  rw [tvDist_eq_sum_max,← P.sum_eq_one,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ =>
    max_le (sub_le_sub_left (y i) _) (sub_nonneg.mpr (x i))

/-- On seeing neither mark, simulate the three nonempty answers
with probabilities x, y, z. In every other case output the empty
answer. w is a lower bound on the overlap in the disagreement row,
and r covers a possible shortfall on the empty answer. -/
structure Scheme where
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ
  r : ℝ

namespace Scheme
variable (s : Scheme)

def mass := s.x + s.y + s.z

structure Fits (q u v : ℝ) : Prop where
  x0 : 0 ≤ s.x
  y0 : 0 ≤ s.y
  z0 : 0 ≤ s.z
  mt : s.mass ≤ 1 - (1-q)*(1-q)
  xm : s.x ≤ (1-q)*q
  ym : s.y ≤ q*(1-u)
  zm : (1-q)*s.z ≤ q*v
  wt : s.w ≤ q*(1-v)
  ws : s.w ≤ (1-q)*s.y
  r0 : 0 ≤ s.r
  rm : (1-q)*s.mass - q ≤ s.r

/-- Row errors in the order both target bits marked, first only,
second only, neither. -/
def errors (q : ℝ) : Quad → ℝ :=
  four (1-(1-q)*(1-q)-s.x-s.y) (q+s.r-s.w-(1-q)*s.z)
    (q+s.r-(1-q)*s.x) ((1-q)*(1-q)*s.mass)

def common (q : ℝ) : Quad → Quad → ℝ :=
  let t := 1-q
  four (four (t*t) s.x s.y 0)
    (four (t-s.r) 0 s.w (t*s.z))
    (four (t-s.r) (t*s.x) 0 0) (four (1-t*t*s.mass) 0 0 0)

theorem remaining (q : ℝ) (i : Quad) :
    1 - ∑ j, s.common q i j = s.errors q i := by
  obtain ⟨x,y⟩ := i
  rw [sum_four]
  cases x <;> cases y <;> simp [common,errors,four] <;> ring

variable {s} {q u v : ℝ}

namespace Fits
variable (h : s.Fits q u v)
include h

theorem mass_le : s.mass ≤ 1 :=
  h.mt.trans (sub_le_self _ (mul_self_nonneg _))

def draw (h : s.Fits q u v) : ProbDist Quad ℝ where
  prob := four (1-s.mass) s.x s.y s.z
  nonneg := by
    rintro ⟨i,j⟩
    cases i <;> cases j
    · exact sub_nonneg.mpr h.mass_le
    · exact h.x0
    · exact h.y0
    · exact h.z0
  sum_eq_one := by rw [sum_four]; simp [four,mass]; ring

def kernel (h : s.Fits q u v) : Channel Bool Quad ℝ :=
  ⟨fun b => if b then h.draw else ProbDist.dirac (false,false)⟩

theorem kernel_row {K : Channel Quad Bool ℝ} {i : Quad} {p : ℝ} (a : K i true = p) (j : Quad) :
    h.kernel.comp K i j = four (1-p*s.mass) (p*s.x) (p*s.y) (p*s.z) j := by
  have b : K i false + K i true = 1 := by simpa [add_comm] using (K i).sum_eq_one
  rw [a] at b
  obtain ⟨x,y⟩ := j
  cases x <;> cases y <;>
    simp [Channel.comp_apply,kernel,draw,four,ProbDist.dirac,a]
  linarith only [b]

end Fits
end Scheme

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
