/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalOverlap

/-!
# Row-by-row error certificates for the common simulator
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

namespace Scheme.Fits
variable {s : Scheme} {q u v : ℝ} (h : s.Fits q u v) (a : q ∈ Icc (0 : ℝ) 1)

include h a

theorem target (l : 0 ≤ u) (i j : Quad) : s.common q i j ≤ table q u v i j := by
  have p := a.1
  have t := sub_nonneg.mpr a.2
  have b : (1-q)*s.x ≤ q := (mul_le_of_le_one_left h.x0 (sub_le_self _ p)).trans
    (h.xm.trans (mul_le_of_le_one_left p (sub_le_self _ p)))
  have g : 0 ≤ s.mass := add_nonneg (add_nonneg h.x0 h.y0) h.z0
  obtain ⟨i,k⟩ := i
  obtain ⟨j,m⟩ := j
  cases i <;> cases k <;> cases j <;> cases m <;>
    simp only [common,table,four] <;>
    first | exact le_rfl | exact h.xm | exact h.ym | exact h.zm | exact h.wt |
      exact b | exact sub_le_self _ h.r0 | exact mul_nonneg p l |
      exact sub_le_self _ (mul_nonneg (mul_nonneg t t) g)

theorem source (i j : Quad) :
    let p := quiet q i
    s.common q i j ≤ four (1-p*s.mass) (p*s.x) (p*s.y) (p*s.z) j := by
  have t := sub_nonneg.mpr a.2
  have x := h.x0
  have y := h.y0
  have z := h.z0
  obtain ⟨i,k⟩ := i
  obtain ⟨j,m⟩ := j
  cases i <;> cases k <;> cases j <;> cases m <;>
    simp only [common,quiet,four,one_mul] <;>
    first | exact le_rfl | exact h.ws | positivity | linarith only [h.rm,h.mt]

omit a in
theorem tv (μ : Law Bool) {b o r : Bool} {m : Mode} (p : μ.p r = q)
    (z : q ∈ Icc (0 : ℝ) 1) (x : m ≠ .full) (l : agree q m = u)
    (k : differ q m = v) (i : Quad) :
    tvDist (Dialogue.signal μ μ (short r (b,o,m)) (state b o i))
      (h.kernel.comp (Dialogue.signal μ μ (neither r (!b))) (state b o i)) ≤ s.errors q i := by
  rw [← s.remaining]
  refine overlap_le _ (fun j => ?_) (fun j => ?_)
  · rw [rows μ b o r x,p,l,k]
    exact h.target z (by rw [← l,agree]; split <;> first | exact z.1 | exact le_rfl) _ _
  rw [h.kernel_row (quiet_row μ b o r i),p]
  exact h.source z _ _

theorem simulates (μ : Law Bool) {b o r : Bool} {m : Mode} (p : μ.p r = q)
    (x : m ≠ .full) (l : agree q m = u) (k : differ q m = v) {ε : ℝ}
    (t : ∀ i, s.errors q i ≤ ε) :
    (Dialogue.signal μ μ (neither r (!b))).Simulates
      (Dialogue.signal μ μ (short r (b,o,m))) ε := by
  refine ⟨h.kernel,fun i => ?_⟩
  rw [← involution b o i]
  exact (h.tv μ p a x l k _).trans (t _)

end Scheme.Fits

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
