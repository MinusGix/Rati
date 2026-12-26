/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BinaryBounds
import Mathlib.Data.Fin.Tuple.Sort

/-! # Concentrating four conditional probabilities under a common cap -/

@[expose] public section
noncomputable section
namespace Rati.Condensation.NoisyParity.Converse
open Real

variable {a b x y t : ℝ}

/-- Concentrating two entries at the ends of an interval lowers a concave sum. -/
theorem concentrate {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (ha : 0 ≤ a) (hb : b ≤ 1) (lo : a ≤ x) (hi : x ≤ b) (eq : x + y = a + b) :
    f a + f b ≤ f x + f y := by
  have seg : x ∈ segment ℝ a b := by rw [segment_eq_Icc (lo.trans hi)]; exact ⟨lo, hi⟩
  obtain ⟨u, v, hu, hv, s, h⟩ := seg
  have left := hf.2 ⟨ha, by linarith⟩ ⟨by linarith, hb⟩ hu hv s
  have right := hf.2 ⟨by linarith, hb⟩ ⟨ha, by linarith⟩ hu hv s
  simp only [smul_eq_mul] at h left right
  have rev : u * b + v * a = y := by linarith only [h, eq, congrArg (· * (a + b)) s]
  rw [h] at left
  rw [rev] at right
  linarith only [left, right, congrArg (· * (f a + f b)) s]

theorem concentrate_lt (ha : 0 ≤ a) (hb : b ≤ 1) (lo : a < x) (hi : x < b)
    (eq : x + y = a + b) :
    binEntropy a + binEntropy b < binEntropy x + binEntropy y := by
  have seg : x ∈ openSegment ℝ a b := by rw [openSegment_eq_Ioo (lo.trans hi)]; exact ⟨lo, hi⟩
  obtain ⟨u, v, hu, hv, s, h⟩ := seg
  have left := strictConcave_binEntropy.2 ⟨ha, by linarith⟩ ⟨by linarith, hb⟩
    (lo.trans hi).ne hu hv s
  have right := strictConcave_binEntropy.2 ⟨by linarith, hb⟩ ⟨ha, by linarith⟩
    (lo.trans hi).ne' hu hv s
  simp only [smul_eq_mul] at h left right
  have rev : u * b + v * a = y := by linarith only [h, eq, congrArg (· * (a + b)) s]
  rw [h] at left
  rw [rev] at right
  linarith only [left, right, congrArg (· * (binEntropy a + binEntropy b)) s]

/-- The four conditional probabilities in decreasing order on one side. -/
structure Side (t : ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  hi : a ≤ 1
  ab : b ≤ a
  bc : c ≤ b
  cd : d ≤ c
  lo : 0 ≤ d
  total : a + b + c + d = t

namespace Side

def sum (r : Side t) (f : ℝ → ℝ) := f r.a + f r.b + f r.c + f r.d
def tail (r : Side t) := r.c + r.d

theorem a_le (r : Side t) : r.a ≤ t := by
  linarith [r.total, r.bc, r.cd, r.lo]

/-- If the cap U can hold at least half the mass, two entries suffice for
the most concentrated vector. -/
theorem pack (r : Side t) {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f)
    (zero : f 0 = 0) {U : ℝ} (cap : r.a ≤ U) (ut : U ≤ t) (one : U ≤ 1) (two : t ≤ 2 * U) :
    f (t - U) + f U ≤ r.sum f := by
  have h := r.total
  have ab := r.ab
  have bc := r.bc
  have cd := r.cd
  have lo := r.lo
  have combine {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x + y ≤ 1) :
      f (x + y) ≤ f x + f y := by
    simpa [zero] using concentrate hf le_rfl hu hx (by linarith) (y := y) (by ring)
  have tail := combine (x := r.c) (y := r.d) (by linarith) lo (by linarith)
  unfold sum
  rcases le_total (r.a + r.b) U with low | high
  · have top := combine (x := r.a) (y := r.b) (by linarith) (by linarith) (low.trans one)
    have p := concentrate hf (sub_nonneg.mpr ut) one (x := r.a + r.b) (y := r.c + r.d)
      (by linarith) low (by linarith)
    linarith only [p, top, tail]
  · have top := concentrate hf (sub_nonneg.mpr high) one (x := r.a) (y := r.b)
      (by linarith) cap (by ring)
    have rest := combine (sub_nonneg.mpr high) (y := r.c + r.d) (by linarith) (by linarith)
    rw [show r.a + r.b - U + (r.c + r.d) = t - U by linarith] at rest
    linarith only [top, tail, rest]

/-- Record the sorting permutation so equality cases refer back to the original labels. -/
theorem sorted {I : Type} [Fintype I] (four : Fintype.card I = 4) (f : I → ℝ)
    (lo : ∀ i, 0 ≤ f i) (hi : ∀ i, f i ≤ 1) (total : ∑ i, f i = t) :
    ∃ (r : Side t) (σ : Fin 4 ≃ I),
      r.a = f (σ 0) ∧ r.b = f (σ 1) ∧ r.c = f (σ 2) ∧ r.d = f (σ 3) := by
  let e := (Fintype.equivFinOfCardEq four).symm
  let σ := (Tuple.sortDesc (f ∘ e)).trans e
  have desc : Antitone (f ∘ σ) := Tuple.antitone_sortDesc (f ∘ e)
  rw [← σ.sum_comp f, Fin.sum_univ_four] at total
  exact ⟨⟨_, _, _, _, hi (σ 0), desc (show (0 : Fin 4) ≤ 1 by decide),
    desc (show (1 : Fin 4) ≤ 2 by decide), desc (show (2 : Fin 4) ≤ 3 by decide),
    lo (σ 3), total⟩, σ, rfl, rfl, rfl, rfl⟩

end Side
end Rati.Condensation.NoisyParity.Converse
