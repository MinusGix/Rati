/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.BinaryEstimate

/-!
# Estimating a scalar mean with one common randomized question

Draw a bit with probability proportional to the score above a
lower endpoint. Only the link-dependent decoding weights differ
across people.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

variable {U Y : Type*} [Fintype U] [Fintype Y] {N : ℕ}
    {t : U → ℝ} {l R : ℝ}

theorem bounded {V : Type*} [Finite V] (t : V → ℝ) :
    ∃ l R : ℝ, 0 < R ∧ ∀ u, t u ∈ Icc l (l + R) := by
  let _ := Fintype.ofFinite V
  let c := 1 + ∑ u, |t u|
  have hc : 0 < c := by unfold c; positivity
  refine ⟨-c, 2 * c, by positivity, fun u => ?_⟩
  have h : |t u| ≤ ∑ i, |t i| :=
    Finset.single_le_sum (fun i _ => abs_nonneg (t i)) (Finset.mem_univ u)
  unfold c
  rw [abs_le] at h
  constructor <;> linarith

def bit (r : ℝ) (h : r ∈ Icc (0 : ℝ) 1) :=
  ProbDist.mix r h.1 h.2 (ProbDist.dirac false) (ProbDist.dirac true)

def ask (hR : 0 < R) (h : ∀ u, t u ∈ Icc l (l + R)) : Channel U Bool ℝ :=
  ⟨fun u => bit ((t u - l) / R)
    ⟨div_nonneg (sub_nonneg.mpr (h u).1) hR.le, (div_le_one hR).mpr (by linarith [(h u).2])⟩⟩

theorem ask_true (p : ProbDist U ℝ) (hR : 0 < R) (h : ∀ u, t u ∈ Icc l (l + R)) :
    (p.bind (ask hR h).kernel) true = (p.expect t - l) / R := by
  simp [ProbDist.bind_apply, ask, bit, ProbDist.expect, ← mul_div_assoc, ← Finset.sum_div,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_eq_one]

def recover (K : Fin N → Channel Bool Y ℝ) (l R : ℝ) (w : Fin N → Y) :=
  l + R * estimate K (fun _ => ()) w ()

/-- The same question and rule work for all record distributions.
The threshold r is expressed as a fraction of the score width. -/
theorem recover_tail (K : Fin N → Channel Bool Y ℝ) (p : ProbDist U ℝ)
    (hR : 0 < R) (h : ∀ u, t u ∈ Icc l (l + R))
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hs : 0 < total K) :
    (receive K (fun _ => ()) (fun _ => p.bind (ask hR h).kernel)).chance
      (fun w => R * r ≤ |recover K l R w - p.expect t|) ≤
      2 * Real.exp (-r ^ 2 * total K / 2) := by
  have e : load K (fun _ => ()) () = total K := by simp [load, total]
  have u := tail K (fun _ => ()) (fun _ => p.bind (ask hR h).kernel)
    () hr (e.symm ▸ hs)
  rw [e] at u
  refine (ProbDist.chance_mono _ ?_).trans u
  intro w hw
  rw [ask_true, ← mul_le_mul_iff_right₀ hR, ← abs_of_pos hR, ← abs_mul, abs_of_pos hR]
  rw [mul_sub, mul_div_cancel₀ _ hR.ne']
  unfold recover at hw
  exact hw.trans_eq (congrArg _ (by ring))

end Rati.Learning.BinaryLink
