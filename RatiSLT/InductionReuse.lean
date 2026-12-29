/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionConcept

/-!
# When a growing repertoire changes the search rate

Concepts and setup costs may vary with the task. A genuine order
improvement requires two things. Preparation must amortize across the
uses, and the chosen concept must concentrate posterior mass by an
unbounded factor. Both conditions together suffice.
-/

noncomputable section
namespace Rati.SLT.Disclosure

open Filter
open scoped Topology

namespace Search

variable {z : Pay}

theorem Concept.relative (u : Concept z) (n : ℕ) :
    effort u.mass n / effort z n = u.prior / u.share n := by
  have hp : 0 < effort z n := div_pos (u.whole_pos 0) (u.whole_pos n)
  rw [div_eq_div_iff hp.ne' (u.share_pos n).ne', u.ratio, mul_comm]

def fraction (A : ℕ → Concept z) (setup reuse : Pay) (n : ℕ) :=
  (setup n + reuse n * effort (A n).mass n) / (reuse n * effort z n)

theorem fraction_eq {A : ℕ → Concept z} {setup reuse : Pay} {n : ℕ} (hr : 0 < reuse n) :
    fraction A setup reuse n =
      setup n / (reuse n * effort z n) + (A n).prior / (A n).share n := by
  rw [fraction, add_div, mul_div_mul_left _ _ hr.ne', (A n).relative]

theorem speedup_iff (A : ℕ → Concept z) {setup reuse : Pay}
    (hs : ∀ n, 0 ≤ setup n) (hr : ∀ n, 0 < reuse n) :
    Tendsto (fraction A setup reuse) atTop (𝓝 0) ↔
      Tendsto (fun n => setup n / (reuse n * effort z n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (A n).prior / (A n).share n) atTop (𝓝 0) := by
  have f (n : ℕ) : 0 ≤ setup n / (reuse n * effort z n) :=
    div_nonneg (hs n) (mul_pos (hr n) (div_pos ((A n).whole_pos _) ((A n).whole_pos _))).le
  have g (n : ℕ) : 0 ≤ (A n).prior / (A n).share n :=
    (div_pos (A n).prior_pos ((A n).share_pos n)).le
  constructor
  · intro h
    constructor
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h f
        fun n => by rw [fraction_eq (hr n)]; exact le_add_of_nonneg_right (g n)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h g
        fun n => by rw [fraction_eq (hr n)]; exact le_add_of_nonneg_left (f n)
  · rintro ⟨a, b⟩
    have hab := a.add b
    rw [zero_add] at hab
    exact hab.congr fun n => (fraction_eq (hr n)).symm

/-- A direct sampler for membership is itself a search problem when
formed only by independent prior draws. -/
def membership (u : Concept z) : Source Unit where
  prob _ := u.prior
  price _ := 1
  unit _ := ⟨u.prior_pos.le, u.share_le 0⟩
  nonneg _ := zero_le_one

theorem membership_cost (u : Concept z) (B : ℝ) : (membership u).Can B ↔ u.prior⁻¹ ≤ B := by
  have a : u.prior⁻¹ * u.prior = 1 := inv_mul_cancel₀ u.prior_pos.ne'
  exact (membership u).optimal (i := ()) u.prior_pos (inv_pos.mpr u.prior_pos)
    (fun _ => a.le) a.symm B

/-- Rejection access to arbitrary concepts, including the whole prior,
has the very same optimal threshold as the original oracle. -/
theorem rejection_iff {I : Type*} (h : Evidence z) (A : I → Concept z)
    (full_mem : ∃ i, A i = full h) (n : ℕ) (B : ℝ) :
    (library A n true).Can B ↔ (h.oracle n).Can B := by
  rw [h.query]
  obtain ⟨i, hi⟩ := full_mem
  refine ⟨paid_bound h A n, fun le => ?_⟩
  have hi' : (library A n true).prob i = z n / z 0 := by simp [library, hi, full, Evidence.oracle]
  have cost : (library A n true).price i = 1 := by
    simp [library, hi, full, Concept.prior, Concept.share, (h.pos 0).ne']
  apply (library A n true).sufficient (i := i)
  · rw [hi']; exact div_pos (h.pos _) (h.pos _)
  · rw [cost, hi', ← mul_div_assoc, le_div_iff₀ (h.pos _), one_mul]
    exact (div_le_iff₀ (h.pos _)).mp le

end Search

end Rati.SLT.Disclosure
