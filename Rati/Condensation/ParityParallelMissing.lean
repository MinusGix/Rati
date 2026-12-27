/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelVisible
import Rati.Condensation.ParityParallelExposure

/-!
# The first missing event gives the exact noise cutoff for replacement
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

variable {U V W Z : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype Z]
  {μ : Law U} {ν : Law V} {σ : Law W} {τ : Law Z} {n : Noise} {q : ℝ}

/-- A probability available to an original sender and missing on
the corresponding replacement side. -/
def missing (μ : Law U) (ν : Law V) (σ : Law W) (τ : Law Z) : Set ℝ :=
  {q | (Weak.HasEvent μ q ∧ ¬ Weak.HasEvent σ q) ∨
       (Weak.HasEvent ν q ∧ ¬ Weak.HasEvent τ q)}

theorem missing_finite (μ : Law U) (ν : Law V) (σ : Law W) (τ : Law Z) :
    (missing μ ν σ τ).Finite := by
  classical
  apply ((Set.finite_range fun u : U → Bool => μ.mass u true).union
    (Set.finite_range fun v : V → Bool => ν.mass v true)).subset
  rintro q (a|b)
  · exact Or.inl a.1
  exact Or.inr b.1

theorem missing_pos (h : q ∈ missing μ ν σ τ) : 0 < q := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact (event_bounds a).1.lt_of_ne fun e => b (e ▸ Weak.HasEvent.empty σ)
  exact (event_bounds a).1.lt_of_ne fun e => b (e ▸ Weak.HasEvent.empty τ)

theorem missing_compl (h : q ∈ missing μ ν σ τ) : 1-q ∈ missing μ ν σ τ := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨a.compl,fun c => b (by simpa using c.compl)⟩
  exact Or.inr ⟨a.compl,fun c => b (by simpa using c.compl)⟩

theorem missing_least (h : (missing μ ν σ τ).Nonempty) :
    ∃ q, IsLeast (missing μ ν σ τ) q := by
  have fin := missing_finite μ ν σ τ
  obtain ⟨q,a,b⟩ := fin.toFinset.exists_min_image id (by simpa using h)
  exact ⟨q,fin.mem_toFinset.mp a,fun _ k => b _ (fin.mem_toFinset.mpr k)⟩

theorem least_missing_range (h : IsLeast (missing μ ν σ τ) q) : q ∈ Ioc (0 : ℝ) (1 / 2) :=
  ⟨missing_pos h.1,by linarith only [h.2 (missing_compl h.1)]⟩

theorem missed_iff : ¬ Reproduces n μ ν σ τ ↔
    ∃ q ∈ missing μ ν σ τ, side n.p q < binEntropy n.p := by
  rw [visible_iff]
  simp only [Visible,missing,mem_ofPred_eq]
  constructor
  · intro h
    rw [not_and_or] at h
    push Not at h
    rcases h with ⟨q,⟨a,k⟩,b⟩|⟨q,⟨a,k⟩,b⟩
    · exact ⟨q,.inl ⟨a,b⟩,k⟩
    exact ⟨q,.inr ⟨a,b⟩,k⟩
  rintro ⟨q,⟨a,b⟩|⟨a,b⟩,k⟩ h
  · exact b (h.1 q ⟨a,k⟩)
  exact b (h.2 q ⟨a,k⟩)

/-- Only the smallest missing event matters. At the endpoint the
replacement can still afford to reveal the bit itself. -/
theorem least_missing_iff (h : IsLeast (missing μ ν σ τ) q) :
    Reproduces n μ ν σ τ ↔ n.p ≤ (exposure (least_missing_range h)).p := by
  rw [← not_lt,exposure_lt,← not_iff_not,not_not,missed_iff]
  refine ⟨?_,fun l => ⟨q,h.1,l⟩⟩
  rintro ⟨r,k,lt⟩
  have a := h.2 k
  rcases a.eq_or_lt with e|l
  · rwa [e]
  have b : r < 1 := by linarith only [missing_pos (missing_compl k)]
  have d := left_between n zero_le_one (missing_pos h.1).le l b
  rw [left_zero,left_zero,left_zero,side_one] at d
  exact (min_lt_iff.mp (d.trans lt)).resolve_right (lt_irrefl _)

end Rati.Condensation.NoisyParity.Masks.Parallel
