/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BinaryPrediction

/-!
# Two binary targets and one shared decision
-/

noncomputable section
namespace Rati.Condensation.Law
open Set

variable {E F S T : Type} [Fintype E] [Fintype F] {μ : Law E} {ν : Law F}
  {x : Bool → E → Bool} {s : E → S} {e : Bool → ℝ} {δ : ℝ}

/-- Favor target `j` on the one piece of evidence where the two
optimal votes conflict. This charges the other target `δ`. -/
def favor (e : Bool → ℝ) (δ : ℝ) (j i : Bool) := e i + if i = j then 0 else δ

/-- The lower boundary for a single deterministic guess used on two
targets. Both corners are attainable and every rule is dominated by
at least one corner. The corners coincide when the votes agree. -/
structure ErrorFrontier (μ : Law E) (x : Bool → E → Bool) (s : E → S)
    (e : Bool → ℝ) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  attain : ∀ j, ∃ d, ∀ i, μ.error (x i) s d = favor e δ j i
  lower : ∀ d, ∃ j, ∀ i, favor e δ j i ≤ μ.error (x i) s d

theorem Predicts.frontier (h : μ.Predicts x s e) : μ.ErrorFrontier x s e 0 := by
  obtain ⟨d,a⟩ := h
  refine ⟨le_rfl,fun _ => ⟨d,fun i => ?_⟩,fun f => ⟨false,fun i => ?_⟩⟩
  · simpa [favor] using (a i).1
  simpa [favor] using (a i).2 f

namespace ErrorFrontier

variable (h : μ.ErrorFrontier x s e δ)
include h

theorem feasible_iff (b : Bool → ℝ) :
    (∃ d, ∀ i, μ.error (x i) s d ≤ b i) ↔ ∃ j, favor e δ j ≤ b := by
  constructor
  · rintro ⟨d,a⟩
    obtain ⟨j,k⟩ := h.lower d
    exact ⟨j,fun i => (k i).trans (a i)⟩
  rintro ⟨j,a⟩
  obtain ⟨d,k⟩ := h.attain j
  exact ⟨d,fun i => (k i).trans_le (a i)⟩

theorem errors : μ.BayesErrors x s e := by
  intro i
  obtain ⟨d,k⟩ := h.attain i
  refine ⟨⟨d,by simpa [favor] using k i⟩,?_⟩
  rintro _ ⟨g,rfl⟩
  obtain ⟨j,a⟩ := h.lower g
  exact le_trans (le_add_of_nonneg_right (by split <;> first | exact h.nonneg | exact le_rfl)) (a i)

theorem predicts_iff : μ.Predicts x s e ↔ δ = 0 := by
  constructor
  · rintro ⟨d,a⟩
    obtain ⟨j,k⟩ := h.lower d
    have q := (k (!j)).trans_eq (a _).1
    exact le_antisymm (by simpa [favor] using q) h.nonneg
  intro z
  obtain ⟨d,k⟩ := h.attain false
  exact ⟨d,fun i => ⟨by simpa [favor,z] using k i,fun f => (h.errors i).2 ⟨f,rfl⟩⟩⟩

/-- Evaluate any increasing loss on the error pair by testing just
the two corners. This also covers non-linear objectives. -/
theorem best {α : Type} [LinearOrder α] {L : (Bool → ℝ) → α} (mono : Monotone L) :
    IsLeast (range fun d => L (fun i => μ.error (x i) s d))
      (min (L (favor e δ false)) (L (favor e δ true))) := by
  constructor
  · rcases le_total (L (favor e δ false)) (L (favor e δ true)) with k|k
    · obtain ⟨d,a⟩ := h.attain false
      exact ⟨d,by dsimp only; rw [funext a,min_eq_left k]⟩
    obtain ⟨d,a⟩ := h.attain true
    exact ⟨d,by dsimp only; rw [funext a,min_eq_right k]⟩
  rintro _ ⟨d,rfl⟩
  obtain ⟨j,k⟩ := h.lower d
  refine le_trans ?_ (mono (show favor e δ j ≤ fun i => μ.error (x i) s d from k))
  cases j
  · exact min_le_left _ _
  exact min_le_right _ _

/-- For a weighted sum, charge the entire conflict to the less
expensive error. -/
theorem weighted {a b : ℝ} (l : 0 ≤ a) (r : 0 ≤ b) :
    IsLeast (range fun d => a * μ.error (x false) s d + b * μ.error (x true) s d)
      (a * e false + b * e true + min a b * δ) := by
  have k := h.best (L := fun f => a * f false + b * f true)
    (fun _ _ u => add_le_add (mul_le_mul_of_nonneg_left (u _) l)
      (mul_le_mul_of_nonneg_left (u _) r))
  simp only [favor,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,add_zero] at k
  convert k using 1
  rw [min_mul_of_nonneg _ _ h.nonneg,min_comm,← min_add_add_left]
  congr 1 <;> ring

theorem minimax :
    IsLeast (range fun d => max (μ.error (x false) s d) (μ.error (x true) s d))
      (max (max (e false) (e true)) (min (e false) (e true) + δ)) := by
  have k := h.best (L := fun f => max (f false) (f true))
    (fun _ _ u => max_le_max (u _) (u _))
  simp only [favor,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,add_zero] at k
  convert k using 1
  have a := h.nonneg
  rcases le_total (e false) (e true) with l|l
  · rw [max_eq_right l,min_eq_left l,max_eq_right (l.trans (le_add_of_nonneg_right a)),
      min_eq_right (max_le (add_le_add_left l _) (le_add_of_nonneg_right a)),max_comm]
  rw [max_eq_left l,min_eq_right l,max_eq_left
    ((l.trans (le_add_of_nonneg_right a)) : e true ≤ e false + δ),
    min_eq_left (max_le (le_add_of_nonneg_right a) (add_le_add_left l _))]

/-- A single guess costs exactly `δ` in total error. -/
theorem sum :
    IsLeast (range fun d => μ.error (x false) s d + μ.error (x true) s d)
      (e false + e true + δ) := by
  simpa using h.weighted (a := 1) (b := 1) zero_le_one zero_le_one

theorem pull {p : F → E} (a : ν.Push μ p) :
    ν.ErrorFrontier (fun i => x i ∘ p) (s ∘ p) e δ := by
  exact ⟨h.nonneg,by simpa only [a.error] using h.attain,by simpa only [a.error] using h.lower⟩

theorem same {t : E → T} (a : ∀ u v, s u = s v ↔ t u = t v) :
    μ.ErrorFrontier x t e δ := by
  refine ⟨h.nonneg,fun j => ?_,fun g => ?_⟩
  · obtain ⟨d,k⟩ := h.attain j
    obtain ⟨f,b⟩ := change_decoder (μ := μ) (x := x) (t := t) (fun _ _ => (a _ _).mpr) d
    exact ⟨f,fun i => (b i).trans (k i)⟩
  obtain ⟨f,b⟩ := change_decoder (μ := μ) (x := x) (t := s) (fun _ _ => (a _ _).mp) g
  obtain ⟨j,k⟩ := h.lower f
  exact ⟨j,fun i => (k i).trans_eq (b i)⟩

theorem reindex (b : Bool) :
    μ.ErrorFrontier (fun i => x (i ^^ b)) s (fun i => e (i ^^ b)) δ := by
  have eq (i j) : favor (fun i => e (i ^^ b)) δ (j ^^ b) i = favor e δ j (i ^^ b) := by
    cases i <;> cases j <;> cases b <;> rfl
  refine ⟨h.nonneg,fun j => ?_,fun d => ?_⟩
  · obtain ⟨d,k⟩ := h.attain (j ^^ b)
    exact ⟨d,fun i => (k _).trans (by simpa using (eq i (j ^^ b)).symm)⟩
  obtain ⟨j,k⟩ := h.lower d
  exact ⟨j ^^ b,fun i => (eq i j).trans_le (k _)⟩

end ErrorFrontier

end Rati.Condensation.Law
