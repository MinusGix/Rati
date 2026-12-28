/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CountSampler
import Rati.Condensation.ContinuousMinimum

/-!
# Assembling an entire channel row from scalar conditions

The support reduction handles zeros. Even when the individual
tests use different lengths and rules, one deterministic rule
simultaneously realizes all of them.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Filter BitPoly
variable {E D : Type} [Fintype E] [Fintype D] {σ : Law E}
    {q : ProbDist D ℝ} {r n : ℕ} {f : (Fin n → E) → D}

omit [Fintype D] in
theorem row_event {q : D → ℝ} (a : IsolatedRow σ q r f) (d : D) :
    σ.IsolatedEvent n r (q d) := by
  classical
  refine ⟨fun w => decide (f w = d),?_⟩
  simpa only [hit,decide_eq_true_eq] using a d

omit [Fintype D] in
theorem row_pad {q : D → ℝ} (a : IsolatedRow σ q r f) :
    ∀ᶠ m : ℕ in atTop, ∃ g : (Fin m → E) → D, IsolatedRow σ q r g := by
  filter_upwards [eventually_ge_atTop n] with m l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨fun w => f (w ∘ firstBlock n k),fun d => below_succ.mp ((below_succ.mpr (a d)).pad k)⟩

theorem positive_of_event {x : ℝ} (a : σ.IsolatedEvent n r x)
    (l : 0 < x) (b : IsAlgebraic ℚ x) : Positive σ x := by
  obtain ⟨_,z⟩ := a
  exact positive_of_mass (isolated_mass z) l b

theorem Mixed.row (h : Mixed σ)
    (a : ∀ d, 0 < q d → Signed σ r (q d) ∧ Positive σ (q d)) :
    ∀ᶠ m : ℕ in atTop, ∃ g : (Fin m → E) → D, IsolatedRow σ q r g := by
  classical
  have c : q.prob ∈ Seed.weights D := by
    refine ⟨⟨q.nonneg,q.le_one⟩,Set.mem_iInter.mpr fun i => ?_⟩
    cases i
    change Weighted.mass q.prob (fun _ => ()) () = 1
    simpa [Weighted.mass] using q.sum_eq_one
  obtain ⟨F,_,κ,j,v⟩ := Seed.support c
  have e (i) : q (j i) = κ.p i := by
    rw [← v]
    simp [mass,j.injective.eq_iff]
  have u (i) : Signed σ r (κ.p i) ∧ Positive σ (κ.p i) := by
    rw [← e]
    exact a _ (by rw [e]; exact κ.pos _)
  obtain ⟨m,g,b⟩ := Sampling.realize h (fun i => (u i).1) (fun i => (u i).2)
  apply row_pad (f := j ∘ g)
  intro d
  by_cases w : d ∈ Set.range j
  · obtain ⟨i,rfl⟩ := w
    simpa only [hit,comp_apply,e,j.injective.eq_iff] using b i
  have z : q d = 0 := (q.nonneg d).eq_or_lt.elim Eq.symm fun l =>
    (w ((κ.mass_pos_iff j d).mp (v.symm ▸ l))).elim
  have t (i : F) : j i ≠ d := fun l => w ⟨i,l⟩
  simp only [hit,comp_apply,t,ite_false,z,sub_self]
  exact below_succ.mp .zero

/-- Once a single input must be tolerated, separate event witnesses
suffice. The sampling rules for different coordinates need not agree. -/
theorem Mixed.row_iff_events (h : Mixed σ) (l : 1 ≤ r) :
    (∃ (m : ℕ) (f : (Fin m → E) → D), IsolatedRow σ q r f) ↔
      ∀ d, ∃ m : ℕ, σ.IsolatedEvent m r (q d) := by
  refine ⟨fun ⟨_,_,b⟩ d => ⟨_,row_event b d⟩,fun a => ?_⟩
  refine (h.row (q := q) (r := r) ?_).exists
  intro d t
  obtain ⟨_,v⟩ := a d
  exact ⟨signed_of_event v,positive_of_event v t (v.algebraic l)⟩

end Rati.Condensation.Law.Marginal.Arithmetic
