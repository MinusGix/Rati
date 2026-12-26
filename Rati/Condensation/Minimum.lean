/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CompactScores

/-!
# The best finite condensation error is attained

Any continuous loss nondecreasing in every block score has a
minimizer of bounded support. In particular the maximum additive
excess has a minimum. Approaching zero on all blocks forces an
exact perfect model.
-/

noncomputable section
namespace Rati.Condensation
open Set

variable {I E D : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype D]
  {X : I → Type} {Y : Finset I → Type}
  (obs : (i : I) → E → X i) (μ : Law E)

/-- Score vectors for arbitrary finite extensions, with arbitrary
private and shared labels, subject only to exact decoding. -/
def Law.attainableScores : Set (Finset I → ℝ) :=
  {v | ∃ (D : Type) (_ : Fintype D) (ν : Law D) (π : D → E)
      (Y : Finset I → Type) (a : (B : Finset I) → D → Y B),
    ν.Push μ π ∧ Decodes (fun i => obs i ∘ π) a ∧ ν.score a = v}

theorem Law.boundedScores_subset (m : ℕ) : μ.boundedScores obs m ⊆ μ.attainableScores obs := by
  rintro _ ⟨D,inst,ν,π,Y,a,_,push,d,h⟩
  exact ⟨D,inst,ν,π,Y,a,push,d,h⟩

theorem Law.attainable_lower {v} (h : v ∈ μ.attainableScores obs) : μ.joint obs ≤ v := by
  obtain ⟨D,inst,ν,π,Y,a,push,d,rfl⟩ := h
  intro A
  exact (push.joint obs A).symm.trans_le (d.lower ν A)

/-- Every attainable vector has a coordinatewise better or equal vector
among the bounded models. -/
theorem Law.dominated {v} (h : v ∈ μ.attainableScores obs) :
    ∃ u ∈ μ.boundedScores obs (supportBound E I), u ≤ v := by
  obtain ⟨D,inst,ν,π,Y,a,push,d,rfl⟩ := h
  obtain ⟨F,inst',ρ,e,card,law,dec,le⟩ := d.compress push
  exact ⟨_,⟨F,inst',ρ,π ∘ e,_,fun B => a B ∘ e,card,law,dec,rfl⟩,le⟩

/-- Any continuous increasing function of the scores has a minimum
over all finite extensions. A single support bound works for all
these objectives, including the maximum additive excess. -/
theorem Law.minimizer (f : (Finset I → ℝ) → ℝ) (cont : Continuous f) (mono : Monotone f) :
    ∃ v ∈ μ.boundedScores obs (supportBound E I),
      IsLeast (f '' μ.attainableScores obs) (f v) := by
  have ne := μ.boundedScores_nonempty obs (supportBound E I) (Nat.le_add_right _ _)
  obtain ⟨v,h,min⟩ := (μ.compact_boundedScores obs _).exists_isMinOn ne cont.continuousOn
  refine ⟨v,h,⟨v,μ.boundedScores_subset obs _ h,rfl⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨u,hu,le⟩ := μ.dominated obs hw
  exact (min hu).trans (mono le)

variable (b : Finset I → ℝ)

/-- The maximum amount by which a score vector exceeds prescribed
budgets. This number can be negative if there is slack on every block. -/
def overrun (v : Finset I → ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty fun A => v A - b A

section
omit [DecidableEq I]

theorem overrun_le_iff {v : Finset I → ℝ} {t : ℝ} :
    overrun b v ≤ t ↔ ∀ A, v A ≤ b A + t := by
  simp only [overrun,Finset.sup'_le_iff,Finset.mem_univ,forall_true_left,sub_le_iff_le_add']

theorem continuous_overrun : Continuous (overrun b) :=
  Continuous.finset_sup'_apply (f := fun A (v : Finset I → ℝ) => v A - b A)
    Finset.univ_nonempty fun A _ => (continuous_apply A).sub continuous_const

theorem monotone_overrun : Monotone (overrun b) := by
  intro u v le
  exact (overrun_le_iff b).mpr fun A => (le A).trans ((overrun_le_iff b).mp le_rfl A)

end

/-- Minimum uniform adjustment needed for the given budgets. -/
def Law.minOverrun := sInf (overrun b '' μ.attainableScores obs)

theorem Law.minOverrun_attained :
    ∃ v ∈ μ.boundedScores obs (supportBound E I),
      overrun b v = μ.minOverrun obs b := by
  obtain ⟨v,h,k⟩ := μ.minimizer obs _ (continuous_overrun b) (monotone_overrun b)
  exact ⟨v,h,k.csInf_eq.symm⟩

theorem Law.minOverrun_le {v} (h : v ∈ μ.attainableScores obs) :
    μ.minOverrun obs b ≤ overrun b v := by
  obtain ⟨u,_,k⟩ := μ.minimizer obs _ (continuous_overrun b) (monotone_overrun b)
  rw [minOverrun,k.csInf_eq]
  exact k.2 ⟨v,h,rfl⟩

/-- Even a limiting budget is met by a single bounded model.
The approximating models may have different supports and alphabets. -/
theorem Law.closed_budgets
    (approach : ∀ ε : ℝ, 0 < ε → ∃ v ∈ μ.attainableScores obs, ∀ A, v A ≤ b A + ε) :
    ∃ v ∈ μ.boundedScores obs (supportBound E I), v ≤ b := by
  obtain ⟨v,h,eq⟩ := μ.minOverrun_attained obs b
  have le : overrun b v ≤ 0 := by
    rw [eq]
    by_contra! pos
    obtain ⟨u,m,k⟩ := approach _ (half_pos pos)
    exact (half_lt_self pos).not_ge ((μ.minOverrun_le obs b m).trans ((overrun_le_iff b).mpr k))
  exact ⟨v,h,fun A => by simpa using (overrun_le_iff b).mp le A⟩

/-- The best uniform additive error over all finite extensions.
Every block counts, including the empty one whose error is zero. -/
def Law.bestExcess := μ.minOverrun obs (μ.joint obs)

theorem Law.bestExcess_attained :
    ∃ (F : Type) (_ : Fintype F) (ρ : Law F) (π : F → E)
      (Y : Finset I → Type) (a : (B : Finset I) → F → Y B),
      Fintype.card F ≤ supportBound E I ∧ ρ.Push μ π ∧
      Decodes (fun i => obs i ∘ π) a ∧
      overrun (μ.joint obs) (ρ.score a) = μ.bestExcess obs := by
  obtain ⟨v,⟨F,inst,ρ,π,Y,a,c,p,d,rfl⟩,h⟩ := μ.minOverrun_attained obs (μ.joint obs)
  exact ⟨F,inst,ρ,π,Y,a,c,p,d,h⟩

theorem Law.bestExcess_nonneg : 0 ≤ μ.bestExcess obs := by
  obtain ⟨v,h,e⟩ := μ.minOverrun_attained obs (μ.joint obs)
  have l := μ.attainable_lower obs (μ.boundedScores_subset obs _ h) ∅
  have u := (overrun_le_iff (μ.joint obs)).mp e.le ∅
  unfold bestExcess
  linarith only [l,u]

variable {obs μ} {ν : Law D} {π : D → E} {a : (B : Finset I) → D → Y B}

theorem Decodes.bestExcess_le (d : Decodes (fun i => obs i ∘ π) a) (push : ν.Push μ π) :
    μ.bestExcess obs ≤ overrun (μ.joint obs) (ν.score a) :=
  μ.minOverrun_le obs _ ⟨D,inferInstance,ν,π,Y,a,push,d,rfl⟩

variable (obs μ)

/-- The exact threshold for simultaneous approximation, with no
cardinality assumptions on the competing models. -/
theorem Law.bestExcess_le_iff {t : ℝ} :
    μ.bestExcess obs ≤ t ↔
      ∃ v ∈ μ.attainableScores obs, ∀ A, v A ≤ μ.joint obs A + t := by
  constructor
  · intro h
    obtain ⟨v,mem,eq⟩ := μ.minOverrun_attained obs (μ.joint obs)
    exact ⟨v,μ.boundedScores_subset obs _ mem,(overrun_le_iff _).mp (eq.trans_le h)⟩
  rintro ⟨v,mem,h⟩
  exact (μ.minOverrun_le obs _ mem).trans ((overrun_le_iff _).mpr h)

theorem Law.bestExcess_eq_zero_iff : μ.bestExcess obs = 0 ↔ HasPerfect obs μ := by
  rw [le_antisymm_iff,and_iff_left (μ.bestExcess_nonneg obs),μ.bestExcess_le_iff]
  constructor
  · rintro ⟨_,⟨F,inst,ρ,π,Y,a,push,d,rfl⟩,le⟩
    refine ⟨F,inst,ρ,π,Y,a,push,d,fun A => le_antisymm ?_ (d.lower ρ A)⟩
    rw [push.joint]
    simpa using le A
  rintro ⟨F,inst,ρ,π,Y,a,push,h⟩
  exact ⟨_,⟨F,inst,ρ,π,Y,a,push,h.decode,rfl⟩,
    fun A => by rw [h.tight,push.joint,add_zero]⟩

/-- If the canonical test fails there is a single positive error
floor for every decodable system on every finite extension. -/
theorem Law.gap_iff :
    0 < μ.bestExcess obs ↔ μ.joint obs Finset.univ < μ.score (part obs) Finset.univ := by
  rw [(μ.bestExcess_nonneg obs).lt_iff_ne,((canonical_decodes obs).lower μ Finset.univ).lt_iff_ne,
    ne_comm (a := (0 : ℝ)),ne_comm (a := μ.joint obs Finset.univ)]
  exact not_congr ((μ.bestExcess_eq_zero_iff obs).trans exists_iff_score)

/-- Some block incurs at least the optimal error. By the canonical test
this is a strictly positive uniform lower bound if perfection fails. -/
theorem Decodes.some_excess {obs : (i : I) → E → X i} {μ : Law E}
    (d : Decodes (fun i => obs i ∘ π) a) (push : ν.Push μ π) :
    ∃ A, μ.joint obs A + μ.bestExcess obs ≤ ν.score a A := by
  obtain ⟨A,_,eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun B => ν.score a B - μ.joint obs B)
  exact ⟨A,le_sub_iff_add_le'.mp ((d.bestExcess_le push).trans_eq eq)⟩

/-- A perfect finite model exists precisely when arbitrarily good
simultaneous approximations by finite models exist. -/
theorem Law.approximable_iff :
    (∀ ε : ℝ, 0 < ε → ∃ v ∈ μ.attainableScores obs, ∀ A, v A ≤ μ.joint obs A + ε) ↔
      HasPerfect obs μ := by
  rw [← μ.bestExcess_eq_zero_iff]
  constructor
  · intro h
    by_contra ne
    have pos := (μ.bestExcess_nonneg obs).lt_of_ne (Ne.symm ne)
    exact (half_lt_self pos).not_ge ((μ.bestExcess_le_iff obs).mpr (h _ (half_pos pos)))
  intro eq ε pos
  exact (μ.bestExcess_le_iff obs).mp (eq.trans_le pos.le)

end Rati.Condensation
