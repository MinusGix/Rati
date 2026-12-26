/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SupportBound

/-!
# Continuous scores on closed sets of weights

Allow positions of weight zero when taking limits. Entropies are
continuous even if an entire label vanishes. Only positive positions
are used when turning a vector of weights back into an extension.
-/

noncomputable section
namespace Rati.Condensation
open Set

namespace Weighted

variable {D E F X : Type} [Fintype D] [Fintype E] [Fintype F]

open Classical in
/-- Mass under a vector of weights, allowing zeros. -/
def mass (w : D → ℝ) (a : D → X) (x : X) := ∑ i, if a i = x then w i else 0

open Classical in
/-- Sum over labels so that a vanishing weight creates no singularity. -/
def entropy (w : D → ℝ) (a : D → X) :=
  ∑ x ∈ Finset.univ.image a, Real.negMulLog (mass w a x)

theorem continuous_mass (a : D → X) (x : X) : Continuous (fun w => mass w a x) := by
  unfold mass
  apply continuous_finsetSum
  intro i _
  split <;> fun_prop

theorem continuous_entropy (a : D → X) : Continuous (fun w => entropy w a) := by
  unfold entropy
  exact continuous_finsetSum _ fun x _ => Real.continuous_negMulLog.comp (continuous_mass a x)

variable {ρ : Law F} {e : F → D} {w : D → ℝ}

theorem mass_eq (h : ∀ i, ρ.mass e i = w i) (a : D → X) (x : X) :
    mass w a x = ρ.mass (a ∘ e) x := by
  classical
  have k := ρ.group_on e Finset.univ (fun _ => Finset.mem_univ _)
    (fun i => if a i = x then 1 else 0)
  simp_rw [h] at k
  simpa only [mass,Law.mass,Function.comp_apply,mul_ite,mul_one,mul_zero] using k

theorem entropy_eq (h : ∀ i, ρ.mass e i = w i) (a : D → X) :
    entropy w a = ρ.H (a ∘ e) := by
  classical
  unfold entropy Law.H
  simp_rw [mass_eq h]
  rw [← ρ.group_on (a ∘ e) (Finset.univ.image a)
    (fun i => Finset.mem_image_of_mem a (Finset.mem_univ (e i)))
    (fun x => -Real.log (ρ.mass (a ∘ e) x))]
  simp [Real.negMulLog]

/-- The closed set of weights over the prescribed base law. -/
def allowed (μ : Law E) (π : D → E) : Set (D → ℝ) :=
  Icc 0 1 ∩ ⋂ i, {w | mass w π i = μ.p i}

theorem compact (μ : Law E) (π : D → E) : IsCompact (allowed μ π) :=
  isCompact_Icc.inter_right (isClosed_iInter fun i =>
    isClosed_eq (continuous_mass π i) continuous_const)

variable {μ : Law E} {π : D → E}

theorem pad (h : ρ.Push μ (π ∘ e)) : ρ.mass e ∈ allowed μ π := by
  refine ⟨⟨ρ.mass_nonneg e,?_⟩,mem_iInter.mpr fun i =>
    (mass_eq (ρ := ρ) (e := e) (fun _ => rfl) π i).trans (h i)⟩
  intro i
  change ρ.mass e i ≤ 1
  rw [← ρ.p.sum_eq_one]
  exact Finset.sum_le_sum fun j _ => by split <;> simp [ρ.p.nonneg]

/-- Discard zero positions to recover an actual positive support.
This also recovers the prescribed law, including at a boundary point. -/
theorem restrict (h : w ∈ allowed μ π) :
    ∃ (F : Type) (_ : Fintype F) (ρ : Law F) (e : F → D),
      Fintype.card F ≤ Fintype.card D ∧ ρ.Push μ (π ∘ e) ∧ ∀ i, ρ.mass e i = w i := by
  classical
  have base (i : E) : mass w π i = μ.p i := mem_iInter.mp h.2 i
  have total : ∑ i, w i = 1 := by
    rw [← μ.p.sum_eq_one]
    simp_rw [← base]
    unfold mass
    rw [Finset.sum_comm]
    simp
  let F := {i // 0 < w i}
  let e : F → D := Subtype.val
  have sum (g : D → ℝ) (zero : ∀ i, w i = 0 → g i = 0) :
      ∑ j : F, g (e j) = ∑ i, g i := by
    change (∑ j : {i // 0 < w i}, g j.val) = _
    rw [← Finset.sum_subtype (Finset.univ.filter (fun i => 0 < w i)) (fun i => by simp) g,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rcases (show 0 ≤ w i from h.1.1 i).eq_or_lt with k|k
    · simp [← k,zero i k.symm]
    simp [k]
  let ρ : Law F := {
    p := {
      prob := w ∘ e
      nonneg := fun j => j.property.le
      sum_eq_one := (sum w fun _ hz => hz).trans total }
    pos := fun j => j.property }
  have same (i : D) : ρ.mass e i = w i := by
    have k := sum (fun j => if j = i then w j else 0) (fun j hj => by simp [hj])
    simpa [ρ,Law.mass] using k
  exact ⟨F,inferInstance,ρ,e,Fintype.card_le_of_injective e Subtype.val_injective,
    fun i => (mass_eq same π i).symm.trans (base i),same⟩

variable {I : Type} [Fintype I] [DecidableEq I] {Y : Finset I → Type}

/-- All conditioned scores of a fixed family of labels. -/
def scores (a : (B : Finset I) → D → Y B) (w : D → ℝ) (A : Finset I) :=
  ∑ B ∈ touch A, (entropy w (block a (cone B)) - entropy w (block a ((cone B).erase B)))

theorem continuous_scores (a : (B : Finset I) → D → Y B) : Continuous (scores a) := by
  refine continuous_pi fun A => ?_
  unfold scores
  exact continuous_finsetSum _ fun B _ =>
    (continuous_entropy (block a (cone B))).sub (continuous_entropy (block a ((cone B).erase B)))

theorem scores_eq (h : ∀ i, ρ.mass e i = w i) (a : (B : Finset I) → D → Y B) :
    scores a w = ρ.score (fun B => a B ∘ e) := by
  funext A
  exact Finset.sum_congr rfl fun B _ =>
    congrArg₂ (· - ·) (entropy_eq h (block a (cone B)))
      (entropy_eq h (block a ((cone B).erase B)))

end Weighted

end Rati.Condensation
