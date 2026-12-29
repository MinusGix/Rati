/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.ValueRecord
import RatiSLT.FollowupAnswers
import RatiSLT.FixedHellinger

/-!
# When a follow-up carries only finite evidence

Under every hypothesis the observed law is equivalent to independent
fair actions, regardless of the finite introductory stage. The full
group of states persists. One constant suffices for all reliable
choices.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open Channel JointOverlap
open scoped Topology

variable {Θ : Type} [Fintype Θ] {k : ℕ} {J : ProbePlan}
  (F : Θ → ProbePlan) (d : Row k → Θ → ℝ)
  (b : J.Bounded) (g : ∀ s, ¬ J.Growing coord s)

include b g

theorem followup_all (H V : ProbePlan) (u v : Row k → ℝ) (s : Stream) :
    s ∈ (H.followup J u).overlapSet 1 (V.followup J v) 1 :=
  (followup_overlap _ _ _ _ _ _).mpr ((stationary_overlap_iff b).mpr (Or.inr (g s)))

theorem followup_fair (H : ProbePlan) (u : Row k → ℝ) (P : Stream → Prop) :
    (∀ᵐ s ∂(H.followup J u).actionLaw 1, P s) ↔ ∀ᵐ s ∂streamLaw 0, P s := by
  let V := fixed (fun _ => 0)
  let v := fun _ : Row k => (0 : ℝ)
  have e : V.followup J v = V := by
    unfold V followup v fixed
    congr 1
    funext n a
    split <;> simp
  have a : (V.followup J v).actionLaw 1 = streamLaw 0 := by
    rw [e]
    exact fixed_one _
  rw [← a]
  constructor
  · intro h
    filter_upwards [transfer_overlap h _ _] with s hs
    exact hs (followup_all b g V H v u s)
  intro h
  filter_upwards [transfer_overlap h _ _] with s hs
  exact hs (followup_all b g H V u v s)

variable [Nonempty Θ]

theorem followup_persists :
    Persists (followupRecords F J d) Finset.univ := by
  have p (i : Θ) : 0 < ProbDist.uniform (R := ℝ) i := by rw [ProbDist.uniform_apply]; positivity
  apply (persists_iff_joint _ _ p Finset.univ_nonempty).mpr
  let i := Classical.arbitrary Θ
  refine ⟨i, ?_⟩
  have a (s : Stream) (j : Θ) (_ : j ∈ (Finset.univ : Finset Θ)) :
      j ∈ survives ProbDist.uniform (followupFamily F J d) (fun _ => 1) i s :=
    ⟨p j, followup_all b g _ _ _ _ s⟩
  rw [show {s | ∀ j ∈ Finset.univ, j ∈ survives ProbDist.uniform
    (followupFamily F J d) (fun _ => 1) i s} = univ from eq_univ_of_forall a,
    measure_univ]
  exact zero_lt_one

omit [Fintype Θ] in
theorem followup_constant [Finite Θ] {A : Type} {ok : Θ → A → Prop} :
    Works ok (followupRecords F J d) ↔ ∃ a, ∀ i, ok i a := by
  let _ := Fintype.ofFinite Θ
  rw [criterion]
  constructor
  · intro h
    obtain ⟨a, e⟩ := h _ (followup_persists F d b g)
    exact ⟨a, fun i => e i (Finset.mem_univ i)⟩
  rintro ⟨a, e⟩ _ _
  exact ⟨a, fun i _ => e i⟩

omit [Fintype Θ] in
theorem followup_one [Finite Θ] :
    Retains (followupRecords F J d) (fun n => Channel.ofDet (fun _ : Row n => ())) := by
  intro A ok h
  obtain ⟨a, l⟩ := (followup_constant F d b g).mp h
  exact criterion.mpr fun _ _ => ⟨a, fun i _ => l i⟩

end Rati.SLT.DiscountProbe.ProbePlan
