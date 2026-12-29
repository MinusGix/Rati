/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Survey

/-!
# A tradeoff between the number of questions and the number of answers

At fixed precision either one question about a prefix or finitely many
binary questions suffice. The two resources may alternate arbitrarily
often. Only the number of available answer probabilities has to grow.
-/

noncomputable section
namespace Rati.Learning.Panel.Survey
open Filter Set Classification
open scoped Topology

/-- The number of free probabilities of answers across the question list. -/
def dimension (Q A : Type*) [Fintype Q] [Fintype A] :=
  Fintype.card Q * (Fintype.card A - 1)

variable {Θ D : Type*} {E : ℕ → Type*} [∀ n, Fintype (E n)] [∀ n, DecidableEq (E n)]
    {Q A : ℕ → Type*}
    {P : Design Θ E} {F : Θ → D} {n N : ℕ → ℕ} [PseudoMetricSpace D]

def Possible (P : Design Θ E) (F : Θ → D) (n N : ℕ → ℕ) (Q A : ℕ → Type*) :=
  ∃ s : ∀ i, Survey (E (n i)) D (Q i) (A i) (N i), Consistent P F (fun i => (s i).result)

def Achievable (P : Design Θ E) (F : Θ → D) (n N : ℕ → ℕ) (Q A : ℕ → Type*) :=
  ∃ s : ∀ i, Survey (E (n i)) D (Q i) (A i) (N i), Uniform P F (fun i => (s i).result)

theorem possible (h : Achievable P F n N Q A) : Possible P F n N Q A := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, hs.consistent⟩

variable [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]

omit [PseudoMetricSpace D] in
theorem send_prefix {Q A : Type*} [Nonempty Q] [Fintype A] (hc : Regular P)
    (F : Θ → D) {k l m : ℕ} (hk : k ≤ l) (hm : 0 < m)
    (ha : Fintype.card (E k) ≤ Fintype.card A) :
    ∃ s : Survey (E l) D Q A m, ∀ w, s.result w = hc.report F k w := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ha
  have he := P.nonempty k
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨s, hs⟩ := one_question (Q := Q) (N := m) (e ∘ P.take hk)
    (fun a => F (hc.fit k (ProbDist.empirical (Function.invFun e ∘ a))))
  refine ⟨s, fun w => ?_⟩
  rw [hs, Regular.report, dite_eq_left (And.intro hk hm.ne')]
  simp only [Function.comp_def, Function.leftInverse_invFun e.injective _]

variable [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (Q i)] [∀ i, Nonempty (A i)]

/-- For arbitrary finite nonempty alphabets, a growing supply of
answer probabilities suffices for every identifiable continuous target. -/
theorem uniform (h : IdentifiedAlong P F n) (hc : Regular P) (hf : Continuous F)
    (hN : Tendsto N atTop atTop)
    (hu : Tendsto (fun i => dimension (Q i) (A i)) atTop atTop) :
    Achievable P F n N Q A := by
  let _ : Nonempty D := ⟨F (Classical.arbitrary Θ)⟩
  apply uniform_select (J := fun i => Survey (E (n i)) D (Q i) (A i) (N i))
    (fun _ s => s.result)
  intro ε hε
  obtain ⟨k, hk, t, ht, hb⟩ := h.exponential hc hf hε
  have ht' := (errorBound_tendsto (E k) ht.1).comp hN
  obtain ⟨l, hl, r, hr, e⟩ := OneBit.exponential h hc hf hε
  obtain ⟨L, hL, b⟩ := ((eventually_gt_atTop 0).and
    ((errorBound_tendsto (E l) hr.1).eventually (gt_mem_nhds hε))).exists
  let B := OneBit.cost E l L
  filter_upwards [hk, hl, hN.eventually (eventually_gt_atTop 0),
    ht'.eventually (gt_mem_nhds hε), hN.eventually (eventually_ge_atTop B),
    hu.eventually (eventually_gt_atTop (B * Fintype.card (E k)))]
    with i hi hj hn hw hB hu'
  by_cases ha : Fintype.card (E k) ≤ Fintype.card (A i)
  · obtain ⟨s, hs⟩ := send_prefix (Q := Q i) hc F hi hn ha
    refine ⟨s, fun x => ?_⟩
    simp_rw [hs]
    exact (hb _ hi _ hn x).trans hw.le
  change B * Fintype.card (E k) < Fintype.card (Q i) * (Fintype.card (A i) - 1) at hu'
  have hq : B ≤ Fintype.card (Q i) := by
    by_contra! u
    exact hu'.not_ge (Nat.mul_le_mul u.le (by omega))
  have ha' : 2 ≤ Fintype.card (A i) := by
    by_contra! u
    rw [show Fintype.card (A i) - 1 = 0 by omega, mul_zero] at hu'
    omega
  obtain ⟨s, hs⟩ := many_questions hq ha' (Fin.castLEEmb hB)
    (fun j => OneBit.answer P (n := n i) j.val) (OneBit.fit hc F (le_refl (OneBit.cost E l L)))
  refine ⟨s, fun x => ?_⟩
  simp_rw [hs]
  have g := e _ hj L B hL le_rfl x
  rw [ProbDist.iid_select_chance _ (Fin.castLEEmb hB)] at g
  exact g.trans b.le

end Rati.Learning.Panel.Survey
