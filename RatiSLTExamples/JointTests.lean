/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.JointDecision

/-!
# Exact criticality versus rational speed

Every closed predicate of the representative pair admits an
eventually correct binary report. Rationality of the exponent has no
pointwise consistent test, even if the signal is known to equal one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning BinaryEvidence Filter Set MeasureTheory TopologicalSpace
open scoped Topology

open Classical in
def answer {X : Type*} (F : Set X) (x : X) : ℝ := if x ∈ F then 1 else 0

theorem answer_separable {Θ : Type*} (g : Θ → ℝ) : IsSeparable (range g) :=
  ⟨range ((↑) : ℚ → ℝ), countable_range _, fun x _ => Rat.denseRange_cast x⟩

theorem closed_answer {F : Set (ℝ × ℝ)} (hf : IsClosed F) : LebesgueOneOn (answer F) domain := by
  classical
  obtain ⟨V, hv, he⟩ := hf.isGδ.eq_iInter_nat
  intro U _
  let C (n : ℕ) := (if (1 : ℝ) ∈ U then F else ∅) ∪
    (if (0 : ℝ) ∈ U then (V n)ᶜ else ∅)
  have hc (n : ℕ) : IsClosed (C n) := by
    unfold C
    apply IsClosed.union
    · split <;> first | exact hf | exact isClosed_empty
    split <;> first | exact (hv n).isClosed_compl | exact isClosed_empty
  refine ⟨C, hc, fun w _ => ?_⟩
  by_cases hw : w ∈ F
  · have hh (n : ℕ) : w ∈ V n := mem_iInter.mp (he ▸ hw) n
    by_cases h₁ : (1 : ℝ) ∈ U <;> by_cases h₀ : (0 : ℝ) ∈ U <;>
      simp [answer, C, hw, hh, h₀, h₁]
  have ha : ∃ n, w ∉ V n := by
    rw [he, mem_iInter] at hw
    exact not_forall.mp hw
  by_cases h₁ : (1 : ℝ) ∈ U <;> by_cases h₀ : (0 : ℝ) ∈ U <;>
    simp [answer, C, hw, ha, h₀, h₁]

variable {Θ : Type*} {p : Θ → ℝ × ℝ}

theorem closed_test (hp : ∀ θ, admissiblePair (p θ)) {F : Set (ℝ × ℝ)} (hf : IsClosed F) :
    ∃ D : ∀ n, Code n → Prop, ∀ θ, ∀ᵐ s ∂actions (p θ),
      ∀ᶠ n in atTop, D n (pack n (ProbDist.samplePrefix n s)) ↔ representative (p θ) ∈ F := by
  let g (θ : Θ) := answer F (representative (p θ))
  obtain ⟨D, hd⟩ := factor_through (g := g) hp (fun _ => rfl) (answer_separable g)
    (closed_answer hf)
  refine ⟨fun n m => 1 / 2 < D n m, fun θ => ?_⟩
  filter_upwards [hd θ] with s hs
  by_cases h : representative (p θ) ∈ F
  · have he : g θ = 1 := by simp [g, answer, h]
    rw [he] at hs
    filter_upwards [hs.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with n hn
    exact iff_of_true hn h
  have he : g θ = 0 := by simp [g, answer, h]
  rw [he] at hs
  filter_upwards [hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  exact iff_of_false hn.not_gt h

theorem critical_test (hp : ∀ θ, admissiblePair (p θ)) :
    ∃ D : ∀ n, Code n → Prop, ∀ θ, ∀ᵐ s ∂actions (p θ),
      ∀ᶠ n in atTop, D n (pack n (ProbDist.samplePrefix n s)) ↔
        (p θ).1 ≠ 0 ∧ (p θ).2 = 1 / 2 := by
  obtain ⟨D, hd⟩ := closed_test hp (F := {w | w.2 = 1 / 2})
    (isClosed_eq continuous_snd continuous_const)
  refine ⟨D, fun θ => ?_⟩
  filter_upwards [hd θ] with s hs
  filter_upwards [hs] with n hn
  rw [hn, representative]
  split_ifs with he
  · norm_num
    exact fun hx ht => he.elim (fun hg => hx hg) (fun hg => hg.ne ht.symm)
  exact ⟨fun ht => ⟨fun hx => he (Or.inl hx), ht⟩, And.right⟩

/-- Even on the one-dimensional slice with known signal 1,
dense countable sets cannot be tested at every speed. -/
theorem no_dense_countable {a b : ℝ} (hab : a < b) {S : Set ℝ} (hs : S.Countable)
    (hd : Dense S) :
    ¬ pointwise (fun c : Icc a b => (1, c.val)) (fun c => answer S c.val) := by
  rintro ⟨E, hE⟩
  let K (n : ℕ) (t : ℝ) := experiment n (1,t)
  have hc (n : ℕ) (y : Row n) : Continuous (fun t => K n t y) :=
    (continuous_experiment n y).comp (continuous_const.prodMk continuous_id)
  have he : ∀ t ∈ Icc a b, ConcentratesAt (fun n => K n t) E (answer S t) :=
    fun t ht => hE ⟨t, ht⟩
  have ht := ConcentratesAt.lebesgueOneOn (K := K) (g := answer S) he hc
  obtain ⟨C, hC, h⟩ := ht (Iio (1 / 2)) isOpen_Iio
  have hx (n : ℕ) : Dense (Icc a b ∩ C n)ᶜ := by
    refine hd.mono fun t hs ht => ?_
    have hu := (h t ht.1).mpr ⟨n, ht.2⟩
    norm_num [answer, hs] at hu
  have : Countable S := hs
  let U : ℕ ⊕ S → Set ℝ := Sum.elim (fun i => (Icc a b ∩ C i)ᶜ) (fun t => {t.val}ᶜ)
  have ho (i : ℕ ⊕ S) : IsOpen (U i) := by
    cases i with
    | inl n => exact (isClosed_Icc.inter (hC n)).isOpen_compl
    | inr t => exact isClosed_singleton.isOpen_compl
  have hu (i : ℕ ⊕ S) : Dense (U i) := by
    cases i with
    | inl n => exact hx n
    | inr t => exact dense_compl_singleton t.val
  obtain ⟨z, hz, hz'⟩ := (dense_iInter_of_isOpen ho hu).exists_between hab
  have hm : z ∉ S := fun h' => mem_iInter.mp hz (Sum.inr ⟨z, h'⟩) rfl
  have hv := Ioo_subset_Icc_self hz'
  obtain ⟨i, hi⟩ := (h z hv).mp (by norm_num [answer, hm])
  exact mem_iInter.mp hz (Sum.inl i) ⟨hv, hi⟩

theorem rational_impossible :
    ¬ pointwise (fun c : Icc (0 : ℝ) (1 / 2) => (1, c.val))
        (fun c => answer (range ((↑) : ℚ → ℝ)) c.val) :=
  no_dense_countable (by norm_num) (countable_range _) Rat.denseRange_cast

end Rati.SLT.DiscountProbe.Ages.SpeedBand
