/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.HalfSuccess
import Rati.Learning.ContinuousStatistic

/-!
# The unattainable half

If every label is dense and the parameter ranges over a Baire
domain with a continuous statistic, eventual half success
is possible precisely for menus of at most two labels. The time
may depend arbitrarily on the law.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A Z : Type*} [Fintype E] [TopologicalSpace Z]
  {K : Channel Θ E ℝ} {t : Θ → Z} {g : Z → A}

/-- For one answer the half-success bound must persist along
examples of every other answer, on the chosen support. -/
theorem Statistic.half_piece (T : Statistic K t) (θ : Θ)
    (hb : BaireSpace (range t)) (hd : DenseLabels K (g ∘ t))
    {D : Procedure E A} (h : EventuallyHalf K (g ∘ t) D) :
    ∃ a, ∀ u, ∃ b, g (t b) = g (t u) ∧ SameSupport (K θ) (K b) ∧
      ∀ᶠ n in atTop, 1 / 2 ≤ (D n).response (K b).prob a := by
  have realize (z : range t) (_ : z ∈ univ) : ∃ u, (K u).prob = T.family θ z := by
    obtain ⟨u,_,he,_⟩ := T.realize θ z z.property
    exact ⟨u,he⟩
  obtain ⟨a,_,W,hw,⟨z,hz⟩,_,j,hj⟩ :=
    h.region isOpen_univ ⟨rangeFactorization t θ,mem_univ _⟩
      ((T.continuous_family θ).comp continuous_subtype_val) realize
  obtain ⟨U,hu,rfl⟩ := isOpen_induced_iff.mp hw
  refine ⟨a,fun u => ?_⟩
  obtain ⟨v,hh,_,_⟩ := T.realize θ z z.property
  have hin : (K v).prob ∈ T.read ⁻¹' U := by
    rw [mem_preimage,T.recover,hh]
    exact hz
  obtain ⟨_,hp,l,hl,rfl⟩ := mem_closure_iff.mp (hd v _ (mem_range_self u))
    _ (hu.preimage T.continuous_read) hin
  rw [mem_preimage,T.recover] at hp
  obtain ⟨b,he,he',hs⟩ := T.realize θ (t l) (mem_range_self l)
  refine ⟨b,(congrArg g he).trans hl,hs,?_⟩
  rw [he']
  exact eventually_atTop.mpr ⟨j,hj (rangeFactorization t l) hp⟩

theorem Statistic.beats_iff_constant (T : Statistic K t) (θ : Θ)
    (hb : BaireSpace (range t)) (hd : DenseLabels K (g ∘ t)) :
    Beats K (g ∘ t) 1 ↔ ∀ u, g (t u) = g (t θ) := by
  classical
  constructor
  · rintro ⟨D,h⟩
    simp only [Nat.cast_one,one_add_one_eq_two,comp_apply] at h
    have hf : EventuallyHalf K (g ∘ t) D := fun u => (h u).mono fun _ hn => hn.le
    obtain ⟨a,ha⟩ := T.half_piece θ hb hd hf
    have eq (u : Θ) : g (t u) = a := by
      obtain ⟨b,he,_,hs⟩ := ha u
      rw [← he]
      by_contra hn
      obtain ⟨n,hl,hu⟩ := ((h b).and hs).exists
      linarith only [hl,hu,(D n).response_pair (K b) hn]
    exact fun u => (eq u).trans (eq θ).symm
  intro he
  rw [← learnable_iff_beats]
  refine ⟨fun _ => Rule.pure (fun _ => g (t θ)),fun u => ?_⟩
  simp only [comp_apply,he u,Rule.response_eq,Rule.pure,ite_true,ProbDist.expect_const]
  exact tendsto_const_nhds

theorem Statistic.half_iff (T : Statistic K t) (θ : Θ)
    (hB : BaireSpace (range t)) (hd : DenseLabels K (g ∘ t)) :
    (∃ D, EventuallyHalf K (g ∘ t) D) ↔ ∃ a b, ∀ u, g (t u) = a ∨ g (t u) = b := by
  classical
  constructor
  · rintro ⟨D,h⟩
    obtain ⟨a,ha⟩ := T.half_piece θ hB hd h
    refine ⟨a,?_⟩
    by_cases hb : ∀ u, g (t u) = a
    · exact ⟨a,fun u => .inl (hb u)⟩
    push Not at hb
    obtain ⟨u,hu⟩ := hb
    refine ⟨g (t u),fun w => ?_⟩
    by_contra! bad
    obtain ⟨b,hb,hb',he⟩ := ha u
    obtain ⟨c,hc,_,hc'⟩ := T.realize θ (t w) (mem_range_self w)
    obtain ⟨n,⟨hna,hnb⟩,hnc⟩ := ((he.and (h b)).and (h c)).exists
    simp only [comp_apply,hb,hc] at hnb hnc
    have sup : SameSupport (K b) (K c) :=
      fun e => (hb' e).symm.trans (hc' e)
    exact (D n).no_three (K b) hu.symm bad.1.symm bad.2.symm hna hnb
      ((D n).positive_transfer sup ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hnc))
  rintro ⟨a,b,h⟩
  have hm (u : Θ) : (g ∘ t) u ∈ ({a,b} : Finset A) := by simpa using h u
  refine ⟨fun _ => Rule.guess (fun _ => {a,b}),fun u => Eventually.of_forall fun n =>
    le_trans ?_ (uniform_guess K hm n u)⟩
  by_cases he : a = b
  · subst b
    norm_num
  norm_num [he]

end Rati.Learning.Classification
