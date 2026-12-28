/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.DenseLabels
import Rati.Learning.BaireLabels

/-!
# When even eventual half success is impossible

At a common support a positive probability of one answer
prevents two other answers having probability at least a half
simultaneously. A Baire argument makes one of these two bounds
hold throughout an open set from a fixed time onward.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E] {N : ℕ} {K : Channel Θ E ℝ} {f : Θ → A}

theorem Rule.positive_transfer (C : Rule (Fin N → E) A) {p q : ProbDist E ℝ}
    (h : SameSupport p q) {a : A} (ha : 0 < C.response q.prob a) :
    0 < C.response p.prob a := by
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ e, t * q e ≤ p e := by
    apply eventually_all.mpr
    intro e
    by_cases he : p e = 0
    · exact Eventually.of_forall fun _ => by rw [(h e).mp he,mul_zero,he]
    have hu : IsOpen {t : ℝ | t * q e < p e} :=
      isOpen_lt (continuous_id.mul continuous_const) continuous_const
    have hz : (0 : ℝ) ∈ {t | t * q e < p e} := by
      simpa using lt_of_le_of_ne' (p.nonneg e) he
    exact (hu.eventually_mem hz).mono fun _ ht => le_of_lt ht
  obtain ⟨t,ht,hpos⟩ := ((hn.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  exact (mul_pos (pow_pos (show 0 < t from hpos) _) ha).trans_le
    (C.response_compare a (le_of_lt hpos) ht)

theorem Rule.no_three (C : Rule (Fin N → E) A) (p : ProbDist E ℝ) {a b c : A}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 1 / 2 ≤ C.response p.prob a) (hb : 1 / 2 ≤ C.response p.prob b)
    (hc : 0 < C.response p.prob c) : False := by
  classical
  have h := C.response_total p {a,b,c}
  simp [hab,hac,hbc] at h
  linarith only [ha,hb,hc,h]

def EventuallyHalf (K : Channel Θ E ℝ) (f : Θ → A) (D : Procedure E A) : Prop :=
  ∀ θ, ∀ᶠ n in atTop, 1 / 2 ≤ (D n).response (K θ).prob (f θ)

variable {D : Procedure E A}

theorem EventuallyHalf.countable (h : EventuallyHalf K f D) : (range f).Countable := by
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  refine Set.Countable.mono ?_ (countable_iUnion fun n => ((D n).finite_responses hp).countable)
  rintro _ ⟨θ,rfl⟩
  obtain ⟨n,hn⟩ := (h θ).exists
  exact mem_iUnion.mpr ⟨n,K θ,hn⟩

/-- An open set on which one fixed answer always receives half
the probability, starting at the same sample size throughout. -/
theorem EventuallyHalf.region {Z : Type*} [TopologicalSpace Z] [BaireSpace Z]
    (h : EventuallyHalf K f D) {I : Set Z} (ho : IsOpen I) (hi : I.Nonempty)
    {v : Z → E → ℝ} (hv : Continuous v)
    (hf : ∀ z ∈ I, ∃ θ, (K θ).prob = v z) :
    ∃ a ∈ range f, ∃ W : Set Z, IsOpen W ∧ W.Nonempty ∧ W ⊆ I ∧
      ∃ j, ∀ z ∈ W, ∀ n ≥ j, 1 / 2 ≤ (D n).response (v z) a := by
  let : Countable (range f) := h.countable.to_subtype
  let F (u : range f × ℕ) :=
    ⋂ n ≥ u.2, {z : Z | 1 / 2 ≤ (D n).response (v z) u.1}
  have hc (u) : IsClosed (F u) :=
    isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_le continuous_const (((D n).response_continuous _).comp hv)
  have cover (z : Z) (hz : z ∈ I) : ∃ u, z ∈ F u := by
    obtain ⟨θ,he⟩ := hf z hz
    obtain ⟨j,hj⟩ := eventually_atTop.mp (h θ)
    rw [he] at hj
    exact ⟨(⟨f θ,mem_range_self θ⟩,j),mem_iInter₂.mpr hj⟩
  obtain ⟨⟨a,j⟩,W,hw,hn,hs,hc'⟩ := open_part_of_closed_cover hc ho hi cover
  exact ⟨a,a.property,W,hw,hn,hs,j,fun _ hz => mem_iInter₂.mp (hc' hz)⟩

end Rati.Learning.Classification
