/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RegionPilot

/-!
# A sharp simulation test for all binary targets

For a jointly affine family every finite lower limiting rate is
settled by comparing all pairs and checking the two boundary
cells. The theorem permits probabilities zero and one and needs
no regularity of the state space.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

open Rare

variable {Θ A B : Type*} [Fintype A] [Fintype B]
    {K : Channel Θ A ℝ} {U : Channel Θ Bool ℝ} {L : Channel Θ B ℝ}
    {M N : ℕ → ℕ} {d r ε : ℝ}

theorem same_of_comparison {x y : Θ}
    (h : (L x).triangular (L y) ≤ 0) : L x = L y := by
  have he := ((L x).tv_sq_triangular (L y)).trans h
  exact (tvDist_eq_zero_iff _ _).mp
    (sq_eq_zero_iff.mp ((sq_nonneg _).antisymm (by linarith only [he])).symm)

theorem Comparison.agree (h : Comparison K L r) {x y : Θ} (he : K x = K y) :
    L x = L y := by
  apply same_of_comparison
  have hh := h x y
  rw [he] at hh
  exact hh.trans_eq (by simp [triangular,Rati.Math.Triangular.term_self])

theorem Boundary.width (hb : Boundary K U r) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ 3*d ≤ 1 / 2 ∧ 8*(3*d) ≤ ε / 2 ∧
      ∀ a x, U x a ≤ 3*d → Table K U a r := by
  have hu (a : Bool) : ∃ v > 0, ∀ x, U x a < v → Table K U a r := by
    rcases hb a with ⟨v,hv,hu⟩|ht
    · exact ⟨v,hv,fun x h => False.elim (h.not_ge (hu x))⟩
    exact ⟨1,zero_lt_one,fun _ _ => ht⟩
  obtain ⟨u,hu',he₁⟩ := hu false
  obtain ⟨v,hv,he₂⟩ := hu true
  obtain ⟨a,ha,hb'⟩ := exists_between (lt_min (lt_min hu' hv)
    (lt_min (by norm_num : (0:ℝ) < 1/2) (div_pos he (by norm_num : (0:ℝ) < 16))))
  simp only [lt_min_iff] at hb'
  refine ⟨a/3,by positivity,by linarith,by linarith,fun b x h => ?_⟩
  cases b
  · exact he₁ x (by linarith)
  exact he₂ x (by linarith)

theorem interior (ha : JointlyAffine K U) (h : Comparison K U r) (hr : 0 ≤ r)
    (hd : 0 < d) (hn : Tendsto N atTop atTop) (hs : AtLeast M N r) :
    Vanishing (onRows K (region U d none)) (onRows U (region U d none)) M N := by
  let S := region U d none
  by_cases hv : Nonempty (Subtype S)
  · have hc : Comparison (onRows K S) (onRows U S) r := fun x y => h x.val y.val
    have he : JointlyAffine (onRows K S) (onRows U S) := by
      intro x y t ht
      obtain ⟨z,hz,hu⟩ := ha x.val y.val t ht
      have hh : S z := by
        intro a
        rw [hu]
        linarith only [mul_le_mul_of_nonneg_left (x.property a) (sub_nonneg.mpr ht.2),
          mul_le_mul_of_nonneg_left (y.property a) ht.1]
      exact ⟨⟨z,hh⟩,hz,hu⟩
    refine hc.sufficient he hr (mul_pos hd hd) (fun x => ?_) hn hs
    change d*d ≤ coinVar (U x.val true)
    have hb : d ≤ U x.val false := x.property false
    rw [complement] at hb
    exact mul_le_mul (x.property true) hb hd.le ((U x.val).nonneg _)
  intro ε _
  filter_upwards with i
  exact ⟨⟨fun _ => dirac (fun _ => false)⟩,fun x => False.elim (hv ⟨x⟩)⟩

theorem Boundary.regions (hb : Boundary K U r) (ha : JointlyAffine K U)
    (h : Comparison K U r) (hr : 0 < r) (hn : Tendsto N atTop atTop) (he : 0 < ε) :
    ∃ d > 0, ∀ M, AtLeast M N r → ∀ᶠ i in atTop, ∀ a : Option Bool,
      ((onRows K (region U d a)).iid (M i)).Simulates
        ((onRows U (region U d a)).iid (N i)) ε := by
  obtain ⟨d,hd,hl,hu,ht⟩ := hb.width he
  refine ⟨d,hd,fun M hs => eventually_all.mpr fun a => ?_⟩
  cases a with
  | none => exact interior ha h hr.le hd hn hs ε he
  | some a =>
    let S := region U d (some a)
    by_cases hh : Nonempty (Subtype S)
    · obtain ⟨x,hx⟩ := hh.some
      obtain ⟨f,hf,hg⟩ := ht a x hx
      have hb' : Table (onRows K S) (onRows U S) a r :=
        ⟨f,hf,fun x => hg x.val⟩
      filter_upwards [Rare.supply hb' hr (fun x => x.property) hl hn hs (half_pos he)] with i hi
      exact relax hi (by linarith only [hu])
    filter_upwards with i
    exact ⟨⟨fun _ => dirac (fun _ => false)⟩,fun x => False.elim (hh ⟨x⟩)⟩

theorem Boundary.sufficient [Nonempty Θ] (hb : Boundary K U r)
    (ha : JointlyAffine K U) (h : Comparison K U r) (hr : 0 ≤ r)
    (hn : Tendsto N atTop atTop) (hs : AtLeast M N r) : Vanishing K U M N := by
  rcases hr.eq_or_lt with h₀|hr
  · exact constant_target fun x y => same_of_comparison
      ((h x y).trans_eq (by rw [← h₀,zero_mul]))
  obtain ⟨f,hf⟩ := identified_score ha fun x y he => by rw [h.agree he]
  intro ε he
  obtain ⟨d,hd,hg⟩ := hb.regions ha h hr hn (half_pos he)
  obtain ⟨k,hp⟩ := choose_pilot f hd (half_pos he)
  have hl := hs.allowance hn k 0 (J := N) (by simp)
  filter_upwards [hg _ hl, (hs.growing hr hn).eventually (eventually_ge_atTop k)]
    with i hi hk
  have hh := combine hd (half_pos he).le f hf hp hi
  rw [add_halves] at hh
  exact resize hh (by omega) le_rfl

/-- The lower limiting ratio is finite, but need not be a limit.
All finite input alphabets and all binary targets are allowed. -/
theorem binary_iff [Nonempty Θ] (ha : JointlyAffine K U) (hr : 0 ≤ r)
    (hn : Tendsto N atTop atTop) (hs : AtLeast M N r)
    (hm : ∀ c > r, ∃ᶠ i in atTop, (M i : ℝ) / N i ≤ c) :
    Vanishing K U M N ↔ Comparison K U r ∧ Boundary K U r :=
  ⟨fun h => ⟨h.comparison ha hr hn hm,h.boundary ha hn hr hm⟩,
    fun h => h.2.sufficient ha h.1 hr hn hs⟩

theorem binary_limit [Nonempty Θ] (ha : JointlyAffine K U) (hr : 0 ≤ r)
    (hn : Tendsto N atTop atTop) (hm : Tendsto (fun i => (M i : ℝ) / N i) atTop (𝓝 r)) :
    Vanishing K U M N ↔ Comparison K U r ∧ Boundary K U r :=
  binary_iff ha hr hn (AtLeast.of_converges hn hm) fun _ hc =>
    (hm.eventually_le_const hc).frequently

end Rati.Learning.SampleConversion
