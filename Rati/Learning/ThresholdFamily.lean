/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PowerProfile
import Rati.Learning.ShareLimits

/-! # Simultaneous empirical curves for approximate threshold decisions

Different observers can make different decisions close to a tie.
It suffices that the ambiguity at each fixed score threshold shrinks.
The constructed subsequence works simultaneously at every threshold,
including discontinuities, for any countable family of observers.
-/

noncomputable section
namespace Rati.Learning.Tube
open Real Filter Set
open scoped Topology

variable {S T Y Z : ℕ → ℝ} {x y c β ε δ r : ℝ} {f : ℝ → ℝ}
  {i j n m : ℕ}
open Occupation
variable {ι : Type*} {X : ℕ → ℝ} {d : ℝ → ℕ → Prop} {D : ι → ℝ → ℕ → Prop}
  {F : ℝ → ℝ} {φ : ℕ → ℕ}

/-- A family of nested tests that asymptotically distinguishes the two
sides of each fixed score threshold away from any fixed margin. -/
structure ThresholdFamily (Y : ℕ → ℝ) (d : ℝ → ℕ → Prop) : Prop where
  nested : ∀ i a b, a ≤ b → d a i → d b i
  margin : ∀ b, ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
    (Y i ≤ b - ε → d b i) ∧ (b + ε ≤ Y i → ¬ d b i)

namespace ThresholdFamily

theorem of_strict (hf : StrictMono f)
    (he : Tendsto (fun i => X i - f (Y i)) atTop (𝓝 0)) :
    ThresholdFamily Y (fun b i => X i < f b) := by
  refine ⟨fun _ _ _ hab h => h.trans_le (hf.monotone hab), fun b ε hε => ?_⟩
  have hl := hf (sub_lt_self b hε)
  have hu := hf (lt_add_of_pos_right b hε)
  filter_upwards [he.eventually (gt_mem_nhds (sub_pos.mpr hl)),
    he.eventually (lt_mem_nhds (sub_neg.mpr hu))] with i hi hj
  exact ⟨fun h => by linarith only [hi, hf.monotone h],
    fun h hn => by linarith only [hj, hf.monotone h, hn]⟩

theorem of_weak (hf : StrictMono f)
    (he : Tendsto (fun i => X i - f (Y i)) atTop (𝓝 0)) :
    ThresholdFamily Y (fun b i => X i ≤ f b) := by
  refine ⟨fun _ _ _ hab h => h.trans (hf.monotone hab), fun b ε hε => ?_⟩
  filter_upwards [(of_strict hf he).margin b ε hε,
    he.eventually (lt_mem_nhds (sub_neg.mpr (hf (lt_add_of_pos_right b hε))))] with i hi hj
  exact ⟨fun h => (hi.1 h).le, fun h hn => by linarith only [hj, hf.monotone h, hn]⟩

theorem mono (h : ThresholdFamily Y d) (n : ℕ) : Monotone (countCurve d n) :=
  fun _ _ hab => fraction_mono count_weights.nonneg (fun i => h.nested i _ _ hab) n

theorem necessary (h : ThresholdFamily Y d) (hl : CurveLimit (countCurve d) φ F) :
    ShareCurve F := by
  refine ⟨fun x y hxy => le_of_tendsto_of_tendsto' (hl x) (hl y)
    (fun k => h.mono (φ k) hxy), fun b => ?_⟩
  exact isClosed_Icc.mem_of_tendsto (hl b) (Eventually.of_forall fun k =>
    fraction_mem count_weights.nonneg _ (φ k))

end ThresholdFamily

namespace PrefixSupport
variable (h : PrefixSupport Y) (hd : ∀ i, ThresholdFamily Y (D i))
include h hd

theorem finite_tests (hF : ShareCurve F) {s : Finset ℝ} (hs : s.Nonempty) (t : Finset ι)
    (he : 0 < ε) :
    ∃ᶠ n in atTop, ∀ i ∈ t, ∀ b ∈ s, |countCurve (D i) n b - F b| < ε := by
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨g, hg, η, hη, hr⟩ := profile_ramps hs hF.1 hp
  have ht := (tendsto_natCast_atTop_atTop.const_mul_atTop hp).eventually (eventually_gt_atTop 1)
  have hh : ∀ᶠ j in atTop, ∀ i ∈ t, ∀ b ∈ s,
      (Y j ≤ b - η / 2 → D i b j) ∧ (b + η / 2 ≤ Y j → ¬ D i b j) :=
    (eventually_all_finite t.finite_toSet).mpr fun i _ =>
      (eventually_all_finite s.finite_toSet).mpr fun b _ => (hd i).margin b _ (half_pos hη)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hh
  have hu := h g hg.continuousOn _ hp _ (half_pos hη)
  refine (hu.and_eventually (ht.and (relative_late hp N))).mono fun n hn i hi b hb => ?_
  rw [← show 3 * (ε / 3) = ε by ring]
  apply count_approximation (hF.2 b) hp hn.2.1
  · intro j hj h₁ h₂
    apply (hN j (hn.2.2 _ h₁) i hi b hb).1
    linarith only [(abs_lt.mp (hn.1 j hj h₁)).2, (hr b hb _).1 h₂]
  intro j hj h₁
  have hl : ε / 3 ≤ relativeIndex j n := by linarith only [(hF.2 b).1, h₁]
  apply (hN j (hn.2.2 _ hl) i hi b hb).2
  linarith only [(abs_lt.mp (hn.1 j hj hl)).1, (hr b hb _).2 h₁]


theorem simultaneous [Countable ι] (hF : ShareCurve F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, CurveLimit (countCurve (D i)) φ F := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι => exact ⟨id, strictMono_id, fun i => isEmptyElim i⟩
  | inr hι =>
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    have hc := hF.1.countable_not_continuousAt.union (countable_range fun q : ℚ => (q : ℝ))
    obtain ⟨z, hz⟩ := hc.exists_eq_range ⟨↑(0 : ℚ), Or.inr ⟨0, rfl⟩⟩
    let s (k : ℕ) := (Finset.range (k + 1)).image z
    let t (k : ℕ) := (Finset.range (k + 1)).image e
    have hs (k : ℕ) : (s k).Nonempty :=
      ⟨z k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr k.lt_succ_self, rfl⟩⟩
    obtain ⟨φ, hp, hh⟩ := diagonal fun k => h.finite_tests hd hF (hs k) (t k)
      (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))
    have hl (i : ι) : ∀ b ∈ range z, Tendsto (fun k => countCurve (D i) (φ k) b)
        atTop (𝓝 (F b)) := by
      rintro _ ⟨m, rfl⟩
      obtain ⟨j, rfl⟩ := he i
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [eventually_ge_atTop m, eventually_ge_atTop j,
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
        with k hm hj hk
      rw [Real.dist_eq]
      exact (hh k _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩)
        _ (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), rfl⟩)).trans hk
    rw [← hz] at hl
    refine ⟨φ, hp, fun i b => ?_⟩
    by_cases hb : ContinuousAt F b
    · exact curve_of_rationals (hd i).mono (fun q => hl i _ (Or.inr ⟨q, rfl⟩)) hb
    exact hl i _ (Or.inl hb)

omit hd in
theorem tests (hd : ThresholdFamily Y d) :
    (∃ φ, StrictMono φ ∧ CurveLimit (countCurve d) φ F) ↔ ShareCurve F := by
  refine ⟨fun ⟨_, _, he⟩ => hd.necessary he, fun hF => ?_⟩
  obtain ⟨φ, hp, he⟩ := h.simultaneous (D := fun _ : Unit => d) (fun _ => hd) hF
  exact ⟨φ, hp, he ()⟩

end PrefixSupport
end Rati.Learning.Tube
