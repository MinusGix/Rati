/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.StrictTail
import RatiSLT.ConcentrationBands

/-! # Approaching the outer radius through prescribed tail shares

The interior signal magnitudes can be chosen strictly increasing
and arbitrarily close to the boundary from the very first stage.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity Edge
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g : ℝ → ℝ} {a b c x y u l r t ε : ℝ}
  {L : ℕ → ℝ → ℝ} {n : ℕ}
open SignRule
variable {φ : ℕ → ℕ} {p : ℝ}
open DiscountProbe

namespace Tail
variable {q Z : ℕ → ℝ} {j : ℕ}

theorem targets [IsFiniteMeasure μ] (hμ : μ unitInterval ≠ 0) (hp : 0 < priorRadius μ)
    (ha : a < priorRadius μ)
    (hc : ∀ j, MapClusterPt (q j) (𝓝[<] (priorRadius μ)) (share μ)) :
    ∃ U : ℕ → ℝ, StrictMono U ∧ (∀ j, U j ∈ Ioo (max 0 a) (priorRadius μ)) ∧
      Tendsto U atTop (𝓝 (priorRadius μ)) ∧
      ∀ j, |report μ (U j) positiveReward.chance 0 - q j| < bandError j := by
  let R := priorRadius μ
  let A := {t : ℝ // t < R}
  have hh (j : ℕ) (t : A) : ∃ s : A, t.val < s.val ∧ R - bandError j < s.val ∧
      |report μ s.val positiveReward.chance 0 - q j| < bandError j := by
    have ht := (strict_cluster hμ hp (hc j)).frequently
      (Metric.ball_mem_nhds (q j) (bandError_pos j))
    have he : ∀ᶠ x in 𝓝[<] R, x ∈ Ioo (max t.val (R - bandError j)) R :=
      Ioo_mem_nhdsLT (max_lt t.property (sub_lt_self _ (bandError_pos _)))
    obtain ⟨s, hs, hx⟩ := (ht.and_eventually he).exists
    exact ⟨⟨s, hx.2⟩, (max_lt_iff.mp hx.1).1, (max_lt_iff.mp hx.1).2,
      by simpa only [Real.dist_eq] using hs⟩
  choose step h₁ h₂ h₃ using hh
  let f : ℕ → A := Nat.rec (motive := fun _ => A) ⟨max 0 a, max_lt hp ha⟩ step
  have hf : StrictMono (fun j => (f j).val) := strictMono_nat_of_lt_succ fun j => h₁ j (f j)
  refine ⟨fun j => (f (j + 1)).val, strictMono_nat_of_lt_succ (fun j => h₁ _ (f (j + 1))),
    fun j => ⟨hf (Nat.zero_lt_succ j), (f (j + 1)).property⟩, ?_, fun j => h₃ j (f j)⟩
  have ht := (tendsto_const_nhds (x := R)).sub bandError_zero
  rw [sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun j => (h₂ j (f j)).le) (fun j => (f (j + 1)).property.le)

def alternating (μ : Measure ℝ) (j : ℕ) := if j % 2 = 0 then lower μ else upper μ

theorem alternating_cluster [IsFiniteMeasure μ] (hp : 0 < priorRadius μ) (j : ℕ) :
    MapClusterPt (alternating μ j) (𝓝[<] (priorRadius μ)) (share μ) := by
  unfold alternating
  split
  · exact lower_cluster hp
  exact upper_cluster hp

theorem alternating_limits
    (ht : ∀ᶠ j in atTop, ∃ n ≥ j, |Z n - alternating μ j| < 2 * bandError j) :
    MapClusterPt (lower μ) atTop Z ∧ MapClusterPt (upper μ) atTop Z := by
  have hh (p : ℝ) (hp : ∀ k : ℕ, ∃ j ≥ k, alternating μ j = p) :
      MapClusterPt p atTop Z := by
    refine mapClusterPt_iff_frequently.mpr fun S hs => frequently_atTop.mpr fun k => ?_
    obtain ⟨e, he, he'⟩ := Metric.mem_nhds_iff.mp hs
    have hl := bandError_zero.const_mul 2
    rw [mul_zero] at hl
    obtain ⟨M, hM⟩ := eventually_atTop.mp (ht.and (hl.eventually (gt_mem_nhds he)))
    obtain ⟨j, hj, heq⟩ := hp (max k M)
    obtain ⟨⟨n, hn, hx⟩, ht'⟩ := hM j ((le_max_right _ _).trans hj)
    refine ⟨n, (le_max_left _ _).trans (hj.trans hn), he' ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, ← heq]
    exact hx.trans ht'
  exact ⟨hh _ fun k => ⟨2 * k, by omega, by simp [alternating]⟩,
    hh _ fun k => ⟨2 * k + 1, by omega, by simp [alternating, Nat.add_mod]⟩⟩

end Tail
end Rati.SLT.ProductModel
