/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.AdaptiveDecision
import Rati.Learning.EmpiricalSupport

/-!
# Exactly where exponential success is possible

One deterministic procedure works simultaneously at all parameters.
On each support it achieves exponential accuracy exactly at the
points where the answer is locally constant. At every other point
it still achieves any prescribed subexponential rate.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E] {K : Channel Θ E ℝ} {f : Θ → A}
  {r : ℕ → ℝ} {D : ℕ → ProbDist E ℝ → A} {g : ℕ → ℝ}

theorem errorBound_geometric (E : Type*) [Fintype E] {d : ℝ} (hd : 0 < d) :
    ∃ b ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop, errorBound E n d ≤ b^n := by
  have ht := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity : 0 < d ^ 2 / 4))
  obtain ⟨b,hb,hb'⟩ := exists_between ht
  refine ⟨b,⟨(Real.exp_pos _).trans hb,hb'⟩,?_⟩
  filter_upwards [smaller_powers (c := (Fintype.card E : ℝ) * 2)
    (Real.exp_pos _).le hb] with n hn
  unfold errorBound
  rw [show -(n : ℝ) * d^2 / 4 = n * (-(d^2 / 4)) by ring,
    Real.exp_nat_mul,← mul_assoc]
  exact hn.le

theorem choose_tolerance (hinf : Tendsto g atTop atTop)
    (hsub : Tendsto (fun n => g n / (n : ℝ)) atTop (𝓝 0)) (E : Type*) [Fintype E] :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, r N ∈ Ioc (0 : ℝ) 1 ∧ errorBound E N (r N) = rate E g N := by
  let r (n : ℕ) := 2 * Real.sqrt (g n / n)
  have hr : Tendsto r atTop (𝓝 0) := by simpa [r] using hsub.sqrt.const_mul 2
  refine ⟨r,hr,?_⟩
  filter_upwards [hr.eventually_le_const one_pos,hinf.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n hn hg hn'
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hn'
  refine ⟨⟨by unfold r; positivity,hn⟩,?_⟩
  unfold r errorBound rate
  rw [mul_pow,Real.sq_sqrt (div_nonneg hg.le hp.le)]
  congr 3
  field_simp
  ring

variable [Nonempty A]

private theorem fast_at {θ : Θ} (hs : SeparatedAt K f θ) (hr : Tendsto r atTop (𝓝 0))
    (hD : ∀ᶠ n in atTop, ∀ q : ProbDist E ℝ, SameSupport q (K θ) →
      ∀ d ≥ r n, Stable K f θ d → dist q.prob (K θ).prob < d → D n q = f θ) :
    ExponentialAt K f (decideFrequencies D) θ := by
  obtain ⟨c,hc,hconst⟩ := hs
  obtain ⟨δ,hδ,hp⟩ := empirical_support (K θ)
  let d := min (c / 2) (min δ 1)
  have hd : 0 < d := by unfold d; positivity
  have hm : d ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have h1 : d ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hst : Stable K f θ d := fun u hu ht => hconst u hu (ht.trans_le
    (by linarith only [show d ≤ c / 2 from min_le_left _ _]))
  obtain ⟨b,hb,hg⟩ := errorBound_geometric E hd
  refine ⟨b,hb,?_⟩
  filter_upwards [eventually_gt_atTop 0,hr.eventually_le_const hd,hD,hg] with N hn ht hu hN
  let : NeZero N := ⟨hn.ne'⟩
  exact (sub_le_sub_left hN 1).trans (decideFrequencies_bound ⟨hd,h1⟩ fun w hw hl =>
    hu _ (hp N w hw (hl.trans_le hm)) d ht hst hl)

/-- One frequency-based procedure obtains all the possible
pointwise exponential bounds, together with the specified rate
at every law. -/
theorem Learnable.deterministic (h : Learnable K f) (hinf : Tendsto g atTop atTop)
    (hsub : Tendsto (fun n => g n / (n : ℝ)) atTop (𝓝 0)) :
    ∃ D : ℕ → ProbDist E ℝ → A, Consistent K f (decideFrequencies D) ∧
      (∀ θ, ∀ᶠ n in atTop, 1 - rate E g n ≤
        (decideFrequencies D n).response (K θ).prob (f θ)) ∧
      ∀ θ, ExponentialAt K f (decideFrequencies D) θ ↔ SeparatedAt K f θ := by
  obtain ⟨r,hr,hg⟩ := choose_tolerance hinf hsub E
  obtain ⟨D,hD⟩ := h.adaptive hr
  have hb (θ : Θ) : ∀ᶠ n in atTop, 1 - rate E g n ≤
      (decideFrequencies D n).response (K θ).prob (f θ) := by
    obtain ⟨δ,hδ,hp⟩ := empirical_support (K θ)
    filter_upwards [hD θ,hr.eventually_le_const hδ,hg,eventually_gt_atTop 0] with n hd hu ht hn
    let : NeZero n := ⟨hn.ne'⟩
    rw [← ht.2]
    exact decideFrequencies_bound ht.1 fun w hw hl =>
      (hd _ (hp n w hw (hl.trans_le hu))).1 hl
  have hc := consistent_of_bound (rate_tendsto E hinf) hb
  exact ⟨D,hc,hb,fun θ => ⟨hc.separated,fun hs =>
    fast_at hs hr ((hD θ).mono fun _ hd q hq => (hd q hq).2)⟩⟩

theorem Learnable.exponential_iff (h : Learnable K f) (θ : Θ) :
    (∃ C : Procedure E A, Consistent K f C ∧ ExponentialAt K f C θ) ↔
      SeparatedAt K f θ := by
  refine ⟨fun ⟨_,hc,he⟩ => hc.separated he,fun hs => ?_⟩
  obtain ⟨D,hc,_,he⟩ := h.deterministic
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) sqrt_sublinear
  exact ⟨_,hc,(he θ).mpr hs⟩

end Rati.Learning.Classification
