/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalScales
import RatiSLT.ModelEffect

/-! # Joint distribution of two costs and the effect of including a latent model -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Rati.Learning MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

variable {D : Design} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y : (n : ℕ) → Fin n → Ω → Bool}
variable {r : ℝ} {c : ℝ → ℝ} {R S : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem measurable_cost {ι : Type*} [Fintype ι] {d : ι → ℝ}
    {X : ι → Ω → Bool} {b e : Ω → ℝ} (hx : IsProbeSample P d 0 X)
    (hb : Measurable b) (he : Measurable e) :
    Measurable fun ω => ProductModel.withNull (b ω) (e ω) (likelihood d (fun i => X i ω)) := by
  classical
  have hm (f : (ℝ → ℝ) → ℝ) : Measurable fun ω => f (likelihood d (fun i => X i ω)) :=
    (measurable_of_finite fun a => f (likelihood d a)).comp hx.joint_law.measurable
  exact ((hm (fun F => ProductModel.direct F (fun x => x ^ 2))).add
    (he.mul (hm (fun F => ProductModel.latent F (fun x => x ^ 2))))).div
      ((hb.mul (hm (fun F => F 0))).add ((hm (fun F => ProductModel.direct F 1)).add
        (he.mul (hm (fun F => ProductModel.latent F 1)))))

theorem critical_pos {k z : ℝ} (hr : 0 < r) (hk : 0 ≤ k) : 0 < critical r k z := by
  have := mass_pos z
  unfold critical
  positivity

theorem continuous_critical (r : ℝ) (hc : Continuous c) :
    Continuous fun z => critical r (c z) z := by
  unfold critical
  exact (continuous_mass.div_const _).mul (by fun_prop)

/-- Standardized score, baseline risk, full risk and relative increase.
Both risks are scaled by t√t. -/
def decisions {ι : Type*} [Fintype ι] (d : ι → ℝ) (a : ι → Bool) (r ρ : ℝ) :=
  let B := ProductModel.withNull r 0 (likelihood d a)
  let A := ProductModel.withNull r ρ (likelihood d a)
  (tilt d a, time d * root d * B, time d * root d * A, ModelEffect.change B A)

def limits (r : ℝ) (c : ℝ → ℝ) (z : ℝ) :=
  (z, critical r 0 z, critical r (c z) z, ModelEffect.fraction (c z) (1 + z ^ 2))

theorem continuous_limits (r : ℝ) (hc : Continuous c) (h : ∀ z, 0 ≤ c z) :
    Continuous (limits r c) := by
  refine continuous_id.prodMk ((continuous_critical r continuous_const).prodMk
    ((continuous_critical r hc).prodMk (hc.div (by fun_prop) ?_)))
  intro z
  have := h z
  exact ne_of_gt (by positivity)

theorem critical_change {k z : ℝ} (hr : 0 < r) (hk : 0 ≤ k) :
    1 - critical r 0 z / critical r k z = ModelEffect.fraction k (1 + z ^ 2) := by
  have := mass_pos z
  unfold critical ModelEffect.fraction
  field_simp
  ring

theorem decisions_tendsto {α : Type*} {L : Filter α} {n : α → ℕ}
    {a : (i : α) → Fin (n i) → Bool} {z : ℝ} {R S : α → ℝ}
    (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun i => strength (D (n i))) L atTop)
    (hz : Tendsto (fun i => tilt (D (n i)) (a i)) L (𝓝 z))
    (hr : 0 < r) (hR : Tendsto R L (𝓝 r)) (hs : ∀ᶠ i in L, 0 ≤ S i)
    (hc : 0 ≤ c z) (h₁ : Tendsto (fun i => time (D (n i)) * S i) L (𝓝 (c z))) :
    Tendsto (fun i => decisions (D (n i)) (a i) (R i) (S i)) L (𝓝 (limits r c z)) := by
  have hy := critical_tendsto hd ht hz hr hR (S := fun _ => 0)
    (Eventually.of_forall fun _ => le_rfl) (c := 0) (by simp [tendsto_const_nhds])
  have ha := critical_tendsto hd ht hz hr hR hs h₁
  have hi := (hy.div ha (critical_pos hr hc).ne').const_sub 1
  rw [critical_change hr hc] at hi
  refine hz.prodMk_nhds (hy.prodMk_nhds (ha.prodMk_nhds (hi.congr fun i => ?_)))
  rw [Pi.div_apply, mul_div_mul_left _ _ (mul_pos (time_pos _) (root_pos _)).ne']
  rfl

omit [IsProbabilityMeasure P] in
theorem measurable_decisions {ι : Type*} [Fintype ι] {d : ι → ℝ}
    {X : ι → Ω → Bool} {b e : Ω → ℝ} (hx : IsProbeSample P d 0 X)
    (hb : Measurable b) (he : Measurable e) :
    Measurable fun ω => decisions d (fun i => X i ω) (b ω) (e ω) := by
  classical
  have hm := (measurable_of_finite (tilt d)).comp hx.joint_law.measurable
  have hy := measurable_cost hx hb (measurable_const (a := (0 : ℝ)))
  have ha := measurable_cost hx hb he
  exact hm.prodMk ((measurable_const.mul hy).prodMk ((measurable_const.mul ha).prodMk
    (measurable_const.sub (hy.div ha))))

/-- The direct and latent odds can both depend on the record. The
limiting scaled latent weight may be a function of the same score. -/
theorem joint_limit (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hr : 0 < r) (hR : ∀ n, Measurable (R n)) (hS : ∀ n, Measurable (S n))
    (h₀ : TendstoInMeasure P R atTop (fun _ => r))
    (hs : ∀ᶠ i in highProbability P atTop, 0 ≤ S i.1 i.2)
    (hc : Continuous c) (hc' : ∀ z, 0 ≤ c z)
    (h₁ : TendstoInMeasure P (fun n ω =>
      time (D n) * S n ω - c (statistic D Y n ω)) atTop (fun _ => 0)) :
    TendstoInDistribution
      (fun n ω => decisions (D n) (fun i => Y n i ω) (R n ω) (S n ω))
      atTop (limits r c) (fun _ => P) (gaussianReal 0 1) := by
  refine (tight hx).limit (clt hx hd ht)
    (fun n => (measurable_decisions (hx n) (hR n) (hS n)).aemeasurable)
    (continuous_limits r hc hc') fun z => ?_
  have hl := atStatistic.le P atTop (statistic D Y) z
  have hz := atStatistic.stat P atTop (statistic D Y) z
  have he := ((highProbability.constant.mp h₁).mono_left hl).add ((hc.tendsto z).comp hz)
  refine decisions_tendsto hd (n := Prod.fst) (a := fun i j => Y i.1 j i.2)
    (ht.comp (atStatistic.fst P _ _ _)) hz hr ((highProbability.constant.mp h₀).mono_left hl)
    (hs.filter_mono hl) (hc' z) ?_
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using he

theorem joint_limit_fixed (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {s : ℕ → ℝ} {k : ℝ} (hr : 0 < r) (hk : 0 ≤ k) (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (h₁ : Tendsto (fun n => time (D n) * s n) atTop (𝓝 k)) :
    TendstoInDistribution
      (fun n ω => decisions (D n) (fun i => Y n i ω) r (s n))
      atTop (limits r (fun _ => k)) (fun _ => P) (gaussianReal 0 1) := by
  refine joint_limit hx hd ht hr (R := fun _ _ => r) (S := fun n _ => s n)
    (fun _ => measurable_const) (fun _ => measurable_const)
    (highProbability.constant.mpr tendsto_const_nhds) ((highProbability.fst P _).eventually hs)
    continuous_const (fun _ => hk) (highProbability.constant.mpr ?_)
  simpa only [sub_self, Function.comp_def] using (h₁.sub_const k).comp (highProbability.fst P _)

end Rati.SLT.DiscountProbe.Local
