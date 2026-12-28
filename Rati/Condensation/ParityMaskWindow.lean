/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFiniteTests
import Rati.Condensation.ParityPinCurve

/-!
# A reusable law is characterized by one interval of event masses

The second mark runs through the whole open interval up to the peak.
Approximating this interval from below also supplies the first mark.
When both sides draw independent copies of one law this gives an
equivalence, including the direction from prices to event coverage.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Stability
open Real Set Rati.Learning TwoReader

open Priority Search Filter Topology

variable {U : Type} [Fintype U] {μ : Law U} {δ η t x : ℝ}

/-- Every target up to t admits an event no larger than the target
and at most δ short. Zero is always allowed. -/
def Window (μ : Law U) (t δ : ℝ) :=
  ∀ x ∈ Icc 0 t, ∃ y ∈ Icc 0 x, Weak.HasEvent μ y ∧ x - y ≤ δ

theorem Window.mono (h : Window μ t δ) (a : δ ≤ η) : Window μ t η := by
  intro x hx
  obtain ⟨y,hy,b,c⟩ := h x hx
  exact ⟨y,hy,b,c.trans a⟩

/-- Cost in nats, uniformly over real noise. -/
theorem Window.loss (h : Window μ star.r δ) (n : Noise) :
    fixedValue n μ μ ≤ optimum n + 0.6 * δ := by
  obtain ⟨a,b⟩ := maxima n
  obtain ⟨u,hx,q,dx⟩ := h _ ⟨(first_mem n).1,
    a.trans (by linarith only [star.hq.2,star.hr.1])⟩
  obtain ⟨v,hy,r,dy⟩ := h _ ⟨(other_mem n).1,b⟩
  have l : Below n u v := ⟨hx,hy⟩
  linarith only [dx,dy,(fixed_trial n q r).trans l.loss]

/-- Each interior mass is forced by a single noise above the crossing. -/
theorem probe (hx : x ∈ Ioo 0 star.r) (d : 0 < δ) :
    ∃ n : Noise, star.p < n.p ∧ ∃ η > (0:ℝ), ∀ {U : Type} [Fintype U] (μ : Law U),
      fixedValue n μ μ < optimum n + η → near μ.p x δ := by
  obtain ⟨n,⟨a,b⟩,_⟩ := second_inverse hx
  obtain ⟨η,pos,g⟩ := necessary a d
  refine ⟨n,a,η,pos,?_⟩
  intro U _ μ low
  have r : near μ.p (other n) δ := (g μ μ low).elim And.right And.right
  rwa [other,optimum_eq_pinScore,b] at r

/-- A uniform cost guarantee forces one-sided coverage including
both endpoints. A finite collection of interior probes suffices. -/
theorem window_needed (d : 0 < δ) :
    ∃ η > (0:ℝ), ∀ {U : Type} [Fintype U] (μ : Law U),
      (∀ n : Noise, fixedValue n μ μ < optimum n + η) → Window μ star.r δ := by
  have c : TotallyBounded (Ioo 0 star.r) :=
    (isCompact_Icc.totallyBounded).subset Ioo_subset_Icc_self
  have l : 0 < δ/4 := by positivity
  obtain ⟨s,sub,f,cover⟩ := Metric.finite_approx_of_totallyBounded c _ l
  have all : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ x ∈ s, ∀ {U : Type} [Fintype U] (μ : Law U),
      (∀ n : Noise, fixedValue n μ μ < optimum n + η) → near μ.p x (δ/4) := by
    apply (eventually_all_finite f).mpr
    intro x hx
    obtain ⟨n,_,r,rp,k⟩ := probe (sub hx) l
    filter_upwards [Ioc_mem_nhdsGT rp] with η hη
    intro U _ μ low
    exact k μ ((low n).trans_le (by gcongr; exact hη.2))
  obtain ⟨η,hη,w⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and all).exists
  refine ⟨η,hη,?_⟩
  intro U _ μ low x hx
  rcases le_or_gt x δ with a|a
  · exact ⟨0,⟨le_rfl,hx.1⟩,Weak.HasEvent.empty _,by rwa [sub_zero]⟩
  have mid : x-δ/2 ∈ Ioo 0 star.r := by constructor <;> linarith only [a,hx.2,d]
  obtain ⟨z,hz,r⟩ := mem_iUnion₂.mp (cover mid)
  rw [Metric.mem_ball,Real.dist_eq] at r
  obtain ⟨y,e,b⟩ := near_iff.mp (w z hz μ low)
  refine ⟨y,⟨(event_bounds e).1,?_⟩,e,?_⟩ <;>
    linarith only [(abs_lt.mp r).1,(abs_lt.mp r).2,(abs_lt.mp b).1,(abs_lt.mp b).2]

/-- The required probes can all be rational. -/
theorem finite_window (d : 0 < δ) :
    ∃ s : Finset Noise, (∀ m ∈ s, (∃ q : ℚ, m.p = q) ∧ star.p < m.p) ∧
      ∃ η > (0:ℝ), ∀ {U : Type} [Fintype U] (μ : Law U),
        (∀ m ∈ s, fixedValue m μ μ < optimum m + η) → Window μ star.r δ := by
  obtain ⟨r,rp,k⟩ := window_needed d
  obtain ⟨s,sub,η,h,g⟩ := rational_samples.finite_tests rp
  exact ⟨s,sub,η,h,fun μ low => k μ (g μ μ low)⟩

end Rati.Condensation.NoisyParity.Masks.Stability
