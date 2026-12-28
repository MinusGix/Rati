/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEventStability
import Rati.Condensation.ParitySearchWindow

/-!
# Convergence to the unrestricted price with varying alphabets

The two pinned probabilities characterize convergence above the
crossing. The sufficient estimate is uniform in the noise and even
allows a perturbation in the supplied noise.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Stability
open Real Set Rati.Learning TwoReader

open Priority Search Filter Topology

variable {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
    {n : Noise} {ε : ℝ}

/-- The price of a trial is uniformly stable in all three inputs. -/
theorem trial_close (e : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ n m : Noise, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
      |n.p-m.p| < δ → |x-a| < δ → |y-b| < δ →
        |upperEnd n x y - upperEnd m a b| < ε := by
  let f (z : ℝ × ℝ × ℝ) := min (binEntropy z.1 / 2) (Priority.cost z.1 z.2.1 z.2.2)
  have c : Continuous f := by
    unfold f Priority.cost joint Priority.left side Priority.entropy second
    fun_prop
  have a : IsCompact (Icc (0:ℝ) 1) := isCompact_Icc
  obtain ⟨δ,d,g⟩ := Metric.uniformContinuousOn_iff.mp
    ((a.prod (a.prod a)).uniformContinuousOn_of_continuous c.continuousOn) ε e
  refine ⟨δ,d,?_⟩
  intro n m x hx y hy u hu v hv p q r
  rw [← Real.dist_eq]
  refine g (n.p,x,y) ⟨⟨n.pos.le,by linarith only [n.small]⟩,hx,hy⟩
    (m.p,u,v) ⟨⟨m.pos.le,by linarith only [m.small]⟩,hu,hv⟩ ?_
  simpa only [Prod.dist_eq,max_lt_iff,Real.dist_eq] using And.intro p (And.intro q r)

/-- It suffices to approximate the events for a nearby noise.
This includes use of a priority pair on the wrong side of the crossing
provided one can always take the cheaper of the gate and the flags. -/
theorem transfer_trial (e : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {n m : Noise}, |n.p-m.p| < δ →
      ∀ {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V),
        Close m μ ν δ → fixedValue n μ ν < optimum n + ε := by
  obtain ⟨δ,d,g⟩ := trial_close (half_pos e)
  refine ⟨δ,d,?_⟩
  intro n m p
  have inv : optimum m < optimum n + ε/2 := by
    obtain ⟨a,b,_,t⟩ := trial_exact n
    have s := g m n _ a _ b _ a _ b (by rwa [abs_sub_comm]) (by simpa using d) (by simpa using d)
    rw [t] at s
    exact (trial_bracket m a b).2.trans_lt (sub_lt_iff_lt_add'.mp (abs_lt.mp s).2)
  have ordered {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
      (q : near μ.p (Search.first m) δ) (r : near ν.p (other m) δ) :
      fixedValue n μ ν < optimum n + ε := by
    obtain ⟨x,a,l⟩ := near_iff.mp q
    obtain ⟨y,b,h⟩ := near_iff.mp r
    have exact_pair : upperEnd m (Search.first m) (other m) = optimum m := (trial_exact m).2.2.2
    have t := g n m x (event_bounds a) y (event_bounds b)
      _ (Search.unit (first_mem m)) _ (Search.unit (other_mem m)) p l h
    rw [exact_pair] at t
    linarith only [inv,(abs_lt.mp t).2,fixed_trial n a b]
  intro U V _ _ μ ν c
  rcases c with ⟨q,r⟩|⟨q,r⟩
  · exact ordered q r
  exact (fixed_swap n μ ν).trans_lt (ordered q r)

/-- Approximate event probabilities suffice at every noise. -/
theorem sufficient (e : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ n : Noise, ∀ {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V),
      Close n μ ν δ → fixedValue n μ ν < optimum n + ε := by
  obtain ⟨δ,d,g⟩ := transfer_trial e
  exact ⟨δ,d,fun _ => g (by simpa using d)⟩

/-- No common bound on either alphabet size is required. -/
theorem tendsto_iff (high : star.p < n.p) {ι : Type*} {l : Filter ι}
    {U V : ι → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)]
    (μ : ∀ i, Law (U i)) (ν : ∀ i, Law (V i)) :
    Tendsto (fun i => fixedValue n (μ i) (ν i)) l (𝓝 (optimum n)) ↔
      ∀ δ > (0:ℝ), ∀ᶠ i in l, Close n (μ i) (ν i) δ := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro lim δ d
    obtain ⟨η,h,g⟩ := necessary high d
    filter_upwards [lim η h] with i ih
    rw [Real.dist_eq] at ih
    exact g _ _ (sub_lt_iff_lt_add'.mp (abs_lt.mp ih).2)
  intro close ε e
  obtain ⟨δ,h,g⟩ := sufficient e
  filter_upwards [close δ h] with i ih
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (fixed_bounds n _ _).1)]
  exact sub_lt_iff_lt_add'.mpr (g _ _ _ ih)

end Rati.Condensation.NoisyParity.Masks.Stability
