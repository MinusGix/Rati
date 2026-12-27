/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.WeightedSimulation
import Rati.Learning.Gains

/-!
# Decision comparison with partial knowledge of the prior
-/

noncomputable section
namespace Rati.Learning.Channel

open Rati.Math Set

variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A]
  {K : Channel X Y ℝ} {L : Channel X Z ℝ} {W : Set (X → ℝ)} {ε : ℝ}

/-- The decision gaps affordable under some permitted weights. -/
def gainsOn (K : Channel X Y ℝ) (L : Channel X Z ℝ) (W : Set (X → ℝ)) :=
  ⋃ w ∈ W, K.gains L w

theorem SimulatesOn.optimum_le [Nonempty A] (h : K.SimulatesOn L W ε)
    {u : X → A → ℝ} (b : u ∈ tests W) : L.optimum u ≤ K.optimum u + ε := by
  classical
  apply finMax_le_iff.mpr
  intro d
  obtain ⟨a,c⟩ := h.transfer b d
  exact c.trans (add_le_add_left (payoff_le_optimum K u a) _)

theorem SimulatesOn.bound (h : K.SimulatesOn L W ε) : ε ∈ upperBounds (K.gainsOn L W) := by
  intro r b
  obtain ⟨w,rw,t⟩ := mem_iUnion₂.mp b
  obtain ⟨D,fd,hd,u,a,rfl⟩ := t
  exact sub_le_iff_le_add'.mpr (h.optimum_le ⟨w,rw,a⟩)

variable [Nonempty Z] (c : Convex ℝ W) (p : ∀ w ∈ W, ∀ x, 0 ≤ w x)

include c p in
theorem optimumOn_iff :
    K.SimulatesOn L W ε ↔ ∀ u ∈ tests (A := Z) W, L.optimum u ≤ K.optimum u + ε := by
  classical
  refine ⟨fun h _ b => h.optimum_le b,fun a => (simulatesOn_iff c p).mpr fun u b => ?_⟩
  obtain ⟨d,e⟩ := finMax_exists (K.payoff u)
  exact ⟨d,(payoff_le_optimum L u _root_.id).trans
    ((a u b).trans_eq (congrArg (· + ε) e))⟩

include c p in
theorem gainsOn_iff :
    K.SimulatesOn L W ε ↔ ε ∈ upperBounds (K.gainsOn L W) := by
  refine ⟨SimulatesOn.bound,fun h => (optimumOn_iff c p).mpr ?_⟩
  rintro u ⟨w,b,a⟩
  exact sub_le_iff_le_add'.mp (h (mem_iUnion₂.mpr ⟨w,b,mem_gains K L a⟩))

omit [Fintype X] [Fintype A] in
include p in
theorem compact_tests (f : IsCompact W) : IsCompact (tests (A := A) W) := by
  let m (t : (X → ℝ) × (X → A → ℝ)) (x : X) (a : A) := t.1 x * t.2 x a
  have r : tests (A := A) W = m '' (W ×ˢ Icc 0 1) := by
    ext u
    constructor
    · rintro ⟨w,b,h⟩
      obtain ⟨v,a,t⟩ := test_rows (p w b) h
      exact ⟨(w,v),⟨b,a⟩,funext fun x => funext (t x)⟩
    rintro ⟨⟨w,v⟩,⟨b,h⟩,rfl⟩
    exact ⟨w,b,fun x a => ⟨mul_nonneg (p w b x) (h.1 x a),
      mul_le_of_le_one_right (p w b x) (h.2 x a)⟩⟩
  rw [r]
  exact (f.prod isCompact_Icc).image (by unfold m; fun_prop)

include c p in
/-- Compactness gives both a least error and a decision attaining
it. At most as many actions as target signals are needed. -/
theorem sharpOn (K : Channel X Y ℝ) (L : Channel X Z ℝ)
    (f : IsCompact W) (e : W.Nonempty) :
    ∃ u ∈ tests (A := Z) W, IsLeast {ε | K.SimulatesOn L W ε} (L.optimum u - K.optimum u) ∧
      IsGreatest (K.gainsOn L W) (L.optimum u - K.optimum u) := by
  obtain ⟨w,b⟩ := e
  have ne : (tests (A := Z) W).Nonempty :=
    ⟨fun _ _ => 0,w,b,fun x _ => ⟨le_rfl,p _ b x⟩⟩
  obtain ⟨u,a,h⟩ := (compact_tests (A := Z) p f).exists_isMaxOn ne
    ((continuous_optimum L).sub (continuous_optimum K)).continuousOn
  have g := (optimumOn_iff (K := K) (L := L) (ε := L.optimum u - K.optimum u) c p).mpr
    fun v t => sub_le_iff_le_add'.mp ((isMaxOn_iff.mp h) v t)
  have t : L.optimum u - K.optimum u ∈ K.gainsOn L W := by
    obtain ⟨v,r,z⟩ := a
    exact mem_iUnion₂.mpr ⟨v,r,mem_gains K L z⟩
  exact ⟨u,a,⟨g,fun _ k => SimulatesOn.bound k t⟩,t,g.bound⟩

include c p in
theorem least_of_greatest (h : IsGreatest (K.gainsOn L W) ε) :
    IsLeast {e | K.SimulatesOn L W e} ε :=
  ⟨(gainsOn_iff c p).mpr h.2,fun _ k => SimulatesOn.bound k h.1⟩


omit [Nonempty Z] in
/-- For the simulator, it is equivalent to check a set of
weights or its convex hull. The decision maker must be allowed
to test mixtures even if only the extreme weights were listed. -/
theorem simulatesOn_hull :
    K.SimulatesOn L (convexHull ℝ W) ε ↔ K.SimulatesOn L W ε := by
  refine ⟨fun ⟨G,h⟩ => ⟨G,fun w b => h w (subset_convexHull ℝ _ b)⟩,?_⟩
  rintro ⟨G,h⟩
  have c : Convex ℝ {w | K.meanError L G w ≤ ε} := by
    intro u x v y a b i j r
    have e : K.meanError L G (a • u + b • v) =
        a * K.meanError L G u + b * K.meanError L G v := by
      simp only [meanError,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,
        Finset.mul_sum,mul_assoc]
    apply e.trans_le
    exact (add_le_add (mul_le_mul_of_nonneg_left x i) (mul_le_mul_of_nonneg_left y j)).trans_eq
      (by rw [← add_mul,r,one_mul])
  exact ⟨G,fun w a => convexHull_min (fun _ t => h _ t) c a⟩

omit [Nonempty Z] in
/-- Pointwise simulation is the special case in which all priors
are allowed, including the point masses. -/
theorem simulatesOn_all :
    K.SimulatesOn L (range fun w : ProbDist X ℝ => w.prob) ε ↔ K.Simulates L ε := by
  classical
  constructor
  · rintro ⟨G,h⟩
    refine ⟨G,fun x => ?_⟩
    simpa [meanError,ProbDist.dirac,ite_mul] using
      h _ (mem_range_self (f := fun w : ProbDist X ℝ => w.prob) (ProbDist.dirac x))
  rintro ⟨G,h⟩
  refine ⟨G,?_⟩
  rintro _ ⟨w,rfl⟩
  exact (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (w.nonneg x)).trans_eq
    (by rw [← Finset.sum_mul,w.sum_eq_one,one_mul])

/-- At a fixed prior the optimal average simulation error is the
largest decision gain under that same prior. -/
theorem fixed_iff (w : X → ℝ) (a : ∀ x, 0 ≤ w x) :
    (∃ G, K.meanError L G w ≤ ε) ↔ ε ∈ upperBounds (K.gains L w) := by
  have t := (gainsOn_iff (K := K) (L := L) (ε := ε) (convex_singleton w)
    (by simpa using a))
  simpa [SimulatesOn,gainsOn] using t

end Rati.Learning.Channel
