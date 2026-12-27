/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.BayesComparison

/-!
# The exact worst loss of value, with both witnesses attained
-/

noncomputable section
namespace Rati.Learning.Channel

open Set Rati.Math

variable {Θ Y Z A : Type*} [Fintype Y] [Fintype Z] [Fintype A]
  {K : Channel Θ Y ℝ} {L : Channel Θ Z ℝ} {M : Channel Θ A ℝ} {ε δ : ℝ}

theorem Simulates.trans (h : K.Simulates L ε) (g : L.Simulates M δ) :
    K.Simulates M (ε + δ) := by
  obtain ⟨F,r⟩ := h
  obtain ⟨G,s⟩ := g
  refine ⟨G.comp F,fun x => ?_⟩
  rw [comp_assoc,add_comm]
  exact (tvDist_triangle _ (G.comp L x) _).trans
    (add_le_add (s x) ((tvDist_bind_le (L x) (F.comp K x) G).trans (r x)))

variable [Fintype Θ]

theorem continuous_optimum [Nonempty A] (K : Channel Θ Y ℝ) :
    Continuous fun u : Θ → A → ℝ => K.optimum u := by
  classical
  exact Continuous.finset_sup'_apply (f := fun d u => K.payoff u d) Finset.univ_nonempty
    fun _ _ => by unfold payoff score ProbDist.expect; fun_prop

variable [Nonempty Θ] [Nonempty Z]

/-- The possible gains of L over K in a bounded decision problem.
It suffices to allow the output alphabet of L as actions. -/
def gaps (K : Channel Θ Y ℝ) (L : Channel Θ Z ℝ) : Set ℝ :=
  {x | ∃ (π : ProbDist Θ ℝ) (u : Θ → Z → ℝ), UnitPayoff u ∧
    x = L.bayesValue π u - K.bayesValue π u}

/-- Directed deficiency with total variation normalized to [0,1]. -/
def deficiency (K : Channel Θ Y ℝ) (L : Channel Θ Z ℝ) := sSup (K.gaps L)

theorem zero_gap : (0 : ℝ) ∈ K.gaps L := by
  classical
  refine ⟨ProbDist.uniform,fun _ _ => 0,by simp [UnitPayoff],?_⟩
  unfold bayesValue optimum payoff
  simp [weighted,score,ProbDist.expect,finMax_const]

theorem worst_problem (K : Channel Θ Y ℝ) (L : Channel Θ Z ℝ) :
    IsGreatest (K.gaps L) (K.deficiency L) := by
  let P : Set (Θ → ℝ) := Icc 0 1 ∩ {p | ∑ x, p x = 1}
  let A : Set (Θ → Z → ℝ) := Icc 0 1
  have c : IsCompact (P ×ˢ A) :=
    (isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)).prod isCompact_Icc
  have m (π : ProbDist Θ ℝ) (u : Θ → Z → ℝ) (h : UnitPayoff u) :
      (π.prob,u) ∈ P ×ˢ A :=
    ⟨⟨⟨π.nonneg,π.le_one⟩,π.sum_eq_one⟩,fun x a => (h x a).1,fun x a => (h x a).2⟩
  let w (t : (Θ → ℝ) × (Θ → Z → ℝ)) (x : Θ) (a : Z) := t.1 x * t.2 x a
  have f : Continuous w := by unfold w; fun_prop
  have b := ((continuous_optimum (A := Z) L).comp f).sub ((continuous_optimum K).comp f)
  obtain ⟨⟨p,u⟩,⟨⟨k,t⟩,a⟩,e⟩ :=
    c.exists_isMaxOn ⟨_,m ProbDist.uniform (fun _ _ => 0) (by simp [UnitPayoff])⟩ b.continuousOn
  let π : ProbDist Θ ℝ := ⟨p,k.1,t⟩
  have g : IsGreatest (K.gaps L) (L.bayesValue π u - K.bayesValue π u) := by
    refine ⟨⟨π,u,fun x i => ⟨a.1 x i,a.2 x i⟩,rfl⟩,?_⟩
    rintro _ ⟨q,v,h,rfl⟩
    have z := (isMaxOn_iff.mp e) (q.prob, v) (m q v h)
    unfold bayesValue weighted
    simpa only [π,w,Pi.sub_apply,Function.comp_apply] using z
  unfold deficiency
  rw [g.csSup_eq]
  exact g

theorem deficiency_nonneg : 0 ≤ K.deficiency L := (worst_problem K L).2 zero_gap

theorem simulates_iff_deficiency :
    K.Simulates L ε ↔ K.deficiency L ≤ ε := by
  constructor
  · intro h
    obtain ⟨π,u,b,g⟩ := (worst_problem K L).1
    have p : 0 ≤ ε := by
      obtain ⟨F,t⟩ := h
      exact (tvDist_nonneg _ _).trans (t (Classical.arbitrary Θ))
    rw [g,sub_le_iff_le_add']
    exact h.bayes p π b
  intro e
  refine (bayes_iff (deficiency_nonneg.trans e)).mpr fun π u h => ?_
  exact sub_le_iff_le_add'.mp (((worst_problem K L).2 ⟨π,u,h,rfl⟩).trans e)

theorem best_simulation (K : Channel Θ Y ℝ) (L : Channel Θ Z ℝ) :
    IsLeast {ε | K.Simulates L ε} (K.deficiency L) :=
  ⟨simulates_iff_deficiency.mpr le_rfl,fun _ h => simulates_iff_deficiency.mp h⟩

theorem deficiency_zero :
    K.deficiency L = 0 ↔ K.BlackwellDominates L := by
  rw [← simulates_zero,simulates_iff_deficiency]
  exact ⟨fun h => h.le,fun h => h.antisymm deficiency_nonneg⟩

theorem deficiency_triangle [Nonempty A] (K : Channel Θ Y ℝ) (L : Channel Θ Z ℝ)
    (M : Channel Θ A ℝ) : K.deficiency M ≤ K.deficiency L + L.deficiency M :=
  simulates_iff_deficiency.mp (Simulates.trans (best_simulation K L).1 (best_simulation L M).1)

/-- An improved observation or an easier target can only lower
the uniform price of simulation. -/
theorem deficiency_mono {W : Type*} [Fintype W] [Nonempty W] {P : Channel Θ W ℝ}
    (l : K.BlackwellDominates M) (r : P.BlackwellDominates L) :
    K.deficiency L ≤ M.deficiency P := by
  have h := ((simulates_zero.mpr l).trans ((best_simulation M P).1 :
    M.Simulates P _)).trans (simulates_zero.mpr r)
  exact simulates_iff_deficiency.mp (by simpa only [zero_add,add_zero] using h)

theorem deficiency_congr [Nonempty A] {W : Type*} [Fintype W] [Nonempty W] {P : Channel Θ W ℝ}
    (l : K.BlackwellDominates M) (l' : M.BlackwellDominates K)
    (r : L.BlackwellDominates P) (r' : P.BlackwellDominates L) :
    K.deficiency L = M.deficiency P :=
  le_antisymm (deficiency_mono l r') (deficiency_mono l' r)

end Rati.Learning.Channel
