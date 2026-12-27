/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Simulation
import Rati.Math.FiniteSeparation

/-!
# A finite convex certificate for approximate simulation
-/

noncomputable section
namespace Rati.Learning.Channel

open Set Rati.Math

variable {Θ Y Z : Type*} [Fintype Y] [Fintype Z] (K : Channel Θ Y ℝ) (ε : ℝ)

namespace Simulation

/-- Real tables within ε of some garbling of K. We also allow
signed target tables in this auxiliary set. -/
def near : Set (Θ × Z → ℝ) :=
  {w | ∃ G : Channel Y Z ℝ, ∀ x : Θ, ∑ z : Z, |w (x, z) - G.comp K x z| ≤ 2 * ε}

theorem convex_near : Convex ℝ (near (Z := Z) K ε) := by
  rintro w ⟨F,r⟩ v ⟨G,t⟩ a b ha hb h
  have e : 1 - b = a := by linarith only [h]
  let H : Channel Y Z ℝ := ⟨fun y => ProbDist.mix b hb (by linarith only [h,ha]) (F y) (G y)⟩
  refine ⟨H,fun x => ?_⟩
  have k (z : Z) : H.comp K x z = a * F.comp K x z + b * G.comp K x z := by
    simp only [H,comp_apply,ProbDist.mix_apply,e,mul_add,Finset.sum_add_distrib,
      Finset.mul_sum,mul_left_comm]
  calc
    _ ≤ a * ∑ z, |w (x, z) - F.comp K x z| +
        b * ∑ z, |v (x, z) - G.comp K x z| := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,k]
      rw [add_sub_add_comm,← mul_sub,← mul_sub]
      simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using
        abs_add_le (a * (w (x, z) - F.comp K x z)) (b * (v (x, z) - G.comp K x z))
    _ ≤ a * (2 * ε) + b * (2 * ε) := add_le_add (mul_le_mul_of_nonneg_left (r x) ha)
      (mul_le_mul_of_nonneg_left (t x) hb)
    _ = _ := by rw [← add_mul,h,one_mul]

/-- A vertex uses one deterministic reply and two actions for
each state. It moves ε units from one action to the other. -/
def vertex [DecidableEq Z] (d : (Y → Z) × (Θ → Z) × (Θ → Z)) (w : Θ × Z) :=
  (ofDet d.1).comp K w.1 w.2 + ε *
    (ofDet (R := ℝ) d.2.1 w.1 w.2 - ofDet (R := ℝ) d.2.2 w.1 w.2)

theorem vertex_near [DecidableEq Z] (p : 0 ≤ ε) :
    range (vertex (Z := Z) K ε) ⊆ near K ε := by
  rintro _ ⟨⟨d,g,f⟩,rfl⟩
  refine ⟨ofDet d,fun x => ?_⟩
  simp only [vertex,add_sub_cancel_left,abs_mul,abs_of_nonneg p,← Finset.mul_sum]
  have b : ∑ z, |ofDet (R := ℝ) g x z - ofDet (R := ℝ) f x z| ≤ 2 := by
    calc
      _ ≤ ∑ z, (ofDet (R := ℝ) g x z + ofDet (R := ℝ) f x z) := by
        refine Finset.sum_le_sum fun z _ => ?_
        simpa only [abs_of_nonneg ((ofDet (R := ℝ) g x).nonneg z),
          abs_of_nonneg ((ofDet (R := ℝ) f x).nonneg z)] using
          abs_sub ((ofDet (R := ℝ) g x) z) ((ofDet (R := ℝ) f x) z)
      _ = 2 := by
        rw [Finset.sum_add_distrib,ProbDist.sum_eq_one,ProbDist.sum_eq_one,one_add_one_eq_two]
  exact (mul_le_mul_of_nonneg_left b p).trans_eq (mul_comm _ _)

variable [Fintype Θ]

theorem score_ofDet [DecidableEq Z] (u : Θ → Z → ℝ) (d : Y → Z) :
    ((ofDet d).comp K).score u = K.payoff u d := by
  simp only [payoff,score,ProbDist.expect,comp_apply,ofDet_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp [mul_ite,ite_mul]

theorem vertex_score [Nonempty Z] [DecidableEq Z] (u : Θ × Z → ℝ) (d : Y → Z) :
    ∃ g f : Θ → Z,
      ∑ w, vertex K ε (d, g, f) w * u w =
        K.payoff (Function.curry u) d + ε * spread (Function.curry u) := by
  choose g hg using fun x => finMax_exists (Function.curry u x)
  choose f hf using fun x => finMin_exists (Function.curry u x)
  refine ⟨g,f,?_⟩
  rw [← score_ofDet]
  simp only [Fintype.sum_prod_type,vertex,add_mul,Finset.sum_add_distrib,
    score,spread,ProbDist.expect,Function.curry_apply]
  congr 1
  simp [← Finset.mul_sum,mul_assoc,sub_mul,ite_mul,Finset.sum_sub_distrib,hg,hf]

/-- A different decision can match each test. Finite separation
then gives one simulator that works for all states. -/
theorem of_scores [Nonempty Z] (L : Channel Θ Z ℝ) (p : 0 ≤ ε)
    (h : ∀ u : Θ → Z → ℝ, ∃ d, L.score u ≤ K.payoff u d + ε * spread u) :
    K.Simulates L ε := by
  classical
  let w : Θ × Z → ℝ := fun x => L x.1 x.2
  have r : w ∈ convexHull ℝ (range (vertex K ε (Θ := Θ) (Z := Z))) := by
    apply mem_hull_of_scores
    intro u
    obtain ⟨d,t⟩ := h (Function.curry u)
    obtain ⟨g,f,e⟩ := vertex_score K ε u d
    refine ⟨(d,g,f),?_⟩
    rw [e,Fintype.sum_prod_type]
    exact t
  obtain ⟨G,s⟩ := convexHull_min (vertex_near K ε p) (convex_near K ε) r
  refine ⟨G,fun x => ?_⟩
  have a := s x
  simp only [w] at a
  rw [tvDist]
  linarith only [a]

end Simulation

end Rati.Learning.Channel
