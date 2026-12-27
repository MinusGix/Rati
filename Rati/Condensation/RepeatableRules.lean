/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TableSeeds
import Rati.Condensation.BitFieldRows

/-!
# A single short random rule for an arbitrary finite channel

Sample the entire random decision rule, keeping only its support.
A rule has mass equal to a product of entries. Repeatability is
closed under these products.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Polynomial BitPoly Marginal
variable {E D : Type} [Fintype E] [Fintype D] {σ : Law Bool} {K : Channel E D ℝ}
    {Q : ℤ[X]} {p : ℝ}

theorem repeat_product (h : Consensus.Bias Q p) {y : E → ℝ} (a : ∀ e, RepeatValue Q p (y e)) :
    RepeatValue Q p (∏ e, y e) := by
  rw [repeat_iff_field h.irred h.root h.left]
  constructor
  · choose P v z using fun e => (a e).1
    refine ⟨∏ e, P e,by rw [map_prod]; simp only [v],fun b x l r => ?_⟩
    rw [map_prod]
    exact Finset.prod_pos fun e m => z e (Finset.prod_ne_zero_iff.mp b _ m) x l r
  exact prod_mem fun e _ => ((repeat_iff_field h.irred h.root h.left).mp (a e)).2

omit [Fintype E] in
theorem short_rules [Finite E] (h : Consensus.Bias Q (σ.p true))
    (a : ∀ e d, RepeatValue Q (σ.p true) (K e d)) :
    ∃ (T : Type) (_ : Fintype T) (κ : Law T), ShortSeeds σ κ ∧
      ∀ e, ∃ g : T → D, κ.mass g = (K e : D → ℝ) := by
  classical
  let _ := Fintype.ofFinite E
  let S := {f : E → D // 0 < K.rules f}
  have m (v : (E → D) → ℝ) : ∑ f : S, K.rules f.val * v f.val = K.rules.expect v := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun i => 0 < K.rules i)) (fun _ => by simp)
      (fun i => K.rules i * v i),Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (K.rules.nonneg i).eq_or_lt with b|b
    · simp [← b]
    simp [b]
  let κ : Law S := ⟨⟨fun f => K.rules f.val,fun _ => K.rules.nonneg _,
    by simpa using m (fun _ => 1)⟩,fun f => f.property⟩
  refine ⟨S,inferInstance,κ,Table.repeatable_short h (fun f => ?_),fun e => ⟨fun f => f.val e,?_⟩⟩
  · exact repeat_product h (fun i => a i (f.val i))
  funext d
  have g := (m (fun f => if f e = d then 1 else 0)).trans
    (K.rules_expect e (fun y => if y = d then 1 else 0))
  simpa [κ,Law.mass,ProbDist.expect,mul_ite] using g

end Rati.Condensation.TwoReader.Experiment
