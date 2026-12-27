/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Deficiency

/-!
# Perturbing finite experiments in the comparison theorem
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Rati.Math

open Filter Topology

variable {X Y Z : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Fintype Z]

/-- Largest total variation between corresponding rows of two
tables with a common output alphabet. -/
def rowTV (K L : Channel X Y ℝ) : ℝ := finMax fun x => tvDist (K x) (L x)

theorem rowTV_self (K : Channel X Y ℝ) : K.rowTV K = 0 := by
  simp [rowTV,tvDist_self,finMax_const]

theorem rowTV_symm (K L : Channel X Y ℝ) : K.rowTV L = L.rowTV K :=
  congrArg finMax (funext fun _ => tvDist_symm _ _)

theorem deficiency_le_rowTV [Nonempty Y] (K L : Channel X Y ℝ) :
    K.deficiency L ≤ K.rowTV L := by
  classical
  apply simulates_iff_deficiency.mp
  refine ⟨Channel.id,fun x => ?_⟩
  rw [id_comp,tvDist_symm]
  exact le_finMax (fun i => tvDist (K i) (L i)) x

variable [Nonempty Y] [Nonempty Z]

theorem comparison_bound (K P : Channel X Y ℝ) (L Q : Channel X Z ℝ) :
    |K.deficiency L - P.deficiency Q| ≤ K.rowTV P + L.rowTV Q := by
  have t (a b : Channel X Y ℝ) (c d : Channel X Z ℝ) :
      a.deficiency c ≤ a.rowTV b + (b.deficiency d + d.rowTV c) :=
    (deficiency_triangle a b c).trans
      (add_le_add (deficiency_le_rowTV _ _) ((deficiency_triangle b d c).trans
        (add_le_add le_rfl (deficiency_le_rowTV _ _))))
  have h := t K P L Q
  have g := t P K Q L
  rw [rowTV_symm Q L] at h
  rw [rowTV_symm P K] at g
  rw [abs_le]
  constructor <;> linarith only [h,g]

variable {T : Type*} [TopologicalSpace T]
  {K P : T → Channel X Y ℝ} {L : T → Channel X Z ℝ}

omit [Nonempty Y] in
theorem continuous_rowTV (h : ∀ x y, Continuous fun t => K t x y)
    (g : ∀ x y, Continuous fun t => P t x y) :
    Continuous fun t => (K t).rowTV (P t) :=
  Continuous.finset_sup'_apply (f := fun x t => tvDist (K t x) (P t x)) Finset.univ_nonempty
    (fun _ _ => by unfold tvDist; fun_prop)

/-- Continuity includes channels with unused labels and all
changes in the set of optimal decision rules. -/
theorem continuous_deficiency (h : ∀ x y, Continuous fun t => K t x y)
    (g : ∀ x z, Continuous fun t => L t x z) :
    Continuous fun t => (K t).deficiency (L t) := by
  rw [continuous_iff_continuousAt]
  intro t
  have v := ((continuous_rowTV h (P := fun _ => K t) (fun _ _ => continuous_const)).add
    (continuous_rowTV g (P := fun _ => L t) (fun _ _ => continuous_const))).tendsto t
  simp only [Pi.add_apply,rowTV_self,add_zero] at v
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_const_nhds.squeeze v (fun _ => dist_nonneg) ?_
  intro s
  simp only [Real.dist_eq,Pi.add_apply]
  exact comparison_bound _ _ _ _

end Rati.Learning.Channel
