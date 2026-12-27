/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LabelMap

/-!
# Printing a common fact and an independent tag

A deterministic function of the common word must supply tags
which are independent on each tested tuple, including independence
from all the common values on that tuple.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F J X D Y : Type} [Fintype E] [Fintype F] [Fintype J] [Fintype D]
    {μ : Law E} {ν : Law F} {σ : Law J} {κ : Law D}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {j : E → J} {y : Bool → F → Y} {v : ℝ}

def withTag (μ : Law E) (j : E → J) (κ : Law D) :=
  (μ.prod_fst κ).observe (Prod.map j id)

theorem tag_decisions (μ : Law E) (j : E → J) (κ : Law D) :
    (μ.push_id.observe j).decisions = (withTag μ j κ).decisions := by
  apply (fact_decisions j (μ.prod_fst κ)).mpr
  refine ⟨((μ.prod κ).given_zero_iff _ _).mpr (fun _ _ e => congrArg Prod.fst e),?_⟩
  change _ ≤ (μ.prod κ).given Prod.fst (fun w => (j w.1,w.2))
  rw [prod_given_pair]
  simp only [← Finset.sum_mul,κ.p.sum_eq_one,one_mul]
  exact le_rfl

theorem full_tag (μ : Law E) (x : Bool → E → X) (j : E → J) (κ : Law D) (b : 0 < n) :
    ExactCode μ x (withTag μ j κ) n n v ↔ objective μ x j + κ.H id ≤ v := by
  rw [withTag,exact_full_iff x _ _ b,objective_difference x (tag_decisions μ j κ).symm,
    prod_H,add_sub_cancel_left]
  rfl

/-- Exact local randomness supplied by a deterministic function of
the word itself. -/
def Supplies (σ : Law J) (κ : Law D) (n r : ℕ) :=
  ∃ f : (Fin n → J) → Fin n → D,
    Tuples (σ.iid n) (fun w i => (w i,f w i)) (σ.prod κ) id r

theorem supplies_iff (u : μ.Push σ j) :
    LabelMap σ (μ.prod κ) (j ∘ Prod.fst) (Prod.map j id) n r ↔ Supplies σ κ n r := by
  have e := u.prod_right κ
  constructor
  · rintro ⟨q,b⟩
    refine ⟨fun w i => (q w i).2,fun {k} {i} l v a => ?_⟩
    exact ((b l v).map (word k (fun w => (w.1,w.2.2))) a).trans
      ((e.iid k).mass (word k id) a)
  rintro ⟨f,b⟩
  refine ⟨fun w i => (w i,f w i),fun {k} {i} l v a => ?_⟩
  let t := fun w : J × D => (w.1,w)
  exact ((b l v).map (word k t) a).trans ((e.iid k).mass (word k t) a).symm

theorem tag_iff_on {h : ν.Push (μ.iid n) z} (u : μ.Push σ j)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (f : ∀ i, FactorsThrough (words n x i ∘ z) (y i))
    (same : info ν y ≤ info (μ.iid n) (words n x)) :
    ExactCodeOn h y (withTag μ j κ) r 0 ↔ Supplies σ κ n r :=
  (labelMap_iff (μ.prod_fst κ) u (tag_decisions μ j κ) read common f same).trans
    (supplies_iff u)

theorem both_info (μ : Law E) : info μ (fun _ => id) = μ.H id := by
  have e : μ.H (reports (fun _ : Bool => (id : E → E))) = μ.H id :=
    μ.H_congr (by simp [reports])
  rw [info,joint_reports,e,add_sub_cancel_right]

theorem tag_iff :
    ExactCode μ (fun _ => id) (withTag μ id κ) n r 0 ↔ Supplies μ κ n r :=
  (exact_on_id.symm).trans (tag_iff_on μ.push_id (fun _ _ _ e => e) (both_info μ)
    (fun _ _ _ e => e) le_rfl)

theorem both_objective (μ : Law E) : objective μ (fun _ => id) id = 0 := by
  simp only [objective,both_info,(μ.given_zero_iff id id).mpr (fun _ _ e => e),
    add_zero,sub_self,max_self]

end Rati.Condensation.TwoReader.Experiment
