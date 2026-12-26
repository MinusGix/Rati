/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BlockRefinement

/-!
# Independent private masks have no asymptotic benefit
-/

noncomputable section
namespace Rati.Condensation
open Real Filter Topology

theorem Law.prod_H {E F X Y : Type} [Fintype E] [Fintype F] (μ : Law E)
    (ν : Law F) (x : E → X) (y : F → Y) :
    (μ.prod ν).H (Prod.map x y) = μ.H x + ν.H y := by
  rw [← (μ.prod_fst ν).H x,← (μ.prod_snd ν).H y]
  unfold Law.H
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ _
  rw [Law.prod_mass,(μ.prod_fst ν).mass x,(μ.prod_snd ν).mass y]
  change _ * -log (μ.mass x (x a) * ν.mass y (y b)) =
    _ * -log (μ.mass x (x a)) + _ * -log (ν.mass y (y b))
  rw [log_mul (μ.mass_pos x a).ne' (ν.mass_pos y b).ne']
  ring

namespace TwoReader
variable {E F X Y U V : Type} [Fintype E] [Fintype F] [Fintype U] [Fintype V]
    (μ : Law E) (x : Bool → E → X)

theorem info_words (n : ℕ) : info (μ.iid n) (words n x) = n * info μ x := by
  rw [info,info,joint_reports,joint_reports,reports_words]
  simp only [words,Law.iid_H]
  ring

/-- Lossless refinement for mutual information preserves the
asymptotic excess, although it can improve the one-pair value. -/
theorem singleRate_refinement {ν : Law F} {p : F → E} {y : Bool → F → Y}
    (push : ν.Push μ p) (refines : ∀ i, Function.FactorsThrough (x i ∘ p) (y i))
    (same : info ν y ≤ info μ x) : singleRate ν y = singleRate μ x := by
  have limit := refined_limit (μ := μ) (x := x) (fun n => ν.iid n) (fun n => Law.word n p)
    (fun n => words n y) (fun n => push.iid n)
    (fun _ i _ _ h => funext fun j => refines i (congrFun h j))
    (fun n => by rw [info_words,info_words];exact mul_le_mul_of_nonneg_left same (by positivity))
  exact tendsto_nhds_unique (block_limit ν y) limit

/-- Each private mask can be recovered from that reader's observation.
The sum type just gives the two observations a common alphabet. -/
def masked (x : Bool → E → X) (i : Bool) (w : E × U × V) : X × (U ⊕ V) :=
  (x i w.1, if i then Sum.inr w.2.2 else Sum.inl w.2.1)

theorem info_masked (α : Law U) (β : Law V) :
    info (μ.prod (α.prod β)) (masked x) = info μ x := by
  let ν := μ.prod (α.prod β)
  have left : ν.H (masked x false) = μ.H (x false) + α.H id := by
    refine (ν.H_congr (g := Prod.map (x false) Prod.fst) (by simp [masked])).trans ?_
    rw [Law.prod_H,show (α.prod β).H Prod.fst = α.H id from (α.prod_fst β).H id]
  have right : ν.H (masked x true) = μ.H (x true) + β.H id := by
    refine (ν.H_congr (g := Prod.map (x true) Prod.snd) (by simp [masked])).trans ?_
    rw [Law.prod_H,show (α.prod β).H Prod.snd = β.H id from (α.prod_snd β).H id]
  have joint : ν.H (reports (masked x)) = μ.H (reports x) + (α.H id + β.H id) := by
    refine (ν.H_congr (g := Prod.map (reports x) (Prod.map id id)) ?_).trans ?_
    · rintro ⟨a,u,v⟩ ⟨b,w,z⟩
      simp only [reports,masked,Prod.map_apply,Prod.mk.injEq,Bool.false_eq_true,ite_false,
        ite_true,Sum.inl.injEq,Sum.inr.injEq,id_eq]
      exact and_and_and_comm
    rw [Law.prod_H,Law.prod_H]
  change info ν _ = _
  rw [info,info,joint_reports,joint_reports,left,right,joint]
  ring

/-- The mask alphabets and laws may vary arbitrarily with block
length. One private draw per reader can contain an entire mask word. -/
theorem masked_limit {A B : ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    (α : ∀ n, Law (A n)) (β : ∀ n, Law (B n)) :
    Tendsto (fun n : ℕ =>
      ((μ.iid n).prod ((α n).prod (β n))).bestExcess (masked (words n x)) / n)
      atTop (𝓝 (singleRate μ x)) :=
  refined_limit (μ := μ) (x := x) (fun n => (μ.iid n).prod ((α n).prod (β n)))
    (fun _ => Prod.fst) (fun n => masked (words n x))
    (fun _ => Law.prod_fst _ _) (fun _ _ _ _ h => congrArg Prod.fst h)
    (fun _ => (info_masked _ _ _ _).le)

end TwoReader

end Rati.Condensation
