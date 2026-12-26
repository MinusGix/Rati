/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BlockMasks
import Rati.Condensation.ConditionalCharge
import Rati.Condensation.Sparsify

/-!
# Reweighting one private draw at fixed information
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Private
open Real Set Rati.Learning Law

variable {E X U V A B S J : Type} [Fintype E] [Fintype U] [Fintype V]
  [Fintype A] [Fintype B] [Fintype J]

/-- Select a small positive support and keep two specified charges and
any requested moments exactly. A third charge can only decrease. -/
theorem select (α : Law U) (a b c : U → ℝ) (g : J → U → ℝ) :
    ∃ (A : Type) (_ : Fintype A) (τ : Law A) (e : A → U),
      Fintype.card A ≤ Fintype.card J + 3 ∧
      τ.p.expect (a ∘ e) = α.p.expect a ∧ τ.p.expect (b ∘ e) = α.p.expect b ∧
      τ.p.expect (c ∘ e) ≤ α.p.expect c ∧
      ∀ j, τ.p.expect (g j ∘ e) = α.p.expect (g j) := by
  let f (u : U) : Option (Bool ⊕ J) → ℝ
    | none => 1
    | some (.inl false) => a u
    | some (.inl true) => b u
    | some (.inr j) => g j u
  obtain ⟨A,_,e,t,size,pos,eq,le⟩ := sparsify f c none (fun _ => rfl) α.p α.pos
  let τ : Law A := {
    p := {
      prob := t
      nonneg := fun j => (pos j).le
      sum_eq_one := by simpa [f,α.p.sum_eq_one] using eq none }
    pos := pos }
  refine ⟨A,inferInstance,τ,e,?_,eq (some (.inl false)),eq (some (.inl true)),le,
    fun j => eq (some (.inr j))⟩
  simp only [Fintype.card_option,Fintype.card_sum,Fintype.card_bool] at size
  omega

/-- Apply the linear bounds to the original conditional surprises.
If the right marginal is unchanged, the three excesses all decrease
weakly. No independence is needed in this step. -/
theorem objective_le {D F Y : Type} [Fintype D] [Fintype F]
    {ρ : Law D} {ν : Law F} {x : Bool → D → X} {y : Bool → F → Y}
    (e : F → D) (s : D → S)
    (fine : ∀ i, Function.FactorsThrough (x i ∘ e) (y i))
    (right : ν.H (x true ∘ e) = ρ.H (x true))
    (info_le : info ν y ≤ info ρ x)
    (a : ν.p.expect (ρ.charge s (x false) ∘ e) ≤ ρ.p.expect (ρ.charge s (x false)))
    (b : ν.p.expect (ρ.charge s (x true) ∘ e) ≤ ρ.p.expect (ρ.charge s (x true)))
    (c : ν.p.expect (ρ.charge (x true) s ∘ e) ≤ ρ.p.expect (ρ.charge (x true) s)) :
    objective ν y (s ∘ e) ≤ objective ρ x s := by
  have L := (ν.given_le (s ∘ e) (fine false)).trans
    ((ρ.given_le_charge ν e s (x false)).trans (a.trans_eq (ρ.expect_charge _ _)))
  have cond := ν.given_le (s ∘ e) (fine true)
  have R := cond.trans
    ((ρ.given_le_charge ν e s (x true)).trans (b.trans_eq (ρ.expect_charge _ _)))
  have T := (ρ.given_le_charge ν e (x true) s).trans (c.trans_eq (ρ.expect_charge _ _))
  unfold objective
  apply max_le_max (max_le_max L R)
  linarith only [L,T,info_le,cond,right,ρ.given_swap s (x true),
    ν.given_swap (s ∘ e) (x true ∘ e)]

/-- Expectation over the source and the second mask at a fixed
realization of the first mask. -/
def row (μ : Law E) (β : Law V) (f : E × U × V → ℝ) (u : U) :=
  μ.p.expect fun w => β.p.expect fun v => f (w,u,v)

theorem rows (μ : Law E) (α : Law U) (β : Law V) (f : E × U × V → ℝ) :
    (μ.prod (α.prod β)).p.expect f = α.p.expect (row μ β f) := by
  simp only [row,ProbDist.expect,Fintype.sum_prod_type,Law.prod_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro v _
  ring

end Rati.Condensation.TwoReader.Private
