/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.AppendScore
import Rati.Condensation.BlockMasks

/-!
# The price of concatenating independent codes
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E F G S T X Y : Type} [Fintype E] [Fintype F] [Fintype G]
    {μ : Law E} {ν : Law F} {ρ : Law G} {k l : ℕ} {z : F → Fin k → E} {r : G → Fin l → E}
    (x : Bool → E → X) (h : ν.Push (μ.iid k) z) (g : ρ.Push (μ.iid l) r)
    (s : F → S) (t : G → T)

theorem prod_given (ν : Law F) (ρ : Law G) (f : F → X) (a : G → Y) :
    (ν.prod ρ).given (Prod.map s t) (Prod.map f a) = ν.given s f + ρ.given t a := by
  have u : (ν.prod ρ).H (fun w => (Prod.map s t w, Prod.map f a w)) =
      ν.H (fun w => (s w,f w)) + ρ.H (fun w => (t w,a w)) := by
    rw [← prod_H]
    apply H_congr
    rintro ⟨b,c⟩ ⟨d,e⟩
    simp only [Prod.map_apply,Prod.mk.injEq]
    exact and_and_and_comm
  rw [given,given,given,u,prod_H]
  ring

omit [Fintype E] [Fintype F] [Fintype G] in
private theorem report_append (i : Bool) :
    words (k+l) x i ∘ (Law.append E k l ∘ Prod.map z r) =
      Law.append X k l ∘ Prod.map (words k x i ∘ z) (words l x i ∘ r) := by
  funext w j
  obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective j
  rcases w with ⟨a,b⟩
  cases u <;> simp only [words,word,Function.comp_apply,Prod.map_apply,append_apply,
    Sum.elim_inl,Sum.elim_inr]

include h g in
theorem append_price :
    objective (ν.prod ρ) (fun i => words (k+l) x i ∘ (Law.append E k l ∘ Prod.map z r))
      (Prod.map s t) ≤
      objective ν (fun i => words k x i ∘ z) s + objective ρ (fun i => words l x i ∘ r) t := by
  have priv (i) : (ν.prod ρ).given (Prod.map s t)
      (words (k+l) x i ∘ (Law.append E k l ∘ Prod.map z r)) =
        ν.given s (words k x i ∘ z) + ρ.given t (words l x i ∘ r) := by
    rw [report_append,← prod_given]
    exact (ν.prod ρ).given_congr _ (fun _ _ => (Law.append X k l).injective.eq_iff)
  have joint : info (ν.prod ρ) (fun i => words (k+l) x i ∘ (Law.append E k l ∘ Prod.map z r)) =
      info ν (fun i => words k x i ∘ z) + info ρ (fun i => words l x i ∘ r) := by
    rw [info_pull (h.append_words g),info_pull h,info_pull g,info_words,info_words,info_words,
      Nat.cast_add,add_mul]
  rw [objective,priv,priv,joint,prod_H]
  have p := (show objective ν (fun i => words k x i ∘ z) s ≤ _ from le_rfl)
  have q := (show objective ρ (fun i => words l x i ∘ r) t ≤ _ from le_rfl)
  rw [objective,max_le_iff,max_le_iff] at p q
  exact max_le (max_le (add_le_add p.1.1 q.1.1) (add_le_add p.1.2 q.1.2))
    (by unfold objective; linarith only [p.2,q.2])

end Rati.Condensation.TwoReader.Experiment
