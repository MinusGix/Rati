/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ComparisonTables
import Rati.Condensation.AccountRates

/-!
# A finite alphabet for simulating an arbitrary target

An n-state source and an m-output target need at most nm + 2 labels,
including on the optimal boundary. Only m - 1 probabilities per row
need to be preserved.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E F B X D : Type} [Fintype E] [Fintype F] [Fintype B] [Fintype D]
    {μ : Law E} {ν : Law F} {p : F → E}
    (x : Bool → E → X) (h : ν.Push μ p) (q : F → B)

abbrev Alphabet (E D : Type) [Fintype E] [Fintype D] :=
  Fin (Fintype.card E * Fintype.card D + 2)

open Classical in
private theorem joint (G : Channel B D ℝ) (a : E) (d : D) :
    ν.p.expect (fun i => if p i = a then G (q i) d else 0) =
      μ.p a * G.comp (h.observe q) a d := by
  refine (h.observe_weighted q (fun i b => if i = a then G b d else 0) id).symm.trans ?_
  simp only [Channel.comp_apply,Channel.payoff,Channel.score,Channel.weighted,
    ProbDist.expect,id_eq,mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,Finset.mul_sum]
  simp only [mul_left_comm]

variable [Nonempty D]

/-- Each retained label uses a row of the original postprocessing.
In particular deterministic rules stay deterministic. -/
theorem reduce_accounts (G : Channel B D ℝ) :
    ∃ (A : Type) (_ : Fintype A) (ρ : Law A) (r : A → E) (s : A → Alphabet E D)
        (w : ρ.Push μ r) (f : Alphabet E D → B),
      costs x w s ≤ costs x h q ∧
      (⟨fun j => G (f j)⟩ : Channel (Alphabet E D) D ℝ).comp (w.observe s) =
        G.comp (h.observe q) := by
  classical
  let d := Classical.arbitrary D
  let M := Finset.univ.erase d
  let c := fun (i : E × ↥M) (a : E) (b : B) => if a = i.1 then G b i.2 else 0
  have size : Fintype.card E + 2 + Fintype.card (E × ↥M) ≤ Fintype.card (Alphabet E D) := by
    simp only [M,Alphabet,Fintype.card_fin,Fintype.card_prod,Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ d),Finset.card_univ]
    have z : Fintype.card E * (Fintype.card D - 1) + Fintype.card E =
        Fintype.card E * Fintype.card D := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (Fintype.card_pos (α := D))]
    omega
  obtain ⟨A,i,ρ,r,s,f,w,priv,u,_,keep⟩ := reduce_conditionals x id h q c size
  let H : Channel (Alphabet E D) D ℝ := ⟨fun j => G (f j)⟩
  refine ⟨A,i,ρ,r,s,w,f,?_,?_⟩
  · dsimp only [Function.id_comp] at u
    rintro (_|j) <;> simp only [costs,priv] <;> gcongr
  change H.comp (w.observe s) = G.comp (h.observe q)
  ext a b
  have t (v) (hv : v ∈ M) : H.comp (w.observe s) a v = G.comp (h.observe q) a v :=
    mul_left_cancel₀ (μ.pos _).ne'
      (((joint w s H a v).symm.trans (keep (a,⟨v,hv⟩))).trans (joint h q G a v))
  by_cases e : b = d
  · subst b
    have l := (H.comp (w.observe s) a).sum_eq_one.trans
      (G.comp (h.observe q) a).sum_eq_one.symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d),
      ← Finset.add_sum_erase _ (fun j => G.comp (h.observe q) a j) (Finset.mem_univ d),
      Finset.sum_congr (s₁ := M) rfl t] at l
    exact add_right_cancel l
  exact t b (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩)

theorem reduce_with_map (G : Channel B D ℝ) :
    ∃ (A : Type) (_ : Fintype A) (ρ : Law A) (r : A → E) (s : A → Alphabet E D)
        (w : ρ.Push μ r) (f : Alphabet E D → B),
      price x w s ≤ price x h q ∧
      (⟨fun j => G (f j)⟩ : Channel (Alphabet E D) D ℝ).comp (w.observe s) =
        G.comp (h.observe q) := by
  obtain ⟨A,i,ρ,r,s,w,f,b,u⟩ := reduce_accounts x h q G
  refine ⟨A,i,ρ,r,s,w,f,?_,u⟩
  rw [max_costs,max_costs]
  exact max_le_max (max_le_max (b _) (b _)) (b _)

/-- Preserve the actual output channel of a postprocessing, with
weakly lower price and an alphabet independent of the input code. -/
theorem reduce (G : Channel B D ℝ) :
    ∃ (A : Type) (_ : Fintype A) (ρ : Law A) (r : A → E) (s : A → Alphabet E D)
        (w : ρ.Push μ r) (H : Channel (Alphabet E D) D ℝ),
      price x w s ≤ price x h q ∧ H.comp (w.observe s) = G.comp (h.observe q) := by
  obtain ⟨A,i,ρ,r,s,w,f,b,u⟩ := reduce_with_map x h q G
  exact ⟨A,i,ρ,r,s,w,⟨fun j => G (f j)⟩,b,u⟩

end Rati.Condensation.TwoReader.Experiment
