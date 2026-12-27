/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LocalSignal

/-!
# Adding an independent rule to a finite auxiliary
-/

noncomputable section
namespace Rati.Condensation.Law.Push
open Real Set Rati.Learning

variable {E F B D J : Type} [Fintype F] [Fintype E] [Fintype B] [Fintype D] [Fintype J]
  {μ : Law E} {ν : Law F} {p : F → E} (h : ν.Push μ p) (q : F → B)

theorem observe_seed (τ : Law J) (x : E) (a : B × J) :
    ((ν.prod_fst τ).comp h).observe (Prod.map q id) x a = h.observe q x a.1 * τ.p a.2 := by
  rw [observe_apply,h.observe_apply,div_mul_eq_mul_div]
  apply congrArg (· / μ.p x)
  have g := ν.prod_mass τ (fun i => (p i,q i)) id ((x,a.1),a.2)
  rw [τ.push_id] at g
  refine Eq.trans ?_ g
  apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ _
  rcases a with ⟨b,j⟩
  by_cases e : p u = x <;> by_cases r : q u = b <;> by_cases t : v = j <;>
    simp [e,r,t]

omit [Fintype B] in
theorem rule_law [Finite B] (G : Channel B D ℝ) :
    ∃ (T : Type) (_ : Fintype T) (τ : Law T) (d : B × T → D),
      ∀ b a, τ.mass (fun t => d (b,t)) a = G b a := by
  classical
  let _ := Fintype.ofFinite B
  have w : G.rules.prob ∈ Seed.weights (B → D) := by
    refine ⟨⟨G.rules.nonneg,G.rules.le_one⟩,mem_iInter.mpr fun i => ?_⟩
    cases i
    change Weighted.mass G.rules.prob (fun _ => ()) () = 1
    simpa [Weighted.mass] using G.rules.sum_eq_one
  obtain ⟨T,inst,τ,d,e⟩ := Seed.support w
  refine ⟨T,inst,τ,fun a => d a.2 a.1,fun b a => ?_⟩
  have r := τ.group_on d Finset.univ (fun _ => Finset.mem_univ _)
    (fun f => if f b = a then 1 else 0)
  rw [e] at r
  simpa [Law.mass,ProbDist.expect,mul_ite] using r.symm.trans
    (G.rules_expect b (fun z => if z = a then 1 else 0))

/-- A random postprocessing can be made deterministic on a
larger signal with exactly the same conditional entropies. -/
theorem simulate_rule (G : Channel B D ℝ) :
    ∃ (T : Type) (_ : Fintype T) (τ : Law T) (d : B × T → D),
      ((ν.prod_fst τ).comp h).observe (d ∘ Prod.map q id) = G.comp (h.observe q) ∧
      ∀ {A : Type} (x : F → A),
        (ν.prod τ).given (x ∘ Prod.fst) (Prod.map q id) = ν.given x q := by
  classical
  obtain ⟨T,inst,τ,d,r⟩ := rule_law G
  refine ⟨T,inst,τ,d,?_,fun x => ?_⟩
  · rw [← observe_map]
    ext x a
    simp only [Channel.comp_apply,Fintype.sum_prod_type,h.observe_seed,Channel.ofDet_apply,
      ← r,Law.mass,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : d (b,j) = a <;> simp [e,Ne.symm]
  change (ν.prod τ).given (x ∘ Prod.fst) (fun w => (q w.1,w.2)) = _
  rw [prod_given_pair]
  simp [← Finset.sum_mul,τ.p.sum_eq_one]

end Rati.Condensation.Law.Push
