/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.AuxiliaryMinimum

/-!
# Cost and finite decision problems for two readers
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

variable {E X J A B F : Type} [Fintype E] [Fintype F]
    (μ : Law E) (x : Bool → E → X) (loss : J → X × X → A → ℝ)

/-- The action must be a function of the common auxiliary. Its
expected losses are specified exactly, one for each test j. -/
def Feasible (v : ℝ) (t : J → ℝ) : Prop :=
  ∃ (F : Type) (_ : Fintype F) (ν : Law F) (p : F → E) (B : Type) (q : F → B) (d : B → A),
    ν.Push μ p ∧ tension ν (fun i => x i ∘ p) q ≤ v ∧
    ∀ j, ν.p.expect (fun a => loss j (reports x (p a)) (d (q a))) = t j

variable {μ x loss} {v : ℝ} {t : J → ℝ} [Fintype J]

/-- With m tests it suffices to use N + 2 + m labels. The bound is
independent of the action alphabet. -/
abbrev TestLabels (E J : Type) [Fintype E] [Fintype J] :=
  Fin (Fintype.card E + 2 + Fintype.card J)

theorem Feasible.finite (ok : Feasible μ x loss v t) :
    ∃ (F : Type) (_ : Fintype F) (ν : Law F) (p : F → E)
        (q : F → TestLabels E J) (d : TestLabels E J → A),
      ν.Push μ p ∧ tension ν (fun i => x i ∘ p) q ≤ v ∧
      ∀ j, ν.p.expect (fun a => loss j (reports x (p a)) (d (q a))) = t j := by
  obtain ⟨F,_,ν,p,B,q,d,h,b,e⟩ := ok
  obtain ⟨G,_,ρ,r,s,f,k,le,same⟩ := reduce_auxiliary_costs x h q
    (fun j u i => loss j (reports x u) (d i)) (L := TestLabels E J) (by simp [TestLabels])
  exact ⟨G,inferInstance,ρ,r,s,d ∘ f,k,le.trans b,fun j => (same j).trans (e j)⟩

variable (μ x loss)

def tableLoss (d : TestLabels E J → A) (w : E × TestLabels E J → ℝ) : J → ℝ :=
  fun j => ∑ a, w a * loss j (reports x a.1) (d a.2)

/-- All actual cost and loss vectors of bounded-alphabet experiments.
The cost can be lower than the allowed budget. -/
def experiments : Set (ℝ × (J → ℝ)) :=
  ⋃ d : TestLabels E J → A, (fun w => (tableTension μ x w,tableLoss x loss d w)) ''
    Weighted.allowed μ Prod.fst

theorem experiments_compact [Finite A] : IsCompact (experiments μ x loss) := by
  classical
  let := Fintype.ofFinite A
  apply isCompact_iUnion
  intro d
  apply (Weighted.compact μ Prod.fst).image
  apply (continuous_table μ x).prodMk
  unfold tableLoss
  fun_prop

theorem feasible_iff {v : ℝ} {t : J → ℝ} :
    Feasible μ x loss v t ↔ ∃ c ≤ v, (c,t) ∈ experiments μ x loss := by
  constructor
  · intro ok
    obtain ⟨F,_,ν,p,q,d,h,b,k⟩ := ok.finite
    let e := fun a => (p a,q a)
    have law : ν.Push μ (Prod.fst ∘ e) := h
    have eq : tableTension μ x (ν.mass e) = tension ν (fun i => x i ∘ p) q :=
      table_eq x (e := e) (w := ν.mass e) law (fun _ => rfl)
    refine ⟨_,b,mem_iUnion.mpr ⟨d,ν.mass e,Weighted.pad (e := e) law,?_⟩⟩
    refine Prod.ext eq (show tableLoss x loss d (ν.mass e) = t from ?_)
    funext j
    refine Eq.trans ?_ (k j)
    exact ν.group_on e Finset.univ (fun _ => Finset.mem_univ _)
      (fun a => loss j (reports x a.1) (d a.2))
  rintro ⟨c,le,h⟩
  obtain ⟨d,w,hw,e⟩ := mem_iUnion.mp h
  obtain ⟨F,_,ν,s,_,law,m⟩ := Weighted.restrict hw
  have cost := congrArg Prod.fst e
  have risk := congrArg Prod.snd e
  refine ⟨F,inferInstance,ν,Prod.fst ∘ s,_,Prod.snd ∘ s,d,law,
    ((table_eq x law m).symm.trans cost).trans_le le,fun j => ?_⟩
  refine Eq.trans ?_ (congrFun risk j)
  change _ = tableLoss x loss d w j
  rw [← show ν.mass s = w from funext m]
  exact (ν.group_on s Finset.univ (fun _ => Finset.mem_univ _)
    (fun a => loss j (reports x a.1) (d a.2))).symm

variable {μ x loss}

omit [Fintype J] in
/-- Taking limits does not enlarge the achievable region, even if
the extension and the decision rule change with the tolerance. -/
theorem feasible_closed [Finite A] [Finite J]
    (h : ∀ ε : ℝ, 0 < ε → ∃ y, Feasible μ x loss (v+ε) y ∧ ∀ j, |y j-t j| ≤ ε) :
    Feasible μ x loss v t := by
  let := Fintype.ofFinite J
  let f := fun z : ℝ × (J → ℝ) => max (z.1-v) (dist z.2 t)
  have near (ε : ℝ) (he : 0 < ε) : ∃ z ∈ experiments μ x loss, f z ≤ ε := by
    obtain ⟨y,u,w⟩ := h ε he
    obtain ⟨c,b,k⟩ := (feasible_iff _ _ _).mp u
    exact ⟨_,k,max_le (by dsimp; linarith only [b]) ((dist_pi_le_iff he.le).mpr
      fun j => by rw [Real.dist_eq]; exact w j)⟩
  obtain ⟨a,b,_⟩ := near 1 one_pos
  obtain ⟨z,hz,opt⟩ := (experiments_compact μ x loss).exists_isMinOn ⟨a,b⟩
    (show Continuous f by unfold f; fun_prop).continuousOn
  have k : f z ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨u,hu,l⟩ := near ε he
    exact (opt hu).trans (by simpa using l)
  obtain ⟨le,d⟩ := max_le_iff.mp k
  have eq := dist_eq_zero.mp (d.antisymm dist_nonneg)
  exact (feasible_iff _ _ _).mpr ⟨z.1,sub_nonpos.mp le,by rw [← eq]; exact hz⟩

end Rati.Condensation.TwoReader
