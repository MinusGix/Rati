/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.SourceProjection
import Rati.Condensation.SimulatedSignal

/-!
# A separate budget for each reader and for their union

The indices some i and none denote reader i and the union.
Each cost contains the common information rate and the private
conditional entropies of the readers in the coalition, minus
the entropy of its original observation.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E X F B D : Type} [Fintype E] [Fintype F] [Fintype D]
    {μ : Law E} {ν : Law F} {p : F → E} {x : Bool → E → X}
    {K : Channel E D ℝ} {r : Option Bool → ℝ} {v : ℝ}

def costs (x : Bool → E → X) (_ : ν.Push μ p) (q : F → B) : Option Bool → ℝ
  | some i => ν.given (x i ∘ p) q + (μ.H id - ν.given p q) - μ.H (x i)
  | none => ν.given (x false ∘ p) q + ν.given (x true ∘ p) q +
      (μ.H id - ν.given p q) - μ.H (reports x)

theorem costs_le (h : ν.Push μ p) (q : F → B) :
    costs x h q ≤ (fun _ => v) ↔ price x h q ≤ v := by
  rw [price_iff]
  constructor
  · exact fun a => ⟨a (some false),a (some true),a none⟩
  rintro ⟨l,k,j⟩ (_|(_|_))
  · exact j
  · exact l
  exact k

def Allocated (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ)
    (r : Option Bool → ℝ) : Prop :=
  ∃ (F B : Type) (_ : Fintype F) (_ : Fintype B) (ν : Law F)
      (p : F → E) (q : F → B) (h : ν.Push μ p),
    costs x h q ≤ r ∧ (h.observe q).BlackwellDominates K

theorem allocated_iff :
    Allocated μ x K (fun _ => v) ↔ Dominated μ x K v := by
  simp only [Allocated,Dominated,costs_le]

theorem Allocated.post {A : Type} [Fintype A] (h : Allocated μ x K r) (G : Channel D A ℝ) :
    Allocated μ x (G.comp K) r := by
  obtain ⟨F,B,i,j,ν,p,q,f,c,H,rfl⟩ := h
  exact ⟨F,B,i,j,ν,p,q,f,c,G.comp H,Channel.comp_assoc _ _ _⟩

theorem Allocated.with_label (a : Allocated μ x K r) :
    ∃ (F B : Type) (_ : Fintype F) (_ : Fintype B) (ν : Law F)
      (p : F → E) (q : F → B) (t : F → D) (h : ν.Push μ p),
      costs x h q ≤ r ∧ Function.FactorsThrough t q ∧ h.observe t = K := by
  obtain ⟨F,B,i,j,ν,p,q,h,c,G,rfl⟩ := a
  obtain ⟨J,_,τ,d,o,k⟩ := h.simulate_rule q G
  refine ⟨_,_,inferInstance,inferInstance,_,_,_,_,(ν.prod_fst τ).comp h,?_,
    fun _ _ e => congrArg d e,o⟩
  rintro (_|i)
  · simpa only [costs,← Function.comp_assoc,k] using c none
  simpa only [costs,← Function.comp_assoc,k] using c (some i)

theorem allocated_read [Finite B] {t : F → D} (h : ν.Push μ p) {q : F → B}
    (b : costs x h q ≤ r) (l : Function.FactorsThrough t q) :
    Allocated μ x (h.observe t) r := by
  classical
  let _ := Fintype.ofFinite B
  have := ν.nonempty.map t
  obtain ⟨g,e⟩ := (Function.factorsThrough_iff t).mp l
  exact ⟨F,B,_,_,ν,p,q,h,b,Channel.ofDet g,(h.observe_map q g).trans (congrArg _ e.symm)⟩

end Rati.Condensation.TwoReader.Experiment
