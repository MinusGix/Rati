/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExperimentRegion

/-!
# A bounded auxiliary with a deterministic output rule

The same Nd + 2 auxiliary labels suffice even if the desired
readout must be deterministic. For the covering argument the
underlying positive space can have at most N(Nd + 2) atoms.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E F X B D : Type} [Fintype E] [Fintype F] [Finite B] [Fintype D]
    {μ : Law E} {ν : Law F} {p : F → E} {x : Bool → E → X}
    {K : Channel E D ℝ} {v : ℝ}

theorem Dominated.readout (r : Dominated μ x K v) :
    ∃ (F B : Type) (_ : Fintype F) (_ : Fintype B) (ν : Law F)
        (p : F → E) (q : F → B) (h : ν.Push μ p) (d : B → D),
      price x h q ≤ v ∧ h.observe (d ∘ q) = K := by
  obtain ⟨F,B,i,j,ν,p,q,h,b,G,rfl⟩ := r
  obtain ⟨T,l,τ,d,r,u⟩ := h.simulate_rule q G
  let w := (ν.prod_fst τ).comp h
  refine ⟨_,_,inferInstance,inferInstance,_,_,_,w,d,?_,r⟩
  rw [price_rates] at b ⊢
  simpa only [← Function.comp_assoc,u] using b

theorem bounded_readout [Nonempty D] (h : ν.Push μ p) (q : F → B) (d : B → D) :
    ∃ (A : Type) (_ : Fintype A) (ρ : Law A) (r : A → E) (s : A → Alphabet E D)
        (w : ρ.Push μ r) (g : Alphabet E D → D),
      price x w s ≤ price x h q ∧ w.observe (g ∘ s) = h.observe (d ∘ q) := by
  classical
  let _ := Fintype.ofFinite B
  obtain ⟨A,i,ρ,r,s,w,f,b,u⟩ := reduce_with_map x h q (Channel.ofDet d)
  refine ⟨A,i,ρ,r,s,w,d ∘ f,b,?_⟩
  rw [← w.observe_map,← h.observe_map]
  exact u

def supportSize (N d : ℕ) := N * (N * d + 2)

theorem Dominated.small [Nonempty D] (r : Dominated μ x K v) :
    ∃ (A : Type) (_ : Fintype A) (ρ : Law A) (p : A → E) (q : A → Alphabet E D)
        (h : ρ.Push μ p) (d : Alphabet E D → D),
      Fintype.card A ≤ supportSize (Fintype.card E) (Fintype.card D) ∧
      price x h q ≤ v ∧ h.observe (d ∘ q) = K := by
  classical
  obtain ⟨_,_,_,_,_,_,q,h,d,b,e⟩ := r.readout
  obtain ⟨A,i,ρ,p,s,w,g,c,u⟩ := bounded_readout (x := x) h q d
  let y := fun a => (p a,s a)
  obtain ⟨τ,l⟩ := ρ.to_range y
  let z := fun a : range y => a.val.1
  let t := fun a : range y => a.val.2
  have k : τ.Push μ z := fun i => (l.mass z i).symm.trans (w i)
  refine ⟨_,_,τ,z,t,k,g,?_,?_,?_⟩
  · exact (Fintype.card_subtype_le _).trans_eq (by simp [Alphabet,supportSize])
  · apply le_trans _ (c.trans b)
    rw [price_rates,price_rates]
    dsimp only
    rw [← l.given z t,← l.given (x false ∘ z) t,← l.given (x true ∘ z) t]
    exact le_rfl
  refine Eq.trans ?_ (u.trans e)
  ext i j
  rw [k.observe_apply,w.observe_apply,← l.mass (fun a => (z a,(g ∘ t) a)) (i,j)]
  rfl

end Rati.Condensation.TwoReader.Experiment
