/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRefinedDecision
import Rati.Condensation.ParityTernaryRigid

/-!
# The smallest experiment exhibiting the prediction jump
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority
variable {E X S : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool} {s : E → S}

/-- Two optimal messages on one experiment. The first allows both
forecasts below eight percent error with one rule. The second keeps
every forecast above 39.1 percent on either target. -/
def Split (n : Noise) (μ : Law E) (x : Bool → E → X) (b : E → Bool × Bool) : Prop :=
  ∃ (G T : Type) (g : E → G) (t : E → T),
    objective μ x g = optimum n ∧ objective μ x t = optimum n ∧
    (∃ d, ∀ i, μ.error (Words.read i ∘ b) g d < 0.08) ∧
    ∀ i d, 0.391 < μ.error (Words.read i ∘ b) t d

/-- The large separation occurs precisely at the crossing and exactly
on those experiments which admit the two tests. -/
theorem Experiment.split_iff (e : Experiment n μ x b) :
    Split n μ x b ↔ n.p = star.p ∧ Fits n μ x b := by
  have low (a : n.p ≤ star.p) : n.p / 2 < 0.08 := by
    have k : star.p < 0.16 := star.noise.2.trans (by norm_num [pHi])
    linarith only [k,a]
  constructor
  · rintro ⟨_,_,g,t,eg,et,⟨d,good⟩,bad⟩
    have lo : n.p ≤ star.p := by
      rcases e.optimal_iff_shared.mp eg with ⟨lo,_⟩|⟨hi,f⟩
      · exact lo
      linarith only [good false,e.flag_error hi f false d]
    rcases e.optimal_iff_shared.mp et with ⟨_,gate⟩|⟨hi,i,u,v,h,_⟩
    · obtain ⟨f,r⟩ := e.gate_prediction gate
      linarith only [low lo,bad false f,(r false).1]
    exact ⟨lo.antisymm hi,i,u,v,h⟩
  rintro ⟨hp,i,u,v,h⟩
  let g := gate true ∘ b
  have gateForm : ∃ j, ∀ w v, g w = g v ↔ gate j (b w) = gate j (b v) :=
    ⟨true,fun _ _ => Iff.rfl⟩
  have flags : Flags n μ x b (announce u v) := ⟨i,u,v,h,fun _ _ => Iff.rfl⟩
  obtain ⟨d,r⟩ := e.gate_prediction gateForm
  exact ⟨_,_,g,announce u v,e.optimal_iff_shared.mpr (Or.inl ⟨hp.le,gateForm⟩),
    e.optimal_iff_shared.mpr (Or.inr ⟨hp.ge,flags⟩),
    ⟨d,fun j => (r j).1.trans_lt (low hp.le)⟩,e.flag_error hp.ge flags⟩

/-- Adding any number of hidden copies of the worlds changes nothing. -/
theorem Experiment.split_pull {D : Type} [Fintype D] {ρ : Law D} {p : D → E}
    (e : Experiment n μ x b) (push : ρ.Push μ p) :
    Split n ρ (fun i => x i ∘ p) (b ∘ p) ↔ Split n μ x b := by
  rw [(e.pull push).split_iff,e.split_iff]
  apply and_congr_right
  intro _
  refine ⟨Fits.descend push,?_⟩
  rintro ⟨i,u,v,l,r,k⟩
  have m (f : E → Bool) (j a : Bool) :
      markRate ρ (b ∘ p) j (f ∘ p) a = markRate μ b j f a :=
    congrArg (2 * ·) (push.mass (fun w => (Words.read j (b w),f w)) (a,true))
  exact ⟨i,u ∘ p,v ∘ p,fun _ _ h => l h,fun _ _ h => r h,by simpa only [m]⟩

open Ternary

/-- Sharp minimum size of the same-source prediction separation. -/
theorem least_split (n : Noise) (hp : n.p = star.p) :
    IsLeast {k : ℕ | ∃ (F Y : Type) (_ : Fintype F) (ρ : Law F)
      (y : Bool → F → Y) (p : F → Bool × Bool), Experiment n ρ y p ∧
      Split n ρ y p ∧ Fintype.card F = k} 9 := by
  constructor
  · have h := experiment n hp.ge false true
    exact ⟨Space,Letter,inferInstance,_,_,_,h,h.split_iff.mpr
      ⟨hp,false,_,_,tests n hp.ge false true⟩,nine⟩
  rintro k ⟨_,_,_,_,_,_,e,t,rfl⟩
  obtain ⟨_,i,u,v,h⟩ := e.split_iff.mp t
  obtain ⟨_,_,p,_⟩ := h.project e hp.ge
  exact p.size

end Rati.Condensation.NoisyParity.Refined
