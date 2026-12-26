/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ContinuousMinimum
import Rati.Condensation.ObservationLaw

/-!
# Sampling a second finite experiment through a shared observation
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E F K X : Type} [Fintype E] [Fintype F] [Fintype K]
    {μ : Law E} {ν : Law F} {f : E → X} {g : F → X}

/-- Add the same independent coordinate to both experiments. -/
theorem Push.prod_right {p : E → F} (h : μ.Push ν p) (κ : Law K) :
    (μ.prod κ).Push (ν.prod κ) (Prod.map p id) := by
  intro v
  rw [prod_mass,h,κ.push_id]
  rfl

/-- Reconstruct the whole second experiment from a shared observation
and an independent finite seed. The reconstruction depends on the first
experiment only through the specified observation. -/
theorem SameLaw.independent_seed (h : μ.SameLaw f ν g) :
    ∃ (T : Type) (_ : Fintype T) (τ : Law T) (draw : E × T → F),
      (μ.prod τ).Push ν draw ∧ (∀ z, g (draw z) = f z.1) ∧
      Function.FactorsThrough draw (Prod.map f id) := by
  classical
  let a : E → range g := fun w => ⟨f w,h.realize w⟩
  obtain ⟨ρ,p⟩ := ν.to_range g
  have q : μ.Push ρ a := by
    intro z
    rw [← p z,show μ.mass a z = μ.mass f z.val by
      simp [mass,a,Subtype.ext_iff],h]
    simp [mass,rangeFactorization,Subtype.ext_iff]
  obtain ⟨T,_,τ,r,k,e⟩ := p.independent_seed
  refine ⟨T,inferInstance,τ,r ∘ Prod.map a id,(q.prod_right τ).comp k,
    fun z => congrArg Subtype.val (e (Prod.map a id z)),?_⟩
  intro b c eq
  exact congrArg r (Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (congrArg (@Prod.snd X T) eq))

/-- Cross entropy is sharp only at equality of the two distributions.
Only their supports need to be finite. -/
theorem relative_entropy (μ : Law E) (f : E → X) (ν : Law F) (g : F → X)
    (sub : range f ⊆ range g) :
    μ.H f ≤ μ.p.expect (fun w => -log (ν.mass g (f w))) ∧
      (μ.H f = μ.p.expect (fun w => -log (ν.mass g (f w))) ↔ μ.SameLaw f ν g) := by
  classical
  choose e he using fun w => show ∃ v, g v = f w from sub ⟨w,rfl⟩
  have a := ν.given_charge μ e g (fun _ => ())
  have eq : g ∘ e = f := funext he
  have cost : ν.charge g (fun _ => ()) ∘ e = fun w => -log (ν.mass g (f w)) := by
    funext w
    simp [charge,he,mass,ν.p.sum_eq_one]
  have zero : μ.given f (fun _ => ()) = μ.H f := by
    rw [given,H_const,sub_zero]
    exact μ.H_congr (by simp)
  rw [eq,cost,show (fun _ : F => ()) ∘ e = fun _ => () from rfl,zero] at a
  refine ⟨a.1,fun t z => ?_,fun k => ?_⟩
  · by_cases hit : ∃ w, g w = z
    · obtain ⟨w,rfl⟩ := hit
      simpa [mass,he,μ.p.sum_eq_one,ν.p.sum_eq_one] using a.2 t w
    have miss : ∀ w, g w ≠ z := not_exists.mp hit
    have miss' : ∀ w, f w ≠ z := fun w hz => hit (sub ⟨w,hz⟩)
    simp [mass,miss,miss']
  rw [H,funext k]
  rfl

/-- A private random table indexed only by the coarse reading. On
every compatible row, each refined label has its exact conditional
probability. Incompatible labels are never returned. -/
theorem SameLaw.refine {Y : Type} {y : F → Y} (h : μ.SameLaw f ν g)
    (reads : Function.FactorsThrough g y) :
    ∃ (T : Type) (_ : Fintype T) (τ : Law T) (r : E → T → Y),
      Function.FactorsThrough r f ∧
      (∀ w k, ∃ v, y v = r w k ∧ g v = f w) ∧
      ∀ w v, f w = g v → τ.mass (r w) (y v) = ν.mass y (y v) / ν.mass g (g v) := by
  classical
  obtain ⟨T,_,τ,draw,push,same,locality⟩ := h.independent_seed
  let r := fun w k => y (draw (w,k))
  have dep : Function.FactorsThrough r f := fun _ _ e => funext fun _ =>
    congrArg y (locality (Prod.ext e rfl))
  refine ⟨T,inferInstance,τ,r,dep,fun w k => ⟨draw (w,k),rfl,same _⟩,?_⟩
  intro w v eq
  rw [eq_div_iff (ν.mass_pos g v).ne',mul_comm,← h (g v),← push.mass y]
  change μ.mass f (g v) * τ.mass (r w) (y v) = _
  rw [← prod_mass μ τ f (r w) (g v,y v)]
  apply Finset.sum_congr rfl
  rintro ⟨u,k⟩ _
  have hit : y (draw (u,k)) = y v → f u = g v :=
    fun e => (same (u,k)).symm.trans (reads e)
  by_cases e : f u = g v
  · have d : r u = r w := dep (e.trans eq.symm)
    have m : y (draw (u,k)) = r w k := congrFun d k
    simp [m,e]
  simp [Function.comp_apply,e,mt hit e]

end Rati.Condensation.Law
