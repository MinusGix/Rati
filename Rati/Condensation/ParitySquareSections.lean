/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityConcentration
import Rati.Condensation.ParityCompression

/-!
# Conditioning on all masks and the extension seed

Draw the two private masks and the independent seed. What remains
is an exact copy of the noisy parity square. We keep all sections,
including ones of very small positive probability, to study ties.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set TwoReader

namespace Sections
open Rati.Learning

variable {U V E S K : Type} [Fintype U] [Fintype V] [Fintype E] [Fintype K]
    {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {κ : Law K} {proj : E → World U V}
    {read : World U V × K → E} {s : E → S}

abbrev Index (U V K : Type) := (U × V) × K

def pick (read : World U V × K → E) (m : Index U V K) (w : Bool × Bool) :=
  read (((w.1,m.1.1),(w.2,m.1.2)),m.2)

structure Sample (n : Noise) (μ : Law U) (ν : Law V) (ρ : Law E) (proj : E → World U V)
    (κ : Law K) (read : World U V × K → E) : Prop where
  model : ((Masks.law n μ ν).prod κ).Push ρ read
  base : ∀ w, proj (read w) = w.1

theorem sample (push : ρ.Push (law n μ ν) proj) :
    ∃ (K : Type) (_ : Fintype K) (κ : Law K) (read : World U V × K → E),
      Sample n μ ν ρ proj κ read := by
  obtain ⟨K,_,κ,read,h,b⟩ := push.independent_seed
  exact ⟨K,inferInstance,κ,read,h,b⟩

private theorem prod_avg {A B : Type} [Fintype A] [Fintype B] (a : Law A) (b : Law B)
    (f : A × B → ℝ) :
    (a.prod b).p.expect f = b.p.expect (fun j => a.p.expect (fun i => f (i,j))) := by
  rw [ProbDist.expect,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [ProbDist.expect,Law.prod_apply,Finset.mul_sum,mul_assoc,mul_left_comm]

variable (h : Sample n μ ν ρ proj κ read)
include h

theorem Sample.average (f : E → ℝ) :
    ((μ.prod ν).prod κ).p.expect (fun m => (square n).p.expect (f ∘ pick read m)) =
      ρ.p.expect f := by
  have g := regroup_push (n := n) (μ := μ) (ν := ν)
  rw [show ρ.p.expect f = ((law n μ ν).prod κ).p.expect (f ∘ read) from
    (h.model.expect f).symm,prod_avg,prod_avg]
  apply κ.p.expect_congr
  intro k
  let u := fun w => f (read (w,k))
  change _ = (law n μ ν).p.expect u
  rw [show (law n μ ν).p.expect u = (((square n).prod μ).prod ν).p.expect (u ∘ regroup)
    from (g.expect u).symm,prod_avg,prod_avg]
  simp_rw [prod_avg]
  rfl

theorem Sample.onto (w : E) : ∃ m z, pick read m z = w := by
  obtain ⟨⟨⟨⟨b,u⟩,c,v⟩,k⟩,eq⟩ := h.model.surjective w
  exact ⟨((u,v),k),(b,c),eq⟩

omit h in
private theorem fix_masks (n : Noise) (μ : Law U) (ν : Law V) (s : World U V → S) :
    gain (law n μ ν) s (obs false) (obs true) ≤
      (μ.prod ν).p.expect (fun m => gain (square n)
        (fun w => s ((w.1,m.1),(w.2,m.2))) Prod.fst Prod.snd) := by
  let a := (square n).prod μ
  let t := s ∘ (regroup : ((Bool × Bool) × U) × V → _)
  let x := fun w : (Bool × Bool) × U => (w.1.1,w.2)
  let y := fun w : (Bool × Bool) × U => w.1.2
  have g := regroup_push (n := n) (μ := μ) (ν := ν)
  have l := g.refine_given s (x := obs false) (y := x ∘ Prod.fst)
    (fun _ _ e => congrArg Sum.inl e)
  have r := g.refine_given s (x := obs true) (y := fun w => (y w.1,w.2))
    (fun _ _ e => congrArg Sum.inr e)
  have step := gain_extend a ν y x t
  have le : gain (law n μ ν) s (obs false) (obs true) ≤
      gain (a.prod ν) t (fun w => (y w.1,w.2)) (x ∘ Prod.fst) := by
    unfold gain t
    rw [g.H,add_comm ((law n μ ν).given s (obs false))]
    exact sub_le_sub_left (add_le_add r l) _
  apply (le.trans step).trans
  rw [prod_avg]
  apply ν.p.expect_mono
  intro v
  have upper := gain_extend (square n) μ Prod.fst Prod.snd (fun w => t (w,v))
  change gain a (fun w => t (w,v)) y x ≤ _
  rw [gain,add_comm]
  exact upper

/-- The globally retained information cannot exceed the average
retained information of the fixed squares. -/
theorem Sample.gain_le (s : E → S) :
    gain ρ s (obs false ∘ proj) (obs true ∘ proj) ≤
      ((μ.prod ν).prod κ).p.expect (fun m => gain (square n)
        (s ∘ pick read m) Prod.fst Prod.snd) := by
  let x := obs (U := U) (V := V) false
  let y := obs (U := U) (V := V) true
  have l := h.model.refine_given s (x := x ∘ proj) (y := fun w => (x w.1,w.2)) (by
    intro u v e
    simp only [Function.comp_apply,h.base]
    exact (Prod.mk.inj e).1)
  have r := h.model.refine_given s (x := y ∘ proj) (y := y ∘ Prod.fst) (by
    intro u v e
    simp only [Function.comp_apply,h.base]
    exact e)
  have le : gain ρ s (x ∘ proj) (y ∘ proj) ≤ gain ((law n μ ν).prod κ)
      (s ∘ read) (fun w => (x w.1,w.2)) (y ∘ Prod.fst) := by
    unfold gain
    rw [h.model.H]
    exact sub_le_sub_left (add_le_add l r) _
  apply (le.trans (gain_extend (law n μ ν) κ x y (s ∘ read))).trans
  rw [prod_avg]
  exact κ.p.expect_mono fun k => fix_masks n μ ν (fun w => s (read (w,k)))

end Sections

end Rati.Condensation.NoisyParity.Masks
