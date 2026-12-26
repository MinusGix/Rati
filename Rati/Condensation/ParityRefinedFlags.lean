/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRefinedTests

/-!
# Both priority flags descend to the original reports
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority Weak
variable {E X S : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool} {s : E → S}
  {U D : Type} [Fintype U] [Fintype D] {α : Law U} {ρ : Law D}
  {proj : D → Masks.World U U} {q : D → E}

omit [Fintype E] [Fintype D] in
/-- A lifted Boolean event that depends only on an original local
observation is already an event in the original experiment. -/
private theorem descend {f : D → Bool} {i : Bool}
    (onto : Function.Surjective q)
    (factors : Function.FactorsThrough f (x i ∘ q)) :
    ∃ u : E → Bool, Function.FactorsThrough u (x i) ∧ ∀ w, u (q w) = f w := by
  let g := Function.surjInv onto
  refine ⟨f ∘ g,?_,?_⟩
  · intro w v e
    exact factors (by simp [g,e,Function.surjInv_eq])
  exact fun w => factors (by simp [g,Function.surjInv_eq])

private theorem off {u : Bool × U → Bool} (j : Bool)
    (zero : Local.rate (Axis.ofMask α) u j = 0) :
    ∃ a, u a = false := by
  obtain ⟨a⟩ := α.nonempty
  rw [Local.rate_ofMask,Local.onBit] at zero
  refine ⟨(j,a),?_⟩
  by_contra! e
  have m : u (j,a) = true := Bool.eq_true_of_not_eq_false e
  exact zero.not_gt ((α.mass_pos_iff _ _).mpr ⟨a,m⟩)

namespace Model

variable (h : Model n μ x b α ρ proj q)
include h

private theorem local_test {u : E → Bool} {i : Bool} (reads : Function.FactorsThrough u (x i)) :
    ∃ f : Bool × U → Bool, ∀ w, u (q w) = f (side i (proj w)) := by
  have a : Function.FactorsThrough (u ∘ q) (side i ∘ proj) :=
    fun _ _ e => reads (h.reports i ((side_eq _ _ _).mp e))
  exact ⟨_,fun w => (congrFun (a.extend_comp (fun _ => false)) w).symm⟩

/-- In priority order, the first test can be read off the announcement.
For the second test we first put the first reader in an unmarked state.
The product simulation has full support. Splicing keeps the old world
fixed while changing only the private realization of a given report. -/
theorem flags_iff :
    Flags n μ x b s ↔ PinnedShared n α α proj (s ∘ q) := by
  rw [← onMasks_iff h.push.surjective]
  constructor
  · rintro ⟨i,u,v,⟨l,r,rates⟩,cells⟩
    obtain ⟨f,ef⟩ := h.local_test l
    obtain ⟨g,eg⟩ := h.local_test r
    rw [h.rate ef,h.rate ef,h.rate eg,h.rate eg] at rates
    refine ⟨i,f,g,rates,fun w t => ?_⟩
    simpa only [Function.comp_apply,announce,ef,eg] using cells (q w) (q t)
  rintro ⟨i,f,g,rates,cells⟩
  let l := f ∘ side i ∘ proj
  let r := g ∘ side (!i) ∘ proj
  have fst : Function.FactorsThrough l (x i ∘ q) := by
    intro w v e
    obtain ⟨t,k,a⟩ := h.splice i e
    have c := (cells w t).mp (congrArg s k)
    exact (congrArg Prod.fst c).trans (congrArg f a)
  obtain ⟨a,ha⟩ : ∃ a, f a = false := by
    rcases rates with ⟨e,_⟩|⟨e,_⟩
    · exact off false e
    exact off true e
  have snd : Function.FactorsThrough r (x (!i) ∘ q) := by
    intro w v e
    obtain ⟨d,hd,bare⟩ : ∃ d, side (!i) (proj d) = side (!i) (proj w) ∧ l d = false := by
      let m := if i then ((proj w).1,a) else (a,(proj w).2)
      obtain ⟨d,hp⟩ := h.push.surjective m
      refine ⟨d,?_⟩
      change side (!i) (proj d) = side (!i) (proj w) ∧ f (side i (proj d)) = false
      rw [hp]
      cases i <;> exact ⟨rfl,ha⟩
    have eq : x (!i) (q d) = x (!i) (q v) :=
      (h.reports (!i) ((side_eq _ _ _).mp hd)).trans e
    obtain ⟨t,k,bv⟩ := h.splice (!i) eq
    have c : announce l r d = announce l r t := (cells d t).mp (congrArg s k)
    have clear : l t = false := (congrArg Prod.fst c).symm.trans bare
    have same : r d = r t := by simpa [announce,bare,clear] using c
    exact (congrArg g hd.symm).trans (same.trans (congrArg g bv))
  obtain ⟨u,ru,eu⟩ := descend h.lift.surjective fst
  obtain ⟨v,rv,ev⟩ := descend h.lift.surjective snd
  refine ⟨i,u,v,⟨ru,rv,?_⟩,?_⟩
  · have m := h.rate (i := i) (u := u) (f := f) eu
    have k := h.rate (i := !i) (u := v) (f := g) ev
    rwa [m,m,k,k]
  intro a c
  obtain ⟨w,rfl⟩ := h.lift.surjective a
  obtain ⟨t,rfl⟩ := h.lift.surjective c
  simp only [announce,eu,ev]
  exact cells w t

theorem gate_iff :
    (∃ j, ∀ a c, s a = s c ↔ gate j (b a) = gate j (b c)) ↔
      GateShared proj (s ∘ q) := by
  simp only [GateShared,h.agree,Function.comp_apply]
  exact exists_congr fun j => ⟨fun g w v => g _ _,fun g a c => by
    obtain ⟨w,rfl⟩ := h.lift.surjective a
    obtain ⟨t,rfl⟩ := h.lift.surjective c
    exact g w t⟩

end Model

end Rati.Condensation.NoisyParity.Refined
