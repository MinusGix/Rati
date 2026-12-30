/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.RegretCenter
import Rati.Condensation.StarForest

/-!
# A support test for simultaneous optimality at every source law

For each output draw the edges between reports that can give
that output. All laws have zero regret exactly for star forests.
A failure is already witnessed on three equiprobable states.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment

variable {E F G X D : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype D]
    {x : Bool → E → X} {K : Channel E D ℝ} {P : ProbDist E ℝ}
    {ν : Law F} {ρ : Law G} {p : F → E} {u : G → F} {d : G → D}

omit [Fintype E] in
def OutputStars (x : Bool → E → X) (K : Channel E D ℝ) :=
  ∀ j : D, StarForest (fun e : {e // 0 < K e j} => x false e.val)
    (fun e => x true e.val)

omit [Fintype E] in
theorem OutputStars.lift (a : OutputStars x K) (h : ρ.Push ν u)
    (k : h.observe d = onStates K p) :
    let y := augmented (fun i => x i ∘ p) u d
    StarForest (y false) (y true) := by
  intro y e
  have ok (v) (b : d v = d e) : 0 < K (p (u v)) (d e) := by
    change 0 < onStates K p (u v) (d e)
    rw [← k,observe_possible]
    exact ⟨v,rfl,b⟩
  rcases a (d e) ⟨p (u e),ok e rfl⟩ with l | r
  · left
    intro v t
    exact Prod.ext (l ⟨p (u v),ok v (congrArg Prod.snd t)⟩
      (congrArg Prod.fst t)) (show d v = d e from congrArg Prod.snd t)
  right
  intro v t
  exact Prod.ext (r ⟨p (u v),ok v (congrArg Prod.snd t)⟩
    (congrArg Prod.fst t)) (show d v = d e from congrArg Prod.snd t)

theorem OutputStars.zero (a : OutputStars x K) (P : ProbDist E ℝ) :
    regretPrice x K P = 0 := by
  obtain ⟨A,_,τ,z,e⟩ := realize P
  obtain ⟨B,_,ξ,v,j,h,k⟩ := τ.realize_channel (onStates K z)
  rw [regret_mass x h e k,singleRate_zero_iff]
  exact StarForest.perfect (a.lift h k) ξ

theorem regret_three (a : ¬ OutputStars x K) :
    ∃ z : Fin 3 → E, Injective z ∧ 0 < regretPrice x K (Law.empirical z) := by
  classical
  unfold OutputStars StarForest SingleAt at a
  push Not at a
  obtain ⟨j,e,⟨v,b,c⟩,w,f,g⟩ := a
  let z : Fin 3 → E := ![e.val,v.val,w.val]
  have ev : e.val ≠ v.val := fun t => c (congrArg (x true) t.symm)
  have ew : e.val ≠ w.val := fun t => g (congrArg (x false) t.symm)
  have vw : v.val ≠ w.val := fun t => g ((congrArg (x false) t.symm).trans b)
  refine ⟨z,?_,?_⟩
  · intro i m
    fin_cases i <;> fin_cases m <;> simp [z,ev,ew,vw,Ne.symm ev,Ne.symm ew,Ne.symm vw]
  have m : (position 3).mass z = (Law.empirical z).prob := by
    funext i
    simp [Law.empirical,Law.mass,position,ProbDist.map_apply]
  obtain ⟨B,_,ξ,u,d,h,k⟩ := (position 3).realize_channel (onStates K z)
  rw [regret_mass x h m k]
  apply singleRate_pos
  intro t
  let y := augmented (fun i => x i ∘ z) u d
  have possible (i : Fin 3) (q : 0 < K (z i) j) : ∃ r, u r = i ∧ d r = j := by
    rw [← observe_possible h,k]
    exact q
  obtain ⟨r₀,h₀,k₀⟩ := possible 0 e.property
  obtain ⟨r₁,h₁,k₁⟩ := possible 1 v.property
  obtain ⟨r₂,h₂,k₂⟩ := possible 2 w.property
  have l : y false r₀ = y false r₁ := by
    simp only [y,augmented,comp_apply,h₀,h₁,k₀,k₁]
    exact Prod.ext b.symm rfl
  have r : y true r₂ = y true r₀ := by
    simp only [y,augmented,comp_apply,h₂,h₀,k₂,k₀]
    exact Prod.ext f rfl
  have eq : part y Finset.univ r₂ = part y Finset.univ r₁ :=
    (visible y _ (Finset.mem_univ true) r).trans (visible y _ (Finset.mem_univ false) l)
  obtain ⟨s,t₀,t₁⟩ := (perfect_iff_independent.mp t).splice eq
  have i : x false w.val = x false (z (u s)) := by
    have q := congrArg Prod.fst t₀
    change x false (z (u r₂)) = _ at q
    rw [h₂] at q
    exact q
  have o : x true (z (u s)) = x true v.val := by
    have q := congrArg Prod.fst t₁
    change _ = x true (z (u r₁)) at q
    rw [h₁] at q
    exact q
  generalize u s = i' at i o
  fin_cases i'
  · exact g i
  · exact g (i.trans b)
  exact c (o.symm.trans f)

theorem outputStars_iff :
    OutputStars x K ↔ ∀ P : ProbDist E ℝ, regretPrice x K P = 0 := by
  refine ⟨OutputStars.zero,fun b => ?_⟩
  by_contra h
  obtain ⟨z,_,u⟩ := regret_three h
  exact u.ne' (b _)

end Rati.Condensation.TwoReader.Histogram
