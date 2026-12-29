/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ClassDesign
import Rati.Condensation.TwoReaderRelabel

/-!
# One deterministic table and a single reader for the whole alphabet

Use a representative of each public cell as its name. The name
alone identifies the histogram and hence the appropriate reader.
Fitting the experiment never requires the source probabilities.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment

variable {E F X D : Type} [Fintype E] [Fintype D] [Fintype F]
    {n : ℕ} [NeZero n] {μ : Law E} {x : Bool → E → X}
    {K : Channel E D ℝ} {t : ℝ}
    {f : Sample E n → Sample E n} {R : Channel (Sample E n × Fin n) D ℝ}

variable [Nonempty D]

structure DesignTable (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ)
    (f : Sample E n → Sample E n) (R : Channel (Sample E n × Fin n) D ℝ) : Prop where
  fixed : ∀ w, f (f w) = f w
  counts_eq : ∀ w, counts n (f w) = counts n w
  tests : ∀ ω : Law (Sample E n), FactorsThrough ω.p (counts n) →
    ∀ l, K.SafeTest t l → ω.p.expect (queryLoss (position n) (uncurry id) f R l) ≤ 0
  cost : ∀ μ : Law E, objective (μ.iid n) (words n x) f ≤
    (μ.iid n).p.expect (designBill x K t) + 2 * (μ.iid n).H (counts n)

theorem design_table [Nonempty E] [Finite X] (x : Bool → E → X)
    (K : Channel E D ℝ) (a : 0 ≤ t) (n : ℕ) [NeZero n] :
    ∃ f R, DesignTable (n := n) x K t f R := by
  classical
  obtain ⟨J,_,A,_,ρ,e,same,mix⟩ := Cover.flat_fibres (counts (E := E) n)
  let z (k : J) (b : A k) := e ⟨k,b⟩
  have inj (k) : Injective (z k) := fun _ _ h => by simpa using e.injective h
  choose s R tests cost using fun k => class_design x K a (ρ k) (z k) (inj k)
    (fun b c => (same ⟨k,b⟩ ⟨k,c⟩).mpr rfl)
  let key (w : Sample E n) := (e.symm w).1
  let g (w : Sample E n) := s (key w) (e.symm w).2
  let name (w : Sample E n) := (g w,counts n w)
  let f (w) := invFun name (name w)
  have valid (w) : name (f w) = name w := invFun_eq ⟨w,rfl⟩
  have ct (w) : counts n (f w) = counts n w := congrArg Prod.snd (valid w)
  have ky (w) : key (f w) = key w :=
    (same (e.symm (f w)) (e.symm w)).mp (by simpa using ct w)
  have cell (u v) : f u = f v ↔ name u = name v :=
    ⟨fun h => (valid u).symm.trans ((congrArg name h).trans (valid v)),congrArg (invFun name)⟩
  let read : Channel (Sample E n × Fin n) D ℝ := ⟨fun w => R (key w.1) (g w.1,w.2)⟩
  have label (j : J) (b : A j) : g (e ⟨j,b⟩) = s j b := by
    unfold g key
    rw [e.symm_apply_apply]
  refine ⟨f,read,(fun w => (cell _ _).mpr (valid w)),ct,?_,?_⟩
  · intro ω flat' l b
    obtain ⟨w,push⟩ := mix ω flat'
    let l₀ := queryLoss (position n) (uncurry id) f read l
    refine ((push.expect l₀).symm.trans (w.compound_expect ρ (l₀ ∘ e))).trans_le ?_
    rw [← w.p.expect_const 0]
    refine w.p.expect_mono fun j => le_trans (le_of_eq ?_) (tests j l b)
    refine (ρ j).p.expect_congr fun y => (position n).p.expect_congr fun i => ?_
    have g' (v) : g (f v) = g v := congrArg Prod.fst (valid v)
    have l' : key (e ⟨j,y⟩) = j := by unfold key; rw [e.symm_apply_apply]
    change (R (key (f (e ⟨j,y⟩))) (g (f (e ⟨j,y⟩)),i)).expect _ = _
    rw [ky,l',g',label]
    rfl
  intro μ
  obtain ⟨w,push⟩ := mix _ (flat μ n)
  rw [objective_congr _ _ cell]
  apply component_bound push same _ g
  intro j part
  simp_rw [label]
  exact cost j (w.pos j) part

end Rati.Condensation.TwoReader.Histogram
