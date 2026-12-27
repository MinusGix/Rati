/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOnePhase
import Rati.Condensation.ParityParallelExact

/-!
# Exactly which one-message partitions attain the minimum?
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
open Real Set Priority Priority.Diagonal Local Parallel TwoReader

variable {I J S : Type} [Fintype I] [Fintype J] {n : Noise}
  {x : Axis I} {y : Axis J} {s : I × J → S} {q : ℝ}

/-- An optimal marking rate, allowing either winner at equality. -/
def Best (n : Noise) (q : ℝ) :=
  (n.p ≤ switchNoise.p ∧ q = 1) ∨ (switchNoise.p ≤ n.p ∧ q = mark n)

theorem Best.mem (h : Best n q) : q ∈ Icc (0 : ℝ) 1 := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact right_mem_Icc.mpr zero_le_one
  exact Ioo_subset_Icc_self (mark_mem _)

theorem Best.spent (h : Best n q) : side n.p q = Interactive.price n 1 := by
  rcases h with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [before a,side_one]
  rw [after a]

/-- A public label which is exactly one pure mark up to renaming. -/
def Test (x : Axis I) (s : I × J → S) (q : ℝ) :=
  ∃ u, Pure x u q ∧ ∀ w z, s w = s z ↔ u w.1 = u z.1

omit [Fintype J] in
theorem Test.one (h : Test x s q) : Transcript 1 s := by
  obtain ⟨u,_,e⟩ := h
  exact .left (.stop (s := fun _ => ()) (fun _ _ => rfl)) (fun _ => u)
    (fun a b => by simpa using e a b)

theorem Test.costs (h : Test x s q) (n : Noise) (y : Axis J) :
    tableCosts n x y s = markCosts n q 0 := by
  obtain ⟨u,a,e⟩ := h
  let v : J → Bool := fun _ => false
  have z (i : Bool) : rate y v i = 0 := by simp [rate,v,Law.mass]
  refine (tableCosts_congr n x y (t := Parallel.send u v)
    (by simp [Parallel.send,e,v])).trans (aligned n x y u v ?_)
  rcases a with ⟨l,r⟩|⟨l,r⟩
  · exact Or.inl ⟨l,r,z _,z _⟩
  exact Or.inr ⟨l,r,z _,z _⟩

theorem Test.price (h : Test x s q) (b : Best n q) (y : Axis J) :
    Axis.cost n x y s = Interactive.price n 1 :=
  (congrArg maxExcess (h.costs n y)).trans ((cost_eq n b.mem).trans ((rates b.mem).mpr b))

theorem classify_left [Finite S] (h : Function.FactorsThrough s Prod.fst)
    (ok : Axis.cost n x y s ≤ Interactive.price n 1) : ∃ q, Best n q ∧ Test x s q := by
  obtain ⟨i⟩ := x.marginal.nonempty
  obtain ⟨j⟩ := y.marginal.nonempty
  have : Nonempty S := ⟨s (i,j)⟩
  obtain ⟨f,rfl⟩ := (Function.factorsThrough_iff s).mp h
  let g : J → Unit := fun _ => ()
  have e := tableCosts_congr n x y (s := Parallel.send f g) (t := f ∘ Prod.fst)
    (by simp [Parallel.send,g])
  change maxExcess (tableCosts n x y _) ≤ _ at ok
  rw [← e] at ok
  have paid := (second_cost n x y f g).symm.trans_le (maxExcess_le.mp ok).2.1
  have bit := (formula n).trans_le (min_le_left _ _)
  obtain ⟨a,l⟩ := popular n x y (paid.trans bit)
  have i : width x (miss f a) ∈ Icc (0 : ℝ) 1 :=
    ⟨width_nonneg _ _,by rw [miss_mass]; linarith only [l]⟩
  have z : width y (miss g ()) = 0 := by simp [width_eq,Law.mass,g,miss,hit]
  have t := reduce_at n x y f g i.2 (z.trans_le zero_le_one)
  rw [z] at t
  have b : Best n (width x (miss f a)) := (rates i).mp
    (((cost_eq n i).symm.trans_le ((maxExcess_mono t).trans ok)).antisymm (upper n i))
  obtain ⟨r,k⟩ := exact_charge n x y (f := f) (a := a) rfl i.2
    (paid.trans_eq b.spent.symm)
  exact ⟨_,b,_,r,fun w z => k w.1 z.1⟩

/-- Both directions and all possible label sets. -/
theorem optimal_iff (h : Transcript 1 s) :
    Axis.cost n x y s = Interactive.price n 1 ↔
      ∃ q, Best n q ∧ (Test x s q ∨ Test y (s ∘ Prod.swap) q) := by
  constructor
  · intro k
    classical
    let f := Set.rangeFactorization s
    have e (a b) : f a = f b ↔ s a = s b := Subtype.ext_iff
    have g : Axis.cost n x y f ≤ Interactive.price n 1 :=
      (congrArg maxExcess (tableCosts_congr n x y e)).trans_le k.le
    rcases (h.rename e).one with a|a
    · obtain ⟨q,p,u,i,l⟩ := classify_left a g
      exact ⟨q,p,.inl ⟨u,i,fun w z => (e _ _).symm.trans (l w z)⟩⟩
    have w : Function.FactorsThrough (f ∘ Prod.swap) Prod.fst := fun _ _ k => a k
    obtain ⟨q,p,u,i,l⟩ := classify_left w ((Axis.cost_swap n y x f).trans_le g)
    exact ⟨q,p,.inr ⟨u,i,fun w z => (e _ _).symm.trans (l w z)⟩⟩
  rintro ⟨q,p,m|m⟩
  · exact m.price p y
  exact (Axis.cost_swap n y x s).symm.trans (m.price p x)

end Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
