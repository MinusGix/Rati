/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistencePaths

/-!
# A single quote as a countable choice of tests

After the first unrestricted menu, an order can use a natural number
selected by its price. Delay the activation schedule until then.
This realizes the exact countable unions in both low-complexity cases.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

structure Index (D : Prices) where
  day : ℕ
  key : ℕ
  pick : ℚ → ℕ
  all : ∀ i, ∃ P, Admits D P ∧ pick (P day key) = i

theorem index_of_wide (live : Live D) (one : (Wide D).Nonempty) :
    Nonempty (Index D) := by
  classical
  obtain ⟨⟨m, j⟩, big⟩ := one
  obtain ⟨Q, legal⟩ := live
  let g := Set.Infinite.natEmbedding _ (show (D m j).Infinite from big)
  let f (n) := (g n).val
  have inj : Function.Injective f := fun _ _ eq => g.injective (Subtype.ext eq)
  refine ⟨m, j, Function.invFun f, fun i => ?_⟩
  let P (a b : ℕ) := if a = m ∧ b = j then f i else Q a b
  refine ⟨P, fun a b => ?_, ?_⟩
  · unfold P
    split
    next h =>
      obtain ⟨rfl, rfl⟩ := h
      exact (g i).property
    exact legal a b
  simp only [P, and_self, ite_true, Function.leftInverse_invFun inj i]

namespace Index

variable (c : Index D) {G : ℕ → I → Bits → Bits}

def choose (c : Index D) (G : ℕ → I → Bits → Bits) (u : Bits) (i : I) (P : Path) (n : ℕ) :=
  if c.day ≤ n then G (c.pick (P c.day c.key)) i u n else false

theorem read (past : ∀ k i, Profile.Past (G k i)) : Read (c.choose G) := by
  intro i n
  by_cases le : c.day ≤ n
  · simp only [choose, ite_eq_left le]
    exact (price_reads c.day c.key).bind (u := fun p x => G (c.pick p) i (parameter x) n)
      fun p => ((past (c.pick p) i).read n).comp (u := parameter) param_reads
  simp only [choose, ite_eq_right le]
  exact Reads.const _

theorem timely (G : ℕ → I → Bits → Bits) : OnTime (c.choose G) := by
  intro u i n P Q eq
  unfold choose
  split
  next le => rw [eq _ le]
  rfl

theorem quiet (G : ℕ → I → Bits → Bits) (u : Bits) (i : I) (P : Path) :
    Profile.Quiet (c.choose G u i P) ↔
      Profile.Quiet (G (c.pick (P c.day c.key)) i u) := by
  have same (n) (le : c.day ≤ n) :
      c.choose G u i P n = G (c.pick (P c.day c.key)) i u n := ite_eq_left le
  constructor
  · rintro ⟨N, law⟩
    refine ⟨max N c.day, fun n le => ?_⟩
    rw [← same n ((le_max_right ..).trans le), law n ((le_max_left ..).trans le)]
  rintro ⟨N, law⟩
  refine ⟨max N c.day, fun n le => ?_⟩
  rw [same n ((le_max_right ..).trans le), law n ((le_max_left ..).trans le)]

theorem select (c : Index D) {T : Family I} (A : ℕ → Set Bits)
    (ok : ∀ u P, Protects bits bitPayoff (T u) P ↔ u ∈ A (c.pick (P c.day c.key))) :
    region T D = {u | ∃ i, u ∈ A i} := by
  ext u
  constructor
  · rintro ⟨P, _, safe⟩
    exact ⟨_, (ok u P).mp safe⟩
  rintro ⟨i, hit⟩
  obtain ⟨P, legal, eq⟩ := c.all i
  exact ⟨P, legal, (ok u P).mpr (by rw [eq]; exact hit)⟩

theorem three (c : Index D) (h : SigmaThree S) :
    ∃ T : Family Unit, Local T ∧ Timely T ∧ region T D = S := by
  obtain ⟨A, good, law⟩ := h
  choose f past ok using fun i => (good i).schedule
  let G (n) (_ : Unit) := f n
  have read := c.read (G := G) (fun n _ => past n)
  refine ⟨_, read.risk, (c.timely G).risk, (c.select (fun i => (A i)ᶜ) ?_).trans ?_⟩
  · intro u P
    rw [risk_iff, c.quiet]
    exact (ok _ u).not.symm
  ext u
  exact not_forall.symm.trans ((law u).not.symm.trans not_not)

theorem four (c : Index D) (h : SigmaFour S) :
    ∃ T : Family ℕ, Local T ∧ Timely T ∧ Funded T ∧ region T D = S := by
  obtain ⟨A, good, law⟩ := h
  unfold Profile.PiThree at good
  choose B each test using good
  choose f past ok using fun i j => (each i j).schedule
  refine ⟨_, (c.read past).locality, (c.timely f).causal, bet_funded _,
    (c.select A ?_).trans (Set.ext law).symm⟩
  intro u P
  rw [bet_iff, test]
  exact forall_congr' fun i => (c.quiet f u i P).trans (ok _ i u).symm

end Index

theorem three_iff (live : Live D) (few : (Many D).Finite) (one : (Wide D).Nonempty) :
    SigmaThree S ↔ ∃ T : Family Unit, Local T ∧ Timely T ∧ region T D = S := by
  obtain ⟨c⟩ := index_of_wide live one
  refine ⟨c.three, ?_⟩
  rintro ⟨T, h, _, rfl⟩
  exact one_upper h live few

theorem four_iff (live : Live D) (few : (Many D).Finite) (one : (Wide D).Nonempty) :
    SigmaFour S ↔
      ∃ T : Family ℕ, Local T ∧ Timely T ∧ Funded T ∧ region T D = S := by
  obtain ⟨c⟩ := index_of_wide live one
  refine ⟨c.four, ?_⟩
  rintro ⟨T, h, _, _, rfl⟩
  exact many_upper h live few

end Existence

end Rati.LogicalInduction.Compact
