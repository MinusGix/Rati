/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlBounds
public import Rati.Physics.ControlFactors

/-!
# Independent choices available to an embedded computation

Read different outputs from possibly different starting states. A response is
available only if one circuit achieves every entry. A coordinate can also group
all the effects on one physical site across all possible starting states.
-/

@[expose] public section

namespace Rati.Physics.Embedded

open ControlFactors

variable {I E S O A : Type} {V : I → Type}
variable (P : Plant S O A) (n : ℕ) (start : I → S) (read : (i : I) → S → V i)

namespace Plant

/-- The answer at each coordinate is taken from a real closed-loop execution.
Two coordinates can refer to the same start and different readouts. -/
def menu : Set ((i : I) → V i) :=
  Set.range fun p : Plan O A n => fun i => read i (p.run P (start i))

theorem menu_nonempty [Nonempty A] : (P.menu n start read).Nonempty := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨_, Plan.fixed (fun _ => a), rfl⟩

theorem fits_menu (x : (i : I) → V i) (D : Set I) :
    Fits (P.menu n start read) x D ↔
      P.Can (fun i s => read i s = x i) n start D := by
  rw [can_iff_plan]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, h⟩
    exact ⟨p, h⟩
  · rintro ⟨p, h⟩
    exact ⟨_, ⟨p, rfl⟩, h⟩

theorem mem_menu_iff [Nonempty A] (x : (i : I) → V i) :
    x ∈ P.menu n start read ↔ ∃ (M : Type) (C : Circuit M O A),
      ∀ i, read i (atTime P C (start i) n).plant = x i := by
  rw [← fits_univ, fits_menu, can_iff_circuit]
  simp

theorem menu_finiteCharacter [Finite A] : FiniteCharacter (P.menu n start read) := by
  let _ := Fintype.ofFinite A
  intro x D bad
  rw [fits_menu] at bad
  obtain ⟨U, sub, _, fail⟩ := obstruction bad
  exact ⟨U, sub, by rwa [fits_menu]⟩

theorem conflict_bound [Fintype A] {x : (i : I) → V i} {U : Finset I}
    (h : Conflict (P.menu n start read) x U) : U.card ≤ Fintype.card A ^ n := by
  have bad := mt (P.fits_menu n start read x ↑U).mpr h.1
  obtain ⟨W, sub, size, fail⟩ := obstruction bad
  by_contra! large
  have strict : W ⊂ U := ⟨Finset.coe_subset.mp sub, fun back =>
    (not_le.mpr (size.trans_lt large)) (Finset.card_le_card back)⟩
  exact fail ((P.fits_menu ..).mp (h.2 W strict))

/-- With finite commands even infinitely many separate local solutions
can be combined, provided none of the conflict components is split. -/
theorem implement_iff_blocks [Finite A] [Nonempty A] (x : (i : I) → V i) :
    (∃ (M : Type) (C : Circuit M O A), ∀ i, read i (atTime P C (start i) n).plant = x i) ↔
      ∀ i, P.Can (fun j s => read j s = x j) n start (block (P.menu n start read) i) := by
  rw [← mem_menu_iff, mem_iff_blocks (P.menu_finiteCharacter n start read)
    (P.menu_nonempty n start read)]
  simp only [fits_menu]

/-- A cut readable from the first observation can always be implemented by
choosing which program to run on that very tick. No extra sensing step. -/
theorem sensor_cut (B : Set O) :
    Cut (P.menu n start read) ((P.sense ∘ start) ⁻¹' B) := by
  classical
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  refine ⟨Plan.select (fun o => if o ∈ B then p else q), ?_⟩
  funext i
  by_cases h : P.sense (start i) ∈ B <;> simp [Plan.run_select, splice, h]

/-- In particular each conflict component lies inside a single first reading. -/
theorem block_reading {i j : I} (path : j ∈ block (P.menu n start read) i) :
    P.sense (start i) = P.sense (start j) :=
  ((P.sensor_cut n start read {P.sense (start i)}).together path |>.mp rfl).symm

/-- Retaining the first command makes the bound by first readings exact.
Decoding the command from the readout is an external property at each site. -/
theorem block_iff_reading [Finite A] [Nontrivial A]
    (recover : ∀ i, ∃ decode : V i → A, ∀ a (k : Plan O A n),
      decode (read i (k.run P (P.advance (start i) a))) = a) (i j : I) :
    j ∈ block (P.menu (n + 1) start read) i ↔ P.sense (start i) = P.sense (start j) := by
  refine ⟨P.block_reading _ start read, fun same => ?_⟩
  obtain ⟨a, b, ne⟩ := exists_pair_ne A
  let k : Plan O A n := Plan.fixed (fun _ => a)
  let r (c : A) := fun t => read t (k.run P (P.advance (start t) c))
  have mem (c : A) : r c ∈ P.menu (n + 1) start read :=
    ⟨.step (fun _ => c) (fun _ => k), rfl⟩
  let B := block (P.menu (n + 1) start read) i
  have hi : i ∈ B := (blocks _).refl i
  by_contra hj
  obtain ⟨p, eq⟩ := cut_block (P.menu_finiteCharacter (n + 1) start read) i _ (mem a) _ (mem b)
  cases p with
  | step send next =>
    obtain ⟨di, li⟩ := recover i
    obtain ⟨dj, lj⟩ := recover j
    have left := congrArg di (congrFun eq i)
    have right := congrArg dj (congrFun eq j)
    rw [splice_inside hi] at left
    rw [splice_outside hj] at right
    simp only [Plan.run, r, li] at left
    simp only [Plan.run, r, lj] at right
    exact ne (left.symm.trans ((congrArg send same).trans right))

/-- If each result reveals the first command, implementing every assignment
of interventions to hidden requests requires reading the request immediately. -/
theorem selects_iff_reading [Finite A] [Nontrivial A]
    (recover : ∀ i, ∃ decode : V i → A, ∀ a (k : Plan O A n),
      decode (read i (k.run P (P.advance (start i) a))) = a) {Q : Type} (q : I → Q) :
    Selects (P.menu (n + 1) start read) q ↔
      Function.FactorsThrough q (P.sense ∘ start) := by
  rw [selects_iff (P.menu_finiteCharacter _ start read) (P.menu_nonempty _ start read)]
  simp only [P.block_iff_reading n start read recover, Function.FactorsThrough,
    Function.comp_apply]

/-- A site intervention specifies that site's response across *all* contexts.
One and the same plan must realize the joint table. -/
def sites (init : E → S) (out : (i : I) → E → S → V i) :
    Set ((i : I) → E → V i) :=
  Set.range fun p : Plan O A n => fun i e => out i e (p.run P (init e))

theorem fits_sites (init : E → S) (out : (i : I) → E → S → V i)
    (x : (i : I) → E → V i) (D : Set I) :
    Fits (P.sites n init out) x D ↔
      P.Can (fun ie : I × E => fun s => out ie.1 ie.2 s = x ie.1 ie.2) n
        (init ∘ Prod.snd) (Prod.fst ⁻¹' D) := by
  rw [can_iff_plan]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, h⟩
    exact ⟨p, fun ⟨i, e⟩ hi => congrFun (h i hi) e⟩
  · rintro ⟨p, h⟩
    exact ⟨_, ⟨p, rfl⟩, fun i hi => funext fun e => h (i, e) hi⟩

theorem sites_obstruction [Fintype A] {init : E → S} {out : (i : I) → E → S → V i}
    {x : (i : I) → E → V i} {D : Set I} (bad : ¬ Fits (P.sites n init out) x D) :
    ∃ U : Finset I, ↑U ⊆ D ∧ U.card ≤ Fintype.card A ^ n ∧
      ¬ Fits (P.sites n init out) x ↑U := by
  classical
  rw [fits_sites] at bad
  obtain ⟨W, sub, size, fail⟩ := obstruction bad
  refine ⟨W.image Prod.fst, ?_, Finset.card_image_le.trans size, ?_⟩
  · intro i hi
    obtain ⟨ie, h, rfl⟩ := Finset.mem_image.mp hi
    exact sub h
  · rw [fits_sites]
    exact fun ok => fail (ok.restrict fun _ h => Finset.mem_image_of_mem _ h)

theorem sites_finiteCharacter [Finite A] (init : E → S) (out : (i : I) → E → S → V i) :
    FiniteCharacter (P.sites n init out) := by
  let _ := Fintype.ofFinite A
  intro x D bad
  obtain ⟨U, sub, _, fail⟩ := P.sites_obstruction n bad
  exact ⟨U, sub, fail⟩

end Plant
end Rati.Physics.Embedded
