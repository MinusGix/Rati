/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlCenter
public import Mathlib.Order.PrimeIdeal

/-!
# Common coordinates without finiteness

Use the Stone space of the Boolean algebra of central decompositions.
At a prime ideal we identify states agreeing on some factor outside
the ideal. These quotients separate all states. Every central split
acts pointwise, and every finite list of distinct coordinates admits
independent choices of states and of effects at each deadline.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

variable {S O A : Type} {P : Plant S O A}

/-- Prime ideals of the center. The factors outside one ideal choose
one side of every central decomposition, consistently under finite meets. -/
def Spectrum (P : Plant S O A) := {I : Order.Ideal P.Center // I.IsPrime}

namespace Spectrum

variable (i : P.Spectrum)

def ideal : Order.Ideal P.Center := i.val

theorem prime : i.ideal.IsPrime := i.property

theorem both {d e : P.Center} (a : d ∉ i.ideal) (b : e ∉ i.ideal) :
    d ⊓ e ∉ i.ideal := fun h => (i.prime.mem_or_mem h).elim a b

theorem other {d : P.Center} (h : d ∈ i.ideal) : dᶜ ∉ i.ideal := by
  intro inBoth
  have bad := Order.Ideal.sup_mem h inBoth
  rw [sup_compl_eq_top] at bad
  exact i.prime.toIsProper.top_notMem bad

/-- Agreement in a neighborhood of this point. -/
def agree : Setoid S where
  r x y := ∃ d : P.Center, d ∉ i.ideal ∧ d.split.left x y
  iseqv := by
    refine ⟨fun x => ⟨⊤, i.prime.toIsProper.top_notMem, (⊤ : P.Center).split.left.refl x⟩,
      ?_, ?_⟩
    · rintro x y ⟨d, a, eq⟩
      exact ⟨d, a, d.split.left.symm eq⟩
    · rintro x y z ⟨d, a, xy⟩ ⟨e, b, yz⟩
      exact ⟨_, i.both a b, (d ⊓ e).split.left.trans
        ((Center.le_iff ..).mp inf_le_left _ _ xy) ((Center.le_iff ..).mp inf_le_right _ _ yz)⟩

theorem autonomous : P.Autonomous i.agree := by
  rintro n p x y ⟨d, h, a⟩
  exact ⟨d, h, d.split.autonomous n p _ _ a⟩

/-- Each valid split acts on the quotient, including splits outside
the center which can themselves split a local state further. -/
theorem pick (e : P.Decomposition) {x y z w : S} (xz : i.agree x z) (yw : i.agree y w) :
    i.agree (e.pick x y) (e.pick z w) := by
  obtain ⟨d, a, l⟩ := xz
  obtain ⟨f, b, r⟩ := yw
  let g := d ⊓ f
  have left := (g.split.left_iff x z).mp ((Center.le_iff g d).mp inf_le_left _ _ l)
  have right := (g.split.left_iff y w).mp ((Center.le_iff g f).mp inf_le_right _ _ r)
  refine ⟨g, i.both a b, (g.split.left_iff ..).mpr ?_⟩
  rw [g.central e, left, right]

private theorem separate {j : P.Spectrum} (ne : i ≠ j) :
    ∃ d : P.Center, d ∉ i.ideal ∧ d ∈ j.ideal := by
  by_contra! sub
  apply ne
  apply Subtype.ext
  apply Order.Ideal.ext
  apply Set.ext
  intro d
  change d ∈ i.ideal ↔ d ∈ j.ideal
  have le (e : P.Center) (mem : e ∈ j.ideal) : e ∈ i.ideal :=
    by_contra fun h => sub e h mem
  refine ⟨fun hi => ?_, le d⟩
  by_contra hj
  exact i.other hi (le _ (j.prime.compl_mem_of_notMem hj))

/-- A central split can isolate any one point from any finite set of others. -/
theorem isolate (F : Finset P.Spectrum) (out : i ∉ F) :
    ∃ d : P.Center, d ∉ i.ideal ∧ ∀ j ∈ F, d ∈ j.ideal := by
  classical
  induction F using Finset.induction with
  | empty => exact ⟨⊤, i.prime.toIsProper.top_notMem, by simp⟩
  | @insert j F _ ih =>
    rw [Finset.mem_insert, not_or] at out
    obtain ⟨d, hd, hj⟩ := i.separate out.1
    obtain ⟨e, he, rest⟩ := ih out.2
    refine ⟨_, i.both hd he, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact k.ideal.lower inf_le_left hj
    · exact k.ideal.lower inf_le_right (rest _ hk)

end Spectrum

variable (P)

/-- The coordinate records the state up to local agreement. -/
def germ (i : P.Spectrum) (s : S) : Quotient i.agree := Quotient.mk _ s

/-- All central factors on which two states agree form an ideal. -/
def agreement (x y : S) : Order.Ideal P.Center where
  carrier := {d | d.split.left x y}
  lower' := fun _ _ le h => (Center.le_iff ..).mp le _ _ h
  nonempty' := ⟨⊥, (Decomposition.left_iff ..).mpr rfl⟩
  directed' := fun d hd e he => ⟨d ⊔ e, (d.left_sup e _ _).mpr ⟨hd, he⟩,
    le_sup_left, le_sup_right⟩

theorem germ_injective : Function.Injective (fun s i => P.germ i s) := by
  intro x y same
  by_contra ne
  have proper : (P.agreement x y).IsProper := by
    rw [Order.Ideal.isProper_iff_ne_top, ne_eq, ← Order.Ideal.top_mem_iff_eq_top]
    exact fun h => ne (((⊤ : P.Center).split.left_iff x y).mp h)
  obtain ⟨J, sub, maxJ⟩ := proper.exists_le_maximal
  let i : P.Spectrum := ⟨J, maxJ.isPrime⟩
  have eq : i.agree x y := Quotient.exact (congrFun same i)
  obtain ⟨d, out, h⟩ := eq
  exact out (sub h)

theorem on_germs (d : P.Center) : d.split.On P.germ {i | d ∉ i.ideal} := by
  intro x y
  constructor
  · intro i hi
    exact Quotient.sound (show i.agree _ _ from ⟨d, hi, d.split.pick_left x y⟩)
  · intro i hi
    have h : d ∈ i.ideal := not_not.mp hi
    exact Quotient.sound (show i.agree _ _ from ⟨dᶜ, i.other h, d.split.pick_right x y⟩)

/-- The common coordinates so obtained describe exactly the center, even
when some operational decompositions are incompatible with each other. -/
theorem central_iff_germs (d : P.Decomposition) :
    d.Central ↔ ∃ B, d.On P.germ B := by
  refine ⟨fun h => ⟨_, P.on_germs ⟨d, h⟩⟩, ?_⟩
  rintro ⟨B, onB⟩ e x y z w
  apply P.germ_injective
  funext i
  by_cases hi : i ∈ B
  · refine ((onB _ _).1 i hi).trans (Quotient.sound ?_)
    exact i.pick e (i.agree.symm (Quotient.exact ((onB x z).1 i hi)))
      (i.agree.symm (Quotient.exact ((onB y w).1 i hi)))
  · refine ((onB _ _).2 i hi).trans (Quotient.sound ?_)
    exact i.pick e (i.agree.symm (Quotient.exact ((onB x z).2 i hi)))
      (i.agree.symm (Quotient.exact ((onB y w).2 i hi)))

section Patching

variable {X : Type} {R : Set (X → S)}
  (live : R.Nonempty)
  (mix : ∀ d : P.Center, ∀ f ∈ R, ∀ g ∈ R, (fun x => d.split.pick (f x) (g x)) ∈ R)
  (goal : (i : P.Spectrum) → (X → Quotient i.agree) → Prop)

/-- The factors over which a single implementation meets all local goals. -/
private def solved : Set P.Center :=
  {d | ∃ f ∈ R, ∀ i : P.Spectrum, d ∉ i.ideal → goal i (P.germ i ∘ f)}

include live mix in
private theorem solved_ideal : Order.IsIdeal (P.solved (R := R) goal) := by
  obtain ⟨f, hf⟩ := live
  constructor
  · rintro d e le ⟨g, mem, ok⟩
    exact ⟨g, mem, fun i out => ok i fun he => out (i.ideal.lower le he)⟩
  · exact ⟨⊥, f, hf, fun i out => (out i.ideal.bot_mem).elim⟩
  · rintro d ⟨g, hg, left⟩ e ⟨k, hk, right⟩
    refine ⟨d ⊔ e, ⟨_, mix d g hg k hk, fun i out => ?_⟩, le_sup_left, le_sup_right⟩
    by_cases a : d ∈ i.ideal
    · have eq (x : X) : P.germ i (d.split.pick (g x) (k x)) = P.germ i (k x) :=
        (P.on_germs d _ _).2 i (fun h => h a)
      exact (show P.germ i ∘ (fun x => d.split.pick (g x) (k x)) = P.germ i ∘ k from
        funext eq).symm ▸ right i (fun b => out (Order.Ideal.sup_mem a b))
    · have eq (x : X) : P.germ i (d.split.pick (g x) (k x)) = P.germ i (g x) :=
        (P.on_germs d _ _).1 i a
      exact (show P.germ i ∘ (fun x => d.split.pick (g x) (k x)) = P.germ i ∘ g from
        funext eq).symm ▸ left i a

include live mix in
/-- Local-to-global principle. Each point must have one solution working
throughout some neighborhood. That is stronger than a solution at each point. -/
theorem patch_iff :
    (∃ f ∈ R, ∀ i, goal i (P.germ i ∘ f)) ↔
    ∀ i : P.Spectrum, ∃ d : P.Center, d ∉ i.ideal ∧
      ∃ f ∈ R, ∀ j : P.Spectrum, d ∉ j.ideal → goal j (P.germ j ∘ f) := by
  constructor
  · rintro ⟨f, hf, ok⟩ i
    exact ⟨⊤, i.prime.toIsProper.top_notMem, f, hf, fun j _ => ok j⟩
  · intro localOk
    let I := (P.solved_ideal live mix goal).toIdeal
    have all : (⊤ : P.Center) ∈ I := by
      by_contra bad
      have proper : I.IsProper := Order.Ideal.isProper_iff_ne_top.mpr
        (mt Order.Ideal.top_mem_iff_eq_top.mpr bad)
      obtain ⟨J, sub, maxJ⟩ := proper.exists_le_maximal
      obtain ⟨d, out, works⟩ := localOk ⟨J, maxJ.isPrime⟩
      exact out (sub (show d ∈ I from works))
    obtain ⟨f, mem, ok⟩ := (show (⊤ : P.Center) ∈ P.solved (R := R) goal from all)
    exact ⟨f, mem, fun i => ok i i.prime.toIsProper.top_notMem⟩

include live mix in
/-- Distinct coordinates can always be chosen independently in finite sets. -/
theorem patch_finite (F : Finset P.Spectrum) (pick : P.Spectrum → X → S)
    (ok : ∀ i ∈ F, pick i ∈ R) :
    ∃ f ∈ R, ∀ i ∈ F, ∀ x, P.germ i (f x) = P.germ i (pick i x) := by
  classical
  apply (P.patch_iff live mix (fun i g => i ∈ F → ∀ x, g x = P.germ i (pick i x))).mpr
  intro i
  obtain ⟨d, out, others⟩ := i.isolate (F.erase i) (Finset.notMem_erase _ _)
  refine ⟨d, out, ?_⟩
  have only (j : P.Spectrum) (a : d ∉ j.ideal) (b : j ∈ F) : j = i :=
    by_contra fun ne => a (others _ (Finset.mem_erase.mpr ⟨ne, b⟩))
  by_cases h : i ∈ F
  · refine ⟨_, ok i h, fun j a b x => ?_⟩
    rw [only j a b]
    rfl
  · obtain ⟨f, mem⟩ := live
    exact ⟨f, mem, fun j a b => (h (only j a b ▸ b)).elim⟩

end Patching

theorem finite_states [Nonempty S] (F : Finset P.Spectrum) (s : P.Spectrum → S) :
    ∃ x, ∀ i ∈ F, P.germ i x = P.germ i (s i) := by
  obtain ⟨f, _, eq⟩ := P.patch_finite (R := Set.univ) Set.univ_nonempty
    (fun _ _ _ _ _ => trivial) F (fun i (_ : Unit) => s i) (fun _ _ => trivial)
  exact ⟨f (), fun i hi => eq i hi ()⟩

private theorem live_effects [Nonempty A] (n : ℕ) : {f | P.Implements n f}.Nonempty := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨_, Plan.fixed (fun _ => a), rfl⟩

theorem finite_effects [Nonempty A] (n : ℕ) (F : Finset P.Spectrum)
    (f : P.Spectrum → S → S) (ok : ∀ i ∈ F, P.Implements n (f i)) :
    ∃ g, P.Implements n g ∧ ∀ i ∈ F, ∀ s, P.germ i (g s) = P.germ i (f i s) :=
  P.patch_finite (P.live_effects n)
    (fun d x hx y hy => d.split.merge n x y hx hy) F f ok

/-- An arbitrary family of prescribed local effects has a unique global
realization as a transformation exactly under the neighborhood condition. -/
theorem assemble_germs_iff [Nonempty A] (n : ℕ)
    (want : (i : P.Spectrum) → S → Quotient i.agree) :
    (∃! g, P.Implements n g ∧ ∀ i, P.germ i ∘ g = want i) ↔
      ∀ i : P.Spectrum, ∃ d : P.Center, d ∉ i.ideal ∧
        ∃ f, P.Implements n f ∧ ∀ j : P.Spectrum, d ∉ j.ideal → P.germ j ∘ f = want j := by
  refine Iff.trans ?_ (P.patch_iff (P.live_effects n)
    (fun d x hx y hy => d.split.merge n x y hx hy) (fun i g => g = want i))
  refine ⟨ExistsUnique.exists, ?_⟩
  rintro ⟨g, mem, ok⟩
  exact ⟨g, ⟨mem, ok⟩, fun h a => funext fun s =>
    P.germ_injective (funext fun i => congrFun ((a.2 i).trans (ok i).symm) s)⟩

/-- A common faithful choice of coordinates for *all* decompositions.
The coordinates can be redundant and their types are not specified. -/
def CommonCoordinates : Prop :=
  ∃ (I : Type) (V : I → Type) (view : (i : I) → S → V i),
    Function.Injective (fun s i => view i s) ∧
    ∀ d : P.Decomposition, ∃ B, d.On view B

theorem CommonCoordinates.compatible {P : Plant S O A} (h : P.CommonCoordinates)
    (d e : P.Decomposition) : d.Compatible e := by
  obtain ⟨_, _, _, faithful, all⟩ := h
  obtain ⟨_, dB⟩ := all d
  obtain ⟨_, eB⟩ := all e
  exact dB.compatible eB faithful

/-- Interchange is precisely the obstruction to common coordinates. -/
theorem commonCoordinates_iff :
    P.CommonCoordinates ↔ ∀ d e : P.Decomposition, d.Compatible e :=
  ⟨fun h => h.compatible, fun compat => ⟨P.Spectrum, _, P.germ,
    P.germ_injective, fun d => (P.central_iff_germs d).mp (compat d)⟩⟩

theorem common_of_synchronizing (h : Decomposition.Synchronizing P) :
    P.CommonCoordinates :=
  P.commonCoordinates_iff.mpr fun d => d.central_of_synchronizing h

theorem common_of_preparable (h : Decomposition.Preparable P) :
    P.CommonCoordinates :=
  P.commonCoordinates_iff.mpr fun d => d.central_of_preparable h

end Rati.Physics.Embedded.Plant
