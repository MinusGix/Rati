/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagPartition

/-!
# All optimal deterministic tables near independence

Both the shape and the rates are forced. A support property of the
resulting table will let us remove the independent seed from a finite
random extension.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

open Priority

variable {n : Noise} {I J S D : Type} [Fintype I] [Fintype J]
    {x : Axis I} {y : Axis J} {s : I × J → S}

theorem InOrder.transfer (ord : InOrder n x y s)
    {t : I × J → D} (same : ∀ a b, s a = s b ↔ t a = t b) : InOrder n x y t := by
  obtain ⟨u,v,rates,cells⟩ := ord
  exact ⟨u,v,rates,fun a b => (same a b).symm.trans (cells a b)⟩

theorem PinnedTable.transfer (form : PinnedTable n x y s)
    {t : I × J → D} (same : ∀ a b, s a = s b ↔ t a = t b) : PinnedTable n x y t := by
  rcases form with l|r
  · exact Or.inl (l.transfer same)
  · exact Or.inr (r.transfer fun a b => same a.swap b.swap)

/-- A row with the same set of possible labels as another row agrees
with it in every column. Even one inclusion is sufficient. -/
theorem PinnedTable.row_eq (form : PinnedTable n x y s) (i k : I) (j : J)
    (shares : ∃ l, s (i, j) = s (k, l)) : s (i, j) = s (k, j) := by
  obtain ⟨l,eq⟩ := shares
  rcases form with ⟨u,v,_,ord⟩ | ⟨u,v,_,ord⟩
  · have a : u i = u k := congrArg Prod.fst ((ord _ _).mp eq)
    exact (ord _ _).mpr (by simp [Local.flags,Local.reply,a])
  · have a := (ord (j, i) (l, k)).mp eq
    refine (ord (j, i) (j, k)).mpr ?_
    simp only [Local.flags,Local.reply,Prod.mk.injEq] at a ⊢
    exact ⟨trivial,by simpa only [a.1] using a.2⟩

/-- All three budget constraints are equalities, in addition to the
structural description of the shared record. -/
structure AtPin (n : Noise) (x : Axis I) (y : Axis J) (s : I × J → S) : Prop where
  form : PinnedTable n x y s
  first : (Axis.table n x y).given s Prod.fst = pinScore n
  second : (Axis.table n x y).given s Prod.snd = pinScore n
  entropy : (Axis.table n x y).H s = information n + pinScore n

theorem AtPin.cost (e : AtPin n x y s) : Axis.cost n x y s = pinScore n := by
  unfold Axis.cost
  dsimp only
  rw [e.first,e.second,e.entropy,max_self]
  unfold information
  rw [show log 2 - binEntropy n.p + pinScore n + pinScore n -
    (log 2 - binEntropy n.p + pinScore n) = pinScore n by ring,max_self]

theorem AtPin.transfer (e : AtPin n x y s) {t : I × J → D}
    (same : ∀ a b, s a = s b ↔ t a = t b) : AtPin n x y t := by
  have eq {B : Type} (f : I × J → B) :
      (Axis.table n x y).given s f = (Axis.table n x y).given t f :=
    congrArg (· - (Axis.table n x y).H f) ((Axis.table n x y).H_congr (by simp [same]))
  exact ⟨e.form.transfer same,(eq _).symm.trans e.first,(eq _).symm.trans e.second,
    ((Axis.table n x y).H_congr same).symm.trans e.entropy⟩

theorem AtPin.swap (e : AtPin n y x (s ∘ Prod.swap)) : AtPin n x y s := by
  have l : (Axis.table n y x).given (s ∘ Prod.swap) Prod.fst =
      (Axis.table n x y).given s Prod.snd := (Axis.swap n y x).given s Prod.snd
  have r : (Axis.table n y x).given (s ∘ Prod.swap) Prod.snd =
      (Axis.table n x y).given s Prod.fst := (Axis.swap n y x).given s Prod.fst
  exact ⟨Or.symm e.form,r.symm.trans e.second,l.symm.trans e.first,
    ((Axis.swap n y x).H s).symm.trans e.entropy⟩

theorem Labeling.atPin [Finite S] (T : Labeling n I J S)
    (h : High n) (hx : Close n T.E.size) (hy : Close n T.E.swap.size)
    (m : T.E.mass ≤ 2 * information n) (order : T.charged ≤ T.swap.charged)
    (cheap : Axis.cost n T.x T.y T.s ≤ pinScore n) : AtPin n T.x T.y T.s := by
  have e := T.saturated h hx hy m order cheap
  refine ⟨Or.inl (T.in_order h hx hy e cheap),e.first_pin,e.second_pin,?_⟩
  change T.law.H T.s = _
  linarith only [e.joint_pin,e.first_pin,e.second_pin]

private theorem classify_finite [Finite S] (h : High n)
    (cheap : Axis.cost n x y s ≤ pinScore n) : AtPin n x y s := by
  obtain ⟨z,m,hx,hy⟩ := RareEvent.locate_table n x y s h cheap
  let T : Labeling n I J S := ⟨x,y,s,z,hx.pos,hy.pos⟩
  rcases le_total T.charged T.swap.charged with le|le
  · exact T.atPin h hx hy m le cheap
  · exact AtPin.swap (T.swap.atPin h hy hx (T.E.mass_swap.trans_le m) le
      (T.swap_cost.trans_le cheap))

/-- No finiteness hypothesis on the shared alphabet is needed. -/
theorem High.classify (h : High n) (cheap : Axis.cost n x y s ≤ pinScore n) :
    AtPin n x y s := by
  classical
  let f := Set.rangeFactorization s
  have same (a b) : f a = f b ↔ s a = s b := Subtype.ext_iff
  have fit := classify_finite (s := f) (x := x) (y := y) h ((cost_congr same).trans_le cheap)
  exact fit.transfer same

theorem High.table_iff (h : High n) : Axis.cost n x y s = pinScore n ↔ PinnedTable n x y s :=
  ⟨fun e => (h.classify e.le).form, fun form => (h.classify (form.optimal h)).cost⟩

end Rati.Condensation.NoisyParity.Masks.Weak
