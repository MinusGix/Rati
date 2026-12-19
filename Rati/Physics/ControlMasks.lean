/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlFull
public import Rati.Physics.ControlResets
import Mathlib.Order.Hom.BoundedLattice

/-!
# Every Boolean algebra occurs as the center of an embedded plant

The blind controller can clear any mask and then set any mask in a tick.
It can wait and prepare every state. Its valid splits are exactly the
masks of the given Boolean algebra, with the original order.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Masks

variable (B : Type) [BooleanAlgebra B]

/-- Keep the first mask, then set the second one. -/
def plant : Plant B Unit (B × B) where
  sense _ := ()
  advance s a := (s ⊓ a.1) ⊔ a.2

theorem wait : (plant B).Implements 1 id :=
  ⟨Plan.finish (⊤, ⊥) [], funext fun s => by simp [Plan.run_finish, plant]⟩

theorem prepare (x : B) : (plant B).Implements 1 (fun _ => x) :=
  ⟨Plan.finish (⊥, x) [], funext fun s => by simp [Plan.run_finish, plant]⟩

theorem resettable : (plant B).Resettable := fun x => ⟨1, prepare B x⟩

theorem common : (plant B).CommonCoordinates :=
  (plant B).common_of_preparable ((resettable B).preparable (wait B))

variable {B}

/-- Merging settings on a mask and its complement. -/
def choose (a x y : B) := (x ⊓ a) ⊔ (y ⊓ aᶜ)

theorem left (a x y : B) : choose a x y ⊓ a = x ⊓ a := by
  simp [choose, inf_sup_right, inf_assoc]

theorem right (a x y : B) : choose a x y ⊓ aᶜ = y ⊓ aᶜ := by
  simp [choose, inf_sup_right, inf_assoc]

private theorem ext (a : B) {x y : B} (l : x ⊓ a = y ⊓ a) (r : x ⊓ aᶜ = y ⊓ aᶜ) :
    x = y := by
  calc
    x = (x ⊓ a) ⊔ (x ⊓ aᶜ) := sup_inf_inf_compl.symm
    _ = y := by rw [l, r, sup_inf_inf_compl]

private theorem same (a x : B) : choose a x x = x := sup_inf_inf_compl

private def merge (a : B) (u v : B × B) := (choose a u.1 v.1, choose a u.2 v.2)

private theorem mix (a x y : B) (u v : B × B) :
    (plant B).advance (choose a x y) (merge a u v) =
      choose a ((plant B).advance x u) ((plant B).advance y v) := by
  apply ext a
  · rw [left]
    simp only [plant, merge, inf_sup_right, left]
    rw [inf_inf_distrib_right, left, left, ← inf_inf_distrib_right]
  · rw [right]
    simp only [plant, merge, inf_sup_right, right]
    rw [inf_inf_distrib_right, right, right, ← inf_inf_distrib_right]

private theorem mix_run (a : B) {n : ℕ} (p q : Plan Unit (B × B) n) :
    ∃ r : Plan Unit (B × B) n, ∀ x y, r.run (plant B) (choose a x y) =
      choose a (p.run (plant B) x) (q.run (plant B) y) := by
  induction p with
  | done =>
    cases q
    exact ⟨.done, fun _ _ => rfl⟩
  | step send next ih =>
    cases q with
    | step give more =>
      obtain ⟨r, ok⟩ := ih () (more ())
      refine ⟨.step (fun _ => merge a (send ()) (give ())) (fun _ => r), fun x y => ?_⟩
      change r.run _ ((plant B).advance (choose a x y) _) = _
      rw [mix]
      exact ok _ _

/-- Every mask indeed defines a control decomposition. -/
def split (a : B) : (plant B).Decomposition where
  pick := choose a
  diag x := by exact same a x
  rect x y z w := by exact ext a (by rw [left, left, left]) (by rw [right, right, right])
  preserve := by
    rintro n f ⟨p, rfl⟩ x y
    obtain ⟨r, ok⟩ := mix_run a p p
    have eq : r.run (plant B) = p.run (plant B) := funext fun s => by
      simpa only [same] using ok s s
    rw [← eq, ok, eq]
  merge := by
    rintro _ _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    obtain ⟨r, ok⟩ := mix_run a p q
    exact ⟨r, funext fun s => by simpa only [same] using ok s s⟩

/-- A single pair of inputs reads off the mask of an arbitrary split. -/
def region (d : (plant B).Center) := d.split.pick ⊤ ⊥

def factor (a : B) : (plant B).Center := ⟨split a, (common B).compatible _⟩

@[simp] theorem region_factor (a : B) : region (factor a) = a := by
  change choose a ⊤ ⊥ = a
  simp [choose]

theorem restrict (d : (plant B).Center) (x : B) : d.split.pick x ⊥ = region d ⊓ x := by
  have cmd : (plant B).Implements 1 (fun s => s ⊓ x) :=
    ⟨Plan.finish (x, ⊥) [], funext fun s => by simp [Plan.run_finish, plant]⟩
  simpa only [region, top_inf_eq, bot_inf_eq] using (d.split.preserve _ _ cmd ⊤ ⊥).symm

theorem left_iff (d : (plant B).Center) (x y : B) :
    d.split.left x y ↔ region d ⊓ x = region d ⊓ y := by
  rw [← restrict, ← restrict]
  refine ⟨fun eq => congrFun eq _, fun eq => funext fun z => ?_⟩
  rw [← d.split.left_pick x ⊥ z, eq, d.split.left_pick]

theorem region_le (d e : (plant B).Center) : region d ≤ region e ↔ d ≤ e := by
  constructor
  · intro sub x y eq
    rw [left_iff] at eq ⊢
    rw [← inf_eq_left.mpr sub, inf_assoc, eq, inf_assoc]
  · intro le
    have h : e.split.left ⊤ (region e) := e.split.left.symm (e.split.pick_left _ _)
    have ok := (left_iff d _ _).mp ((Plant.Center.le_iff ..).mp le _ _ h)
    rw [inf_top_eq] at ok
    exact inf_eq_left.mp ok.symm

/-- There are no hidden extra splits. This realizes an arbitrary Boolean
algebra as the center of a blind, resettable plant that can wait. -/
def centerIso (B : Type) [BooleanAlgebra B] : (plant B).Center ≃o B where
  toFun := region
  invFun := factor
  left_inv _ := le_antisymm ((region_le ..).mp (region_factor _).le)
    ((region_le ..).mp (region_factor _).ge)
  right_inv := region_factor
  map_rel_iff' := region_le _ _

variable {I : Type} (e : B ≃o Set I)

def bit (i : I) (s : B) := i ∈ e s

private theorem read_advance (i : I) (s : B) (a : B × B) :
    bit e i ((plant B).advance s a) = ((bit e i s ∧ bit e i a.1) ∨ bit e i a.2) := by
  simp only [bit, plant, e.map_sup, e.map_inf]
  rfl

private theorem combine_bits : ControlFactors.Combines (V := fun _ => Prop) (bit e) := by
  intro f
  refine ⟨e.symm {i | i ∈ e (f i)}, fun i => ?_⟩
  simp [bit]

private theorem one_step : (plant B).CombinesAt (V := fun _ => Prop) (bit e) 1 := by
  intro f
  have cmd (i : I) : ∃ a, ∀ s, (f i).run (plant B) s = (plant B).advance s a := by
    cases f i with
    | step send next =>
      cases h : next ()
      refine ⟨send (), fun s => ?_⟩
      simp [Plan.run, plant, h]
  choose a ok using cmd
  obtain ⟨x, hx⟩ := combine_bits e (fun i => (a i).1)
  obtain ⟨y, hy⟩ := combine_bits e (fun i => (a i).2)
  refine ⟨Plan.finish (x, y) [], fun i => funext fun s => ?_⟩
  change bit e i ((plant B).advance s (x, y)) = bit e i ((f i).run (plant B) s)
  rw [ok, read_advance, read_advance, hx, hy]

theorem product : (plant B).ProductView (V := fun _ => Prop) (bit e) := by
  have auto (i : I) : (plant B).Autonomous (Setoid.ker (bit e i)) := by
    rw [Plant.autonomous_iff]
    refine ⟨fun x y h a => ?_, fun _ _ _ _ => rfl⟩
    rw [Setoid.ker_def, read_advance, read_advance, Setoid.ker_def.mp h]
  refine ⟨fun x y eq => e.injective (Set.ext fun i => eq_iff_iff.mp (congrFun eq i)),
    fun i => ⟨⊤, ⊥, ?_⟩, auto, combine_bits e, (one_step e).all auto, fun d => ?_⟩
  · simp [bit, e.map_bot, e.map_top]
  · let c : (plant B).Center := ⟨d, (common B).compatible d⟩
    have eq (x y) : d.pick x y = choose (region c) x y :=
      congrArg (fun u : (plant B).Center => u.split.pick x y) ((centerIso B).left_inv c).symm
    refine ⟨e (region c), fun x y => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · simp [eq, choose, bit, map_compl', hi]
    · simp [eq, choose, bit, map_compl', show i ∉ e (region c) from hi]

/-- Exact criterion for this entire family, including infinite algebras. -/
theorem hasProduct_iff_powerset (B : Type) [BooleanAlgebra B] :
    (plant B).HasProduct ↔ ∃ I : Type, Nonempty (B ≃o Set I) := by
  constructor
  · rintro ⟨I, V, view, v⟩
    obtain ⟨e⟩ := v.cuts.powerset
    exact ⟨I, ⟨(centerIso B).symm.trans e⟩⟩
  · rintro ⟨I, ⟨e⟩⟩
    exact ⟨I, _, bit e, product e⟩

end Rati.Physics.Embedded.Masks
