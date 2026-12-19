/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlComponents
public import Rati.Physics.ControlEffects
public import Rati.Physics.EditParallel

/-!
# From autonomous control to the duration law

Once the physical state is faithfully represented and the controller can
wait, a parallel cut induces an internal direct product of *actual effects*.
The shortest deadline is the maximum of the two local times. This rules out
every nontrivial additive factorization if both sides allow any choice.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

variable {I S O A : Type} {V : I → Type}
variable {P : Plant S O A} {view : (i : I) → S → V i} {B : Set I}
variable {n : ℕ}

/-- The wait operation can itself use the sensor. -/
theorem wait_for (wait : P.Implements 1 id) (k : ℕ) : P.Implements k id := by
  induction k with
  | zero => exact ⟨.done, rfl⟩
  | succ k ih => exact ih.seq wait

theorem Effect.by_deadline (wait : P.Implements 1 id) (x : P.Effect) (k : ℕ) :
    P.Implements k x.act ↔ x.duration ≤ k := by
  refine ⟨x.least, fun le => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  exact x.fastest.seq (wait_for wait m)

/-- The submonoid which leaves every coordinate of B untouched. -/
def fixing (P : Plant S O A) (view : (i : I) → S → V i) (B : Set I) : Set P.Effect :=
  {x | ∀ s, sameOn view B (x.act s) s}

theorem one_fixing : (1 : P.Effect) ∈ P.fixing view B := fun _ => (sameOn view B).refl _

theorem mul_fixing (x : P.Effect) (hx : x ∈ P.fixing view B)
    (y : P.Effect) (hy : y ∈ P.fixing view B) : x * y ∈ P.fixing view B :=
  fun s => (sameOn view B).trans (hy (x.act s)) (hx s)

theorem Autonomous.effect {r : Setoid S} (h : P.Autonomous r)
    (x : P.Effect) (s t : S) (eq : r s t) : r (x.act s) (x.act t) := by
  obtain ⟨p, same⟩ := x.fastest
  rw [← same]
  exact h _ p _ _ eq

variable {x y z : P.Effect}

private theorem agree (faithful : Function.Injective (fun s i => view i s))
    (l : ∀ s, sameOn view B (x.act s) (y.act s))
    (r : ∀ s, sameOn view Bᶜ (x.act s) (y.act s)) : x = y := by
  apply Effect.ext
  intro s
  apply faithful
  funext i
  by_cases hi : i ∈ B
  · exact l s i hi
  · exact r s i hi

/-- At any common deadline the two output halves can be specified separately. -/
theorem Parallel.join (h : P.Parallel view B) (px : P.Implements n x.act)
    (py : P.Implements n y.act) : ∃ z : P.Effect, P.Implements n z.act ∧
      (∀ s, sameOn view B (z.act s) (x.act s)) ∧
      (∀ s, sameOn view Bᶜ (z.act s) (y.act s)) := by
  obtain ⟨p, hp⟩ := px
  obtain ⟨q, hq⟩ := py
  obtain ⟨r, both⟩ := (P.cut_effects_iff view n B).mp (h.merge n) p q
  rw [← hp, ← hq]
  exact ⟨Effect.ofPlan P r, ⟨r, rfl⟩, fun s => (both s).1, fun s => (both s).2⟩

namespace Parallel

variable (h : P.Parallel view B) (faithful : Function.Injective (fun s i => view i s))
  (wait : P.Implements 1 id)

include h in
private theorem right_product (hx : x ∈ P.fixing view Bᶜ) (y : P.Effect) (s : S) :
    sameOn view Bᶜ ((x * y).act s) (y.act s) :=
  h.right.effect y _ _ (hx s)

include h faithful in
theorem commute (hx : x ∈ P.fixing view Bᶜ) (hy : y ∈ P.fixing view B) :
    x * y = y * x := by
  refine agree faithful (B := B) (fun s => ?_) (fun s => ?_)
  · exact (sameOn view B).trans (hy (x.act s))
      ((sameOn view B).symm (h.left.effect x _ _ (hy s)))
  · exact (sameOn view Bᶜ).trans (h.right_product hx y s)
      ((sameOn view Bᶜ).symm (hx (y.act s)))

include h faithful wait in
/-- Project a program onto each side by splicing with the identity. -/
theorem project (pz : P.Implements n z.act) :
    ∃ x ∈ P.fixing view Bᶜ, ∃ y ∈ P.fixing view B, x * y = z ∧
      P.Implements n x.act ∧ P.Implements n y.act := by
  have idle : P.Implements n (1 : P.Effect).act := wait_for wait n
  obtain ⟨x, px, l, hx⟩ := h.join pz idle
  obtain ⟨y, py, hy, r⟩ := h.join idle pz
  refine ⟨x, hx, y, hy, ?_, px, py⟩
  exact agree faithful (B := B) (fun s => (sameOn view B).trans (hy _) (l s))
    (fun s => (sameOn view Bᶜ).trans (h.right_product hx y s) (r s))

include h faithful in
theorem unique (x : P.Effect) (hx : x ∈ P.fixing view Bᶜ)
    (y : P.Effect) (hy : y ∈ P.fixing view B)
    (u : P.Effect) (hu : u ∈ P.fixing view Bᶜ) (v : P.Effect) (hv : v ∈ P.fixing view B)
    (eq : x * y = u * v) : x = u ∧ y = v := by
  let l := sameOn view B
  let r := sameOn view Bᶜ
  constructor
  · refine agree faithful (B := B) (fun s => ?_) (fun s => r.trans (hx s) (r.symm (hu s)))
    have after : l ((x * y).act s) (u.act s) := by rw [eq]; exact hv _
    exact l.trans (l.symm (hy _)) after
  · refine agree faithful (B := B) (fun s => l.trans (hy s) (l.symm (hv s))) (fun s => ?_)
    have after : r ((x * y).act s) (v.act s) := by rw [eq]; exact h.right_product hu v s
    exact r.trans (r.symm (h.right_product hx y s)) after

include h faithful wait in
theorem duration (hx : x ∈ P.fixing view Bᶜ) (hy : y ∈ P.fixing view B) :
    (x * y).duration = max x.duration y.duration := by
  apply Nat.le_antisymm
  · let k := max x.duration y.duration
    obtain ⟨z, pz, l, r⟩ := h.join ((x.by_deadline wait k).mpr (le_max_left _ _))
      ((y.by_deadline wait k).mpr (le_max_right _ _))
    have eq : x * y = z := agree faithful (B := B)
      (fun s => (sameOn view B).trans (hy _) ((sameOn view B).symm (l s)))
      (fun s => (sameOn view Bᶜ).trans (h.right_product hx y s) ((sameOn view Bᶜ).symm (r s)))
    exact (x * y).least (eq.symm ▸ pz)
  · obtain ⟨u, hu, v, hv, eq, pu, pv⟩ := h.project faithful wait (x * y).fastest
    obtain ⟨rfl, rfl⟩ := h.unique faithful u hu v hv x hx y hy eq
    exact max_le (u.least pu) (v.least pv)

include h faithful wait in
theorem maxSplit : P.cost.MaxSplit (P.fixing view Bᶜ) (P.fixing view B) where
  unitL := one_fixing
  unitR := one_fixing
  mulL := mul_fixing
  mulR := mul_fixing
  commute := fun _ hx _ hy => h.commute faithful hx hy
  unique := h.unique faithful
  onto z := by
    obtain ⟨x, hx, y, hy, eq, _⟩ := h.project faithful wait z.fastest
    exact ⟨x, hx, y, hy, eq⟩
  time := fun _ hx _ hy => h.duration faithful wait hx hy

include h in
theorem compl : P.Parallel view Bᶜ where
  state := h.state.compl
  left := h.right
  right := by rw [compl_compl]; exact h.left
  merge n := (h.merge n).compl

include h wait in
/-- Any pair of distinct local outcomes can be realized while the other side waits. -/
theorem nontrivial (live : ∃ s, P.Live (sameOn view B) s) : P.fixing view Bᶜ ≠ {1} := by
  obtain ⟨s, ls⟩ := live
  obtain ⟨n, p, q, diff⟩ := (((P.autonomous_iff _).mp h.left).1.live_iff s).mp ls
  intro trivial
  have rigid (v : Plan O A n) : sameOn view B s (v.run P s) := by
    have idle : P.Implements n (1 : P.Effect).act := wait_for wait n
    obtain ⟨z, _, l, r⟩ := h.join (x := Effect.ofPlan P v) ⟨v, rfl⟩ idle
    have hz : z ∈ P.fixing view Bᶜ := r
    rw [trivial, Set.mem_singleton_iff] at hz
    rw [hz] at l
    exact l s
  exact diff ((sameOn view B).trans ((sameOn view B).symm (rigid p)) (rigid q))

include h faithful wait in
/-- Even a different choice of factors cannot make the minimum times add. -/
theorem no_additive (left : ∃ s, P.Live (sameOn view B) s)
    (right : ∃ s, P.Live (sameOn view Bᶜ) s) {L R : Set P.Effect} (d : P.cost.Split L R) :
    L = {1} ∨ R = {1} := by
  have other := h.compl.nontrivial wait right
  rw [compl_compl] at other
  exact (h.maxSplit faithful wait).no_additive (h.nontrivial wait left) other d

end Parallel

/-- Conversely, given autonomous state factors, the maximum law and the
direct product of effects recover *all* simultaneous deadlines. -/
theorem parallel_iff_maxSplit (faithful : Function.Injective (fun s i => view i s))
    (wait : P.Implements 1 id) (state : ControlFactors.Cut (states view) B)
    (left : P.Autonomous (sameOn view B)) (right : P.Autonomous (sameOn view Bᶜ)) :
    P.Parallel view B ↔ P.cost.MaxSplit (P.fixing view Bᶜ) (P.fixing view B) := by
  refine ⟨fun h => h.maxSplit faithful wait, fun split => ⟨state, left, right, fun k => ?_⟩⟩
  rw [cut_effects_iff]
  intro p q
  obtain ⟨x, hx, y, hy, ep⟩ := split.onto (Effect.ofPlan P p)
  obtain ⟨u, hu, v, hv, eq⟩ := split.onto (Effect.ofPlan P q)
  have bound (w : Plan O A k) : P.cost.price (Effect.ofPlan P w) ≤ k :=
    (Effect.ofPlan P w).least ⟨w, rfl⟩
  have lx := bound p
  have rv := bound q
  rw [← ep, split.time x hx y hy] at lx
  rw [← eq, split.time u hu v hv] at rv
  have ok : P.cost.price (x * v) ≤ k := by
    rw [split.time x hx v hv]
    exact max_le ((max_le_iff.mp lx).1) ((max_le_iff.mp rv).2)
  obtain ⟨r, er⟩ := ((x * v).by_deadline wait k).mpr ok
  refine ⟨r, fun s => ?_⟩
  change sameOn view B (r.run P s) ((Effect.ofPlan P p).act s) ∧
    sameOn view Bᶜ (r.run P s) ((Effect.ofPlan P q).act s)
  rw [er, ← ep, ← eq]
  exact ⟨(sameOn view B).trans (hv _) ((sameOn view B).symm (hy _)),
    right.effect v _ _ ((sameOn view Bᶜ).trans (hx _) ((sameOn view Bᶜ).symm (hu _)))⟩

end Rati.Physics.Embedded.Plant
