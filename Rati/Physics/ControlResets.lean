/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlIntrinsic
public import Rati.Physics.ControlLatency
public import Rati.Physics.EditProduct

/-!
# Recovering physical components from the monoid of local interventions

Assume every target state can be forced by some one program from every
start, and waiting is possible. The constant effects then identify the states.
Mixing two effects in a maximum-time product gives a state selector by
mixing their resets. Conversely every operational decomposition gives just
such a product. No state variables or privileged actuators are supplied.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

variable {S O A I : Type} {V : I → Type} {P : Plant S O A}
variable {L R : Set P.Effect}

/-- For each target use one uniform intervention, independent of the start.
The time and implementation may depend on the target. -/
def Resettable (P : Plant S O A) : Prop :=
  ∀ t : S, ∃ n, P.Implements n (fun _ => t)

namespace Resettable

variable (h : P.Resettable) (wait : P.Implements 1 id)

include h wait in
theorem preparable : Decomposition.Preparable P := by
  intro t
  obtain ⟨n, reset⟩ := h t
  exact ⟨n, wait_for wait n, reset⟩

/-- The intervention resetting the plant to s, independent of implementation. -/
def point (s : S) : P.Effect := ⟨fun _ => s, h s⟩

@[simp] theorem point_act (s t : S) : (h.point s).act t = s := rfl

@[simp] theorem mul_point (f : P.Effect) (s : S) : f * h.point s = h.point s := rfl

@[simp] theorem point_mul (s : S) (f : P.Effect) :
    h.point s * f = h.point (f.act s) := rfl

/-- In execution order the right zeros are exactly the physical states. -/
noncomputable def points [Nonempty S] : S ≃ {x : P.Effect // ∀ y, y * x = x} where
  toFun s := ⟨h.point s, fun _ => rfl⟩
  invFun x := x.val.act (Classical.arbitrary S)
  left_inv _ := rfl
  right_inv x := Subtype.ext (x.property (h.point _))

variable (k : P.cost.MaxSplit L R)

/-- Extract a state-level replacement from a product of interventions. -/
noncomputable def mix (s t : S) :=
  (k.toDirect.combine (h.point s) (h.point t)).act s

theorem point_mix (s t : S) :
    h.point (h.mix k s t) = k.toDirect.combine (h.point s) (h.point t) := by
  have e := k.toDirect.combine_mul (h.point s) (h.point s) (h.point s) (h.point t)
  rw [mul_point, mul_point, EditFactors.Cost.Direct.combine_self] at e
  exact e.symm

theorem mixed_action (f g : P.Effect) (s t : S) :
    (k.toDirect.combine f g).act (h.mix k s t) = h.mix k (f.act s) (g.act t) := by
  have e := k.toDirect.combine_mul (h.point s) (h.point t) f g
  rw [point_mul, point_mul, ← h.point_mix k s t, point_mul, ← h.point_mix k] at e
  exact congrArg (fun z => z.act s) e.symm

theorem mix_action (f g : P.Effect) (s : S) :
    (k.toDirect.combine f g).act s = h.mix k (f.act s) (g.act s) := by
  have diag : h.mix k s s = s := by rw [mix, EditFactors.Cost.Direct.combine_self, point_act]
  simpa only [diag] using h.mixed_action k f g s s

/-- A common deadline is preserved because the product has the maximum law.
Nothing requires either factor to have its own visible clock. -/
noncomputable def decompose (h : P.Resettable) (wait : P.Implements 1 id)
    (k : P.cost.MaxSplit L R) : P.Decomposition where
  pick := h.mix k
  diag x := by rw [mix, EditFactors.Cost.Direct.combine_self, point_act]
  rect x y z w := by
    have e := k.toDirect.combine_combine (h.point x) (h.point y) (h.point z) (h.point w)
    rw [← h.point_mix k, ← h.point_mix k, ← h.point_mix k, ← h.point_mix k] at e
    exact congrArg (fun f => f.act x) e
  preserve n f ok x y := by
    let z : P.Effect := ⟨f, n, ok⟩
    have eq := h.mixed_action k z z x y
    rw [EditFactors.Cost.Direct.combine_self] at eq
    exact eq
  merge n f g a b := by
    let u : P.Effect := ⟨f, n, a⟩
    let v : P.Effect := ⟨g, n, b⟩
    have le : (k.toDirect.combine u v).duration ≤ n :=
      (k.combine_le u v).trans (max_le (u.least a) (v.least b))
    have valid := ((k.toDirect.combine u v).by_deadline wait n).mpr le
    rwa [funext (h.mix_action k u v)] at valid

end Resettable

namespace Decomposition

variable (d : P.Decomposition)

/-- The effects confined to the first factor. -/
def first : Set P.Effect := {x | ∀ s, d.flip.left (x.act s) s}

theorem mem_first (x : P.Effect) : x ∈ d.first ↔ ∀ s, d.pick (x.act s) s = x.act s := by
  constructor
  · exact fun ok s => (d.flip.left_iff _ _).mp (d.flip.left.symm (ok s))
  · exact fun ok s => d.flip.left.symm ((d.flip.left_iff _ _).mpr (ok s))

theorem On.first_eq {d : P.Decomposition} {view : (i : I) → S → V i} {B : Set I}
    (onB : d.On view B) (faithful : Function.Injective (fun s i => view i s)) :
    d.first = P.fixing view Bᶜ := by
  rw [first, onB.flip.left_eq faithful]
  rfl

theorem On.second_eq {d : P.Decomposition} {view : (i : I) → S → V i} {B : Set I}
    (onB : d.On view B) (faithful : Function.Injective (fun s i => view i s)) :
    d.flip.first = P.fixing view B := by
  rw [onB.flip.first_eq faithful, compl_compl]

/-- Every selector supplies its own faithful two-coordinate description. -/
def sides (b : Bool) := if b then d.flip.pick else d.pick

theorem on_sides : d.On (V := fun _ => S → S) d.sides {false} := by
  intro x y
  constructor
  · rintro i (rfl : i = false)
    exact d.pick_left x y
  · intro i hi
    cases i
    · exact (hi rfl).elim
    · exact d.pick_right x y

theorem sides_injective : Function.Injective (fun s b => d.sides b s) := by
  intro x y eq
  exact (d.reconstruct (x := y) (y := y) (z := x) (congrFun eq false) (congrFun eq true)).trans
    (d.diag y)

theorem maxSplit (wait : P.Implements 1 id) : P.cost.MaxSplit d.first d.flip.first := by
  rw [d.on_sides.first_eq d.sides_injective, d.on_sides.second_eq d.sides_injective]
  exact (d.on_sides.parallel d.sides_injective).maxSplit d.sides_injective wait

end Decomposition

namespace Resettable

variable (h : P.Resettable) (wait : P.Implements 1 id) (k : P.cost.MaxSplit L R)

theorem first : (h.decompose wait k).first = L := by
  ext x
  rw [Decomposition.mem_first, ← k.toDirect.combine_one]
  constructor
  · intro ok
    exact Effect.ext fun s => (h.mix_action k x 1 s).trans (ok s)
  · intro eq s
    exact (h.mix_action k x 1 s).symm.trans (congrArg (fun f => f.act s) eq)

theorem second : (h.decompose wait k).flip.first = R := by
  ext x
  rw [Decomposition.mem_first, ← k.toDirect.one_combine]
  constructor
  · intro ok
    exact Effect.ext fun s => (h.mix_action k 1 x s).trans (ok s)
  · intro eq s
    exact (h.mix_action k 1 x s).symm.trans (congrArg (fun f => f.act s) eq)

end Resettable

namespace Decomposition

/-- The reachable replacements in the first factor recover equality on
the second. In particular no hidden choice of a state description remains. -/
theorem fiber (d : P.Decomposition) (h : Preparable P) (s t : S) :
    d.flip.left s t ↔ ∃ f ∈ d.first, f.act t = s := by
  constructor
  · intro eq
    obtain ⟨n, idle, set⟩ := h s
    let f : P.Effect := ⟨fun u => d.pick s u, n, d.merge n _ _ set idle⟩
    exact ⟨f, fun u => d.pick_right s u, (d.flip.left_iff t s).mp (d.flip.left.symm eq)⟩
  · rintro ⟨f, hf, rfl⟩
    exact hf t

theorem determined (h : Preparable P) {d e : P.Decomposition}
    (l : d.first = e.first) (r : d.flip.first = e.flip.first) : d = e := by
  apply ext
  intro x y
  refine e.reconstruct ?_ ?_
  · rw [← e.flip_flip, e.flip.fiber h, ← r, ← d.flip.fiber h]
    exact d.pick_left x y
  · rw [e.fiber h, ← l, ← d.fiber h]
    exact d.pick_right x y

end Decomposition

variable (h : P.Resettable) (wait : P.Implements 1 id)

include h wait in
/-- Exact correspondence on arbitrary state spaces, with no naming of sites. -/
theorem maxSplit_iff_decomposition (L R : Set P.Effect) :
    P.cost.MaxSplit L R ↔ ∃! d : P.Decomposition, d.first = L ∧ d.flip.first = R := by
  constructor
  · intro k
    refine ⟨h.decompose wait k, ⟨h.first wait k, h.second wait k⟩, fun e he => ?_⟩
    exact Decomposition.determined (h.preparable wait)
      (he.1.trans (h.first wait k).symm) (he.2.trans (h.second wait k).symm)
  · rintro ⟨d, ⟨rfl, rfl⟩, _⟩
    exact d.maxSplit wait

include h wait in
/-- On a resettable finite plant with a way to wait, the components classify
*every* maximum-time product of the local intervention monoid. Each ordered
product is given by a unique subset of the canonical factors. -/
theorem canonical_maxSplit [Finite P.Center] (L R : Set P.Effect) :
    P.cost.MaxSplit L R ↔ ∃! B : Set P.Factor,
      P.fixing (V := fun _ => S → S) P.coordinate Bᶜ = L ∧
      P.fixing (V := fun _ => S → S) P.coordinate B = R := by
  have rep (B : Set P.Factor) :
      (P.powerset.symm B).split.On (V := fun _ => S → S) P.coordinate B := by
    have eq : P.support (P.powerset.symm B) = B := P.powerset.apply_symm_apply _
    have onB := P.on_support (P.powerset.symm B)
    rwa [eq] at onB
  constructor
  · intro k
    let d : P.Center := ⟨h.decompose wait k, (h.decompose wait k).central_of_preparable
      (h.preparable wait)⟩
    have onB := P.on_support d
    refine ⟨P.support d, ⟨(onB.first_eq P.coordinate_injective).symm.trans (h.first wait k),
      (onB.second_eq P.coordinate_injective).symm.trans (h.second wait k)⟩, fun B hB => ?_⟩
    have same : P.powerset.symm B = d := by
      apply Subtype.ext
      exact Decomposition.determined (h.preparable wait)
        (((rep B).first_eq P.coordinate_injective).trans (hB.1.trans (h.first wait k).symm))
        (((rep B).second_eq P.coordinate_injective).trans (hB.2.trans (h.second wait k).symm))
    exact (P.powerset.apply_symm_apply B).symm.trans (congrArg P.powerset same)
  · rintro ⟨B, ⟨rfl, rfl⟩, _⟩
    exact (P.parallel_coordinates B).maxSplit P.coordinate_injective wait

namespace Decomposition

/-- A nontrivial factor of a preparable system admits a choice from every state. -/
theorem live (d : P.Decomposition) (prep : Preparable P) (changes : d.first ≠ {1}) (s : S) :
    P.Live d.left s := by
  by_contra none
  have rigid (t : S) : d.left s t := by
    obtain ⟨n, ⟨p, hp⟩, ⟨q, hq⟩⟩ := prep t
    have eq := ((P.autonomous_iff _).mp d.autonomous).1.forced none (d.left.refl s) p q
    rwa [hp, hq] at eq
  apply changes
  ext f
  constructor
  · intro hf
    apply Effect.ext
    intro t
    have same := d.left.trans (d.left.symm (rigid (f.act t))) (rigid t)
    exact ((d.mem_first f).mp hf t).symm.trans ((d.left_iff _ _).mp same)
  · rintro (rfl : f = 1)
    exact fun _ => d.flip.left.refl _

/-- With arbitrary feedback on one shared sensor, two active autonomous
factors force blindness if every state can be prepared. -/
theorem blind (d : P.Decomposition) (prep : Preparable P)
    (l : d.first ≠ {1}) (r : d.flip.first ≠ {1}) : ∀ s t, P.sense s = P.sense t := by
  intro s t
  let u := d.pick s t
  have a := d.autonomous.sensor s u (d.left.symm (d.pick_left s t)) (d.live prep l s)
  have b := d.flip.autonomous.sensor t u (d.flip.left.symm (d.pick_right s t))
    (d.flip.live prep r t)
  exact a.trans b.symm

end Decomposition

include h wait in
/-- The feedback obstruction also holds for *any* maximum-time product
identified purely from composition and durations, without finiteness. -/
theorem maxSplit_blind (k : P.cost.MaxSplit L R) (l : L ≠ {1}) (r : R ≠ {1}) :
    ∀ s t, P.sense s = P.sense t :=
  (h.decompose wait k).blind (h.preparable wait)
    (by rwa [h.first]) (by rwa [h.second])

end Rati.Physics.Embedded.Plant
