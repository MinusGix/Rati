/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchEffective
import Rati.LogicalInduction.Branching

/-!
# The exact effective criterion for online prices

For necessity, it suffices to compute *one bit* from each public prefix,
the comparison of the quote with the current midpoint. For sufficiency
the constructed rule computes the entire quote as a finite list of bits.
The list specifies a dyadic interval midpoint with an exact interpretation
over any ordered field. No arbitrary field operations are assumed computable.
-/

namespace Rati.LogicalInduction.Branching.Effective

open Encodable

variable {S : Set Path} {g : List Bool → Bool} {x : Path} {n : ℕ}

open Universal Universal.Interval

theorem history_computable {A : Type*} [Primcodable A]
    {E : A → Path} (he : Computable₂ E) :
    Computable₂ fun a i => history (E a) i := by
  let step (p : A × ℕ) (v : ℕ × List Bool) := v.2 ++ [E p.1 v.1]
  have c : Computable₂ step :=
    Computable.list_concat.comp (Computable.snd.comp .snd)
      (he.comp (Computable.fst.comp .fst) (Computable.fst.comp .snd))
  apply (Computable.nat_rec .snd (.const []) c).of_eq
  rintro ⟨a, i⟩
  change Nat.rec (motive := fun _ => List Bool) [] (fun j t => t ++ [E a j]) i =
    history (E a) i
  induction i with
  | zero => rfl
  | succ i ih => simp [ih, history, List.range_succ]

/-- Reuse the prefix at each step. This calls the predictor once per
simulated bit, avoiding repeated reconstruction of earlier rollouts. -/
def simulate (g : List Bool → Bool) (v : List Bool) : ℕ → List Bool
  | 0 => v
  | n+1 =>
    let t := simulate g v n
    t ++ [g t]

theorem simulated (g : List Bool → Bool) (v : List Bool) (k : ℕ) :
    simulate g v k = history (continueFrom g v) (v.length + k) := by
  induction k with
  | zero =>
    rw [simulate, Nat.add_zero, continueFrom,
      history_online _ _ _ (rollout_agrees (drive g) (unpack v) v.length)]
    refine List.ext_getElem? fun i => ?_
    rcases lt_or_ge i v.length with hi | hi
    · rw [get_history _ hi, unpack, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl
    rw [List.getElem?_eq_none hi, List.getElem?_eq_none (by simpa)]
  | succ k ih =>
    rw [simulate, ih, show v.length + (k+1) = (v.length + k) + 1 by omega]
    have eq : continueFrom g v (v.length+k) = g (history (continueFrom g v) (v.length+k)) :=
      rollout_follows (drive_online g) (unpack v) (Nat.le_add_right ..)
    simp only [history, List.range_succ, List.map_append, List.map_singleton]
    rw [eq]
    rfl

/-- Simulate one more bit than the public history, plus `k` extra steps. -/
def codeAhead (g : List Bool → Bool) (k : ℕ) (v : List Bool) : List Bool :=
  simulate g v (v.length+k+1)

theorem codeAhead_computable (h : Computable g) (k : ℕ) : Computable (codeAhead g k) := by
  have depth : Computable fun v : List Bool => v.length + (v.length+k+1) :=
    Primrec.nat_add.to_comp.comp .list_length <|
      Computable.succ.comp (Primrec.nat_add.to_comp.comp .list_length (.const k))
  exact ((history_computable (continue_computable h)).comp .id depth).of_eq
    fun v => (simulated g v _).symm

def quoteCode (g : List Bool → Bool) : List Bool → List Bool := codeAhead g 0

theorem code_computable (h : Computable g) : Computable (quoteCode g) :=
  codeAhead_computable h 0

theorem continue_history (g : List Bool → Bool) (x : Path) (n : ℕ) :
    continueFrom g (history x n) = rollout (drive g) x n := by
  rw [continueFrom, length_history]
  exact rollout_online (drive_online g) _ _ n (unpack_same x n)

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Decode by following the indicated children of the unit interval, then
returning the midpoint. The list need not encode an infinite path. -/
def publish (R : Type*) [Field R] (v : List Bool) : Unit → R :=
  payoff (center R (unpack v) v.length)

def posted (R : Type*) [Field R] (code : List Bool → List Bool) : Rule (Unit → R) :=
  fun x n => publish R (code (history x n))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem posted_online (code : List Bool → List Bool) : Online (posted R code) :=
  fun x y n h => congrArg (fun v => publish R (code v)) (history_online x y n h)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem posted_eq (g : List Bool → Bool) :
    posted R (quoteCode g) = forecast R (drive g) := by
  funext x n
  simp only [posted, quoteCode, codeAhead, simulated, publish, length_history, Nat.add_zero,
    continue_history, forecast]
  exact congrArg payoff (center_online R _ _ _ (unpack_same _ _))

theorem read_forecast {f : Rule Bool} (online : Online f) :
    readPrice (forecast R f) = f := by
  funext x i
  let y := rollout f x i
  have same : Same y x i := rollout_agrees f x i
  have eq : y i = f x i := (rollout_follows online x le_rfl).trans (online _ x i same)
  have h := side (by omega : i < i + (i+1)) (possible R y _)
  rw [center_online R _ _ i same, eq] at h
  have pos := radius_pos R i
  change decide (center R x i ≤ center R y (i + (i+1))) = f x i
  cases e : f x i <;> simp [e] at h ⊢ <;> linarith

/-- The quote only needs a total computable comparison with today's
midpoint. On histories outside `S` the comparison program need not match it. -/
def Readable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (S : Set Path) : Prop :=
  ∃ (M : Rule (Unit → R)) (g : List Bool → Bool), Online M ∧ Computable g ∧
    ∀ x ∈ S, (∀ n, readPrice M x n = drive g x n) ∧
      IsLogicalInductorStream (stream R x) payoff Set.univ (M x)

theorem Covered.market (h : Covered S) :
    ∃ (code : List Bool → List Bool) (g : List Bool → Bool),
      Computable code ∧ Computable g ∧ readPrice (posted R code) = drive g ∧
      ∀ x ∈ S, IsLogicalInductorStream (stream R x) payoff Set.univ (posted R code x) := by
  obtain ⟨g, comp, fits⟩ := h.predictable
  refine ⟨quoteCode g, g, code_computable comp, comp, ?_, ?_⟩
  · rw [posted_eq, read_forecast (drive_online g)]
  rw [posted_eq]
  intro x hx
  obtain ⟨_, cap⟩ := fits x hx
  exact safe_of_errors (drive_online g) cap

theorem readable_iff [Archimedean R] : Readable R S ↔ Covered S := by
  constructor
  · rintro ⟨M, g, _, comp, fits⟩
    apply Predictable.covered
    refine ⟨g, comp, fun x hx => ?_⟩
    obtain ⟨eq, safe⟩ := fits x hx
    obtain ⟨d, bound⟩ := mistakes_of_safe safe
    have bit : ∀ n, guess (M x) x n = drive g x n := eq
    refine ⟨d, fun n => ?_⟩
    simpa only [errors, bit] using bound n
  intro h
  obtain ⟨code, g, _, comp, eq, safe⟩ := h.market (R := R)
  exact ⟨posted R code, g, posted_online code, comp, fun x hx =>
    ⟨fun n => by rw [eq], safe x hx⟩⟩

end Rati.LogicalInduction.Branching.Effective
