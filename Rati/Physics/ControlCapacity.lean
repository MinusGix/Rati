/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlAlphabet
public import Rati.Physics.ControlCuts

/-!
# Sharp command bounds

Independent bits can be set irreversibly, or written and erased.
Both devices have a common start for every pair and can synchronize.
Only the latter can prepare every target independently of the start.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Bits

variable (I : Type) {A : Type} (step : Bool → A → Bool)

def plant : Plant (I → Bool) Unit (I → A) :=
  ⟨fun _ => (), fun s a i => step (s i) (a i)⟩

def site (i : I) (s : I → Bool) := s i

theorem parallel (B : Set I) : (plant I step).Parallel (V := fun _ => Bool) (site I) B := by
  classical
  have localState (D : Set I) :
      (plant I step).Autonomous (sameOn (V := fun _ => Bool) (site I) D) := by
    rw [Plant.autonomous_iff]
    refine ⟨fun s t same a i hi => ?_, fun _ _ _ _ => rfl⟩
    exact congrArg (fun x => step x (a i)) (same i hi)
  rw [Plant.parallel_iff_uniform]
  refine ⟨?_, ?_, localState _, localState _⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact ⟨ControlFactors.splice B s t, rfl⟩
  · intro a b
    refine ⟨fun i => if i ∈ B then a i else b i, fun s => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · simp [plant, site, hi]
    · simp [plant, site, show i ∉ B from hi]

/-- Synchronization rules out alternative bases. Independent bit choices
can be assembled even when the set of sites is infinite. -/
theorem product (sync : Plant.Decomposition.Synchronizing (plant I step)) :
    (plant I step).ProductView (V := fun _ => Bool) (site I) := by
  have cuts := (plant I step).cutView_of_bits (site I) (fun _ _ e => e)
    (fun i => ⟨fun _ => false, fun _ => true, Bool.false_ne_true⟩)
    (parallel I step) ((plant I step).common_of_synchronizing sync)
  have one : (plant I step).CombinesAt (V := fun _ => Bool) (site I) 1 := by
    intro p
    have sent (i : I) : ∃ a, ∀ s, (p i).run (plant I step) s = (plant I step).advance s a := by
      cases p i with
      | step send next =>
        cases h : next ()
        exact ⟨send (), fun s => by simp [Plan.run, plant, h]⟩
    choose a eq using sent
    refine ⟨Plan.finish (fun i => a i i) [], fun i => funext fun s => ?_⟩
    change step (s i) (a i i) = (p i).run (plant I step) s i
    rw [eq]
    rfl
  exact ⟨cuts.faithful, cuts.varies, cuts.autonomous, fun f => ⟨fun i => f i i, fun _ => rfl⟩,
    one.all cuts.autonomous, cuts.covers⟩

theorem factors (sync : Plant.Decomposition.Synchronizing (plant I step)) :
    Nonempty (I ≃ (plant I step).Factor) := by
  obtain ⟨e, _⟩ := (product I step sync).cuts.matchFactors
  exact ⟨e⟩

/-- Each bit can be left alone or set permanently to true. -/
def latch := plant I (fun x a => x || a)

/-- Each bit can be left alone or written to either value. -/
def writer := plant I (fun x (a : Option Bool) => a.getD x)

theorem latch_sync : Plant.Decomposition.Synchronizing (latch I) := by
  have idle : (latch I).Implements 1 id :=
    ⟨Plan.finish (fun _ => false) [], funext fun s => funext fun i => Bool.or_false _⟩
  have set : (latch I).Implements 1 (fun _ _ => true) :=
    ⟨Plan.finish (fun _ => true) [], funext fun s => funext fun i => Bool.or_true _⟩
  exact Plant.Decomposition.synchronizing_of_reset idle set

theorem latch_no_reset [Nonempty I] : ¬ (latch I).Resettable := by
  intro reset
  obtain ⟨n, p, eq⟩ := reset (fun _ => false)
  have fixed : p.run (latch I) (fun _ => true) = fun _ => true := by
    clear eq
    induction p with
    | done => rfl
    | step send next ih =>
      have stay (a) : (latch I).advance (fun _ => true) a = fun _ => true :=
        funext fun i => Bool.true_or (a i)
      rw [Plan.run, stay]
      exact ih _
  rw [eq] at fixed
  obtain ⟨i⟩ := ‹Nonempty I›
  exact Bool.false_ne_true (congrFun fixed i)

theorem writer_reset : (writer I).Resettable := fun t =>
  ⟨1, Plan.finish (fun i => some (t i)) [], rfl⟩

theorem writer_wait : (writer I).Implements 1 id := ⟨Plan.finish (fun _ => none) [], rfl⟩

theorem latch_exact [Finite I] : Nat.card (latch I).Factor = Nat.card I ∧
    Nat.card (I → Bool) = 2 ^ Nat.card (latch I).Factor := by
  obtain ⟨e⟩ := factors I (fun x a => x || a) (latch_sync I)
  have size : Nat.card (latch I).Factor = Nat.card I := Nat.card_congr e.symm
  exact ⟨size, by rw [size, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]⟩

theorem writer_exact [Finite I] : Nat.card (writer I).Factor = Nat.card I ∧
    Nat.card (I → Option Bool) = 3 ^ Nat.card (writer I).Factor := by
  obtain ⟨e⟩ := factors I (fun x (a : Option Bool) => a.getD x)
    (fun x y => Plant.Decomposition.synchronizing_of_reset (writer_wait I) (s := x)
      (show (writer I).Implements 1 (fun _ => x) from
        ⟨Plan.finish (fun i => some (x i)) [], rfl⟩) x y)
  have size : Nat.card (writer I).Factor = Nat.card I := Nat.card_congr e.symm
  exact ⟨size, by rw [size, Nat.card_fun, Nat.card_eq_fintype_card (α := Option Bool),
    Fintype.card_option, Fintype.card_bool]⟩

end Rati.Physics.Embedded.Bits
