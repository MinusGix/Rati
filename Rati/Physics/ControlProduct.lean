/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlAutonomy
public import Rati.Physics.ControlMenu

/-!
# Products of interventions that respect local state

The two halves of a response can be chosen independently at every horizon.
In addition each output half must be a function of its own input half.
Both requirements reduce to a one-step combination test and the autonomy
criterion. This concerns every controller allowed to access a shared sensor.
-/

@[expose] public section

namespace Rati.Physics.Embedded

open ControlFactors

variable {I S O A : Type} {V : I → Type}
variable (view : (i : I) → S → V i)

/-- Physical states may satisfy joint constraints on their coordinates. -/
def states : Set ((i : I) → V i) := Set.range fun s i => view i s

/-- Two complete states describe the same state on the named side. -/
def sameOn (B : Set I) : Setoid S where
  r s t := ∀ i ∈ B, view i s = view i t
  iseqv := ⟨fun _ _ _ => rfl, fun eq i hi => (eq i hi).symm,
    fun e f i hi => (e i hi).trans (f i hi)⟩

theorem combine_states {B : Set I} (h : Cut (states view) B) (s t : S) :
    ∃ z, sameOn view B s z ∧ sameOn view Bᶜ t z := by
  obtain ⟨z, eq⟩ := h _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  refine ⟨z, fun i hi => ?_, fun i hi => ?_⟩
  · exact ((congrFun eq i).trans (splice_inside hi)).symm
  · exact ((congrFun eq i).trans (splice_outside hi)).symm

namespace Plant

variable (P : Plant S O A)

/-- The transformations of each coordinate, compared at all initial states. -/
def effects (n : ℕ) : Set ((i : I) → S → V i) :=
  P.sites n id (fun i _ => view i)

/-- At each deadline any two programs can be combined across the cut,
and neither projected transformation needs the other input coordinates. -/
structure Parallel (B : Set I) : Prop where
  state : Cut (states view) B
  left : P.Autonomous (sameOn view B)
  right : P.Autonomous (sameOn view Bᶜ)
  merge : ∀ n, Cut (P.effects view n) B

/-- The combined command may depend on the reading, but must be valid on
every state giving that reading. -/
def Mix (B : Set I) : Prop :=
  ∀ (o : O) (a b : A), ∃ c, ∀ s, P.sense s = o →
    sameOn view B (P.advance s c) (P.advance s a) ∧
    sameOn view Bᶜ (P.advance s c) (P.advance s b)

variable {view P} {B : Set I}

theorem cut_effects_iff (P : Plant S O A) (view : (i : I) → S → V i) (n : ℕ) (B : Set I) :
    Cut (P.effects view n) B ↔ ∀ p q : Plan O A n, ∃ r : Plan O A n, ∀ s,
      sameOn view B (r.run P s) (p.run P s) ∧ sameOn view Bᶜ (r.run P s) (q.run P s) := by
  constructor
  · intro h p q
    obtain ⟨r, eq⟩ := h _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    refine ⟨r, fun s => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · exact congrFun ((congrFun eq i).trans (splice_inside hi)) s
    · exact congrFun ((congrFun eq i).trans (splice_outside hi)) s
  · rintro h _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    obtain ⟨r, both⟩ := h p q
    refine ⟨r, ?_⟩
    funext i
    by_cases hi : i ∈ B
    · rw [splice_inside hi]
      exact funext fun s => (both s).1 i hi
    · rw [splice_outside hi]
      exact funext fun s => (both s).2 i hi

theorem mix_of_cut (h : Cut (P.effects view 1) B) : P.Mix view B := by
  intro o a b
  obtain ⟨r, acts⟩ := (P.cut_effects_iff view 1 B).mp h (Plan.finish a []) (Plan.finish b [])
  cases r with
  | step send next =>
    refine ⟨send o, fun s eq => ?_⟩
    specialize acts s
    rw [Plan.run, eq] at acts
    cases hnext : next o
    rw [hnext] at acts
    exact acts

/-- Combine the two first commands for this reading, then use the combined
suffix for the two requested continuations. Autonomy licenses the change of
starting state for each continuation, including changes to future readings. -/
theorem Mix.all (mix : P.Mix view B) (left : P.Autonomous (sameOn view B))
    (right : P.Autonomous (sameOn view Bᶜ)) (n : ℕ) : Cut (P.effects view n) B := by
  rw [cut_effects_iff]
  induction n with
  | zero =>
    intro p q
    cases p
    cases q
    exact ⟨.done, fun s => ⟨(sameOn view B).refl s, (sameOn view Bᶜ).refl s⟩⟩
  | succ n ih =>
    intro p q
    cases p with
    | step a l =>
      cases q with
      | step b r =>
        choose c first using fun o => mix o (a o) (b o)
        choose cont rest using fun o => ih (l o) (r o)
        refine ⟨.step c cont, fun s => ?_⟩
        let o := P.sense s
        obtain ⟨hl, hr⟩ := first o s rfl
        obtain ⟨ll, rr⟩ := rest o (P.advance s (c o))
        exact ⟨(sameOn view B).trans ll (left n (l o) _ _ hl),
          (sameOn view Bᶜ).trans rr (right n (r o) _ _ hr)⟩

/-- A test that mentions no policies, using only the original plant. -/
theorem parallel_iff (P : Plant S O A) (view : (i : I) → S → V i) (B : Set I) :
    P.Parallel view B ↔ Cut (states view) B ∧ P.Mix view B ∧
      (P.OpenLoop (sameOn view B) ∧ P.LocalSensor (sameOn view B)) ∧
      (P.OpenLoop (sameOn view Bᶜ) ∧ P.LocalSensor (sameOn view Bᶜ)) := by
  rw [← autonomous_iff, ← autonomous_iff]
  exact ⟨fun h => ⟨h.state, mix_of_cut (h.merge 1), h.left, h.right⟩,
    fun ⟨state, mix, l, r⟩ => ⟨state, l, r, mix.all l r⟩⟩

/-- With N states it suffices to test recombination at time one and input
locality through time N. There is no need to test recombination again. -/
theorem parallel_iff_bounded [Fintype S] (P : Plant S O A)
    (view : (i : I) → S → V i) (B : Set I) :
    P.Parallel view B ↔ Cut (states view) B ∧ Cut (P.effects view 1) B ∧
      ∀ n ≤ Fintype.card S, P.LocalAt (sameOn view B) n ∧ P.LocalAt (sameOn view Bᶜ) n := by
  constructor
  · exact fun h => ⟨h.state, h.merge 1, fun n _ => ⟨h.left n, h.right n⟩⟩
  · rintro ⟨state, one, h⟩
    have l := (P.autonomous_iff_bounded (sameOn view B)).mpr fun n hn => (h n hn).1
    have r := (P.autonomous_iff_bounded (sameOn view Bᶜ)).mpr fun n hn => (h n hn).2
    exact ⟨state, l, r, (mix_of_cut one).all l r⟩

/-- If each side ever admits a choice, the shared sensor is constant wherever
*either* side still admits a choice, even if their active states are different. -/
theorem Parallel.constant_on_live (h : P.Parallel view B)
    (l : ∃ s, P.Live (sameOn view B) s) (r : ∃ t, P.Live (sameOn view Bᶜ) t) :
    ∃ o, ∀ s, P.Live (sameOn view B) s ∨ P.Live (sameOn view Bᶜ) s → P.sense s = o := by
  have cross (s t : S) (ls : P.Live (sameOn view B) s) (rt : P.Live (sameOn view Bᶜ) t) :
      P.sense s = P.sense t := by
    obtain ⟨z, left, right⟩ := combine_states view h.state s t
    exact (h.left.sensor _ z left ls).trans (h.right.sensor _ z right rt).symm
  obtain ⟨s, ls⟩ := l
  obtain ⟨t, rt⟩ := r
  refine ⟨P.sense s, ?_⟩
  rintro u (lu | ru)
  · exact (cross u t lu rt).trans (cross s t ls rt).symm
  · exact (cross s u ls ru).symm

/-- A single command combines the two desired commands at *every* state. -/
def UniformMix (P : Plant S O A) (view : (i : I) → S → V i) (B : Set I) : Prop :=
  ∀ a b, ∃ c, ∀ s, sameOn view B (P.advance s c) (P.advance s a) ∧
    sameOn view Bᶜ (P.advance s c) (P.advance s b)

theorem UniformMix.mix (m : P.UniformMix view B) : P.Mix view B := by
  intro _ a b
  obtain ⟨c, h⟩ := m a b
  exact ⟨c, fun s _ => h s⟩

/-- The apparent freedom to mix differently on each sensor cell is redundant.
If both sides are active there is just one reading where it could matter.
If one side is always forced, use the command requested by the other. -/
theorem Parallel.uniform (h : P.Parallel view B) : P.UniformMix view B := by
  intro a b
  have forced (r : Setoid S) (s : S) (dead : ¬ P.Live r s) (u v : A) :
      r (P.advance s u) (P.advance s v) := by
    by_contra ne
    exact dead ⟨[], u, v, ne⟩
  by_cases left : ∃ s, P.Live (sameOn view B) s
  · by_cases right : ∃ s, P.Live (sameOn view Bᶜ) s
    · obtain ⟨o, blind⟩ := h.constant_on_live left right
      obtain ⟨c, works⟩ := mix_of_cut (h.merge 1) o a b
      refine ⟨c, fun s => ?_⟩
      by_cases seen : P.sense s = o
      · exact works s seen
      · exact ⟨forced _ s (fun l => seen (blind s (.inl l))) c a,
          forced _ s (fun r => seen (blind s (.inr r))) c b⟩
    · exact ⟨a, fun s => ⟨(sameOn view B).refl _, forced _ s (fun r => right ⟨s, r⟩) a b⟩⟩
  · exact ⟨b, fun s => ⟨forced _ s (fun l => left ⟨s, l⟩) b a, (sameOn view Bᶜ).refl _⟩⟩

theorem parallel_iff_uniform (P : Plant S O A) (view : (i : I) → S → V i) (B : Set I) :
    P.Parallel view B ↔ Cut (states view) B ∧ P.UniformMix view B ∧
      P.Autonomous (sameOn view B) ∧ P.Autonomous (sameOn view Bᶜ) :=
  ⟨fun h => ⟨h.state, h.uniform, h.left, h.right⟩,
    fun ⟨state, mix, l, r⟩ => ⟨state, l, r, mix.mix.all l r⟩⟩

end Plant
end Rati.Physics.Embedded
