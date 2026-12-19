/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlJoint

/-!
# When undisturbed histories suffice to infer internal independence

If from every reachable next external state the unforced future can
distinguish all behaviorally different memories, environmental probes add
no new obstruction to decomposition. Reachability here is in the external
state only. Some of the competing register values may be counterfactual.
-/

@[expose] public section

namespace Rati.Physics.Embedded.ClosedSystem

variable {M S : Type} (F : ClosedSystem M S)

/-- All initial settings are allowed, with no new settings after time zero. -/
def unperturbed : ControlFamily S M ℕ := ⟨fun m n => F.run n m⟩

theorem unperturbed_iff (d : S → S → S) :
    F.unperturbed.Split d ↔ (F.trajectories Set.univ).Split d := by
  symm
  exact ControlFamily.split_iff_of_surjective (fun m => m.val)
    (fun m => ⟨⟨m, trivial⟩, rfl⟩) (fun _ => rfl) d

/-- Agreement of the undisturbed future at an attainable external state
implies equality of the entire response to further tests. -/
def Revealing : Prop :=
  ∀ m x i j, (∀ n, F.run n i (F.act x m) = F.run n j (F.act x m)) →
    F.probes.run i = F.probes.run j

theorem Revealing.reduced {F : ClosedSystem M S} (h : F.Revealing) : F.reduced.Revealing := by
  intro m x i j
  obtain ⟨k, rfl⟩ := F.remember_surjective m
  obtain ⟨a, rfl⟩ := F.remember_surjective i
  obtain ⟨b, rfl⟩ := F.remember_surjective j
  rw [← F.reduces.probes, ← F.reduces.probes, ← F.reduces.act]
  intro eq
  exact h k x a b fun n => by rw [F.reduces.run, F.reduces.run]; exact eq n

/-- The only point requiring revelation from a *particular* state is
identifying the memory remaining after the first mixed tick. -/
theorem unperturbed_joint [Nonempty S] (obs : F.Observable) (h : F.Revealing)
    {d : S → S → S} (p : F.unperturbed.Split d) : ∃ c, F.JointSplit d c := by
  have inj : Function.Injective F.unperturbed.run := by
    intro i j eq
    obtain ⟨x⟩ := ‹Nonempty S›
    exact obs (h i x i j fun n => congrFun (congrFun eq n) _)
  choose c mix using p.merge_inputs
  have eq (i j t s) : F.unperturbed.run (c i j) t s =
      d (F.unperturbed.run i t s) (F.unperturbed.run j t s) := by
    simpa only [p.diag] using mix i j t s s
  refine ⟨c, p.diag, p.rect, ?_, ?_, ?_, fun i j => mix i j 1⟩
  · intro i
    exact inj (funext fun t => funext fun s => by rw [eq, p.diag])
  · intro i j k l
    exact inj (funext fun t => funext fun s => by rw [eq, eq, eq, eq, p.rect])
  · intro i j x y
    apply obs
    apply h (c i j) (d x y)
    intro n
    have a : F.act (d x y) (c i j) = d (F.act x i) (F.act y j) := mix i j 1 x y
    have b := mix (F.update i x) (F.update j y) n (F.act x i) (F.act y j)
    rw [← a] at b
    exact (mix i j (n + 1) x y).trans b.symm

/-- A hidden transfer requires a pair of memories which can be told apart
by probes but stay indistinguishable from some attainable external state. -/
theorem probe_iff_trajectory [Nonempty S] (h : F.Revealing) (d : S → S → S) :
    F.probes.Split d ↔ (F.trajectories Set.univ).Split d := by
  refine ⟨F.trajectory_of_probes, fun split => ?_⟩
  have p := (F.reduced.unperturbed_iff d).mpr ((F.reduces.trajectory_split d).mp split)
  obtain ⟨_, joint⟩ := F.reduced.unperturbed_joint F.reduced_observable h.reduced p
  exact (F.reduces.probe_split d).mpr joint.probe_split

theorem revealing_iff_bounded [Fintype S] [Fintype M] :
    F.Revealing ↔ ∀ m x i j,
      (∀ n < Fintype.card (M × S) - 1, F.run n i (F.act x m) = F.run n j (F.act x m)) →
      ∀ w : List S, w.length < Fintype.card M - 1 →
        ∀ s, F.act s (F.after i w) = F.act s (F.after j w) := by
  unfold Revealing run
  simp only [history_equal_iff, F.probes_eq_iff_bounded]

end Rati.Physics.Embedded.ClosedSystem
