/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.ControlMachines
import Rati.Physics.ControlReveal

/-!
# What visible histories and redundant registers can conceal

The first pair of machines has exactly the same visible trajectory for each
register and external start. Only one has a specified internal product.
The second example duplicates one register value. Only the reduced memory
admits the product, despite the duplication changing no available response.
-/

namespace Rati.Physics.Embedded.ProbeExamples

open ClosedSystem

abbrev Bits := Bool × Bool
abbrev State := Bool × Option Bool

def pair {A B : Type} (x y : A × B) : A × B := (x.1, y.2)

namespace Latch

/-- The second site is written only when blank. After the first step it
can never be blank again without an external change to the surroundings. -/
def device (save : Bool → Bool → Bool) : ClosedSystem Bits State where
  step z :=
    ((z.1.1, save z.1.2 z.2.1), (z.1.1, some (z.2.2.getD z.1.2)))

def keep := device (fun b _ => b)
def copy := device (fun _ x => x)

theorem observable (save : Bool → Bool → Bool) : (device save).Observable := by
  intro m n eq
  have out := congrFun (congrFun eq ([], [])) (false, none)
  exact Prod.ext (congrArg (fun x : State => x.1) out) (Option.some.inj (congrArg Prod.snd out))

theorem latched (save : Bool → Bool → Bool) (m : Bits) (s : State) (n : ℕ) :
    (device save).run (n + 1) m s = (m.1, some (s.2.getD m.2)) := by
  induction n generalizing m s with
  | zero => rfl
  | succ n ih => exact ih ((device save).update m s) ((device save).act s m)

theorem same_behavior : keep.unperturbed = copy.unperturbed := by
  have eq : keep.unperturbed.run = copy.unperturbed.run := by
    funext m n
    cases n with
    | zero => rfl
    | succ n => exact funext fun s => (latched _ m s n).trans (latched _ m s n).symm
  exact congrArg ControlFamily.mk eq

theorem independent : keep.JointSplit pair pair :=
  ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem visible_product : (copy.trajectories Set.univ).Split pair := by
  rw [← copy.unperturbed_iff, ← same_behavior, keep.unperturbed_iff]
  exact independent.trajectory_split

/-- Give the right site another blank on tick two. The old left bit
appears in it, contradicting autonomy of the right side. -/
theorem hidden_transfer : ¬ copy.probes.Split pair := by
  intro h
  have eq := h.preserve (false, false) ([], [(false, none)]) (true, none) (false, none)
  exact (Ne.symm Bool.false_ne_true) (Option.some.inj (congrArg Prod.snd eq))

theorem no_internal_split : ¬ ∃ c, copy.JointSplit pair c :=
  fun ⟨_, h⟩ => hidden_transfer h.probe_split

theorem not_revealing : ¬ copy.Revealing :=
  fun h => hidden_transfer ((copy.probe_iff_trajectory h pair).mpr visible_product)

/-- When replacing the code, the observed signal can be used immediately. -/
def transfer (s : State) : State := (false, some (s.2.getD s.1))

theorem code_gap : copy.induced.Implements 1 transfer ∧ ¬ keep.induced.Implements 1 transfer := by
  refine ⟨⟨.step (fun o => o (false, false)) (fun _ => .done), rfl⟩, ?_⟩
  rintro ⟨p, ok⟩
  have eq : p.run keep.induced (true, none) = p.run keep.induced (false, none) := by
    cases p with
    | step send next =>
      rw [Plan.run, Plan.run]
      rfl
  rw [ok] at eq
  exact (Ne.symm Bool.false_ne_true) (Option.some.inj (congrArg Prod.snd eq))

end Latch

namespace Duplicate

def read (m : Option Bits) := m.getD (false, false)

def plain : ClosedSystem Bits Bits := ⟨fun z => (z.1, z.1)⟩
def repeated : ClosedSystem (Option Bits) Bits := ⟨fun z => (z.1, read z.1)⟩

theorem reduction : repeated.Reduction plain read :=
  ⟨fun m => ⟨some m, rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩

theorem independent : plain.JointSplit pair pair :=
  ⟨fun _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem reduced_product : ∃! c, repeated.reduced.JointSplit pair c :=
  (repeated.probe_iff_joint pair).mp ((reduction.probe_split pair).mpr independent.probe_split)

/-- The two encodings of zero would agree on both halves. The rectangular
law would then reconstruct them as the very same register value. -/
theorem no_physical_product : ¬ ∃ c, repeated.JointSplit pair c := by
  rintro ⟨c, h⟩
  let a : Option Bits := none
  let b := some (false, false)
  let z := some (true, true)
  have agrees (m n) : read (c m n) = pair (read m) (read n) :=
    h.act m n (false, false) (false, false)
  have unique (m : Option Bits) (x : Bits) (nz : x ≠ (false, false))
      (eq : read m = x) : m = some x := by
    cases m with
    | none => exact (nz eq.symm).elim
    | some p => exact congrArg some eq
  have l : c a z = c b z :=
    (unique _ (false, true) (by decide) (agrees a z)).trans
      (unique _ _ (by decide) (agrees b z)).symm
  have r : c z a = c z b :=
    (unique _ (true, false) (by decide) (agrees z a)).trans
      (unique _ _ (by decide) (agrees z b)).symm
  have impossible : a = b := by
    calc
      a = c (c a z) (c z a) := ((h.mem_rect a z z a).trans (h.mem_diag a)).symm
      _ = c (c b z) (c z b) := by rw [l, r]
      _ = b := (h.mem_rect b z z b).trans (h.mem_diag b)
  exact (by decide : (none : Option Bits) ≠ some (false, false)) impossible

end Duplicate
end Rati.Physics.Embedded.ProbeExamples
