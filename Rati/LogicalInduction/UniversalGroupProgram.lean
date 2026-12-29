/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupFamily
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Rat.Encodable

/-!
# A fixed decodable rational market beyond every program pair

One partial recursive program chooses a finite rational portfolio
given the history of earlier answers. The other computes a requested
output coordinate from its index and the history through the current
answer. Both need halt only along runs on promised targets.

There is a single static law, allowing just one consecutive finite
group at a time, on which no pair succeeds. A mathematical decoder on
the noisy scan exists for this law. Its description may use the law's
entire partition. No effectiveness is claimed for that partition.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program

open Nat.Partrec (Code)
open Encodable (encode)

abbrev Order := List (ℕ × ℚ)

/-- Repeated names add. A program does not need to normalize its order. -/
noncomputable def shares (order : Order) : Portfolio ℕ ℚ :=
  (order.map fun term => Finsupp.single term.1 term.2).sum

def history (y : ℕ → ℚ) (i : ℕ) : List ℚ := List.ofFn (fun t : Fin i => y t.val)

/-- A program need only return well-formed orders along this run.
All replies are truthful and exact. -/
def Replies (ask : Code) (p y : ℕ → ℚ) : Prop :=
  ∀ i, ∃ order : Order, encode order ∈ ask.eval (encode (history y i)) ∧
    y i = value p (shares order)

/-- Each individual request for a forecast must terminate. -/
def Quotes (publish : Code) (y : ℕ → ℚ) (Q : Market ℕ ℚ) : Prop :=
  ∀ i j, encode (Q i j) ∈ publish.eval (encode (history y (i + 1), j))

/-- Truthful tracking of all safe constant targets on one evidence stream. -/
def SucceedsOn (W : WorldStream (ℕ → ℚ)) (ask publish : Code) : Prop :=
  ∀ p, IsLogicalInductorStream W eval Set.univ (fun _ => p) →
    ∃ y Q, Replies ask p y ∧ Quotes publish y Q ∧
      IsLogicalInductorStream W eval Set.univ Q ∧
      Approaches W eval (fun _ => p) Q

abbrev Succeeds (S : Set (Finset ℕ)) := SucceedsOn (stream ℚ S)

/-- Arbitrary completion outside the promise, used only to prove
impossibility. The learner is never given a halting oracle. -/
noncomputable def complete {α : Type*} [Encodable α] [Inhabited α]
    (code : Code) (input : ℕ) : α := by
  classical
  exact if h : (code.eval input).Dom then
    (Encodable.decode ((code.eval input).get h)).getD default else default

theorem complete_eq {α : Type*} [Encodable α] [Inhabited α]
    {code : Code} {input : ℕ} {a : α} (h : encode a ∈ code.eval input) :
    complete code input = a := by
  have dom := Part.dom_iff_mem.mpr ⟨_, h⟩
  simp [complete, dom, Part.get_eq_of_mem h]

noncomputable def oracle (ask : Code) : Probe ℕ ℚ where
  ask _ h := shares (complete ask (encode (List.ofFn h)))
  radius _ _ := 0

noncomputable def read (publish : Code) (y : ℕ → ℚ) : Market ℕ ℚ :=
  fun i j => complete publish (encode (history y (i + 1), j))

theorem causal (publish : Code) : Probe.Causal (read publish) := by
  intro y z i same
  have eq : history y (i + 1) = history z (i + 1) := by
    unfold history
    exact congrArg List.ofFn (funext fun j => same j (Nat.le_of_lt_succ j.isLt))
  funext j
  simp only [read, eq]

variable {ask publish : Code} {p y : ℕ → ℚ} {S : Set (Finset ℕ)}

theorem replay (replies : Replies ask p y) :
    (oracle ask).truthful (fun _ => p) = y := by
  funext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨order, returns, price⟩ := replies i
    rw [Probe.truthful_eq]
    have eq : (fun j : Fin i => (oracle ask).truthful (fun _ => p) j.val) =
        (fun j : Fin i => y j.val) := funext fun j => ih j.val j.isLt
    unfold Probe.questions
    rw [eq]
    change value p (shares (complete ask (encode (history y i)))) = _
    rw [complete_eq returns, price]

noncomputable def simulate (c : Code × Code) (p : ℕ → ℚ) :=
  read c.2 ((oracle c.1).truthful (fun _ => p))

theorem simulated_on {W : WorldStream (ℕ → ℚ)} (success : SucceedsOn W ask publish) :
    ∀ p, IsLogicalInductorStream W eval Set.univ (fun _ => p) →
      IsLogicalInductorStream W eval Set.univ (simulate (ask, publish) p) ∧
        Approaches W eval (fun _ => p) (simulate (ask, publish) p) := by
  intro p safe
  obtain ⟨y, Q, replies, outputs, good⟩ := success p safe
  have same : read publish y = Q :=
    funext fun i => funext fun j => complete_eq (outputs i j)
  simpa only [simulate, replay replies, same] using good

theorem simulated (success : Succeeds S ask publish) :
    Learns S (simulate (ask, publish)) :=
  simulated_on success

/-- **Nonuniform separation.** A single partition defeats every pair
of partial recursive programs. Programs may depend on the partition,
and the target witnessing failure may depend on both programs. -/
theorem separation :
    ∃ block : ℕ → ℕ, Monotone block ∧ (∀ b, ∃ m, ∀ j, block j = b → j < m) ∧
      (∃ D, (Refresh.coordinates ℚ).Decodes (stream ℚ (oneBlock block)) eval D) ∧
      ∀ ask publish, ¬ Succeeds (oneBlock block) ask publish := by
  have loc (c : Code × Code) : Local (simulate c) :=
    local_of_probe (oracle c.1) (causal c.2)
  obtain ⟨block, mono, finite, fail⟩ := misses_interval simulate loc
  exact ⟨block, mono, finite, (grouped_oneBlock finite).decodes ⟨_, full_oneBlock _ 0⟩,
    fun ask publish ok => fail (ask, publish) (simulated ok)⟩

end Rati.LogicalInduction.Universal.Groups.Program
