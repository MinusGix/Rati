/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Bridge.TemporalCompression

/-!
# Sharp memory costs for satiation and an outstanding balance

Each observation is a Boolean. The immediate question compares two
actions. The ranking now takes at most two values in both examples.
-/

@[expose] public section

namespace Rati.Bridge.TemporalCompression

variable {M : Type}

namespace Satiation

/-- True consumes one unit of a lifetime allowance. -/
def remaining (K : ℕ) (h : List Bool) := K - h.count true

/-- Compare all finite plans, including arbitrarily distant consumption. -/
def plans (K : ℕ) : Ranking Bool (List Bool) :=
  fun h a b => min K ((h ++ a).count true) ≤ min K ((h ++ b).count true)

/-- Ask only whether taking or skipping this unit is at least as good. -/
def now (K : ℕ) : Ranking Bool Bool :=
  fun h a b => plans K h [a] [b]

theorem now_iff (K : ℕ) (h : List Bool) (a b : Bool) :
    now K h a b ↔ a = false ∨ b = true ∨ remaining K h = 0 := by
  cases a <;> cases b <;> simp [now, plans, remaining]
  omega

theorem one_bit (K : ℕ) : Exact (now K) (fun h => decide (remaining K h = 0)) := by
  intro h k eq
  have same : remaining K h = 0 ↔ remaining K k = 0 := by simpa using eq
  funext a b
  exact propext (by rw [now_iff, now_iff, same])

/-- After z more observations, indifference detects whether z exhausted
the old allowance. Testing all z recovers the exact allowance. -/
theorem profile_iff (K : ℕ) (h k : List Bool) :
    profile (now K) h = profile (now K) k ↔ remaining K h = remaining K k := by
  rw [profile_eq_iff]
  constructor
  · intro same
    have test (n : ℕ) : remaining K h ≤ n ↔ remaining K k ≤ n := by
      have eq := Iff.of_eq (congrFun (congrFun (same (List.replicate n true)) true) false)
      simp [now_iff, remaining] at eq
      unfold remaining
      omega
    exact le_antisymm ((test _).mpr le_rfl) ((test _).mp le_rfl)
  · intro eq z
    funext a b
    apply propext
    rw [now_iff, now_iff]
    have left : remaining K (h ++ z) = remaining K h - z.count true := by
      simp [remaining, Nat.sub_sub]
    have right : remaining K (k ++ z) = remaining K k - z.count true := by
      simp [remaining, Nat.sub_sub]
    rw [left, right, eq]

/-- Enlarging the menu reveals exactly the extra information already
required for streaming the smaller menu. -/
theorem plans_iff (K : ℕ) (h k : List Bool) :
    plans K h = plans K k ↔ remaining K h = remaining K k := by
  constructor
  · intro same
    apply (profile_iff K h k).mp
    apply (profile_eq_iff _ _ _).mpr
    intro z
    funext a b
    simpa only [now, plans, List.append_assoc] using
      congrFun (congrFun same (z ++ [a])) (z ++ [b])
  · intro eq
    funext a b
    apply propext
    simp only [plans, List.count_append]
    unfold remaining at eq
    omega

theorem memory_iff (K : ℕ) (store : List Bool → M) :
    (task (now K)).Works store ↔ Function.FactorsThrough (remaining K) store := by
  rw [works_iff]
  exact ⟨fun ok h k eq => (profile_iff K h k).mp (ok eq),
    fun ok h k eq => (profile_iff K h k).mpr (ok eq)⟩

def counter (K : ℕ) (h : List Bool) : Fin (K + 1) :=
  ⟨remaining K h, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

def step (K : ℕ) (s : Fin (K + 1)) (x : Bool) : Fin (K + 1) :=
  ⟨s.val - (if x then 1 else 0), lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩

theorem counter_step (K : ℕ) (h : List Bool) (x : Bool) :
    counter K (h ++ [x]) = step K (counter K h) x := by
  apply Fin.ext
  cases x <;> simp [counter, remaining, step, Nat.sub_sub]

theorem fits (K n : ℕ) :
    (∃ store : List Bool → Fin n, Exact (now K) store ∧ Updatable store) ↔ K + 1 ≤ n := by
  rw [← fits_iff]
  constructor
  · rintro ⟨store, ok⟩
    let witness := fun i : Fin (K + 1) => List.replicate i.val true
    have inj : Function.Injective (fun i => store (witness i)) := by
      intro i j eq
      have same : remaining K (witness i) = remaining K (witness j) := (memory_iff K store).mp ok eq
      simp [remaining, witness] at same
      exact Fin.ext (by omega)
    simpa using Fintype.card_le_of_injective _ inj
  · intro hn
    refine ⟨fun h => Fin.castLE hn (counter K h), (memory_iff K _).mpr ?_⟩
    exact fun _ _ eq => congrArg Fin.val eq

end Satiation

namespace Balance

/-- A credit and a debit cancel. The only query is whether an audit
is worth doing. It is strictly preferred to skipping exactly off balance. -/
def balanced (h : List Bool) : Bool := decide (h.count true = h.count false)

def audit : Ranking Bool Bool :=
  fun h a b => a = false ∨ b = true ∨ balanced h = true

theorem one_bit : Exact audit balanced := by
  intro h k eq
  funext a b
  simp only [audit, eq]

def balance (h : List Bool) : ℤ := (h.count true : ℤ) - h.count false

/-- A suffix that cancels the first history tests its signed balance.
Knowing that balance suffices for every future query. -/
theorem profile_iff (h k : List Bool) :
    profile audit h = profile audit k ↔ balance h = balance k := by
  rw [profile_eq_iff]
  constructor
  · intro same
    let cancel := List.replicate (h.count false) true ++ List.replicate (h.count true) false
    have test := Iff.of_eq (congrFun (congrFun (same cancel) true) false)
    simp [audit, balanced, cancel, List.count_replicate] at test
    unfold balance
    omega
  · intro eq z
    have same : balanced (h ++ z) = balanced (k ++ z) := by
      simp [balanced]
      unfold balance at eq
      omega
    funext a b
    simp only [audit, same]

theorem minimal : (task audit).Coarsest balance ∧ Updatable balance := by
  constructor
  · refine ⟨(works_iff _ _).mpr (fun i j eq => (profile_iff i j).mpr eq), ?_⟩
    intro B f ok i j eq
    exact (profile_iff i j).mp ((works_iff _ _).mp ok eq)
  · refine ⟨fun s x => if x then s + 1 else s - 1, ?_⟩
    intro h x
    cases x <;> simp [balance] <;> omega

/-- Append i debits to distinguish a history of i credits from any other
credit count. A single bit answers now, but no finite register can update it. -/
theorem unbounded (n : ℕ) : ¬ ∃ store : List Bool → Fin n, Exact audit store ∧ Updatable store := by
  rw [← fits_iff]
  rintro ⟨store, ok⟩
  let credits := fun i : Fin (n + 1) => List.replicate i.val true
  have inj : Function.Injective (fun i => store (credits i)) := by
    intro i j eq
    have test := minimal.1.2 store ok (credits i) (credits j) eq
    exact Fin.ext (by simpa [balance, credits, List.count_replicate] using test)
  have bound := Fintype.card_le_of_injective _ inj
  simp at bound

end Balance

end Rati.Bridge.TemporalCompression
