/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Prediction on a family of binary histories

At date `n` the predictor sees exactly the first `n` bits. There is a
single predictor with finitely many mistakes on each possible history
precisely for countable families. A list of candidate histories gives
the bound `k` on the mistakes made on its `k`-th entry. Conversely the
finite set of mistake locations recovers the whole history.
-/

namespace Rati.LogicalInduction.Branching

abbrev Path := ℕ → Bool
abbrev Rule (A : Type*) := Path → ℕ → A

/-- Two histories give the same information when the next bit is requested. -/
def Same (x y : Path) (n : ℕ) : Prop := ∀ i < n, x i = y i

/-- The dependence on the whole path is only a convenient indexing scheme. -/
def Online {A : Type*} (f : Rule A) : Prop :=
  ∀ x y n, Same x y n → f x n = f y n

variable {x y z : Path} {m n : ℕ} {f : Rule Bool} {S : Set Path}

theorem Same.refl (x : Path) (n : ℕ) : Same x x n := fun _ _ => rfl

theorem Same.symm (h : Same x y n) : Same y x n := fun _ hi => (h _ hi).symm

theorem Same.trans (h : Same x y n) (k : Same y z n) : Same x z n :=
  fun i hi => (h i hi).trans (k i hi)

theorem Same.mono (h : Same x y n) (le : m ≤ n) : Same x y m :=
  fun i hi => h i (hi.trans_le le)

theorem Same.next (h : Same x y n) (e : x n = y n) : Same x y (n+1) := by
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | lt
  · exact e
  exact h i lt

/-- Number of mistakes strictly before date `n`. -/
def errors (f : Rule Bool) (x : Path) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => f x i ≠ x i).card

@[simp] theorem errors_zero (f : Rule Bool) (x : Path) : errors f x 0 = 0 := by simp [errors]

theorem errors_succ (f : Rule Bool) (x : Path) (n : ℕ) :
    errors f x (n+1) = errors f x n + if f x n = x n then 0 else 1 := by
  by_cases e : f x n = x n <;>
    simp [errors, Finset.range_add_one, Finset.filter_insert, e]

theorem errors_le (f : Rule Bool) (x : Path) (n : ℕ) : errors f x n ≤ n := by
  unfold errors
  exact (Finset.card_filter_le ..).trans_eq (Finset.card_range _)

/-- A bound specific to this one path forces eventual exact prediction. -/
theorem eventual {d : ℕ} (cap : ∀ n, errors f x n ≤ d) :
    ∃ m, ∀ i ≥ m, f x i = x i := by
  have mono : Monotone (errors f x) := monotone_nat_of_le_succ (fun n => by
    rw [errors_succ]; exact Nat.le_add_right ..)
  by_contra! bad
  have many (k : ℕ) : ∃ n, k ≤ errors f x n := by
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨i, hi, miss⟩ := bad n
      exact ⟨i+1, by rw [errors_succ, ite_eq_right miss]; exact Nat.succ_le_succ (hn.trans
        (mono hi))⟩
  obtain ⟨n, hn⟩ := many (d+1)
  exact Nat.not_succ_le_self _ (hn.trans (cap n))

theorem countable_of_predictor (online : Online f)
    (success : ∀ x ∈ S, ∃ d, ∀ n, errors f x n ≤ d) : Countable S := by
  have record (x : S) : ∃ t : Finset ℕ, ∀ i, i ∈ t ↔ f x.val i ≠ x.val i := by
    obtain ⟨_, cap⟩ := success x.val x.property
    obtain ⟨m, done⟩ := eventual cap
    refine ⟨(Finset.range m).filter fun i => f x.val i ≠ x.val i, fun i => ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun miss => ⟨lt_of_not_ge fun hi => miss (done i hi), miss⟩⟩
  choose code spec using record
  have inj : Function.Injective code := by
    intro x y eq
    apply Subtype.ext
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have h := online x.val y.val n (fun i hi => ih i hi)
      have iff' := spec x n
      rw [eq, spec y, h] at iff'
      cases e : x.val n <;> cases e' : y.val n <;> cases a : f y.val n <;>
        simp [e, e', a] at iff' ⊢
  exact inj.countable

/-- Start at entry zero and advance one entry on each mistake. The index
itself records the total number of previous mistakes. The algorithm uses
one call to the supplied family at each step. -/
def index (E : ℕ → Path) (x : Path) : ℕ → ℕ :=
  Nat.rec 0 fun i k => cond (E k i == x i) k (k+1)

def predict (E : ℕ → Path) : Rule Bool := fun x n => E (index E x n) n

theorem index_succ (E : ℕ → Path) (x : Path) (n : ℕ) :
    index E x (n+1) = index E x n + if predict E x n = x n then 0 else 1 := by
  change cond (E (index E x n) n == x n) (index E x n) (index E x n + 1) = _
  by_cases h : E (index E x n) n = x n <;> simp [predict, h]

theorem index_online (E : ℕ → Path) : Online (index E) := by
  intro x y n same
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [index_succ, index_succ, predict, predict, ih (same.mono (Nat.le_succ n)),
      same n (Nat.lt_succ_self n)]

theorem predict_online (E : ℕ → Path) : Online (predict E) := fun x y n h =>
  congrArg (fun k => E k n) (index_online E x y n h)

theorem index_eq_errors (E : ℕ → Path) (x : Path) (n : ℕ) :
    index E x n = errors (predict E) x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [index_succ, errors_succ, ih]

/-- A quantitative elimination bound. After reaching the correct index
the learner will never move past it. -/
theorem errors_predict (E : ℕ → Path) (k n : ℕ) : errors (predict E) (E k) n ≤ k := by
  rw [← index_eq_errors]
  induction n with
  | zero => exact Nat.zero_le k
  | succ n ih =>
    rw [index_succ]
    rcases ih.eq_or_lt with h | lt
    · simp [predict, h]
    split <;> omega

/-- An extensional, pathwise criterion. The bound can depend on the
history. Neither the enumeration nor its predictions need be computable. -/
theorem prediction_iff_countable :
    (∃ f, Online f ∧ ∀ x ∈ S, ∃ d, ∀ n, errors f x n ≤ d) ↔ Countable S := by
  refine ⟨fun ⟨_, h, g⟩ => countable_of_predictor h g, ?_⟩
  intro count
  cases isEmpty_or_nonempty S with
  | inl empty =>
    exact ⟨fun _ _ => false, fun _ _ _ _ => rfl, fun x hx => (empty.false ⟨x, hx⟩).elim⟩
  | inr live =>
    obtain ⟨e, all⟩ := exists_surjective_nat S
    let E (k) := (e k).val
    refine ⟨predict E, predict_online E, fun x hx => ?_⟩
    obtain ⟨k, h⟩ := all ⟨x, hx⟩
    have eq : E k = x := congrArg Subtype.val h
    exact ⟨k, eq ▸ errors_predict E k⟩

/-- Continue the observed prefix by repeatedly feeding the prediction
back as the next observation. The value used for unknown future bits
never matters to an online rule. -/
def rollout (f : Rule Bool) (x : Path) (n i : ℕ) : Bool :=
  if i < n then x i else f (fun j => if _h : j < i then rollout f x n j else false) i
termination_by i

theorem rollout_agrees (f : Rule Bool) (x : Path) (n : ℕ) :
    Same (rollout f x n) x n := by
  intro i hi
  rw [rollout, ite_eq_left hi]

theorem rollout_follows (online : Online f) (x : Path) (le : n ≤ m) :
    rollout f x n m = f (rollout f x n) m := by
  conv => lhs; rw [rollout, ite_eq_right le.not_gt]
  apply online
  intro i hi
  simp [hi]

theorem rollout_unique (online : Online f) (agree : Same y x n)
    (follows : ∀ i ≥ n, y i = f y i) : y = rollout f x n := by
  funext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases lt_or_ge i n with lt | ge
    · exact (agree i lt).trans ((rollout_agrees f x n i lt).symm)
    rw [follows i ge, rollout_follows online x ge]
    exact online _ _ _ ih

theorem rollout_online (online : Online f) : Online (A := Path) (rollout f) := by
  intro x y n h
  exact rollout_unique online ((rollout_agrees f x n).trans h)
    (fun _ hi => rollout_follows online x hi)

theorem rollout_correct (online : Online f) (hit : f x n = x n) :
    rollout f x n = rollout f x (n+1) := by
  have agree := rollout_agrees f x n
  have eq : rollout f x n n = x n :=
    (rollout_follows online x le_rfl).trans ((online _ x n agree).trans hit)
  exact rollout_unique online (agree.next eq)
    (fun _ hi => rollout_follows online x (Nat.le_of_succ_le hi))

/-- Any proposed online bit predictor can be made wrong every day by
a recursively determined path. -/
theorem contrary (online : Online f) : ∃ x : Path, ∀ n, f x n ≠ x n := by
  let g : Rule Bool := fun x n => !(f x n)
  have hg : Online g := fun x y n h => congrArg (!·) (online x y n h)
  let z : Path := fun _ => false
  let x := rollout g z 0
  refine ⟨x, fun n => ?_⟩
  have eq : x n = !(f x n) := rollout_follows hg z (Nat.zero_le n)
  rw [eq]
  cases f x n <;> decide

end Rati.LogicalInduction.Branching
