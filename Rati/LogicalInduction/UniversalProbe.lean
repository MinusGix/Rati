/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalFiniteRead
import Mathlib.Data.Nat.Pairing

/-!
# What can be learned from one noisy price a day?

An observer chooses a portfolio and an absolute error tolerance from
past replies. Nature can return any number in the resulting interval.
Allow exact observations too. If a policy identifies safe markets, the list
of questions along *any truthful transcript* is a determining dictionary.
Conversely, a fixed scan of such a dictionary suffices. These statements
concern identification in the limit, with no bound on convergence time.
-/

namespace Rati.LogicalInduction.Universal

/-- Each input history contains only the answers before this date. -/
structure Probe (Φ R : Type*) [Zero R] where
  ask : ∀ i : ℕ, (Fin i → R) → Portfolio Φ R
  radius : ∀ i : ℕ, (Fin i → R) → R

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {A : Set (Portfolio Φ R)} {books : ℕ → Portfolio Φ R}
  {probe : Probe Φ R} {y : ℕ → R}

namespace Probe

/-- Portfolios inspected on a particular sequence of replies. -/
def questions (probe : Probe Φ R) (y : ℕ → R) (i : ℕ) : Portfolio Φ R :=
  probe.ask i (fun j => y j.val)

/-- A transcript is admissible whenever every reply lies within
the error interval chosen before seeing that reply. -/
def Accepts (probe : Probe Φ R) (P : Market Φ R) (y : ℕ → R) : Prop :=
  ∀ i, |y i - value (P i) (probe.questions y i)| ≤ probe.radius i (fun j => y j.val)

def Valid (probe : Probe Φ R) : Prop :=
  ∀ i h, 0 ≤ probe.radius i h

def Uses (probe : Probe Φ R) (A : Set (Portfolio Φ R)) : Prop :=
  ∀ i h, probe.ask i h ∈ A

/-- Any two safe markets compatible with a single transcript must
agree, even when the replies are chosen adversarially. -/
def Identifies (probe : Probe Φ R) (W : WorldStream World) (eval : World → Φ → R) : Prop :=
  ∀ P Q, IsLogicalInductorStream W eval Set.univ P →
    IsLogicalInductorStream W eval Set.univ Q →
    ∀ y, probe.Accepts P y → probe.Accepts Q y → Approaches W eval P Q

/-- The replies obtained by returning exact prices. -/
def truthful (probe : Probe Φ R) (P : Market Φ R) (i : ℕ) : R :=
  value (P i) (probe.ask i (fun j => truthful probe P j.val))
termination_by i

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem truthful_eq (probe : Probe Φ R) (P : Market Φ R) (i : ℕ) :
    probe.truthful P i = value (P i) (probe.questions (probe.truthful P) i) := by
  rw [truthful]
  rfl

theorem Valid.accepts (valid : probe.Valid) (P : Market Φ R) :
    probe.Accepts P (probe.truthful P) := by
  intro i
  rw [truthful_eq, sub_self, abs_zero]
  exact valid i _

/-- Revisit every question arbitrarily late with decreasing errors.
The index uses a fixed pairing function and ignores the replies. -/
def scan (books : ℕ → Portfolio Φ R) : Probe Φ R where
  ask i _ := books (Nat.unpair i).1
  radius i _ := (1 / 2 : R) ^ i

theorem scan_positive (books : ℕ → Portfolio Φ R) (i : ℕ) (history : Fin i → R) :
    0 < (scan books).radius i history := pow_pos (by norm_num) _

theorem scan_valid (books : ℕ → Portfolio Φ R) : (scan books).Valid :=
  fun i h => (scan_positive books i h).le

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem scan_uses (allowed : ∀ j, books j ∈ A) : (scan books).Uses A :=
  fun _ _ => allowed _

variable [Archimedean R]

/-- Feedback cannot evade a failure of identification on the list
of questions that were actually asked. -/
theorem Identifies.necessary (identify : probe.Identifies W eval)
    (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P)
    (valid : probe.Valid)
    (bounded : ∀ i, BoundedPayoff W eval (probe.questions (probe.truthful P) i)) :
    Dictionary.Determines W eval (probe.questions (probe.truthful P)) := by
  by_contra missing
  obtain ⟨Q, qsafe, apart, equal⟩ :=
    Dictionary.finite_challenge live bounded safe missing (fun i => {i})
  apply apart
  apply identify P Q safe qsafe _ (valid.accepts P)
  intro i
  rw [truthful_eq, equal i i (Finset.mem_singleton_self i), sub_self, abs_zero]
  exact valid i _

/-- Conversely, repeating one fixed list is sufficient. -/
theorem scan_identifies (live : ∀ i, (W.atDay i).Nonempty)
    (bounded : ∀ j, BoundedPayoff W eval (books j))
    (test : Dictionary.Determines W eval books) : (scan books).Identifies W eval := by
  intro P Q psafe qsafe y py qy
  apply test.individual live bounded psafe qsafe
  intro j m ε pos
  obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one (half_pos pos) (by norm_num : (1/2 : R) < 1)
  let i := Nat.pair j (max k m)
  have le : max k m ≤ i := Nat.right_le_pair ..
  have err := (pow_le_pow_of_le_one (by norm_num : (0:R) ≤ 1/2) (by norm_num)
    ((le_max_left ..).trans le)).trans small.le
  refine ⟨i, (le_max_right ..).trans le, ?_⟩
  have a := py i
  have b := qy i
  have eq : (scan books).questions y i = books j := by simp [questions, scan, i]
  rw [eq] at a b
  change |y i - value (P i) (books j)| ≤ (1/2 : R)^i at a
  change |y i - value (Q i) (books j)| ≤ (1/2 : R)^i at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith

/-- With a fixed set of available queries, adaptivity does not enlarge
the class of problems identifiable even using exact readings. A safe
reference market excludes the vacuous case. -/
theorem exists_iff (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P)
    (bounded : ∀ q ∈ A, BoundedPayoff W eval q) :
    (∃ probe : Probe Φ R, probe.Uses A ∧ probe.Valid ∧ probe.Identifies W eval) ↔
      ∃ books : ℕ → Portfolio Φ R, (∀ j, books j ∈ A) ∧
        Dictionary.Determines W eval books := by
  constructor
  · rintro ⟨probe, allowed, valid, identify⟩
    refine ⟨probe.questions (probe.truthful P), fun i => allowed i _,
      identify.necessary live safe valid (fun i => bounded _ (allowed i _))⟩
  rintro ⟨books, allowed, test⟩
  exact ⟨_, scan_uses allowed, scan_valid books,
    scan_identifies live (fun j => bounded _ (allowed j)) test⟩

end Probe
end Rati.LogicalInduction.Universal
