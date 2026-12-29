/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchLimit

/-!
# When does a single path require gross wealth six?

A run of length `k` has the same bit on `k` consecutive dates. Arbitrarily
long runs force every later pair of reserves to total at least six. A bound
on all run lengths leaves uniform room to lower the wealth budget.

The lower bound applies inside any family. The upper bounds here use
knowledge of one entire path and so concern singleton families only.
-/

namespace Rati.LogicalInduction.Branching.Odds.Endpoint

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {x : Path} {S : Set Path} {G : R} {A : Rule (Bool → R)}

/-- A bit can recur for arbitrarily many consecutive dates. -/
def LongRuns (x : Path) : Prop :=
  ∀ k : ℕ, ∃ n b, ∀ i < k, x (n + i) = b

def EventuallyConstant (x : Path) : Prop := ∃ n b, ∀ i ≥ n, x i = b

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem total_eq (a : Bool → R) (b : Bool) : total a = a b + a (!b) := by
  cases b <;> simp [total, add_comm]

theorem decreasing (cert : Reserves S A G) (hx : x ∈ S) :
    Antitone (fun n => total (A x n)) := by
  apply antitone_nat_of_succ_le
  intro i
  exact (pull_total (x i) (A x (i+1))).symm.le.trans
    (total_mono (cert.carry x hx i))

/-- A strict deficit below six persists on every later date. On a run of
one bit, its reserve then drops by at least one eighth of that deficit per
step. A long enough run would consume the full available balance. -/
theorem floor_six [Archimedean R] (cert : Reserves S A G) (hx : x ∈ S)
    (runs : LongRuns x) (N : ℕ) : 6 ≤ total (A x N) := by
  by_contra! low
  let δ := (6 - total (A x N)) / 8
  have pos : 0 < δ := div_pos (sub_pos.mpr low) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (4/δ)
  obtain ⟨m, b, same⟩ := runs (N + k)
  have cap (j : ℕ) : A x (m+N+j) b + 1 ≤ total (A x N) := by
    refine le_trans ?_ (decreasing cert hx (show N ≤ m+N+j by omega))
    dsimp only
    rw [total_eq _ b]
    exact add_le_add le_rfl (cert.unit x hx _ _)
  have step (i : ℕ) (hi : i < k) :
      A x (m+N+(i+1)) b + δ ≤ A x (m+N+i) b := by
    have h := cert.carry x hx (m+N+i) b
    have hit : x (m+N+i) = b := by
      rw [Nat.add_assoc]
      exact same _ (Nat.add_lt_add_left hi N)
    rw [pull, hit, ite_eq_left rfl, total_eq _ b, Nat.add_assoc (m+N) i] at h
    unfold δ
    linarith [cap (i+1), cert.unit x hx (m+N+(i+1)) (!b)]
  have drop (i : ℕ) (hi : i ≤ k) :
      A x (m+N+i) b + i * δ ≤ A x (m+N) b := by
    induction i with
    | zero => simp
    | succ i ih =>
      push_cast
      linarith [ih (Nat.le_of_succ_le hi), step i hi]
  have start := cap 0
  rw [Nat.add_zero] at start
  linarith [drop k le_rfl, (div_lt_iff₀ pos).mp hk, cert.unit x hx (m+N+k) b]

theorem tight [Archimedean R] (cert : Reserves S A 6) (hx : x ∈ S)
    (runs : LongRuns x) (n : ℕ) : total (A x n) = 6 :=
  ((decreasing cert hx (Nat.zero_le n)).trans (cert.start x hx)).antisymm
    (floor_six cert hx runs n)

/-- Starting at a terminal pair of balances, pull them back through
`h` actual bits. The total stays unchanged. -/
private def back (x : Path) (a : Bool → R) : ℕ → ℕ → Bool → R
  | 0, _ => a
  | h+1, n => pull (x n) (back x a h (n+1))

private theorem back_total (x : Path) (a : Bool → R) (h n : ℕ) :
    total (back x a h n) = total a := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih => rw [back, pull_total, ih]

private theorem back_one (x : Path) {a : Bool → R} (budget : total a = 6)
    (one : ∀ b, 1 ≤ a b) (h n : ℕ) (b : Bool) :
    1 ≤ back x a h n b := by
  induction h generalizing n with
  | zero => exact one b
  | succ h ih =>
    rw [back, pull, back_total, budget]
    split <;> linarith [ih (n+1)]

/-- A terminal balance of three leaves a positive margin in coordinate `b`
when `b` occurs after at most `j` more steps, even if the horizon stops
before that occurrence. -/
private theorem margin (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (n j : ℕ) (b : Bool) (hit : x (n + j) = b) (h : ℕ) :
    1 + (1/4 : R)^j ≤ back x (fun _ => 3) h n b := by
  have budget : total (fun _ => (3 : R)) = 6 := by norm_num [total]
  induction j generalizing h n with
  | zero =>
    cases h with
    | zero => norm_num [back]
    | succ h =>
      rw [Nat.add_zero] at hit
      rw [back, pull, back_total, budget, hit, ite_eq_left rfl, pow_zero]
      linarith [back_one x budget (fun _ => by norm_num) h (n+1) b]
  | succ j ih =>
    cases h with
    | zero =>
      rw [back]
      have le : (1/4 : R)^(j+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    | succ h =>
      have hhit : x (n+1+j) = b := (show n+1+j = n+(j+1) by omega).symm ▸ hit
      rw [back, pull, back_total, budget, pow_succ]
      split <;> linarith [ih (n+1) hhit h]

/-- If every length-`k` window has both bits, this explicit budget
strictly below six pays for all finite horizons. -/
theorem window_budget (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {k : ℕ} (hits : ∀ n b, ∃ j < k, x (n + j) = b) :
    Affordable {x} (6 / (1 + (1/4 : R)^k)) := by
  let d := 1 + (1/4 : R)^k
  have pos : 0 < d := by unfold d; positivity
  let a := fun _ : Bool => (3 : R)
  have one (h n : ℕ) (b : Bool) : 1 ≤ back x a h n b / d := by
    obtain ⟨j, hj, hit⟩ := hits n b
    rw [le_div_iff₀ pos, one_mul]
    exact le_trans (add_le_add le_rfl (pow_le_pow_of_le_one
      (by norm_num : (0:R) ≤ 1/4) (by norm_num) hj.le)) (margin R n j b hit h)
  have le (h n : ℕ) (b : Bool) : need R {x} h x n b ≤ back x a h n b / d := by
    induction h generalizing n b with
    | zero => exact one 0 n b
    | succ h ih =>
      refine need_succ_le.mpr ⟨one _ _ _, ?_⟩
      rintro y (rfl : y = x) _
      apply le_trans (pull_mono (ih (n+1)) _ _)
      rw [back]
      simp only [pull, total]
      exact le_of_eq (by ring)
  rintro y (rfl : y = x) h
  apply le_trans (total_mono (le h 0))
  change _ ≤ (6:R) / d
  unfold total
  rw [← add_div, show back y a h 0 true + back y a h 0 false = 6 from
    (back_total _ a h _).trans (by norm_num [total, a])]

theorem window_iff : ¬ LongRuns x ↔ ∃ k, ∀ n b, ∃ j < k, x (n + j) = b := by
  unfold LongRuns
  push Not
  refine exists_congr fun k => ?_
  constructor
  · intro h n b
    obtain ⟨j, hj, ne⟩ := h n (!b)
    exact ⟨j, hj, by cases b <;> cases e : x (n + j) <;> simp_all⟩
  · intro h n b
    obtain ⟨j, hj, eq⟩ := h n (!b)
    exact ⟨j, hj, by rw [eq]; simp⟩

/-- Over any Archimedean ordered field, the attainable budgets below six
are nonempty exactly for paths with a uniform bound on run lengths. -/
theorem below_iff (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] (x : Path) :
    (∃ G < (6:R), Finance {x} G) ↔ ¬ LongRuns x := by
  constructor
  · rintro ⟨G, lt, h⟩ runs
    obtain ⟨_, cert⟩ := h.reserves
    exact lt.not_ge ((floor_six cert (Set.mem_singleton _) runs 0).trans
      (cert.start x (Set.mem_singleton _)))
  · intro short
    obtain ⟨k, hits⟩ := window_iff.mp short
    refine strict_iff.mpr ⟨_, ?_, window_budget R hits⟩
    rw [div_lt_iff₀ (by positivity : 0 < 1 + (1/4 : R)^k)]
    linarith [show 0 < (1/4 : R)^k by positivity]

/-- If switching stops, reserve five for the permanent bit and one for
the other bit, then pull back through the finite exceptional prefix. -/
theorem constant_finance (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (constant : EventuallyConstant x) : Finance {x} (6:R) := by
  obtain ⟨N, y, hy⟩ := constant
  let a (b : Bool) : R := if b = y then 5 else 1
  have budget : total a = 6 := by cases y <;> norm_num [a, total]
  have unit (b : Bool) : 1 ≤ a b := by unfold a; split <;> norm_num
  let U : Rule (Bool → R) := fun _ n => back x a (N-n) n
  apply finance_iff.mpr
  refine ⟨U, fun _ _ _ _ => rfl, fun _ _ _ _ => back_one x budget unit _ _ _,
    ?_, fun _ _ => (back_total _ _ _ _).le.trans budget.le⟩
  rintro z (rfl : z = x) n b
  unfold U
  rcases lt_or_ge n N with lt | ge
  · rw [show N-n = N-(n+1)+1 by omega, back]
  · rw [Nat.sub_eq_zero_of_le ge, Nat.sub_eq_zero_of_le (by omega : N ≤ n+1),
      back, back, hy n ge, pull, budget]
    unfold a
    split <;> norm_num

end Rati.LogicalInduction.Branching.Odds.Endpoint
