/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveLoadCost
import Rati.LogicalInduction.EffectiveMovingExamples

/-!
# Same proof dates, different costs of uncertainty

In each model a world is the finite set of claims paying zero. Failures
are confined to one dyadic block, which disappears from consideration
as a whole on its proof date. The joint model permits arbitrary subsets
of that block. The isolated model permits at most one failure.

When failures can coincide, the cost is the sum of block maxima. With
isolated failures it is the sum over all dates. This distinction separates
the two models for the same harmonic threshold signal.
-/

namespace Rati.LogicalInduction.Universal.Effective.Load.Blocks

open Finset

/-- The `k`th block starts at `2^k - 1` and contains `2^k` observations. -/
def start (k : ℕ) := 2 ^ k - 1

def block (i : ℕ) := (i + 1).log2

def days (k : ℕ) := Ico (start k) (start (k + 1))

def proofDate (i : ℕ) := start (block i + 1)

theorem start_succ (k : ℕ) : start k + 1 = 2 ^ k :=
  Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))

theorem start_lt (k : ℕ) : start k < start (k + 1) := by
  have lo := Nat.one_le_pow k 2 (by decide)
  rw [start, start, pow_succ]
  omega

theorem mem_days {i k : ℕ} : i ∈ days k ↔ block i = k := by
  have key (m : ℕ) : start m ≤ i ↔ m ≤ block i := by
    rw [block, Nat.le_log2 (Nat.succ_ne_zero i), start]
    omega
  rw [days, mem_Ico, key, lt_iff_not_ge, key]
  omega

theorem start_mem (k : ℕ) : start k ∈ days k := mem_Ico.mpr ⟨le_rfl, start_lt k⟩

theorem proof_start (k : ℕ) : proofDate (start k) = start k + 2 ^ k := by
  rw [proofDate, mem_days.mp (start_mem k)]
  have lo := Nat.one_le_pow k 2 (by decide)
  rw [start, start, pow_succ]
  omega

theorem card_days (k : ℕ) : (days k).card = 2 ^ k := by
  have eq := proof_start k
  rw [proofDate, mem_days.mp (start_mem k)] at eq
  rw [days, Nat.card_Ico, eq, Nat.add_sub_cancel_left]

theorem before_proof (i : ℕ) : i < proofDate i :=
  (mem_Ico.mp (mem_days.mpr (rfl : block i = block i))).2

theorem sum_blocks (a : ℕ → ℚ) (m : ℕ) :
    ∑ i ∈ range (start m), a i = ∑ k ∈ range m, ∑ i ∈ days k, a i := by
  induction m with
  | zero => simp [start]
  | succ m ih =>
    rw [sum_range_succ, ← ih, days, sum_range_add_sum_Ico _ (start_lt m).le]

/-- The same binary payoff map is used in both models. -/
def pay (w : Finset ℕ) (i : ℕ) : ℚ := if i ∈ w then 0 else 1

theorem unit (w : Finset ℕ) (i : ℕ) : 0 ≤ pay w i ∧ pay w i ≤ 1 := by
  unfold pay
  split <;> norm_num

/-- With `many = true`, all subsets of a live block are possible. -/
def stream (many : Bool) : WorldStream (Finset ℕ) where
  atDay n := {w | (many = true ∨ w.card ≤ 1) ∧ ∃ k, w ⊆ days k ∧ n < start (k + 1)}
  anti := by
    rintro m n le w ⟨card, k, sub, later⟩
    exact ⟨card, k, sub, le.trans_lt later⟩

abbrev joint := stream true

abbrev isolated := stream false

theorem survives (many : Bool) : ∅ ∈ (stream many).limit ∧ ∀ i, pay ∅ i = 1 := by
  refine ⟨Set.mem_iInter.mpr fun n => ?_, by simp [pay]⟩
  exact ⟨Or.inr (by simp), block n, empty_subset _, before_proof n⟩

/-- On each day the entire current block can fail together. -/
theorem joint_failure (n : ℕ) : days (block n) ∈ joint.atDay n ∧
    ∀ i ∈ days (block n), pay (days (block n)) i = 0 := by
  exact ⟨⟨Or.inl rfl, block n, Subset.rfl, before_proof n⟩, fun i hi => by simp [pay, hi]⟩

theorem isolated_failure {n : ℕ} {w : Finset ℕ} (hw : w ∈ isolated.atDay n)
    {i j : ℕ} (hi : pay w i = 0) (hj : pay w j = 0) : i = j := by
  have card : w.card ≤ 1 := hw.1.resolve_left (by decide)
  exact card_le_one.mp card i (by simpa [pay] using hi) j (by simpa [pay] using hj)

/-- Claim `i` can still fail precisely before the common proof date. -/
theorem zero_iff (many : Bool) (n i : ℕ) :
    (∃ w ∈ (stream many).atDay n, pay w i = 0) ↔ n < proofDate i := by
  constructor
  · rintro ⟨w, ⟨_, k, sub, late⟩, fail⟩
    have mem : i ∈ w := by simpa [pay] using fail
    rwa [proofDate, mem_days.mp (sub mem)]
  intro early
  refine ⟨{i}, ⟨Or.inr (by simp), block i, singleton_subset_iff.mpr (mem_days.mpr rfl), early⟩,
    by simp [pay]⟩

theorem one_iff (many : Bool) (n i : ℕ) :
    (∀ w ∈ (stream many).atDay n, pay w i = 1) ↔ proofDate i ≤ n := by
  rw [← not_lt, ← zero_iff many]
  push Not
  constructor
  · intro all w hw
    rw [all _ hw]
    exact one_ne_zero
  intro all w hw
  unfold pay
  split
  · next hit => exact (all w hw (by simp [pay, hit])).elim
  rfl

theorem openDays (many : Bool) : OpenDays (stream many) pay :=
  ⟨fun n w _ => unit w n, fun n => (zero_iff many n n).mpr (before_proof n)⟩

theorem settles (many : Bool) : Settles (stream many) pay :=
  fun i => ⟨proofDate i, (one_iff many _ i).mpr le_rfl⟩

variable {x a : ℕ → ℚ}

private theorem loss (w : Finset ℕ) (x : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ range n, x i * (1 - pay w i) = ∑ i ∈ range n with i ∈ w, x i := by
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases failed : i ∈ w <;> simp [pay, failed]

private theorem loss_le (w : Finset ℕ) (nn : ∀ i, 0 ≤ x i) (n : ℕ) :
    ∑ i ∈ range n, x i * (1 - pay w i) ≤ ∑ i ∈ w, x i := by
  rw [loss]
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => (mem_filter.mp hi).2) (fun i _ _ => nn i)

/-- With isolated failures each stake can separately be as large as one. -/
theorem feasible_isolated_iff : Feasible isolated pay x ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  constructor
  · exact fun hx i => ⟨hx.1 i, hx.le_one (openDays false) i⟩
  intro box
  have nn : ∀ i, 0 ≤ x i := fun i => (box i).1
  refine ⟨nn, fun n w hw => (loss_le w nn _).trans ?_⟩
  have card : w.card ≤ 1 := hw.1.resolve_left (by decide)
  refine (sum_le_sum (s := w) (fun i _ => (box i).2)).trans ?_
  simpa using (show (w.card : ℚ) ≤ 1 by exact_mod_cast card)

/-- With joint failures the total stake of each block is at most one. -/
theorem feasible_joint_iff :
    Feasible joint pay x ↔ (∀ i, 0 ≤ x i) ∧ ∀ k, ∑ i ∈ days k, x i ≤ 1 := by
  constructor
  · intro hx
    refine ⟨hx.1, fun k => ?_⟩
    let n := start (k + 1) - 1
    have late : n + 1 = start (k + 1) := Nat.sub_add_cancel (by have := start_lt k; omega)
    have live : days k ∈ joint.atDay n := ⟨Or.inl rfl, k, Subset.rfl, by omega⟩
    have eq : (range (n + 1)).filter (· ∈ days k) = days k := by
      ext i
      rw [mem_filter, mem_range, late]
      exact and_iff_right_of_imp fun hi => (mem_Ico.mp hi).2
    have cap := hx.2 n _ live
    rwa [loss, eq] at cap
  rintro ⟨nn, cap⟩
  refine ⟨nn, ?_⟩
  rintro n w ⟨_, k, sub, _⟩
  exact (loss_le w nn _).trans ((sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => nn i)).trans (cap k))

/-- Isolated failures give exactly ordinary bounded partial sums. -/
theorem cost_isolated_iff : Cost isolated pay a ↔ FiniteCost a := by
  refine ⟨?_, Cost.of_finiteCost (openDays false)⟩
  rintro ⟨nn, B, bound⟩
  have all : Feasible isolated pay (fun _ => 1) :=
    feasible_isolated_iff.mpr fun _ => ⟨zero_le_one, le_rfl⟩
  exact ⟨nn, B, fun n => by simpa using bound _ all n⟩

/-- Largest discount in the block. -/
def peak (a : ℕ → ℚ) (k : ℕ) := (days k).sup' ⟨_, start_mem k⟩ a

theorem peak_nonneg (nn : ∀ i, 0 ≤ a i) (k : ℕ) : 0 ≤ peak a k :=
  (nn _).trans (le_sup' a (start_mem k))

/-- Concentrate a unit stake on a maximizing date in every block. -/
theorem attains (a : ℕ → ℚ) : ∃ x, Feasible joint pay x ∧
    ∀ k, ∑ i ∈ days k, x i * a i = peak a k := by
  have pick (k : ℕ) : ∃ i ∈ days k, peak a k = a i :=
    exists_mem_eq_sup' ⟨_, start_mem k⟩ a
  choose best mem eq using pick
  let x (i : ℕ) : ℚ := if i = best (block i) then 1 else 0
  have take (k : ℕ) (v : ℕ → ℚ) : ∑ i ∈ days k, x i * v i = v (best k) := calc
    _ = ∑ i ∈ days k, if i = best k then v i else 0 := by
      refine sum_congr rfl fun i hi => ?_
      simp [x, mem_days.mp hi, ite_mul]
    _ = _ := by rw [sum_ite_eq', ite_eq_left (mem k)]
  refine ⟨x, feasible_joint_iff.mpr ⟨fun i => ?_, fun k => ?_⟩,
    fun k => (take k a).trans (eq k).symm⟩
  · unfold x
    split <;> norm_num
  · simpa using (take k (fun _ => 1)).le

/-- A proposed uniform cost bound works precisely when it bounds every
finite sum of the block maxima. This preserves the bound itself. -/
theorem joint_bound_iff (nn : ∀ i, 0 ≤ a i) (B : ℚ) :
    (∀ x, Feasible joint pay x → ∀ n, ∑ i ∈ range n, x i * a i ≤ B) ↔
      ∀ m, ∑ k ∈ range m, peak a k ≤ B := by
  constructor
  · intro bound m
    obtain ⟨x, hx, best⟩ := attains a
    have cap := bound x hx (start m)
    rwa [sum_blocks (fun i => x i * a i), sum_congr rfl (fun k _ => best k)] at cap
  intro bound x hx n
  have each (k : ℕ) : ∑ i ∈ days k, x i * a i ≤ peak a k := calc
    _ ≤ ∑ i ∈ days k, x i * peak a k := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (le_sup' a hi) (hx.1 i)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (peak_nonneg nn k) ((feasible_joint_iff.mp hx).2 k)
  let m := block n + 1
  calc
    _ ≤ ∑ i ∈ range (start m), x i * a i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (before_proof n).le)
        (fun i _ _ => mul_nonneg (hx.1 i) (nn i))
    _ = ∑ k ∈ range m, ∑ i ∈ days k, x i * a i := sum_blocks _ m
    _ ≤ ∑ k ∈ range m, peak a k := sum_le_sum fun k _ => each k
    _ ≤ B := bound m

theorem cost_joint_iff :
    Cost joint pay a ↔ (∀ i, 0 ≤ a i) ∧ FiniteCost (peak a) := by
  constructor
  · rintro ⟨nn, B, bound⟩
    exact ⟨nn, peak_nonneg nn, B, (joint_bound_iff nn B).mp bound⟩
  rintro ⟨nn, _, B, cap⟩
  exact ⟨nn, B, (joint_bound_iff nn B).mpr cap⟩

theorem peak_antitone (h : Antitone a) (k : ℕ) : peak a k = a (start k) :=
  le_antisymm (sup'_le _ a fun _ hi => h (mem_Ico.mp hi).1) (le_sup' a (start_mem k))

theorem windows_isolated_iff {σ : Type*} (s : ℕ → ℚ → σ) :
    Windows isolated pay s ↔ Moving.Windows s := by
  simp only [Windows, Moving.Windows, cost_isolated_iff]

/-- The same threshold is observed at each index in both models. -/
def harmonic (i : ℕ) : ℚ := 1 / ((i : ℚ) + 1)

def signal : ℕ → ℚ → Bool := Reader.threshold harmonic

theorem harmonic_peak (k : ℕ) : peak harmonic k = (1 / 2 : ℚ) ^ k := by
  have mono : Antitone harmonic := by
    intro i j le
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr le) _)
  rw [peak_antitone mono, harmonic, ← Nat.cast_succ, Nat.succ_eq_add_one, start_succ,
    Nat.cast_pow, Nat.cast_ofNat, div_pow, one_pow]

/-- The least uniform bound on achievable total discount is exactly two. -/
theorem harmonic_bound_iff (B : ℚ) :
    (∀ x, Feasible joint pay x → ∀ n, ∑ i ∈ range n, x i * harmonic i ≤ B) ↔ 2 ≤ B := by
  rw [joint_bound_iff (fun i => by unfold harmonic; positivity)]
  simp_rw [harmonic_peak]
  change (∀ m, ∑ k ∈ range m, Moving.Gate.mesh k ≤ B) ↔ _
  constructor
  · intro bound
    by_contra! small
    have cost : FiniteCost Moving.Gate.mesh :=
      ⟨fun n => (Moving.Gate.mesh_pos n).le, B, bound⟩
    obtain ⟨m, _, tiny⟩ := cost.small 0 (show 0 < (2 - B) / 4 by linarith)
    linarith only [bound m, tiny m le_rfl, Moving.Gate.mesh_sum m, small]
  intro big n
  linarith only [big, Moving.Gate.mesh_sum n, Moving.Gate.mesh_pos n]

theorem harmonic_cost : Cost joint pay harmonic :=
  ⟨fun i => by unfold harmonic; positivity, 2, (harmonic_bound_iff 2).mpr le_rfl⟩

theorem not_harmonic_cost_isolated : ¬ Cost isolated pay harmonic :=
  fun h => Moving.not_windows_harmonic (Moving.windows_threshold_of_cost (cost_isolated_iff.mp h))

theorem windows_joint : Windows joint pay signal :=
  ⟨1, zero_lt_one, le_rfl, harmonic, harmonic_cost,
    fun n => (Moving.dense_threshold_iff harmonic n _ _).mpr (.inl le_rfl)⟩

theorem not_windows_isolated : ¬ Windows isolated pay signal :=
  fun win => Moving.not_windows_harmonic ((windows_isolated_iff signal).mp win)

end Rati.LogicalInduction.Universal.Effective.Load.Blocks
