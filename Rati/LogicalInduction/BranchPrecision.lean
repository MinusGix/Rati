/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchDelay

/-!
# The exact display error for a forced causal exploit

Trade once at the start of each block. Read the display once, then
continue in the chosen direction until settlement is profitable in
every remaining world. At most one position is exposed at any time.
The boundary is one third of the interval width.
-/

namespace Rati.LogicalInduction.Branching.Display

open Universal Universal.Interval Odds

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S T : ℕ → R} {D : Rule R} {F : (ℕ → R) → Path} {P : Market Unit R}
  {x y : Path} {L i j n : ℕ} {δ w : R}

private def first (L i : ℕ) := i - i % L

private def direction (L : ℕ) (S : ℕ → R) : Rule Bool :=
  fun x n => decide (S (first L n) < center R x (first L n))

omit [IsStrictOrderedRing R] in
private theorem simulate_online (L : ℕ) (S : ℕ → R) : Online (direction L S) := by
  intro x y n h
  unfold direction
  rw [center_online R x y (first L n) (h.mono (Nat.sub_le ..))]

/-- Commit to a direction for the entire block. -/
def blocks (L : ℕ) (S : ℕ → R) : Path :=
  rollout (direction L S) (fun _ => false) 0

omit [IsStrictOrderedRing R] in
theorem blocks_eq (L : ℕ) (S : ℕ → R) (n : ℕ) :
    blocks L S n = decide (S (first L n) < center R (blocks L S) (first L n)) :=
  rollout_follows (simulate_online L S) _ (Nat.zero_le n)

omit [IsStrictOrderedRing R] in
theorem blocks_causal (L : ℕ) : Causal (blocks (R := R) L) := by
  intro S T n eq
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have le : first L n ≤ n := Nat.sub_le ..
    have same : Same (blocks L S) (blocks L T) (first L n) :=
      fun j hj => ih j (hj.trans_le le) (fun k hk => eq k ((hk.trans hj.le).trans le))
    rw [blocks_eq L S, blocks_eq L T, eq _ le, center_online R _ _ _ same]

/-- Place a single order on the opening date of each block. -/
noncomputable def orders (L : ℕ) (S : ℕ → R) : Trader Unit R :=
  fun n => if n % L = 0 then stake R (blocks L S n) n else 0

omit [IsStrictOrderedRing R] in
theorem orders_causal (L : ℕ) : Causal (orders (R := R) L) := by
  intro S T n eq
  unfold orders
  rw [blocks_causal L S T n eq]

variable {k : ℕ}

omit [IsStrictOrderedRing R] in
private theorem open_side (k L : ℕ) (S : ℕ → R) :
    blocks L S (k * L) = decide (S (k * L) < center R (blocks L S) (k * L)) := by
  simpa [first] using blocks_eq L S (k * L)

omit [IsStrictOrderedRing R] in
private theorem repeat_side (k L : ℕ) (S : ℕ → R) (j : ℕ) (lt : j < L) :
    blocks L S (k * L + j) = blocks L S (k * L) := by
  rw [blocks_eq L S (k * L+j), open_side]
  simp [first, Nat.mul_add_mod_of_lt lt]

omit [IsStrictOrderedRing R] in
private theorem one_order (k : ℕ) (pos : 0 < j) (le : j ≤ L) :
    ∑ i ∈ Finset.range j, dayProfit P payoff (orders L S) w (k * L+i) =
      portfolioProfit P payoff (stake R (blocks L S (k * L)) (k * L)) w (k * L) := by
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr pos)]
  · simp [dayProfit, orders]
  intro i hi ne
  have lt := (Finset.mem_range.mp hi).trans_le le
  simp [dayProfit, orders, Nat.mul_add_mod_of_lt lt, ne]

private theorem bank (close : Compatible δ S P) (pos : 0 < L)
    (live : w ∈ (stream R (blocks L S)).atDay (k * L)) :
    (k:R) * (margin R L - δ) ≤
      ∑ i ∈ Finset.range (k * L), dayProfit P payoff (orders L S) w i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul] at live
    rw [Nat.succ_mul, Finset.sum_range_add, one_order k pos le_rfl,
      Nat.cast_succ, add_mul, one_mul]
    have prev := (stream R (blocks L S)).anti (Nat.le_add_right ..) live
    exact add_le_add (ih prev)
      (gain (close _) (open_side k L S) (repeat_side k L S) live)

/-- Uniform lower bound at *every* live horizon, including the open
position. Earlier positions have already earned the full margin. -/
theorem profit (close : Compatible δ S P) (pos : 0 < L)
    (live : w ∈ (stream R (blocks L S)).atDay n) :
    (↑(n / L) : R) * (margin R L - δ) - (1 + δ) ≤
      worldProfit P payoff (orders L S) w n := by
  let a := n / L
  have eq : a*L + n%L = n := by rw [Nat.add_comm]; exact Nat.mod_add_div' ..
  have start : a*L ≤ n := eq ▸ Nat.le_add_right _ _
  have early := (stream R (blocks L S)).anti start live
  have floor := claim (close _) (open_side a L S) early
  rw [worldProfit, show n+1 = a*L + (n%L+1) by omega,
    Finset.sum_range_add, one_order a (Nat.zero_lt_succ _) (Nat.mod_lt _ pos),
    sub_eq_add_neg]
  exact add_le_add (bank close pos early) floor


theorem forces_of_margin [Archimedean R] (nn : 0 ≤ δ) (pos : 0 < L)
    (good : δ < margin R L) : Forces δ := by
  refine ⟨nn, blocks L, orders L, blocks_causal L, orders_causal L, fun S P close => ?_⟩
  have h := sub_pos.mpr good
  refine ⟨⟨1 + δ, fun n w hw => le_trans ?_ (profit close pos hw)⟩, fun B => ?_⟩
  · have nn : 0 ≤ (↑(n / L) : R) * (margin R L - δ) := by positivity
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((B + (1+δ)) / (margin R L - δ))
  have live := possible R (blocks L S) (k * L)
  refine ⟨_, _, live, lt_of_lt_of_le ?_ (profit close pos live)⟩
  rw [Nat.mul_div_cancel _ pos]
  exact lt_sub_iff_add_lt.mpr ((div_lt_iff₀ h).mp hk)

/-- A deterministic causal response and trader can force exploitation
against every compatible market exactly below one third of the width. -/
theorem forces_iff [Archimedean R] : Forces δ ↔ 0 ≤ δ ∧ δ < 2 / 3 := by
  refine ⟨fun h => ⟨h.1, lt_of_not_ge fun le => impossible le h⟩, ?_⟩
  rintro ⟨nn, small⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr small)
    (by norm_num : (1/4 : R) < 1)
  apply forces_of_margin (L := k+1) nn (Nat.zero_lt_succ _)
  rw [margin, pow_succ]
  linarith

end Rati.LogicalInduction.Branching.Display
