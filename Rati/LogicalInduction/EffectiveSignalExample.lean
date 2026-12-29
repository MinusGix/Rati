/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSignal

/-!
# Why dense answers may depend on the left endpoint

With finitely many outputs a single answer must work down to zero.
The primitive recursive signal `layers` has infinitely many outputs.
Label `k` is dense above `1 / (k + 1)` and absent at or below this
cutoff among positive discounts. This gives exactly the distinction
between a dense answer on every interior interval and one on the full interval.
-/

namespace Rati.LogicalInduction.Universal.Effective.Signal

open Finset
open scoped Groups.Program
open Groups.Program (num_prim den_prim natAbs_prim)

variable {σ : Type*} {s : ℚ → σ} {c : ℚ}

/-- With finite range, choose one gap for each candidate answer.
A left endpoint below every chosen gap rules them all out at once. -/
theorem denseAnswer_of_finite_range (finite : (Set.range s).Finite) (pos : 0 < c)
    (hits : ∀ a : ℚ, 0 < a → a < c → ∃ b, DenseAnswer s a c b) :
    ∃ b, DenseAnswer s 0 c b := by
  classical
  by_contra! reject
  have gaps : ∀ b, ∃ l u : ℚ, 0 < l ∧ l < u ∧ u < c ∧ ∀ d, l < d → d < u → s d ≠ b := by
    intro b
    have h := reject b
    unfold DenseAnswer at h
    push Not at h
    exact h
  choose l u lo lt hi miss using gaps
  have nonempty : finite.toFinset.Nonempty :=
    ⟨s 0, finite.mem_toFinset.mpr (Set.mem_range_self _)⟩
  obtain ⟨i, _, least⟩ := finite.toFinset.exists_min_image l nonempty
  obtain ⟨a, pa, ha⟩ := exists_between (lt_min pos (lo i))
  obtain ⟨ac, ai⟩ := lt_min_iff.mp ha
  obtain ⟨b, dense⟩ := hits a pa ac
  obtain ⟨x, ax, xc⟩ := exists_between ac
  obtain ⟨y, xy, yc⟩ := exists_between xc
  obtain ⟨d, _, _, db⟩ := dense x y ax xy yc
  have lower := ai.trans_le (least b (finite.mem_toFinset.mpr ⟨d, db⟩))
  obtain ⟨e, le, eu, eb⟩ := dense (l b) (u b) lower (lt b) (hi b)
  exact miss b e le eu eb

theorem interior_iff_of_finite_range (finite : (Set.range s).Finite) :
    Interior s ↔ ∃ c : ℚ, 0 < c ∧ c ≤ 1 ∧ ∃ b, DenseAnswer s 0 c b := by
  constructor
  · rintro ⟨c, pos, cap, hits⟩
    exact ⟨c, pos, cap, denseAnswer_of_finite_range finite pos hits⟩
  · rintro ⟨c, pos, cap, b, dense⟩
    exact ⟨c, pos, cap, fun _ pa _ => ⟨b, fun l u al => dense l u (pa.trans al)⟩⟩

theorem interior_iff_of_finite [Finite σ] (s : ℚ → σ) :
    Interior s ↔ ∃ c : ℚ, 0 < c ∧ c ≤ 1 ∧ ∃ b, DenseAnswer s 0 c b :=
  interior_iff_of_finite_range (Set.toFinite (Set.range s))

/-- Read a label from the binary length of the reduced denominator.
Raise the result to at least the integer part of the reciprocal discount. -/
def layers (d : ℚ) : ℕ := max d.den.log2.unpair.1 ⌊1 / |d|⌋₊

open Primrec in
theorem layers_prim : Primrec layers := by
  have pow : Primrec fun k : ℕ => (2 : ℕ) ^ k := by
    refine (nat_rec₁ (1 : ℕ) (nat_mul.comp₂ Primrec₂.right (Primrec₂.const 2))).of_eq ?_
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, ← ih]
  have log : Primrec fun d : ℚ => d.den.log2 := by
    have test : PrimrecRel fun d : ℚ => fun i => 2 ^ i ≤ d.den :=
      nat_le.comp (pow.comp snd) (den_prim.comp fst)
    refine (nat_findGreatest den_prim test).of_eq fun d => ?_
    have ok := Nat.findGreatest_spec (P := fun i => 2 ^ i ≤ d.den) (Nat.zero_le d.den)
      (by simpa using Nat.succ_le_of_lt d.den_pos)
    have lower := (Nat.le_log2 d.den_nz).mp (le_refl d.den.log2)
    exact le_antisymm ((Nat.le_log2 d.den_nz).mpr ok)
      (Nat.le_findGreatest (Nat.lt_two_pow_self.trans_le lower).le lower)
  have inv : Primrec fun d : ℚ => ⌊1 / |d|⌋₊ := by
    refine (nat_div.comp den_prim (natAbs_prim.comp num_prim)).of_eq fun d => ?_
    rw [Rat.abs_def, Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast,
      one_div_div, Rat.natFloor_natCast_div_natCast]
  exact nat_max.comp (fst.comp (unpair.comp log)) inv

/-- Dyadic fractions with odd numerators retain their denominator. Pairing
the label with a free index supplies arbitrarily fine grids for every label. -/
private theorem dyadics (k : ℕ) {l u : ℚ} (lo : 0 < l) (lt : l < u) :
    ∃ d : ℚ, l < d ∧ d < u ∧ d.den.log2.unpair.1 = k := by
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (3 / (u - l)) one_lt_two
  let n := Nat.pair k t
  let N := 2 ^ n
  have pos : 0 < N := by
    unfold N
    positivity
  have np : (0 : ℚ) < N := by exact_mod_cast pos
  have gap : 3 < (N : ℚ) * (u - l) := by
    rw [show (N : ℚ) = (2 : ℚ) ^ n by simp [N]]
    exact (div_lt_iff₀ (sub_pos.mpr lt)).mp
      (ht.trans_le (pow_le_pow_right₀ one_le_two (Nat.right_le_pair k t)))
  let m := 2 * (⌊l * N / 2⌋₊ + 1) + 1
  have cop : Nat.Coprime m N := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    unfold Nat.Coprime
    rw [Nat.gcd_rec, show m % 2 = 1 by omega]
    decide
  have reduced : ((m : ℚ) / N).den = N := by
    have h := Rat.den_div_eq_of_coprime (a := m) (b := N)
      (by exact_mod_cast pos) (by simpa using cop)
    rw [Int.cast_natCast, Int.cast_natCast] at h
    exact_mod_cast h
  refine ⟨(m : ℚ) / N, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ np]
    unfold m
    push_cast
    linarith [Nat.lt_floor_add_one (l * N / 2)]
  · rw [div_lt_iff₀ np]
    unfold m
    push_cast
    linarith [Nat.floor_le (by positivity : (0 : ℚ) ≤ l * N / 2)]
  · rw [reduced]
    simp [N, n, Nat.log2_two_pow]

theorem layers_lower {d : ℚ} (pos : 0 < d) : 1 / ((layers d : ℚ) + 1) < d := by
  rw [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ pos]
  have h : ⌊1 / d⌋₊ ≤ layers d := by
    rw [layers, abs_of_pos pos]
    exact le_max_right _ _
  exact (Nat.lt_floor_add_one _).trans_le (by gcongr)

/-- Label `k` occurs densely exactly on intervals to the right of its cutoff. -/
theorem denseAnswer_layers_iff {a c : ℚ} (nonneg : 0 ≤ a) (lt : a < c) (k : ℕ) :
    DenseAnswer layers a c k ↔ 1 / ((k : ℚ) + 1) ≤ a := by
  constructor
  · intro dense
    by_contra! small
    obtain ⟨u, au, up⟩ := exists_between (lt_min lt small)
    obtain ⟨l, al, lu⟩ := exists_between au
    obtain ⟨d, ld, du, eq⟩ := dense l u al lu (lt_min_iff.mp up).1
    have lower := layers_lower (nonneg.trans_lt (al.trans ld))
    rw [eq] at lower
    exact (du.trans (lt_min_iff.mp up).2).not_gt lower
  · intro lower l u al lu _
    obtain ⟨d, ld, du, eq⟩ := dyadics k (nonneg.trans_lt al) lu
    have pos := nonneg.trans_lt (al.trans ld)
    have small : 1 / d < (k : ℚ) + 1 := by
      rw [div_lt_iff₀ pos, mul_comm]
      exact (div_lt_iff₀ (by positivity)).mp (lower.trans_lt (al.trans ld))
    have h : ⌊1 / d⌋₊ < k + 1 := (Nat.floor_lt (by positivity)).mpr (by simpa using small)
    exact ⟨d, ld, du, by rw [layers, eq, abs_of_pos pos, max_eq_left (Nat.le_of_lt_succ h)]⟩

theorem interior_layers : Interior layers := by
  refine ⟨1, one_pos, le_rfl, fun a pos lt => ?_⟩
  obtain ⟨k, large⟩ := exists_nat_gt (1 / a)
  refine ⟨k, (denseAnswer_layers_iff pos.le lt k).mpr ?_⟩
  rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ pos]
  exact large.le.trans (le_add_of_nonneg_right zero_le_one)

theorem not_denseAnswer_layers {c : ℚ} (pos : 0 < c) (k : ℕ) :
    ¬ DenseAnswer layers 0 c k := by
  rw [denseAnswer_layers_iff le_rfl pos k]
  exact not_le.mpr (by positivity)

theorem infinite_range_layers : (Set.range layers).Infinite := by
  intro finite
  obtain ⟨c, pos, _, k, dense⟩ := (interior_iff_of_finite_range finite).mp interior_layers
  exact not_denseAnswer_layers pos k dense

end Rati.LogicalInduction.Universal.Effective.Signal
