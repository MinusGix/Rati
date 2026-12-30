/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroups

/-!
# Revealing groups of coordinates over time

Reveal group `b` from day `b` onwards. At any settlement, add together
one unit-spread position per newly revealed group. A world can see at
most `K` terms and each term is worth at most one half in absolute value
by symmetry. Mark these positions at the final quote and subtract the
intervening price changes. This controls the cumulative cost of revealing
groups, even though the positions can change every night.

The source stream can contain additional worlds. It suffices that the
part of every current world supported on revealed coordinates is already
possible in the static stream. No bound is needed on unrevealed payoffs
in the larger stream.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Set (Finset ℕ)} {P : Market ℕ R} {m n i K : ℕ} {d V : R}
  {W : WorldStream (ℕ → R)} {w : ℕ → R} {q : Portfolio ℕ R}

section Masks
variable (A : ℕ → Prop) [DecidablePred A]

/-- Restrict the holdings to an arbitrary collection of coordinates. -/
def mask_position (u : Portfolio ℕ R) : Portfolio ℕ R := u.filter A

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mask_position_apply (u : Portfolio ℕ R) (j : ℕ) :
    mask_position A u j = if A j then u j else 0 := rfl

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem value_mask_position (p : ℕ → R) (u : Portfolio ℕ R) :
    value p (mask_position A u) = value (fun j => if A j then p j else 0) u := by
  simp only [value, mask_position, Finsupp.sum, Finsupp.support_filter, sum_filter,
    Finsupp.filter_apply]
  exact sum_congr rfl fun j _ => by split <;> simp

theorem mask_world (hw : w ∈ (stream R S).atDay i) :
    (fun j => if A j then w j else 0) ∈ (stream R S).atDay i := by
  obtain ⟨bound, F, mem, off⟩ := hw
  refine ⟨fun j => ?_, F, mem, fun j hj => by simp [off j hj]⟩
  by_cases h : A j
  · simpa [h] using bound j
  simp [h]

omit [IsStrictOrderedRing R] in
theorem mask_spread_of {s : Set (ℕ → R)}
    (maps : ∀ w ∈ s, (fun j => if A j then w j else 0) ∈ (stream R S).atDay i)
    (width : Spread ((stream R S).atDay i) eval q d) :
    Spread s eval (mask_position A q) d := by
  intro w hw v hv
  rw [value_mask_position, value_mask_position]
  exact width _ (maps w hw) _ (maps v hv)

theorem mask_spread (width : Spread ((stream R S).atDay i) eval q d) :
    Spread ((stream R S).atDay i) eval (mask_position A q) d :=
  mask_spread_of A (fun _ hw => mask_world A hw) width

end Masks

omit [IsStrictOrderedRing R] in
private theorem opposite (hw : w ∈ (stream R S).atDay i) : -w ∈ (stream R S).atDay i := by
  obtain ⟨bound, F, mem, off⟩ := hw
  exact ⟨fun j => by simpa using bound j, F, mem, fun j hj => by simp [off j hj]⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem opposite_value (w : ℕ → R) (q : Portfolio ℕ R) :
    value (-w) q = -value w q := by
  simpa [value_zero_left] using value_sub_left 0 w q

private theorem half (width : Spread ((stream R S).atDay i) eval q 1)
    (hw : w ∈ (stream R S).atDay i) : |value w q| ≤ 1 / 2 := by
  have neg := opposite hw
  have lo := width _ neg _ hw
  have hi := width _ hw _ neg
  simp only [eval, id_eq, opposite_value] at lo hi
  rw [abs_le]
  constructor <;> linarith

/-- Choose a different unit-spread position on every group, then
retain only the coordinates in its assigned group. -/
theorem mask_block_bound (block : ℕ → ℕ) (overlap : ∀ F ∈ S, (F.image block).card ≤ K)
    (B : Finset ℕ) (H : Trader ℕ R)
    (unit : ∀ b ∈ B, Spread ((stream R S).atDay i) eval (H b) 1)
    (hw : w ∈ (stream R S).atDay i) :
    |value w (∑ b ∈ B, mask_position (fun j => block j = b) (H b))| ≤ (K : R) / 2 := by
  obtain ⟨F, mem, off⟩ := hw.2
  let f (b) := value w (mask_position (fun j => block j = b) (H b))
  have trim : ∑ b ∈ B ∩ F.image block, f b = ∑ b ∈ B, f b := by
    refine sum_subset inter_subset_left fun b hb out => ?_
    have eq : (fun j => if block j = b then w j else 0) = 0 := by
      funext j
      split
      · next h => exact off j fun hj => out (mem_inter.mpr ⟨hb, mem_image.mpr ⟨j, hj, h⟩⟩)
      rfl
    unfold f
    rw [value_mask_position, eq, value_zero_left]
  have count : ((B ∩ F.image block).card : R) ≤ K := by
    exact_mod_cast (card_le_card inter_subset_right).trans (overlap F mem)
  rw [value_finset_sum, ← trim]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => 1 / 2) ?_).trans ?_)
  · intro b hb
    exact half (mask_spread _ (unit _ (mem_inter.mp hb).1)) hw
  rw [sum_const, nsmul_eq_mul]
  linarith

section Accounting
omit [LinearOrder R] [IsStrictOrderedRing R]

/-- Retain one position for every group first quoted after `m` and
up through `i`. Group `b` was revealed on the night starting at `b-1`. -/
private noncomputable def bundle (block : ℕ → ℕ) (H : Trader ℕ R) (m i : ℕ) : Portfolio ℕ R :=
  ∑ b ∈ Ico (m+1) (i+1), mask_position (fun j => block j = b) (H (b-1))

/-- Every holding accumulated by date i uses only groups revealed by i. -/
private theorem bundle_value (block : ℕ → ℕ) (H : Trader ℕ R) (m i : ℕ) (w : ℕ → R) :
    value w (bundle block H m i) =
    value (fun j => if block j ≤ i then w j else 0) (bundle block H m i) := by
  rw [bundle, value_finset_sum, value_finset_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [value_mask_position, value_mask_position]
  apply value_congr
  intro j _
  have hi := (mem_Ico.mp hb).2
  by_cases eq : block j = b
  · simp [eq, Nat.le_of_lt_succ hi]
  simp [eq]

private theorem step (block : ℕ → ℕ) (P : Market ℕ R) (H : Trader ℕ R) (hi : m ≤ i) :
    tick (fun t j => if block j ≤ t then P t j else 0) i (H i) =
      (value (P (i+1)) (bundle block H m (i+1)) - value (P i) (bundle block H m i)) +
      tick P i (mask_position (fun j => block j ≤ i) (H i) - bundle block H m i) := by
  have add : mask_position (fun j => block j ≤ i+1) (H i) =
      mask_position (fun j => block j ≤ i) (H i) +
      mask_position (fun j => block j = i+1) (H i) := by
    ext j
    simp only [mask_position_apply, Finsupp.add_apply]
    split_ifs <;> first | omega | simp
  have next : bundle block H m (i+1) = bundle block H m i +
      mask_position (fun j => block j = i+1) (H i) := by
    unfold bundle
    rw [sum_Ico_succ_top (Nat.succ_le_succ hi), Nat.succ_sub_one]
  rw [tick, ← value_mask_position (fun j => block j ≤ i+1),
    ← value_mask_position (fun j => block j ≤ i), add, next, tick]
  simp only [sub_eq_add_neg, value_add, value_neg]
  ring

end Accounting

/-- The visible support law may change each day. Its worlds must still
be possible when the holdings for their groups are first accumulated. -/
theorem project_variation_of_windows {U : WorldStream (ℕ → R)}
    (kept : ∀ i, U.atDay i ⊆ W.atDay i) (block : ℕ → ℕ)
    (window : ∀ i, ∃ S : Set (Finset ℕ), (stream R S).atDay i ⊆ U.atDay i ∧
      (∀ F ∈ S, (F.image block).card ≤ K) ∧ ∀ w ∈ W.atDay i,
        (fun j => if block j ≤ i then w j else 0) ∈ (stream R S).atDay i)
    (var : VariationAt W eval P m V)
    (ok : ∀ i ≥ m, Respects (W.atDay i) eval (P i)) :
    VariationAt U eval (fun i j => if block j ≤ i then P i j else 0) m
      ((K : R) / 2 + (1 + K) * V) := by
  intro n hn here H unit
  let Q : Market ℕ R := fun i j => if block j ≤ i then P i j else 0
  let T : Trader ℕ R := fun i => if 0 ≤ tick Q i (H i) then H i else -H i
  have orient (i) : |tick Q i (H i)| = tick Q i (T i) := by
    unfold T
    split
    · exact abs_of_nonneg ‹_›
    rw [tick_neg, abs_of_neg (lt_of_not_ge ‹_›)]
  have size (i) (hi : i ∈ Ico m n) : Spread (U.atDay i) eval (T i) 1 := by
    unfold T
    split
    · exact unit i hi
    exact (unit i hi).neg
  have bound {i} (hi : i ≤ n) {w} (hw : w ∈ W.atDay i) :
      |value w (bundle block T m i)| ≤ (K : R) / 2 := by
    rw [bundle_value]
    obtain ⟨S, sub, overlap, settled⟩ := window i
    apply mask_block_bound block overlap (Ico (m+1) (i+1)) (fun b => T (b-1)) _ (settled w hw)
    intro b hb
    obtain ⟨left, right⟩ := mem_Ico.mp hb
    exact (size (b-1) (mem_Ico.mpr (by omega))).mono (sub.trans (U.anti (by omega)))
  have final : value (P n) (bundle block T m n) ≤ (K : R) / 2 := by
    rw [← neg_le_neg_iff, ← value_neg]
    apply ok n hn _ _ _ (here.mono (kept n))
    intro w hw
    rw [value_neg]
    exact neg_le_neg (abs_le.mp (bound le_rfl hw)).2
  let G := fun i => mask_position (fun j => block j ≤ i) (T i) - bundle block T m i
  have width (i) (hi : i ∈ Ico m n) : Spread (W.atDay i) eval (G i) (1 + K) := by
    have rest : Spread (W.atDay i) eval (bundle block T m i) K := by
      intro w hw v hv
      have le := (mem_Ico.mp hi).2.le
      change value w _ - value v _ ≤ _
      linarith [(abs_le.mp (bound le hw)).2, (abs_le.mp (bound le hv)).1]
    unfold G
    rw [sub_eq_add_neg]
    obtain ⟨S, sub, _, settled⟩ := window i
    exact (mask_spread_of _ settled ((size i hi).mono sub)).add rest.neg
  have start : bundle block T m m = 0 := by simp [bundle]
  calc
    _ = ∑ i ∈ Ico m n,
        ((value (P (i+1)) (bundle block T m (i+1)) - value (P i) (bundle block T m i)) +
          tick P i (G i)) := sum_congr rfl fun i hi =>
      (orient i).trans (step block P T (mem_Ico.mp hi).1)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_Ico_sub (fun i => value (P i) (bundle block T m i)) hn,
        start, value_zero, sub_zero]
      exact add_le_add final ((sum_le_sum fun i _ => le_abs_self _).trans
        (var.scaled hn (here.mono (kept n)) G (by positivity) width))

/-- While evidence changes, only the projections of current worlds on
revealed coordinates enter the variation estimate. -/
theorem project_variation (kept : ∀ i, (stream R S).atDay i ⊆ W.atDay i)
    (block : ℕ → ℕ) (overlap : ∀ F ∈ S, (F.image block).card ≤ K)
    (settled : ∀ i, ∀ w ∈ W.atDay i,
      (fun j => if block j ≤ i then w j else 0) ∈ (stream R S).atDay i)
    (var : VariationAt W eval P m V)
    (ok : ∀ i ≥ m, Respects (W.atDay i) eval (P i)) :
    VariationAt (stream R S) eval (fun i j => if block j ≤ i then P i j else 0) m
      ((K : R) / 2 + (1 + K) * V) :=
  project_variation_of_windows kept block
    (fun i => ⟨S, Set.Subset.rfl, overlap, settled i⟩) var ok

/-- Truncation costs at most half the overlap bound in terminal value
and at most `1 + K` times the original variation. No restriction on the
number of coordinates inside an individual group is needed here. -/
theorem truncate_variation (block : ℕ → ℕ) (overlap : ∀ F ∈ S, (F.image block).card ≤ K)
    (var : VariationAt (stream R S) eval P m V)
    (ok : ∀ i ≥ m, Respects ((stream R S).atDay i) eval (P i)) :
    VariationAt (stream R S) eval (fun i j => if block j ≤ i then P i j else 0) m
      ((K : R) / 2 + (1 + K) * V) :=
  project_variation (fun _ => Set.Subset.rfl) block overlap (fun _ _ hw => mask_world _ hw) var ok

/-- Safety and agreement need only one allowed support. Coordinates
that no world can use present no additional obstruction. -/
theorem truncate_safe_of_nonempty [Archimedean R] (someSupport : S.Nonempty) (block : ℕ → ℕ)
    (overlap : ∀ F ∈ S, (F.image block).card ≤ K)
    (safe : IsLogicalInductorStream (stream R S) eval Set.univ P) :
    IsLogicalInductorStream (stream R S) eval Set.univ
      (fun i j => if block j ≤ i then P i j else 0) ∧
    Approaches (stream R S) eval P (fun i j => if block j ≤ i then P i j else 0) := by
  obtain ⟨F, mem⟩ := someSupport
  have here (i) : ((stream R S).atDay i).Nonempty :=
    ⟨0, by simp, F, mem, fun _ _ => rfl⟩
  obtain ⟨m, V, var⟩ := variation_of_li safe
  obtain ⟨n, ok⟩ := (daily_of_safe safe).feasible
  have finite := truncate_variation block overlap (var.later (le_max_left m n))
    fun i hi => ok i ((le_max_right ..).trans hi)
  refine reconstruct here safe (fun j => ⟨0, 2, zero_le_two, coordinate S 0 j⟩)
    ⟨_, _, finite⟩ ?_
  intro j a ε pos
  exact ⟨max a (block j), le_max_left .., by simpa [le_max_right] using pos.le⟩

/-- A safe market may suppress each group until its assigned date.
The resulting market remains safe and learns the original prices in
relative units, uniformly over all bounded trading directions. -/
theorem truncate_safe [Archimedean R] (full : Full S) (block : ℕ → ℕ) {K : ℕ}
    (overlap : ∀ F ∈ S, (F.image block).card ≤ K)
    (safe : IsLogicalInductorStream (stream R S) eval Set.univ P) :
    IsLogicalInductorStream (stream R S) eval Set.univ
      (fun i j => if block j ≤ i then P i j else 0) ∧
    Approaches (stream R S) eval P (fun i j => if block j ≤ i then P i j else 0) :=
  truncate_safe_of_nonempty ⟨_, full 0⟩ block overlap safe

/-- Projecting a quote preserves its depth bound when the visible
worlds are exactly the corresponding projections of the static worlds.
A violation would improve the floor on the masked position repeatedly,
because every visible payoff can also occur with the opposite sign. -/
theorem project_centered [Archimedean R] (base : S.Nonempty)
    (A : ℕ → Prop) [DecidablePred A] {s : Set (ℕ → R)} {p : ℕ → R}
    (kept : (stream R S).atDay i ⊆ s)
    (settled : ∀ w ∈ s, (fun j => if A j then w j else 0) ∈ (stream R S).atDay i)
    (one : 1 ≤ d) (center : Centered s eval p d) :
    Centered ((stream R S).atDay i) eval (fun j => if A j then p j else 0) d := by
  rw [centered_floor_iff]
  intro q b low w hw
  let u := mask_position A q
  rw [← value_mask_position]
  change value w q - b ≤ (d + 1) * (value p u - b)
  by_contra! bad
  let δ := value w q - b - (d + 1) * (value p u - b)
  have pos : 0 < δ := sub_pos.mpr bad
  have neg : b ≤ value (-w) q := low _ (opposite hw)
  rw [opposite_value] at neg
  have same (v : ℕ → R) : value (fun j => if A j then v j else 0) u = value v u := by
    have idem : mask_position A u = u := by
      ext j
      by_cases hj : A j <;> simp [u, mask_position_apply, hj]
    rw [← value_mask_position, idem]
  have raise (k : ℕ) (v : ℕ → R) (hv : v ∈ (stream R S).atDay i) :
      b + k * δ ≤ value v u := by
    induction k generalizing v with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact (low _ (mask_world A hv)).trans_eq (value_mask_position A v q).symm
    | succ k ih =>
      have floor (x) (hx : x ∈ s) : b + k * δ ≤ value (eval x) u :=
        (ih _ (settled x hx)).trans_eq (same x)
      have step := centered_floor_iff.mp center _ _ floor _ (kept (opposite hv))
      simp only [eval, id_eq, opposite_value] at step
      have gain := mul_le_mul_of_nonneg_right one (show 0 ≤ (k : R) * δ by positivity)
      rw [Nat.cast_succ]
      unfold δ at *
      linarith
  obtain ⟨F, mem⟩ := base
  have here : (0 : ℕ → R) ∈ (stream R S).atDay i := ⟨by simp, F, mem, fun _ _ => rfl⟩
  obtain ⟨k, large⟩ := Archimedean.arch (1 - b) pos
  rw [nsmul_eq_mul] at large
  have bound := raise k _ here
  rw [value_zero_left] at bound
  linarith

/-- Learn on the static support family by publishing a safe moving
market only on groups whose projection has already settled. -/
theorem project_safe [Archimedean R] (base : S.Nonempty)
    (kept : ∀ i, (stream R S).atDay i ⊆ W.atDay i)
    (block : ℕ → ℕ) {K : ℕ} (overlap : ∀ F ∈ S, (F.image block).card ≤ K)
    (settled : ∀ i, ∀ w ∈ W.atDay i,
      (fun j => if block j ≤ i then w j else 0) ∈ (stream R S).atDay i)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    IsLogicalInductorStream (stream R S) eval Set.univ
      (fun i j => if block j ≤ i then P i j else 0) := by
  obtain ⟨_, ⟨n, D, one, deep⟩, m, V, var⟩ := unrestricted_iff.mp safe
  have ok (i) (hi : max m n ≤ i) : Respects (W.atDay i) eval (P i) :=
    (deep i ((le_max_right ..).trans hi)).respects (zero_le_one.trans one)
      (Within.refl _ _ _ (by positivity))
  have cap (i) : FiniteUpside ((stream R S).atDay i) eval Set.univ := by
    apply finiteUpside_of_bounded
    exact fun j => ⟨1, fun _ hw => hw.1 j⟩
  refine unrestricted_iff.mpr ⟨cap, ⟨n, D, one, fun i hi => ?_⟩,
    ⟨_, _, project_variation kept block overlap settled (var.later (le_max_left m n)) ok⟩⟩
  exact project_centered base _ (kept i) (settled i) one (deep i hi)

end Rati.LogicalInduction.Universal.Groups
