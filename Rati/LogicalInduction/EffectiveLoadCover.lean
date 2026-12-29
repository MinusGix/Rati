/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveLoadCoverAverage

/-!
# Equal-weight covers of finitely many open dates

The feasible positions give a packing problem. A finite cover selects
dated possible worlds and pays a common weight to each of them. Every
such cover bounds every feasible objective. Conversely, if `B` bounds all
feasible objectives, every rational `H > B` is the total weight of a
finite cover. No finiteness or closure of the possible worlds is needed.
-/

namespace Rati.LogicalInduction.Universal.Effective.Load

open Finset

variable {World : Type*} {W : WorldStream World} {pay : World → ℕ → ℚ}
  {S : Finset ℕ} {a x : ℕ → ℚ} {B D H : ℚ}

theorem OpenDays.row_unit (h : OpenDays W pay) (p : ℕ × World)
    (hp : p.2 ∈ W.atDay p.1) (i : ℕ) : 0 ≤ row pay p i ∧ row pay p i ≤ 1 := by
  unfold row
  split
  · exact h.loss hp ‹_›
  exact ⟨le_rfl, zero_le_one⟩

private theorem sum_row (S : Finset ℕ) (x : ℕ → ℚ) (pay : World → ℕ → ℚ) (n : ℕ) (w : World) :
    ∑ i ∈ range (n + 1), (if i ∈ S then x i else 0) * (1 - pay w i) =
      ∑ i ∈ S, x i * row pay (n, w) i := by
  have eq : (range (n + 1)).filter (· ∈ S) = S.filter (· ≤ n) := by
    ext i
    simp [and_comm]
  simp only [row, ite_mul, mul_ite, zero_mul, mul_zero, ← sum_filter, eq]

/-- A strictly separating test would itself rescale to a feasible position
of value `D`. The strict slack avoids assuming any maximizing world. -/
theorem OpenDays.row_test (h : OpenDays W pay) (pos : 0 < D) (slack : B < D)
    (cap : ∀ x, Feasible W pay x → ∑ i ∈ S, x i * a i ≤ B) :
    RowTest S (fun p : ℕ × World => p.2 ∈ W.atDay p.1) (row pay) (fun i => a i / D) := by
  intro x nn
  by_contra! reject
  let M := ∑ i ∈ S, x i * (a i / D)
  have low (p : ℕ × World) (hp : p.2 ∈ W.atDay p.1) :
      ∑ i ∈ S, x i * row pay p i < M := by
    apply sub_pos.mp
    simpa only [mul_sub, sum_sub_distrib, M] using reject p hp
  have mp : 0 < M := by
    obtain ⟨w, hw, _⟩ := h.zero 0
    exact lt_of_le_of_lt (sum_nonneg fun i hi =>
      mul_nonneg (nn i hi) (h.row_unit (0, w) hw i).1) (low (0, w) hw)
  let y (i : ℕ) := if i ∈ S then x i / M else 0
  have ok : Feasible W pay y := by
    constructor
    · intro i
      unfold y
      split
      · exact div_nonneg (nn i ‹_›) mp.le
      exact le_rfl
    intro n w hw
    unfold y
    rw [sum_row]
    simp_rw [div_mul_eq_mul_div, ← sum_div]
    exact ((div_lt_one mp).mpr (low (n, w) hw)).le
  have value : ∑ i ∈ S, y i * a i = D := by
    calc
      _ = (∑ i ∈ S, x i * a i) / M := by
        rw [sum_div]
        exact sum_congr rfl fun i hi => by simp [y, hi, div_mul_eq_mul_div]
      _ = M * D / M := by
        congr 1
        unfold M
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by rw [mul_assoc, div_mul_cancel₀ _ pos.ne']
      _ = D := mul_div_cancel_left₀ _ mp.ne'
  exact slack.not_ge (value ▸ cap y ok)

/-- Choose a finite cover with any specified total strictly above
the packing bound. The finite set may be empty. -/
theorem finite_cover_of_lt (h : OpenDays W pay) (nonneg : 0 ≤ B) (slack : B < H)
    (ap : ∀ i ∈ S, 0 < a i)
    (cap : ∀ x, Feasible W pay x → ∑ i ∈ S, x i * a i ≤ B) :
    ∃ z : Cover W pay S a, z.total = H := by
  obtain ⟨D, bd, dh⟩ := exists_between slack
  have dp := nonneg.trans_lt bd
  have hp := dp.trans dh
  have test := h.row_test dp bd cap
  obtain ⟨n, pos, p, live, reaches⟩ := test.exists_average
    (fun i hi => div_nonneg (ap i hi).le dp.le) (fun q hq i _ => h.row_unit q hq i)
    (b := fun i => a i / H) (fun i hi => div_lt_div_of_pos_left (ap i hi) dp dh)
  have np : (0 : ℚ) < n := by exact_mod_cast pos
  refine ⟨⟨n, p, live, H / n, div_nonneg hp.le np.le, ?_⟩, mul_div_cancel₀ H np.ne'⟩
  intro i hi
  have bound := reaches i hi
  rw [← mul_div_assoc, div_le_iff₀ hp] at bound
  rw [← mul_sum, div_mul_eq_mul_div, le_div_iff₀ np]
  simpa only [mul_comm] using bound

theorem finite_cover (h : OpenDays W pay) {S : Finset ℕ} {B : ℚ} (pos : 0 < B)
    (ap : ∀ i ∈ S, 0 < a i)
    (cap : ∀ x, Feasible W pay x → ∑ i ∈ S, x i * a i ≤ B) :
    ∃ z : Cover W pay S a, z.total ≤ 4 * B := by
  obtain ⟨z, hz⟩ := finite_cover_of_lt h pos.le (show B < 4 * B by linarith) ap cap
  exact ⟨z, hz.le⟩

/-- Deleting positions cannot increase loss on a live row. -/
theorem Feasible.select (hx : Feasible W pay x) (h : OpenDays W pay)
    (keep : ℕ → Prop) [DecidablePred keep] :
    Feasible W pay (fun i => if keep i then x i else 0) := by
  constructor
  · intro i
    by_cases k : keep i <;> simp [k, hx.1 i]
  intro n w hw
  refine le_trans (sum_le_sum fun i hi => ?_) (hx.2 n w hw)
  apply mul_le_mul_of_nonneg_right _ (h.loss hw (Nat.le_of_lt_succ (mem_range.mp hi))).1
  by_cases k : keep i <;> simp [k, hx.1 i]

theorem Feasible.row_le (hx : Feasible W pay x) (h : OpenDays W pay)
    (S : Finset ℕ) (p : ℕ × World) (hp : p.2 ∈ W.atDay p.1) :
    ∑ i ∈ S, x i * row pay p i ≤ 1 := by
  obtain ⟨n, w⟩ := p
  rw [← sum_row]
  exact (hx.select h (· ∈ S)).2 n w hp

/-- Weak duality holds even with signed objectives. -/
theorem Cover.bounds (z : Cover W pay S a) (h : OpenDays W pay) (hx : Feasible W pay x) :
    ∑ i ∈ S, x i * a i ≤ z.total := by
  calc
    _ ≤ ∑ i ∈ S, x i * ∑ j, z.weight * row pay (z.rows j) i :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (z.covers i hi) (hx.1 i)
    _ = ∑ j, z.weight * ∑ i ∈ S, x i * row pay (z.rows j) i := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ ∑ _j : Fin z.size, z.weight :=
      sum_le_sum fun j _ => mul_le_of_le_one_right z.nn (hx.row_le h S _ (z.live j))
    _ = z.total := by simp [Cover.total]

/-- A rational bound on the packing objective is equivalent to equal-weight
finite covers at every strictly larger total. Coordinates with nonpositive
demands can be omitted from the approximation step. -/
theorem finite_duality (h : OpenDays W pay) :
    (∀ x, Feasible W pay x → ∑ i ∈ S, x i * a i ≤ B) ↔
      ∀ H : ℚ, B < H → ∃ z : Cover W pay S a, z.total = H := by
  constructor
  · intro cap H slack
    have zero : Feasible W pay (fun _ => 0) :=
      ⟨fun _ => le_rfl, fun _ _ _ => by simp⟩
    have nonneg : 0 ≤ B := by simpa using cap _ zero
    let T := S.filter fun i => 0 < a i
    have bound (x : ℕ → ℚ) (hx : Feasible W pay x) : ∑ i ∈ T, x i * a i ≤ B := by
      simpa only [T, sum_filter, ite_mul, zero_mul] using
        cap _ (hx.select h (fun i => 0 < a i))
    obtain ⟨z, eq⟩ := finite_cover_of_lt h nonneg slack (S := T)
      (fun _ hi => (mem_filter.mp hi).2) bound
    refine ⟨⟨z.size, z.rows, z.live, z.weight, z.nn, fun i hi => ?_⟩, eq⟩
    by_cases pos : 0 < a i
    · exact z.covers i (mem_filter.mpr ⟨hi, pos⟩)
    exact (le_of_not_gt pos).trans
      (sum_nonneg fun j _ => mul_nonneg z.nn (h.row_unit _ (z.live j) i).1)
  · intro covers x hx
    by_contra! large
    obtain ⟨H, slack, small⟩ := exists_between large
    obtain ⟨z, eq⟩ := covers H slack
    exact small.not_ge ((z.bounds h hx).trans eq.le)

end Rati.LogicalInduction.Universal.Effective.Load
