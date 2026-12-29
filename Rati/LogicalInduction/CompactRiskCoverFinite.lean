/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRisk

/-!
# Equal-weight covers for finite families of dated claims

All losses in a row are evaluated at the same dated world. A bound on
every feasible position gives a finite mixture whose weighted losses
meet all demands, at any total strictly above that bound. For the price
test it suffices to cover four times one well-chosen gap in each cell.
-/

namespace Rati.LogicalInduction.Compact.Risk

open Finset Universal Universal.Effective
open Load (Mixture RowTest Schedule)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {d : ℕ × Φ → ℚ}
  {m : ℕ} {c B H : ℚ}

namespace Covering

private theorem unit (h : Cube W eval) (p : ℕ × World) (live : p.2 ∈ W.atDay p.1)
    (i : ℕ × Φ) : 0 ≤ loss eval p.1 p.2 i ∧ loss eval p.1 p.2 i ≤ 1 := by
  unfold loss
  split
  · obtain ⟨lo, hi⟩ := h.unit _ (W.anti (Nat.zero_le _) live) i.2
    exact ⟨sub_nonneg.mpr hi, sub_le_self _ lo⟩
  exact ⟨le_rfl, zero_le_one⟩

/-- A strict separation would provide a feasible position worth `H`. -/
private theorem rows (h : Cube W eval) (pos : 0 < H) (slack : B < H)
    (cap : ∀ x, Feasible W eval S x → ∑ i ∈ S, x i * d i ≤ B) :
    RowTest S (fun p : ℕ × World => p.2 ∈ W.atDay p.1)
      (fun p i => loss eval p.1 p.2 i) (fun i => d i / H) := by
  intro x nn
  by_contra! reject
  let M := ∑ i ∈ S, x i * (d i / H)
  have low (p : ℕ × World) (live : p.2 ∈ W.atDay p.1) :
      ∑ i ∈ S, x i * loss eval p.1 p.2 i < M := by
    apply sub_pos.mp
    simpa only [M, mul_sub, sum_sub_distrib] using reject p live
  have mp : 0 < M := by
    obtain ⟨w, live⟩ := h.live 0
    exact lt_of_le_of_lt (sum_nonneg fun i hi =>
      mul_nonneg (nn i hi) (unit h (0, w) live i).1) (low (0, w) live)
  let y (i : ℕ × Φ) := x i / M
  have feasible : Feasible W eval S y := by
    refine ⟨fun i hi => div_nonneg (nn i hi) mp.le, fun n w live => ?_⟩
    simp_rw [y, div_mul_eq_mul_div, ← sum_div]
    exact ((div_lt_one mp).mpr (low (n, w) live)).le
  have value : ∑ i ∈ S, y i * d i = H := by
    simp_rw [y, div_mul_eq_mul_div, ← sum_div]
    unfold M
    rw [div_eq_iff mp.ne', mul_comm H, sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_assoc, div_mul_cancel₀ _ pos.ne']
  exact slack.not_ge (value ▸ cap y feasible)

theorem sum_eq (z : Mixture W) (eval : World → Φ → ℚ) (i : ℕ × Φ) :
    z.sum i.1 (fun w => 1 - eval w i.2) =
      ∑ j, z.weight * loss eval (z.rows j).1 (z.rows j).2 i :=
  sum_congr rfl fun j _ => by simp [Mixture.coeff, loss, ite_mul, mul_ite]

/-- The sample can include several claims from the same date and can
also be empty. Liveness permits the same total in either case. -/
theorem mixture (h : Cube W eval) (nn : 0 ≤ B) (slack : B < H)
    (positive : ∀ i ∈ S, 0 < d i)
    (cap : ∀ x, Feasible W eval S x → ∑ i ∈ S, x i * d i ≤ B) :
    ∃ z : Mixture W, z.total = H ∧
      ∀ i ∈ S, d i ≤ z.sum i.1 (fun w => 1 - eval w i.2) := by
  obtain ⟨K, bk, kh⟩ := exists_between slack
  have kp := nn.trans_lt bk
  have hp := nn.trans_lt slack
  obtain ⟨n, pos, p, live, enough⟩ := (rows h kp bk cap).exists_average
    (fun i hi => div_nonneg (positive i hi).le kp.le)
    (fun q hq i _ => unit h q hq i) (b := fun i => d i / H)
    (fun i hi => div_lt_div_of_pos_left (positive i hi) kp kh)
  have np : (0 : ℚ) < n := Nat.cast_pos.mpr pos
  refine ⟨⟨n, p, live, H / n, div_nonneg hp.le np.le⟩, mul_div_cancel₀ H np.ne', ?_⟩
  intro i hi
  have bound := enough i hi
  rw [← mul_div_assoc, div_le_iff₀ hp] at bound
  rw [sum_eq]
  change d i ≤ ∑ j, H / n * loss eval (p j).1 (p j).2 i
  rw [← mul_sum, div_mul_eq_mul_div, le_div_iff₀ np]
  simpa only [mul_comm] using bound

theorem representative {A : Set ℚ} (existsHole : ∃ l, Hole A c l) :
    ∃ d, Hole A c d ∧ ∀ l, Hole A c l → l ≤ 2 * d := by
  obtain ⟨x, hx⟩ := existsHole
  have bounded : BddAbove {l | Hole A c l} := by
    refine ⟨c, ?_⟩
    rintro _ ⟨_, _, lt, hi, _⟩
    exact (lt.trans hi).le
  have pos := hx.choose_spec.1
  obtain ⟨d, hd, best⟩ := near_max ⟨x, hx⟩ bounded (half_pos pos)
  exact ⟨d, hd, fun l hl => by linarith only [best l hl, best x hx]⟩

end Covering

/-- A single mixture supplies the window of every requested open cell.
Cells with no missing interval need no weight of their own. -/
theorem Cap.cover (h : Cube W eval) (cap : Cap W eval D c m B)
    (nn : 0 ≤ B) (slack : 4 * B < H) (S : Finset (ℕ × Φ)) :
    ∃ z : Mixture W, z.total = H ∧ ∀ i ∈ S, m ≤ i.1 → Open W eval i →
      Band.Window (D i.1 i.2) (z.sum i.1 (fun w => 1 - eval w i.2) / 2) c := by
  classical
  let T := S.filter fun i => m ≤ i.1 ∧ Open W eval i ∧ ∃ l, Hole (D i.1 i.2) c l
  choose! d hole best using fun i (hi : i ∈ T) =>
    Covering.representative (mem_filter.mp hi).2.2.2
  have positive (i) (hi : i ∈ T) : 0 < 4 * d i :=
    mul_pos (by norm_num) (hole i hi).choose_spec.1
  have bound (x) (hx : Feasible W eval T x) : ∑ i ∈ T, x i * (4 * d i) ≤ 4 * B := by
    have paid := cap T x d ⟨hx, fun i hi =>
      ⟨(mem_filter.mp hi).2.1, (mem_filter.mp hi).2.2.1, hole i hi⟩⟩
    simp_rw [← mul_left_comm (4 : ℚ), ← mul_sum]
    exact mul_le_mul_of_nonneg_left paid (by norm_num)
  obtain ⟨z, exactTotal, enough⟩ := Covering.mixture h (by positivity) slack positive bound
  refine ⟨z, exactTotal, fun i hi late active l r above lt below => ?_⟩
  by_contra miss
  have low : 0 ≤ z.sum i.1 (fun w => 1 - eval w i.2) :=
    z.nonneg fun _ live => sub_nonneg.mpr (h.unit _ (W.anti (Nat.zero_le _) live) i.2).2
  have gap : Hole (D i.1 i.2) c l :=
    ⟨r, (div_nonneg low zero_le_two).trans_lt above, lt, below, fun p hp le =>
      le_of_not_gt fun small => miss ⟨p, hp, le, small⟩⟩
  have mem : i ∈ T := mem_filter.mpr ⟨hi, late, active, l, gap⟩
  linarith only [above, best i mem l gap, enough i mem]

end Rati.LogicalInduction.Compact.Risk
