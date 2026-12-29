/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRisk

/-!
# What makes the reference price available?

At a one-sided bound, respecting every portfolio floor is equivalent
to approximation on every finite set by a single live world. The
converse uses one short sale for each member of the finite set.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

theorem Face.reference (face : Face W eval)
    (top : ∀ w ∈ W.atDay 0, ∀ j, eval w j ≤ 1) (n : ℕ) :
    Respects (W.atDay n) eval (fun _ => 1) := by
  intro q b bound _
  by_contra! high
  let M := ∑ j ∈ q.support, |q j|
  let δ := b - value (fun _ => 1) q
  have pos : 0 < δ := sub_pos.mpr high
  have nn : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  let ε := δ / (M + 1)
  have ep : 0 < ε := div_pos pos (by linarith)
  obtain ⟨w, hw, small⟩ := face n q.support ε ep
  have diff : value (eval w) q - value (fun _ => 1) q ≤ M * ε := by
    rw [← value_sub_left]
    unfold M
    rw [sum_mul]
    refine sum_le_sum fun j hj => (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simp only [Pi.sub_apply]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (top w (W.anti (Nat.zero_le _) hw) j))]
    exact small j hj
  have exact : (M + 1) * ε = δ := mul_div_cancel₀ _ (by linarith : M + 1 ≠ 0)
  unfold δ at exact
  linarith only [diff, exact, bound w hw, ep]

theorem face_iff_reference (top : ∀ w ∈ W.atDay 0, ∀ j, eval w j ≤ 1)
    (live : ∀ n, (W.atDay n).Nonempty) :
    Face W eval ↔ ∀ n, Respects (W.atDay n) eval (fun _ => 1) := by
  refine ⟨fun face => face.reference top, fun respect n F ε pos => ?_⟩
  by_contra! bad
  let q : Portfolio Φ ℚ := ∑ j ∈ F, Finsupp.single j (-1)
  have lower (w) (hw : w ∈ W.atDay n) : value (fun _ => 1) q + ε ≤ value (eval w) q := by
    obtain ⟨j, mem, big⟩ := bad w hw
    have total : ε ≤ ∑ i ∈ F, (1 - eval w i) := big.le.trans
      (single_le_sum (f := fun i => 1 - eval w i) (fun i _ =>
        sub_nonneg.mpr (top w (W.anti (Nat.zero_le _) hw) i)) mem)
    rw [← le_sub_iff_add_le', ← value_sub_left]
    simpa only [q, value_finset_sum, value_single, Pi.sub_apply, neg_one_mul, neg_sub] using total
  exact (lt_add_of_pos_right _ pos).not_ge (respect n q _ lower (live n))

theorem Cube.reference (h : Cube W eval) (n : ℕ) :
    Respects (W.atDay n) eval (fun _ => 1) :=
  h.near.reference (fun w hw j => (h.unit w hw j).2) n

/-- Different error demands and repeated names can be requested in
one finite test. -/
theorem Face.approx (h : Face W eval) {ι : Type*} (n : ℕ) (S : Finset ι)
    (j : ι → Φ) (e : ι → ℚ) (pos : ∀ i, 0 < e i) :
    ∃ w ∈ W.atDay n, ∀ i ∈ S, 1 - eval w (j i) ≤ e i := by
  classical
  have common : ∃ δ : ℚ, 0 < δ ∧ ∀ i ∈ S, δ ≤ e i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert i S _ ih =>
      obtain ⟨δ, dp, small⟩ := ih
      refine ⟨min δ (e i), lt_min dp (pos i), ?_⟩
      intro k hk
      rcases mem_insert.mp hk with rfl | mem
      · exact min_le_right ..
      exact (min_le_left ..).trans (small k mem)
  obtain ⟨δ, dp, small⟩ := common
  obtain ⟨w, hw, ok⟩ := h n (S.image j) δ dp
  exact ⟨w, hw, fun i hi => (ok _ (mem_image_of_mem _ hi)).trans (small i hi)⟩

end Risk

end Rati.LogicalInduction.Compact
