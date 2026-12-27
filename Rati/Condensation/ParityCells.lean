/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityAxis
import Rati.Condensation.ParitySquare

/-!
# Lower bounds for a partially labelled table

Unassigned cells can be distributed among the rare labels. Bound each
conditional entropy by placing all unassigned mass on a single label.
For the joint cost, use that conditional independence would put mass
on cells already known to belong to a different label.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Cells
open Real Rati.Learning

variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

/-- In one row or column let u be the mass already assigned to each
rare label and v the extra masses in any completion. -/
theorem unassigned [Nonempty S] (u v : S → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    {d : ℝ} (bound : ∀ i, d ≤ negMulLog (u i + ∑ j, v j) - negMulLog (u i)) :
    (∑ i, negMulLog (u i)) + d ≤ ∑ i, negMulLog (u i + v i) := by
  let m := ∑ j, v j
  have pos : 0 ≤ m := Finset.sum_nonneg (fun i _ => hv i)
  rcases pos.eq_or_lt with eq | lt
  · have zero (i) : v i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hv j)).mp eq.symm i (Finset.mem_univ _)
    obtain ⟨i⟩ := ‹Nonempty S›
    simpa [zero] using bound i
  have part (i) : v i / m * d ≤ negMulLog (u i + v i) - negMulLog (u i) := by
    have le : v i ≤ m := Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)
    have frac := div_nonneg (hv i) pos
    have small := sub_nonneg.mpr ((div_le_one lt).mpr le)
    have h := concaveOn_negMulLog.2 (show u i + m ∈ Set.Ici (0 : ℝ) from add_nonneg (hu i) pos)
      (show u i ∈ Set.Ici (0 : ℝ) from hu i) frac small (by ring)
    simp only [smul_eq_mul] at h
    rw [show v i / m * (u i + m) + (1-v i / m) * u i = u i + v i by
      rw [mul_add, div_mul_cancel₀ _ lt.ne']; ring] at h
    have low : d ≤ negMulLog (u i + m) - negMulLog (u i) := bound i
    linarith only [h, mul_le_mul_of_nonneg_left low frac]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => part i)
  rw [← Finset.sum_mul, ← Finset.sum_div, show (∑ i, v i) / m = 1 from div_self lt.ne',
    one_mul, Finset.sum_sub_distrib] at sum
  linarith

def row (p : I × J → ℝ) (i : I) := ∑ j, p (i,j)
def col (p : I × J → ℝ) (j : J) := ∑ i, p (i,j)
def reference (p : I × J → ℝ) (w : I × J) := row p w.1 * col p w.2 / ∑ v, p v

/-- Contribution of one label, using its unnormalized masses.
This is the mass of the label times its conditional mutual information. -/
def contribution (p : I × J → ℝ) := ∑ w, p w * log (p w / reference p w)

variable (p : I × J → ℝ) (nonneg : ∀ w, 0 ≤ p w)

theorem total_row : ∑ i, row p i = ∑ w, p w := (Fintype.sum_prod_type p).symm

theorem total_col : ∑ j, col p j = ∑ w, p w := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem total_ref : ∑ w, reference p w = ∑ w, p w := by
  unfold reference
  rw [← Finset.sum_div, Fintype.sum_prod_type (fun w => row p w.1 * col p w.2)]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, total_col, total_row, mul_self_div_self]

include nonneg in
theorem support {w : I × J} (h : 0 < p w) : 0 < reference p w := by
  have r : p w ≤ row p w.1 :=
    Finset.single_le_sum (f := fun j => p (w.1,j)) (fun _ _ => nonneg _) (Finset.mem_univ w.2)
  have c : p w ≤ col p w.2 :=
    Finset.single_le_sum (f := fun i => p (i,w.2)) (fun _ _ => nonneg _) (Finset.mem_univ w.1)
  have m := Finset.single_le_sum (f := p) (fun _ _ => nonneg _) (Finset.mem_univ w)
  exact div_pos (mul_pos (h.trans_le r) (h.trans_le c)) (h.trans_le m)

include nonneg in
/-- If a cell is forbidden, its product mass can be charged to this
label's joint cost. Lower estimates for the row and column masses and
an upper estimate for the total mass suffice. -/
theorem forbidden (holes : Finset (I × J)) (empty : ∀ w ∈ holes, p w = 0)
    (u : I → ℝ) (v : J → ℝ) (cap : ℝ)
    (hu : ∀ i, u i ∈ Set.Icc 0 (row p i)) (hv : ∀ j, v j ∈ Set.Icc 0 (col p j))
    (high : ∑ w, p w ≤ cap) :
    (∑ w ∈ holes, u w.1 * v w.2) / cap ≤ contribution p := by
  classical
  have r (i) := (hu i).1.trans (hu i).2
  have c (j) := (hv j).1.trans (hv j).2
  have m : 0 ≤ ∑ w, p w := Finset.sum_nonneg (fun _ _ => nonneg _)
  have lo (w : I × J) : u w.1 * v w.2 / cap ≤ reference p w := by
    rcases m.eq_or_lt with eq | pos
    · have le : row p w.1 ≤ ∑ z, p z :=
        (Finset.single_le_sum (fun i _ => r i) (Finset.mem_univ w.1)).trans_eq (total_row p)
      have zero : u w.1 = 0 := le_antisymm ((hu w.1).2.trans (le.trans_eq eq.symm)) (hu w.1).1
      simp [zero, reference, ← eq]
    · exact div_le_div₀ (mul_nonneg (r _) (c _))
        (mul_le_mul (hu _).2 (hv _).2 (hv _).1 (r _)) pos high
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ w ∈ holes, reference p w := Finset.sum_le_sum (fun w _ => lo w)
    _ = ∑ w ∈ holes, (p w * log (p w / reference p w) + (reference p w - p w)) := by
      apply Finset.sum_congr rfl
      intro w h
      simp [empty w h]
    _ ≤ ∑ w, (p w * log (p w / reference p w) + (reference p w - p w)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro w _ _
      have h₁ := sub_le_mul_log_div (nonneg w)
        (show 0 ≤ reference p w from div_nonneg (mul_nonneg (r _) (c _)) m)
        (fun k => (support p nonneg (lt_of_le_of_ne (nonneg w) k.symm)).ne')
      linarith only [h₁]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, total_ref, sub_self,
      add_zero, contribution]

open Classical in
def piece (μ : Law (I × J)) (s : I × J → S) (z : S) (w : I × J) :=
  if s w = z then μ.p w else 0

variable (μ : Law (I × J)) (s : I × J → S)

omit [Fintype S] in
theorem piece_row (z : S) (i : I) :
    row (piece μ s z) i = μ.mass (fun w => (s w, w.1)) (z,i) := by
  rw [Law.mass, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : s (i,j) = z <;> simp [h, piece]
  · exact fun j _ h => by simp [h]
  · simp

omit [Fintype S] in
theorem piece_col (z : S) (j : J) :
    col (piece μ s z) j = μ.mass (fun w => (s w, w.2)) (z,j) := by
  rw [Law.mass, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : s (i,j) = z <;> simp [h, piece]
  · exact fun i _ h => by simp [h]
  · simp

/-- Sum the conditional mutual information contributions over the labels. -/
theorem partition :
    (∑ z, contribution (piece μ s z)) =
      μ.H Prod.fst + μ.H Prod.snd - μ.H id + μ.given s Prod.fst + μ.given s Prod.snd - μ.H s := by
  classical
  have eq : μ.H Prod.fst + μ.H Prod.snd - μ.H id + μ.given s Prod.fst +
      μ.given s Prod.snd - μ.H s =
      μ.H (fun w => (s w, w.1)) + μ.H (fun w => (s w, w.2)) - μ.H id - μ.H s := by
    unfold Law.given
    ring
  rw [eq]
  simp only [contribution, Law.H, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_eq_single (s w)]
  · rw [reference, piece_row, piece_col, show ∑ i, piece μ s (s w) i = μ.mass s (s w) from rfl,
      show piece μ s (s w) w = μ.p w by simp [piece], id_eq, μ.push_id]
    have a : 0 < μ.mass (fun v => (s v,v.1)) (s w,w.1) := μ.mass_pos _ w
    have b : 0 < μ.mass (fun v => (s v,v.2)) (s w,w.2) := μ.mass_pos _ w
    have c := μ.mass_pos s w
    rw [log_div (μ.pos w).ne' (div_pos (mul_pos a b) c).ne',
      log_div (mul_pos a b).ne' c.ne', log_mul a.ne' b.ne']
    ring
  · exact fun z _ h => by simp [piece, Ne.symm h]
  · simp

variable (n : Noise) (x : Axis I) (y : Axis J)

/-- Reading the two distinguished bits recovers the original noisy pair. -/
theorem bits_push :
    (Axis.table n x y).Push (square n) (fun w => (x.bit w.1, y.bit w.2)) := by
  rintro ⟨b,c⟩
  calc
    _ = x.marginal.mass x.bit b * y.marginal.mass y.bit c * (4 * cell n b c) := by
      rw [Law.mass, Law.mass, Law.mass, Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      by_cases l : x.bit i = b <;> by_cases r : y.bit j = c <;> simp [l,r,Axis.table_apply]
    _ = _ := by rw [x.fair, y.fair]; change _ = cell n b c; ring

theorem table_info :
    let α := Axis.table n x y
    α.H Prod.fst + α.H Prod.snd - α.H id = log 2 - binEntropy n.p := by
  let α := Axis.table n x y
  let f := fun w : Bool × Bool => log (4 * cell n w.1 w.2)
  calc
    _ = ∑ w, α.p w * f (x.bit w.1, y.bit w.2) := by
      rw [Law.H, Law.H, Law.H, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro w _
      have pc : 0 < cell n (x.bit w.1) (y.bit w.2) :=
        (square n).pos (x.bit w.1, y.bit w.2)
      have l := x.marginal.pos w.1
      have r := y.marginal.pos w.2
      dsimp only [α,f]
      rw [Axis.fst, Axis.snd, Law.push_id, id_eq, Axis.table_apply,
        log_mul (mul_pos l r).ne' (by positivity), log_mul l.ne' r.ne']
      ring
    _ = ∑ w, (square n).p w * f w := (bits_push n x y).expect f
    _ = _ := by
      norm_num [square, f, Fintype.sum_prod_type, Fintype.sum_bool, cell,
        binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog,
        show 4 * ((1 - n.p) / 2) = 2 * (1 - n.p) by ring,
        show 4 * (n.p / 2) = 2 * n.p by ring]
      rw [log_mul (by norm_num) (by linarith [n.small]), log_mul (by norm_num) n.pos.ne']
      ring

theorem joint :
    let α := Axis.table n x y
    (∑ z, contribution (piece α s z)) =
      log 2 - binEntropy n.p + α.given s Prod.fst + α.given s Prod.snd - α.H s := by
  dsimp only
  rw [partition, table_info]

/-- Every label contributes a nonnegative amount of conditional
information. The statement also covers a label of mass zero. -/
theorem contribution_nonneg (p : I × J → ℝ) (hp : ∀ w, 0 ≤ p w) :
    0 ≤ contribution p := by
  have r (i) : 0 ≤ row p i := Finset.sum_nonneg (fun _ _ => hp _)
  have c (j) : 0 ≤ col p j := Finset.sum_nonneg (fun _ _ => hp _)
  simpa using forbidden p hp ∅ (by simp) _ _ (∑ w, p w)
    (fun i => ⟨r i,le_rfl⟩) (fun j => ⟨c j,le_rfl⟩) le_rfl

omit [Fintype S] in
theorem piece_nonneg (z : S) : 0 ≤ contribution (piece μ s z) := by
  apply contribution_nonneg
  intro w
  classical
  exact ite_nonneg (μ.pos w).le le_rfl

omit [Fintype S] in
theorem piece_le_joint [Finite S] (z : S) :
    let α := Axis.table n x y
    contribution (piece α s z) ≤
      log 2 - binEntropy n.p + α.given s Prod.fst + α.given s Prod.snd - α.H s := by
  let _ := Fintype.ofFinite S
  exact (Finset.single_le_sum (fun i _ => piece_nonneg (Axis.table n x y) s i)
    (Finset.mem_univ z)).trans_eq (joint s n x y)

omit [Fintype S] in
theorem joint_nonneg [Finite S] :
    let α := Axis.table n x y
    0 ≤ log 2 - binEntropy n.p + α.given s Prod.fst + α.given s Prod.snd - α.H s := by
  let _ := Fintype.ofFinite S
  exact (Finset.sum_nonneg (fun i _ => piece_nonneg (Axis.table n x y) s i)).trans_eq
    (joint s n x y)

/-- Conditional entropy from the masses in each row. Switching the report
used as x gives the corresponding column formula. -/
theorem conditional {E : Type} [Fintype E] (ρ : Law E) (x : E → I) (label : E → S)
    (pos : ∀ i, 0 < ρ.mass x i) :
    ρ.given label x = ∑ i, ρ.mass x i *
      ∑ z, negMulLog (ρ.mass (fun w => (label w,x w)) (z,i) / ρ.mass x i) := by
  let pair := fun w => (label w,x w)
  have total (i : I) : ∑ z, ρ.mass pair (z,i) = ρ.mass x i := by
    unfold Law.mass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_eq_single (label w)]
    · by_cases h : x w = i <;> simp [pair,h]
    · exact fun z _ ne => by simp [pair,Ne.symm ne]
    · simp
  have term (i : I) (z : S) : negMulLog (ρ.mass pair (z,i)) =
      ρ.mass x i * negMulLog (ρ.mass pair (z,i) / ρ.mass x i) +
      ρ.mass pair (z,i) / ρ.mass x i * negMulLog (ρ.mass x i) := by
    simpa [mul_div_cancel₀ _ (pos i).ne', add_comm, mul_comm] using
      negMulLog_mul (ρ.mass x i) (ρ.mass pair (z,i) / ρ.mass x i)
  change ρ.H pair - ρ.H x = _
  rw [Law.H_sum, Law.H_sum, Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [term, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, total,
    div_self (pos i).ne', one_mul, add_sub_cancel_right, Finset.mul_sum]
  rfl

private theorem grouped (u : I → ℝ) (hu : ∀ i, 0 < u i) :
    (∑ w, p w * -log (row p w.1 / u w.1)) =
      ∑ i, u i * negMulLog (row p i / u i) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [← Finset.sum_mul, negMulLog]
  change row p i * _ = _
  rw [← mul_assoc, mul_neg (u i), mul_div_cancel₀ _ (hu i).ne']
  ring

include nonneg in
/-- Use the exact contribution for the common label. The other terms in
this identity are the two conditional entropy terms for that label and
the negative of its marginal entropy term. -/
theorem exact_contribution (u : I → ℝ) (v : J → ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) :
    contribution p =
      (∑ w, p w * log (p w / (u w.1 * v w.2))) +
      (∑ i, u i * negMulLog (row p i / u i)) +
      (∑ j, v j * negMulLog (col p j / v j)) - negMulLog (∑ w, p w) := by
  have cols : (∑ w, p w * -log (col p w.2 / v w.2)) =
      ∑ j, v j * negMulLog (col p j / v j) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    exact (Fintype.sum_prod_type (fun w : J × I =>
      p w.swap * -log (col p w.1 / v w.1))).symm.trans (grouped (p ∘ Prod.swap) v hv)
  rw [← grouped p u hu, ← cols, negMulLog, neg_mul, sub_neg_eq_add, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rcases (nonneg w).eq_or_lt with h | h
  · simp [← h]
  have r : 0 < row p w.1 := h.trans_le
    (Finset.single_le_sum (f := fun j => p (w.1,j)) (fun _ _ => nonneg _) (Finset.mem_univ w.2))
  have c : 0 < col p w.2 := h.trans_le
    (Finset.single_le_sum (f := fun i => p (i,w.2)) (fun _ _ => nonneg _) (Finset.mem_univ w.1))
  have m := h.trans_le (Finset.single_le_sum (f := p) (fun _ _ => nonneg _) (Finset.mem_univ w))
  rw [log_div h.ne' (support p nonneg h).ne', reference,
    log_div (mul_pos r c).ne' m.ne', log_mul r.ne' c.ne',
    log_div h.ne' (mul_pos (hu _) (hv _)).ne', log_mul (hu _).ne' (hv _).ne',
    log_div r.ne' (hu _).ne', log_div c.ne' (hv _).ne']
  ring

end Rati.Condensation.NoisyParity.Masks.Cells
