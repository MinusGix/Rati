/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityMasks

/-!
# The four parity outcomes

For any label on the parity square, every row and column where it changes
contributes h(p)/2 to the sum of its two conditional entropies. A nonconstant
label changes on at least two edges. For labels of entropy at least log 2,
the joint score gives a stronger estimate.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real

/-- A lower bound on the sum of the individual costs at a given shared
entropy. Equality is impossible strictly between zero and one bit. -/
def EntropyBound (n : Noise) (H a b : ℝ) : Prop :=
  binEntropy n.p * H ≤ log 2 * (a + b) ∧
    (log 2 * (a + b) ≤ binEntropy n.p * H → H = 0 ∨ log 2 ≤ H)

variable (n : Noise) {S : Type}

def square : Law (Bool × Bool) where
  p := {
    prob := fun w => cell n w.1 w.2
    nonneg := by
      intro w
      unfold cell
      split <;> linarith [n.pos, n.small]
    sum_eq_one := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool, cell]; ring }
  pos := by
    intro w
    change 0 < cell n w.1 w.2
    unfold cell
    split <;> linarith [n.pos, n.small]

private theorem row (b : Bool) : (square n).mass Prod.fst b = 1 / 2 := by
  cases b <;> norm_num [Law.mass, square, Fintype.sum_prod_type, Fintype.sum_bool, cell] <;> ring

open Classical in
private theorem edge_sum (s : Bool × Bool → S) :
    (square n).given s Prod.fst =
      (if s (false, false) = s (false, true) then 0 else binEntropy n.p / 2) +
      (if s (true, false) = s (true, true) then 0 else binEntropy n.p / 2) := by
  classical
  let d := fun w : Bool × Bool => decide (s w ≠ s (w.1, w.1))
  let rate := fun b => if s (b, false) = s (b, true) then 0 else n.p
  have same : (square n).given s Prod.fst = (square n).given d Prod.fst := by
    unfold Law.given
    congr 1
    apply Law.H_congr
    rintro ⟨a,b⟩ ⟨c,e⟩
    by_cases h : a = c
    · subst c
      cases a <;> cases b <;> cases e <;> simp [d] <;> grind
    · simp [h]
  have joint (b) : (square n).mass (fun w => (d w, w.1)) (true, b) =
      (square n).mass Prod.fst b * rate b := by
    rw [row]
    cases b <;> simp [Law.mass, square, d, rate, Fintype.sum_prod_type, cell]
      <;> split_ifs <;> grind
  rw [same, Law.given_binary _ _ _ _ joint, Fintype.sum_bool, row, row]
  unfold rate
  split_ifs <;> simp [binEntropy_zero] <;> ring

open Classical in
private theorem column_sum (s : Bool × Bool → S) :
    (square n).given s Prod.snd =
      (if s (false, false) = s (true, false) then 0 else binEntropy n.p / 2) +
      (if s (false, true) = s (true, true) then 0 else binEntropy n.p / 2) := by
  have swap : (square n).Push (square n) Prod.swap := by
    rintro ⟨a,b⟩
    cases a <;> cases b <;>
      norm_num [Law.mass, square, Fintype.sum_prod_type, Fintype.sum_bool, cell]
  have eq : (square n).given s Prod.snd = (square n).given (s ∘ Prod.swap) Prod.fst := by
    unfold Law.given
    rw [← swap.H (fun w => (s w, w.2)), ← swap.H Prod.snd]
    rfl
  rw [eq]
  exact edge_sum n (s ∘ Prod.swap)

/-- A label that merges the two agreements can mark at most two
disagreement cells. Each costs at least its own entropy to mark. -/
theorem square_merged (s : Bool × Bool → S) (z : S) (lo : s (false, false) = z)
    (hi : s (true, true) = z) :
    (square n).H s ≤ (square n).given s Prod.fst + (square n).given s Prod.snd := by
  classical
  let mark := fun (b : Bool) (w : Bool × Bool) =>
    decide (s (b, !b) ≠ z ∧ w = (b, !b))
  have cost (b : Bool) : (square n).H (mark b) ≤
      if s (b, !b) = z then 0 else binEntropy n.p := by
    by_cases h : s (b, !b) = z
    · simp [mark, h, Law.H_const]
    · rw [ite_eq_right h, Law.H_binary]
      have prob : (square n).mass (mark b) true = n.p / 2 := by
        cases b <;> simp at h <;>
          norm_num [Law.mass, mark, square, Fintype.sum_prod_type, Fintype.sum_bool, cell, h]
      rw [prob]
      exact binEntropy_strictMonoOn.monotoneOn
        ⟨by linarith [n.pos], by linarith [n.small]⟩ ⟨n.pos.le, by linarith [n.small]⟩
        (by linarith [n.pos])
  have read : Function.FactorsThrough s (fun w => (mark false w, mark true w)) := by
    rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ eq <;> simp [mark, hi, lo] at eq ⊢ <;> grind
  have both := ((square n).submodular_iff (f := mark false) (g := mark true)
    (z := fun _ => ()) (fun _ _ _ => rfl) (fun _ _ _ => rfl)).1
  rw [Law.H_const, add_zero] at both
  apply (((square n).H_mono read).trans both).trans
  apply (add_le_add (cost false) (cost true)).trans
  rw [edge_sum, column_sum, hi, lo]
  simp only [Bool.not_false, Bool.not_true]
  split_ifs <;> grind

theorem square_boundary (s : Bool × Bool → S) (ne : (square n).H s ≠ 0) :
    binEntropy n.p ≤ (square n).given s Prod.fst + (square n).given s Prod.snd := by
  have change : ¬ (s (false, false) = s (false, true) ∧
      s (false, false) = s (true, false) ∧ s (false, false) = s (true, true)) := by
    rintro ⟨a,b,c⟩
    apply ne
    have fixed : s = fun _ => s (false, false) := by
      funext w
      rcases w with ⟨_|_, _|_⟩ <;> simp [← a, ← b, ← c]
    rw [fixed, Law.H_const]
  have pos := binEntropy_pos n.pos (by linarith [n.small])
  rw [edge_sum, column_sum]
  split_ifs <;> grind

theorem square_joint (s : Bool × Bool → S) :
    (square n).H s ≤ (square n).given s Prod.fst + (square n).given s Prod.snd +
      (log 2 - binEntropy n.p) := by
  let ρ := square n
  have first : ρ.H Prod.fst = log 2 := by
    rw [Law.H_binary, row, one_div, binEntropy_two_inv]
  have side : ρ.given Prod.fst Prod.snd = binEntropy n.p := by
    rw [column_sum]
    norm_num
  have step := ρ.given_merge s (f := Prod.fst) (g := Prod.snd) (z := fun _ => ())
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have erase : ρ.H (fun w => (s w, ())) = ρ.H s := ρ.H_congr (by simp)
  unfold Law.given at side step ⊢
  rw [erase, Law.H_const] at step
  change ρ.H s ≤ _
  linarith only [step, side, first]

theorem square_bound (s : Bool × Bool → S) :
    EntropyBound n ((square n).H s) ((square n).given s Prod.fst)
      ((square n).given s Prod.snd) := by
  have pos := binEntropy_pos n.pos (by linarith [n.small])
  have L := log_pos (by norm_num : (1 : ℝ) < 2)
  rcases le_or_gt (log 2) ((square n).H s) with hi | lo
  · refine ⟨?_, fun _ => .inr hi⟩
    have le := mul_le_mul_of_nonneg_left (square_joint n s) L.le
    have h := mul_nonneg (sub_nonneg.mpr (binEntropy_le_log_two (p := n.p)))
      (sub_nonneg.mpr hi)
    linarith only [le, h]
  by_cases e : (square n).H s = 0
  · refine ⟨?_, fun _ => .inl e⟩
    rw [e, mul_zero]
    exact mul_nonneg L.le (add_nonneg
      (sub_nonneg.mpr ((square n).H_mono fun _ _ h => (Prod.mk.inj h).2))
      (sub_nonneg.mpr ((square n).H_mono fun _ _ h => (Prod.mk.inj h).2)))
  have strict := mul_lt_mul_of_pos_left lo pos
  have le := mul_le_mul_of_nonneg_left (square_boundary n s e) L.le
  exact ⟨by linarith only [strict, le], fun h => by linarith only [h, strict, le]⟩

end Rati.Condensation.NoisyParity.Masks
