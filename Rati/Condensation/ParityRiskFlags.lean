/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPrediction

/-!
# Prediction costs of ordered announcements

An arbitrary policy on the three possible messages chooses a bit for
each message. Relative to its action on silence, the policy can gain
a fixed amount from each announcement. These two gains determine
the entire binary decision problem.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Risk
open Real Set Priority Weak Rati.Learning

variable {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
    {u : Bool × U → Bool} {v : Bool × V → Bool} {n : Noise} {q r : ℝ}

private def mix (p : ℝ) (g : Bool → ℝ) := p * g true + (1 - p) * g false

private theorem binary (α : Law U) (f : U → Bool) (g : Bool → ℝ) :
    ∑ i, α.p i * g (f i) = mix (α.mass f true) g := by
  have e : α.mass f false = 1 - α.mass f true := by
    rw [eq_sub_iff_add_eq,← α.p.sum_eq_one,Law.mass,Law.mass,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases f i <;> simp
  rw [← α.group_on f Finset.univ (fun _ => Finset.mem_univ _) g,Fintype.sum_bool,mix,e]

private theorem paired (n : Noise) (μ : Law U) (ν : Law V)
    (u : Bool × U → Bool) (v : Bool × V → Bool)
    (g : Bool → Bool → Bool → Bool → ℝ) :
    (law n μ ν).p.expect (fun w => g w.1.1 w.2.1 (u w.1) (v w.2)) =
      ∑ b, ∑ c, cell n b c * mix (Local.onBit μ u b) (fun a =>
        mix (Local.onBit ν v c) (fun t => g b c a t)) := by
  rw [ProbDist.expect,Fintype.sum_prod_type]
  simp_rw [law_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  unfold Local.onBit
  rw [← binary,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← binary,mul_assoc,Finset.mul_sum]

/-- Reduction in error due to the first and second announcements
respectively, compared to always predicting the opposite bit. -/
def firstGain (p q : ℝ) (i : Bool) := (if i then 1 - 2*p else 1) * q / 2

def secondGain (p q r : ℝ) (i : Bool) :=
  ((if i then 1 else 1 - 2*p) - (1 - p)*q) * r / 2

def rate (p q r : ℝ) (i : Bool) := 1/2 - firstGain p q i - secondGain p q r i

/-- On bit b the mark has rate q, and on its complement it never fires. -/
def Marks (μ : Law U) (u : Bool × U → Bool) (b : Bool) (q : ℝ) :=
  ∀ j, Local.onBit μ u j = if j = b then q else 0

def vote (b a : Bool) : ℝ := if a = b then 1 else 0

theorem vote_le (b a c : Bool) : vote b a - vote b c ≤ 1 := by
  unfold vote
  split_ifs <;> norm_num

theorem rule (n : Noise) {b : Bool} (l : Marks μ u b q) (h : Marks ν v b r)
    (i : Bool) (d : Bool × Bool → Bool) :
    (law n μ ν).error (parity i) (Local.flags u v) d =
      1/2 - firstGain n.p q i * (vote b (d (true,false)) - vote b (d (false,false))) -
      secondGain n.p q r i * (vote b (d (false,true)) - vote b (d (false,false))) := by
  let g (x y a t : Bool) : ℝ :=
    if (if i then y else x) = b then 1 - vote b (d (a,(!a && t)))
    else vote b (d (a,(!a && t)))
  have e : (law n μ ν).error (parity i) (Local.flags u v) d =
      (law n μ ν).p.expect (fun w => g w.1.1 w.2.1 (u w.1) (v w.2)) := by
    apply ProbDist.expect_congr
    intro w
    have a (x y : Bool) : @ite ℝ (x = y) (Classical.propDecidable _) 0 1 =
        (if x = b then 1 - vote b y else vote b y) := by
      cases x <;> cases y <;> cases b <;> simp [vote]
    exact a (parity i w) (d (Local.flags u v w))
  rw [e,paired]
  simp only [l _,h _]
  cases b <;> cases i <;>
    simp [cell,mix,g,firstGain,secondGain] <;> ring

/-- Predict the marked bit on either announcement and its opposite
on silence. Both readers can use this same rule. -/
theorem both_of_gain (n : Noise) {b : Bool} (l : Marks μ u b q) (h : Marks ν v b r)
    (lo : 0 ≤ q) (gain : ∀ i, 0 ≤ secondGain n.p q r i) :
    (law n μ ν).Predicts parity (Local.flags u v) (rate n.p q r) := by
  let d (w : Bool × Bool) := if w.1 || w.2 then b else !b
  refine ⟨d,fun i => ⟨?_,fun f => ?_⟩⟩
  · rw [rule n l h]
    cases b <;> simp [rate,vote,d]
  have a : 0 ≤ firstGain n.p q i := by
    unfold firstGain
    exact div_nonneg (mul_nonneg (by split <;> linarith [n.small]) lo) zero_le_two
  have c := gain i
  rw [rule n l h,rate]
  linarith only [mul_le_mul_of_nonneg_left (vote_le b (f (true,false)) (f (false,false))) a,
    mul_le_mul_of_nonneg_left (vote_le b (f (false,true)) (f (false,false))) c]

theorem both (n : Noise) {b : Bool} (l : Marks μ u b q) (h : Marks ν v b r)
    (lo : 0 ≤ q) (low : 0 ≤ r) (small : (1 - n.p) * q ≤ 1 - 2 * n.p) :
    (law n μ ν).Predicts parity (Local.flags u v) (rate n.p q r) := by
  refine both_of_gain n l h lo (fun i => ?_)
  unfold secondGain
  exact div_nonneg (mul_nonneg (by split <;> linarith [n.pos]) low) zero_le_two

theorem aligned_marks (h : Local.Aligned q r
    (Local.rate (Axis.ofMask μ) u false) (Local.rate (Axis.ofMask μ) u true)
    (Local.rate (Axis.ofMask ν) v false) (Local.rate (Axis.ofMask ν) v true)) :
    ∃ z, Marks μ u z q ∧ Marks ν v z r := by
  simp only [Local.rate_ofMask] at h
  rcases h with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · exact ⟨true,by rintro (_|_) <;> [exact a; exact b], by rintro (_|_) <;> [exact c; exact d]⟩
  exact ⟨false,by rintro (_|_) <;> [exact b; exact a], by rintro (_|_) <;> [exact d; exact c]⟩

theorem predict_marked {S : Type} {f : World U V → S}
    (ord : Local.Marked (Axis.ofMask μ) (Axis.ofMask ν) f q r)
    (l : 0 ≤ q) (k : 0 ≤ r) (small : (1 - n.p) * q ≤ 1 - 2 * n.p) :
    (law n μ ν).Predicts parity f (rate n.p q r) := by
  obtain ⟨a,b,rates,same⟩ := ord
  obtain ⟨z,i,j⟩ := aligned_marks rates
  exact (both n i j l k small).same (fun w t => (same w t).symm)

end Rati.Condensation.NoisyParity.Masks.Risk
