/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLocalRectangle
import Rati.Condensation.ParityVector

/-!
# The three costs of arbitrary local flags

The four numbers are flag probabilities given bit zero and bit one,
first on the left and then on the right. The order is fixed, with the
left flag taking precedence.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Local
open Real Set Priority

/-- Cost for the right reader, who needs just the left flag. -/
def single (p a b : ℝ) := (binEntropy (mix p a b) + binEntropy (mix p b a)) / 2

/-- Cost for the left reader, who needs the right flag only on a miss. -/
def follow (p a b c d : ℝ) :=
  ((1-a) * binEntropy (mix p c d) + (1-b) * binEntropy (mix p d c)) / 2

/-- Sum of contributions from the three disjoint message rectangles. -/
def residual (p a b c d : ℝ) :=
  rect p a b 1 1 + rect p (1-a) (1-b) c d + rect p (1-a) (1-b) (1-c) (1-d)

def score (p a b c d : ℝ) :=
  max (max (follow p a b c d) (single p a b)) (residual p a b c d)

/-- Entropy of the three message probabilities. -/
def messageH (p a b c d : ℝ) :=
  let x := (a+b)/2
  let y := mass p (1-a) (1-b) c d
  negMulLog x + negMulLog y + negMulLog (1-x-y)

variable (p a b c d : ℝ)

theorem residual_eq :
    residual p a b c d = log 2 - binEntropy p + follow p a b c d + single p a b -
      messageH p a b c d := by
  rw [residual,add_assoc,rect_split,mass_compl,
    show (1-a+(1-b))/2 = 1-(a+b)/2 by ring,← add_sub_assoc,← add_assoc,rect_first]
  unfold follow single messageH pairEntropy
  dsimp only
  rw [show mass p (1-a) (1-b) c d + (1-(a+b)/2 - mass p (1-a) (1-b) c d)
    = 1-(a+b)/2 by ring]
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

theorem single_compl : single p (1-a) (1-b) = single p a b := by
  simp only [single,mix_compl,binEntropy_one_sub]

theorem follow_compl : follow p a b (1-c) (1-d) = follow p a b c d := by
  simp only [follow,mix_compl,binEntropy_one_sub]

theorem residual_compl : residual p a b (1-c) (1-d) = residual p a b c d := by
  simp only [residual,sub_sub_cancel]
  ring

theorem score_compl : score p a b (1-c) (1-d) = score p a b c d := by
  rw [score,score,follow_compl,residual_compl]

theorem score_flip : score p b a d c = score p a b c d := by
  have h : messageH p b a d c = messageH p a b c d := by
    simp only [messageH,mass,add_comm b a,add_comm ((1-b)*mix p d c)]
  rw [score,score,residual_eq,residual_eq,h,
    show single p b a = single p a b by unfold single; ring,
    show follow p b a d c = follow p a b c d by unfold follow; ring]

theorem single_pure : single p 0 a = side p a := by simp [single,mix,side]

theorem follow_pure : follow p 0 a 0 b = Priority.left p a b := by
  simp [follow,mix,Priority.left]

theorem residual_pure : residual p 0 a 0 b = joint p a b := by
  have h : messageH p 0 a 0 b = entropy p a b := by
    have e : mass p (1-0) (1-a) 0 b = second p a b := by unfold mass mix second; ring
    simp only [messageH,e,zero_add,entropy]
  rw [residual_eq,h,follow_pure,single_pure,joint]

theorem score_pure : score p 0 a 0 b = Priority.cost p a b := by
  rw [score,follow_pure,single_pure,residual_pure,Priority.cost]

variable {a b c d} (n : Noise)

theorem mix_mem (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    mix n.p a b ∈ Icc (0 : ℝ) 1 := by
  have hk : 0 < 1-n.p := by linarith [n.small]
  refine ⟨add_nonneg (mul_nonneg hk.le ha.1) (mul_nonneg n.pos.le hb.1),?_⟩
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left ha.2 hk.le, mul_le_mul_of_nonneg_left hb.2 n.pos.le]

theorem follow_nonneg (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hd : d ∈ Icc (0 : ℝ) 1) : 0 ≤ follow n.p a b c d := by
  have e := mix_mem n hc hd
  have f := mix_mem n hd hc
  exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ha) (binEntropy_nonneg e.1 e.2))
    (mul_nonneg (sub_nonneg.mpr hb) (binEntropy_nonneg f.1 f.2))) (by norm_num)

private theorem range (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ 1) :
    0 ≤ n.p*(a+b) ∧ (1-n.p)*(a+b) ≤ 1 ∧
      n.p*(a+b) ≤ mix n.p a b ∧ mix n.p a b ≤ (1-n.p)*(a+b) := by
  have k : 0 ≤ 1-2*n.p := by linarith [n.small]
  unfold mix
  exact ⟨mul_nonneg n.pos.le (add_nonneg ha hb),
    by linarith [mul_nonneg n.pos.le (add_nonneg ha hb)],
    by linarith [mul_nonneg k ha], by linarith [mul_nonneg k hb]⟩

theorem single_floor (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ 1) :
    side n.p (a+b) ≤ single n.p a b := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := range n ha hb hs
  exact div_le_div_of_nonneg_right (Converse.concentrate strictConcave_binEntropy.concaveOn
    h₁ h₂ h₃ h₄ (y := mix n.p b a) (by unfold mix; ring)) (by norm_num)

theorem single_strict (ha : 0 < a) (hb : 0 < b) (hs : a + b ≤ 1) :
    side n.p (a+b) < single n.p a b := by
  obtain ⟨h₁,h₂,_⟩ := range n ha.le hb.le hs
  have k : 0 < 1-2*n.p := by linarith [n.small]
  have l : n.p*(a+b) < mix n.p a b := by unfold mix; linarith [mul_pos k ha]
  have r : mix n.p a b < (1-n.p)*(a+b) := by unfold mix; linarith [mul_pos k hb]
  exact div_lt_div_of_pos_right (Converse.concentrate_lt h₁ h₂ l r
    (y := mix n.p b a) (by unfold mix; ring)) (by norm_num)

private theorem mix_floor (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ 1) :
    binEntropy (n.p*(a+b)) ≤ binEntropy (mix n.p a b) := by
  obtain ⟨pos,_,lo,hi⟩ := range n ha hb hs
  rcases le_total (mix n.p a b) (1/2) with h | h
  · exact binEntropy_strictMonoOn.monotoneOn ⟨pos,by linarith⟩ ⟨pos.trans lo,by linarith⟩ lo
  · rw [← binEntropy_one_sub (mix n.p a b)]
    exact binEntropy_strictMonoOn.monotoneOn ⟨pos,by linarith⟩
      ⟨by linarith,by linarith⟩ (by linarith)

theorem follow_gap (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : c + d ≤ 1) :
    (1-(a+b)) * (single n.p c d - side n.p (c+d)) ≤
      follow n.p a b c d - Priority.left n.p (a+b) (c+d) := by
  have i := mix_floor n hc hd ht
  have j := mix_floor n hd hc (by linarith)
  rw [add_comm d c] at j
  unfold follow single side Priority.left
  linarith only [mul_le_mul_of_nonneg_left i hb, mul_le_mul_of_nonneg_left j ha]

theorem follow_floor (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : c + d ≤ 1) :
    Priority.left n.p (a+b) (c+d) ≤ follow n.p a b c d :=
  sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (single_floor n hc hd ht))).trans
    (follow_gap n ha hb hc hd ht))

theorem follow_strict (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b < 1)
    (hc : 0 < c) (hd : 0 < d) (ht : c + d ≤ 1) :
    Priority.left n.p (a+b) (c+d) < follow n.p a b c d :=
  sub_pos.mp ((mul_pos (sub_pos.mpr hs) (sub_pos.mpr (single_strict n hc hd ht))).trans_le
    (follow_gap n ha hb hc.le hd.le ht))

theorem score_opposite (q r : ℝ) : score n.p 0 q r 0 = Priority.cost (1-n.p) q r := by
  have h : messageH n.p 0 q r 0 = entropy (1-n.p) q r := by
    have e : mass n.p (1-0) (1-q) r 0 = second (1-n.p) q r := by
      unfold mass mix second
      ring
    simp only [messageH,e,zero_add,entropy]
  have f : follow n.p 0 q r 0 = Priority.left (1-n.p) q r := by
    simp [follow,mix,Priority.left]
  have g : single n.p 0 q = side (1-n.p) q := by rw [single_pure,side,side,sub_sub_cancel,add_comm]
  rw [score,residual_eq,f,g,h,Priority.cost,joint,binEntropy_one_sub]

end Rati.Condensation.NoisyParity.Masks.Local
