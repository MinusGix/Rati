/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagTrial

/-!
# Affine upper bounds for the pin and lower bounds for the saving

Use one explicit priority rule throughout a noise interval. Both
biases move. The entropy chord pays for the joint term, while binary
tangents bound each reader's cost and the channel information.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

open Priority

/-- Upper bounds for the two binary entropies of each reader at one
end of a moving trial. -/
structure Sample where
  xa : ℝ
  xb : ℝ
  ya : ℝ
  yb : ℝ

def Sample.side (a : Sample) := (a.xa + a.xb) / 2
def Sample.follow (a : Sample) (x z : ℝ) := (a.ya + (1 - x) * a.yb + z) / 2

structure Pair (p q x u y v : ℝ) (A B : Sample) : Prop where
  trial : Trial p q x u y v
  xa : Major p q x u A.xa B.xa
  xb : Major (1 - p) (1 - q) x u A.xb B.xb
  ya : Major p q y v A.ya B.ya
  yb : Major (1 - p) (1 - q) y v A.yb B.yb

structure Sample.Valid (a : Sample) (p x y z r t w : ℝ) : Prop where
  side : a.side + w ≤ log 2 - line r p
  reply : a.follow x z + w ≤ log 2 - line r p
  info : a.side + a.follow x z + w ≤ Priority.entropy p x y
  score : log 2 - binEntropy p - w ≤ t

variable {s t p q x u y v z r a b l k : ℝ} {n : Noise} {A B : Sample}

private theorem mul_inside {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) :
    d * x ∈ Ioo (0 : ℝ) 1 :=
  ⟨mul_pos hd.1 hx.1,(mul_le_of_le_one_left hx.1.le hd.2.le).trans_lt (by linarith only [hx.2])⟩

theorem Pair.singleton (h : Pair p q x u y v A B) (m : Mix s t)
    (e : n.p = s * p + t * q)
    (extra : bump (1 - x) (1 - u) A.yb B.yb ≤ z) :
    side n.p (s*x + t*u) ≤ s * A.side + t * B.side ∧
    Priority.left n.p (s*x + t*u) (s*y + t*v) ≤ s * A.follow x z + t * B.follow u z := by
  have hp : n.p ∈ Ioo (0 : ℝ) 1 := ⟨n.pos,by linarith only [n.small]⟩
  have hn : 1 - n.p ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2,sub_lt_self _ hp.1⟩
  have hx := m.interior h.trial.first h.trial.next
  have hy := m.interior h.trial.reply h.trial.last
  have off := h.xa.bound m (by rw [← e]; exact mul_inside hp hx)
  have on := h.xb.bound m (by rw [m.complement,← e]; exact mul_inside hn hx)
  have l := h.ya.bound m (by rw [← e]; exact mul_inside hp hy)
  have b := h.yb.bound m (by rw [m.complement,← e]; exact mul_inside hn hy)
  simp only [m.complement,← e] at off on l b
  have right := m.upper (1-x) (1-u) A.yb B.yb
  rw [m.complement] at right
  have k := mul_le_mul_of_nonneg_left b (show 0 ≤ 1 - (s*x+t*u) by linarith only [hx.2])
  unfold side Sample.side Priority.left Sample.follow
  constructor
  · linarith only [off,on]
  linarith only [l,k,right,m.mono extra extra]

private theorem trial_bound {t : ℝ} (le : t ≤ Priority.cost n.p x y)
    (first : side n.p x + z ≤ information n)
    (second : Priority.left n.p x y + z ≤ information n)
    (joint : side n.p x + Priority.left n.p x y + z ≤ Priority.entropy n.p x y) :
    z ≤ information n - t := by
  have h : Priority.cost n.p x y ≤ information n - z := by
    rw [Priority.cost,max_le_iff,max_le_iff,Priority.joint,← information]
    exact ⟨⟨by linarith only [second],by linarith only [first]⟩,by linarith only [joint]⟩
  linarith only [le,h]

/-- The same interpolation works for restricted families when the interpolated
trial remains admissible. This includes requiring the two mark rates to agree. -/
theorem Pair.band_of_trial {score : Noise → ℝ} (h : Pair p q x u y v A B)
    (hr : r ∈ Ioo (0 : ℝ) 1) (extra : bump (1 - x) (1 - u) A.yb B.yb ≤ z)
    (first : A.Valid p x y z r l a) (last : B.Valid q u v z r k b)
    (le : ∀ (n : Noise) (s t : ℝ), Mix s t →
      score n ≤ Priority.cost n.p (s * x + t * u) (s * y + t * v)) :
    Band p q l k a b score := by
  intro n s t m e
  obtain ⟨single,follow⟩ := h.singleton m e extra
  have cap := line_upper
    (show n.p ∈ Ioo (0:ℝ) 1 from ⟨n.pos,by linarith only [n.small]⟩) hr
  rw [show line r n.p = s*line r p + t*line r q by rw [e,m.line_eq]] at cap
  have msg := h.trial.entropy m
  rw [← e] at msg
  have w : s*a+t*b ≤ information n - score n := by
    apply trial_bound (le n s t m)
    · rw [information]
      linarith only [single,cap,m.mono first.side last.side,m.same (log 2)]
    · rw [information]
      linarith only [follow,cap,m.mono first.reply last.reply,m.same (log 2)]
    linarith only [single,follow,msg,m.mono first.info last.info]
  have chord := strictConcave_binEntropy.concaveOn.2
    ⟨h.trial.noise,h.trial.ordered.trans h.trial.unit⟩
    ⟨h.trial.noise.trans h.trial.ordered,h.trial.unit⟩ m.fst m.snd m.sum
  simp only [smul_eq_mul,← e] at chord
  refine ⟨?_,w⟩
  unfold information at w
  linarith only [w,chord,m.mono first.score last.score,m.same (log 2)]

theorem Pair.band (h : Pair p q x u y v A B)
    (hr : r ∈ Ioo (0 : ℝ) 1) (extra : bump (1 - x) (1 - u) A.yb B.yb ≤ z)
    (first : A.Valid p x y z r l a) (last : B.Valid q u v z r k b) : Band p q l k a b := by
  refine h.band_of_trial hr extra first last ?_
  intro n s t m
  have hx := m.interior h.trial.first h.trial.next
  have hy := m.interior h.trial.reply h.trial.last
  exact (pinScore_minimum n).2 (Or.inr ⟨_,⟨hx.1.le,by linarith only [hx.2]⟩,
    _,⟨hy.1.le,by linarith only [hy.2]⟩,rfl⟩)

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
