/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryCompare

/-!
# Optimality for stochastic tables on the first interval above the crossing
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

open Priority.Diagonal

namespace Anchor

/-- A secant of binary entropy through the origin majorizes the
curve to the right of its second endpoint. -/
private theorem secant {a z k : ℝ} (ha : 0 < a) (le : a ≤ z) (hi : z ≤ 1)
    (b : binEntropy a ≤ k * a) : binEntropy z ≤ k * z := by
  have hz := ha.trans_le le
  have mem : a ∈ segment ℝ z 0 := by
    rw [segment_symm,segment_eq_Icc hz.le]
    exact ⟨ha.le,le⟩
  obtain ⟨u,v,hu,hv,total,e⟩ := mem
  have h := strictConcave_binEntropy.concaveOn.2 (show z ∈ Icc (0:ℝ) 1 from ⟨hz.le,hi⟩)
    (left_mem_Icc.mpr zero_le_one) hu hv total
  rw [e] at h
  simp only [smul_eq_mul,mul_zero,add_zero,binEntropy_zero] at e h
  have pos : 0 < u := pos_of_mul_pos_left (e.symm ▸ ha : 0 < u * z) hz.le
  apply le_of_mul_le_mul_left _ pos
  exact (h.trans b).trans_eq (by rw [← e]; ring)

variable {n : Noise}

private theorem low_loss {x : ℝ} (c : Center n x) :
    0.2 * binEntropy (2 * (1-n.p) * x) ≤ 0.8 * (2 * (1-n.p) * x) := by
  have t := entropy_range (p := 0.1) (l := 0) (u := 0.4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have a : 0.1 ≤ 2 * (1-n.p) * x :=
    (by norm_num : (0.1:ℝ) ≤ 1.679 * 0.06).trans
      (mul_le_mul c.span.range.2.1 c.size.1 (by norm_num) (by linarith only [c.on.1]))
  have g := secant (k := 4) (by norm_num) a (by linarith only [(c.unit c.on).2])
    (by norm_num at t ⊢; linarith only [t.2])
  linarith only [g]

private theorem high_loss {x : ℝ} (band : Band n) (c : Center n x) (b : bias n ≤ 2 * x) :
    0.25 * binEntropy (2 * (1-n.p) * x) ≤ 0.8 * (2 * (1-n.p) * x) := by
  have t := entropy_range (p := 0.105) (l := 0) (u := 0.336)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e := band.floor
  have a : 0.105 ≤ 2 * (1-n.p) * x :=
    (by norm_num : (0.105:ℝ) ≤ 1.679 * 0.063).trans
      (mul_le_mul c.span.range.2.1 (by linarith only [e,b]) (by norm_num)
        (by linarith only [c.on.1]))
  have g := secant (k := 3.2) (by norm_num) a (by linarith only [(c.unit c.on).2])
    (by norm_num at t ⊢; linarith only [t.2])
  linarith only [g]

end Anchor

variable {n : Noise} {S : Type} [Fintype S]
    {T : Channel n (Bool × Bool) (Bool × Bool) S} {μ : Law Bool}

/-- A near-optimal record forces a nearby mask probability. Retaining
the weighted comparison also identifies both tight constraints at equality. -/
theorem Channel.necessary (band : Anchor.Band n)
    (left : T.x = Axis.ofMask μ) (right : T.y = Axis.ofMask μ) (w : T.Under n.target) :
    ∃ b, ∃ δ ∈ Icc (0.2 : ℝ) 0.25, (1 + δ) * (value n + |μ.p b - bias n| / 64) ≤
        T.joint + δ * max T.cost T.swap.cost := by
  have h := band.span
  obtain ⟨x,hx,l,r⟩ := w.shapes band.range
    (h.budget.trans (by norm_num [Bound.gate])) left right
  obtain ⟨i,j,a,b⟩ := w.singles h hx l r
  have p := w.pair h hx a b
  have c : Anchor.Center n x := ⟨h,(p.above w h).le,(p.below w h).le⟩
  refine ⟨i.2,?_⟩
  rw [show μ.p i.2 = 2 * x by linarith only [a.weight,axis_atom left i]]
  rcases le_total (2 * x) (bias n) with low|high
  · exact ⟨0.2,by norm_num,((Anchor.lower band).bound band (by norm_num) (by norm_num)
      (Or.inl ⟨by linarith only [c.size.1],low⟩)).trans
        (p.comparison w c (by norm_num) (Anchor.low_loss c))⟩
  exact ⟨0.25,by norm_num,((Anchor.upper band).bound band (by norm_num) (by norm_num)
      (Or.inr ⟨high,by linarith only [c.size.2]⟩)).trans
        (p.comparison w c (by norm_num) (Anchor.high_loss band c high))⟩

theorem Channel.stability (band : Anchor.Band n)
    (left : T.x = Axis.ofMask μ) (right : T.y = Axis.ofMask μ) (w : T.Under n.target) :
    ∃ b, value n + |μ.p b - bias n| / 64 ≤ max (max T.cost T.swap.cost) T.joint := by
  obtain ⟨b,δ,hδ,f⟩ := necessary band left right w
  have pos : 0 < δ := by linarith only [hδ.1]
  refine ⟨b,le_of_mul_le_mul_left (f.trans ?_) (by positivity : 0 < 1 + δ)⟩
  rw [add_mul,one_mul]
  exact add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_left (le_max_left _ _) pos.le)

/-- The joint cost and one singleton exhaust the budget at a tie. -/
theorem Channel.rigidity (band : Anchor.Band n)
    (left : T.x = Axis.ofMask μ) (right : T.y = Axis.ofMask μ)
    (u : T.Under (value n)) :
    (∃ b, μ.p b = bias n) ∧ T.joint = value n ∧ max T.cost T.swap.cost = value n := by
  have cap := le_target n
  have w : T.Under n.target :=
    ⟨u.rare,u.left.trans cap,u.right.trans cap,u.joint.trans cap⟩
  obtain ⟨b,δ,hδ,f⟩ := necessary band left right w
  have pos : 0 < δ := by linarith only [hδ.1]
  have m := max_le u.left u.right
  have e := mul_le_mul_of_nonneg_left m pos.le
  have y := mul_nonneg (show 0 ≤ 1 + δ by positivity) (abs_nonneg (μ.p b - bias n))
  refine ⟨⟨b,?_⟩,le_antisymm u.joint ?_,le_antisymm m ?_⟩
  · apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    exact le_antisymm (le_of_mul_le_mul_left (by linarith only [f,e,u.joint])
      (by positivity : 0 < 1 + δ)) (abs_nonneg _)
  · linarith only [f,y,e]
  exact le_of_mul_le_mul_left (by linarith only [f,y,u.joint]) pos

theorem Channel.no_improvement (band : Anchor.Band n)
    (left : T.x = Axis.ofMask μ) (right : T.y = Axis.ofMask μ)
    (rare : T.mass ≤ 0.31) : value n ≤ max (max T.cost T.swap.cost) T.joint := by
  by_contra! cheap
  rw [max_lt_iff,max_lt_iff] at cheap
  exact cheap.2.ne (rigidity band left right ⟨rare,cheap.1.1.le,cheap.1.2.le,cheap.2.le⟩).2.1

end Rati.Condensation.NoisyParity.Masks.Binary
