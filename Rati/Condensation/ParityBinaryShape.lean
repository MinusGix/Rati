/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryBudget
import Rati.Condensation.ParityBinaryScope

/-!
# Possible marked lines of a binary mask
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (T : Channel n I J S)

variable {T} {x θ : ℝ}

/-- The only marked line has mass x. -/
structure Single (T : Channel n I J S) (x : ℝ) (i : I) : Prop where
  weight : T.x.marginal.p i = x
  only : ∀ k, 1 / 2 ≤ T.freq k ↔ k = i

/-- Each bit contributes x to the marked set. -/
def Double (T : Channel n I J S) (x : ℝ) :=
  ∀ f : Bool → ℝ, T.x.marginal.p.expect (fun i => T.mark (1/2) i * f (T.x.bit i)) =
    x * f false + x * f true

theorem Single.active {i : I} (h : T.Single x i) : 1 / 2 ≤ T.freq i :=
  (h.only i).mpr rfl

theorem Single.quiet {i : I} (h : T.Single x i) : T.line i T.z ≤ 1 / 2 := by
  have := h.active
  unfold freq at this
  linarith

theorem Single.sum {i : I} (h : T.Single x i) (f : I → ℝ) :
    T.x.marginal.p.expect (fun k => T.mark (1/2) k * f k) = x * f i := by
  classical
  simp only [ProbDist.expect,mark,h.only]
  rw [Finset.sum_eq_single i]
  · simp [h.weight]
  · intro k _ ne
    simp [ne]
  simp

theorem Single.width {i : I} (h : T.Single x i) : T.width (1 / 2) = x := by
  simpa [Channel.width] using h.sum (fun _ => 1)

theorem Double.width (h : T.Double x) : T.width (1 / 2) = 2 * x := by
  simpa [Channel.width,two_mul] using h (fun _ => 1)

theorem Double.flat (h : T.swap.Double x) : T.Flat (1 / 2) true := by
  intro _ i
  have b := h (fun a => 4 * cell n (T.x.bit i) a)
  rw [h.width]
  refine Eq.trans ?_ (b.trans ?_)
  · apply Finset.sum_congr rfl
    intro j _
    change T.y.marginal.p j * (4 * cell n (T.x.bit i) (T.y.bit j)) * T.swap.mark (1/2) j =
      T.y.marginal.p j * (T.swap.mark (1/2) j * (4 * cell n (T.x.bit i) (T.y.bit j)))
    ring
  cases T.x.bit i <;> norm_num [cell] <;> ring

theorem contains {i : I} (h : θ ≤ T.freq i) : T.x.marginal.p i ≤ T.width θ := by
  have k := Finset.single_le_sum (f := fun j => T.x.marginal.p j * T.mark θ j)
    (fun j _ => mul_nonneg (T.x.marginal.p.nonneg _) (T.mark_mem θ j).1)
    (Finset.mem_univ i)
  rw [mark,ite_eq_left h,mul_one] at k
  exact k

theorem exists_mark (pos : 0 < T.width θ) : ∃ i, θ ≤ T.freq i := by
  by_contra! h
  have e : T.mark θ = (fun _ => 0) := funext (fun i => ite_eq_right (not_le.mpr (h i)))
  simp [width,e] at pos

/-- A threshold that eliminates the wide and empty configurations. -/
structure Screened (n : Noise) (t θ : ℝ) : Prop where
  cut : θ ∈ Icc (1 / 2 : ℝ) 0.54
  high : θ ≤ 1 - n.p
  empty : ∀ x ∈ Icc (0:ℝ) 0, ∀ y ∈ Icc (0:ℝ) 0.5,
    Separated n.p θ t (information n) x y
  outer : ∀ x ∈ Icc (0.11:ℝ) 0.5, ∀ y ∈ Icc (0.11:ℝ) 0.5,
    Separated n.p θ t (information n) x y
  wide : ∀ x ∈ Icc (0.39:ℝ) 0.5, ∀ y ∈ Icc (0:ℝ) 0.11,
    Separated n.p θ t (information n) x y

variable {t : ℝ}

theorem Under.widths (w : T.Under t) (s : Screened n t θ) (cut : t ≤ 0.22) :
    T.width θ ∈ Ioo (0 : ℝ) 0.39 ∧ (T.width θ < 0.11 ∨ T.swap.width θ < 0.11) := by
  have a := w.width s.cut.1 cut
  have b := w.flip.width s.cut.1 cut
  rw [show (1:ℝ)/2 = 0.5 by norm_num] at a b
  have h : θ ∈ Icc n.p (1-n.p) := ⟨n.small.le.trans s.cut.1,s.high⟩
  have ne : 0 < T.width θ := by
    by_contra! le
    exact T.exclude h w (s.empty _ ⟨a.1,le⟩ _ b)
  have u : T.width θ < 0.11 ∨ T.swap.width θ < 0.11 := by
    by_contra! big
    exact T.exclude h w (s.outer _ ⟨big.1,a.2⟩ _ ⟨big.2,b.2⟩)
  refine ⟨⟨ne,?_⟩,u⟩
  by_contra! big
  exact T.exclude h w (s.wide _ ⟨big,a.2⟩ _ ⟨b.1,
    (u.resolve_left (by linarith only [big])).le⟩)

theorem Under.light {i : I} (w : T.Under t)
    (s : Screened n t θ) (cut : t ≤ 0.22)
    (active : 1 / 2 ≤ T.freq i) : T.x.marginal.p i < 0.39 := by
  rcases le_or_gt θ (T.freq i) with h|small
  · exact (contains h).trans_lt (w.widths s cut).1.2
  have b := binary_chord (sub_nonneg.mpr (T.freq_mem i).2)
    (by linarith only [active] : 1 - T.freq i ≤ 1 / 2)
  rw [binEntropy_one_sub] at b
  have floor : 0.6 ≤ entropy (T.line i) := by
    refine le_trans ?_ (show binEntropy (T.freq i) ≤ entropy (T.line i) from freq_le _ _)
    linarith only [b,small,s.cut.2,
      mul_le_mul_of_nonneg_right ln_two.1 (sub_nonneg.mpr (T.freq_mem i).2)]
  have le : T.x.marginal.p i * entropy (T.line i) ≤ T.cost :=
    Finset.single_le_sum (f := fun k => T.x.marginal.p k * entropy (T.line k)) (fun k _ =>
      mul_nonneg (T.x.marginal.p.nonneg _) ((binEntropy_nonneg (T.freq_mem k).1
        (T.freq_mem k).2).trans (freq_le _ _))) (Finset.mem_univ i)
  linarith only [le,w.left,cut,mul_le_mul_of_nonneg_left floor (T.x.marginal.p.nonneg i)]

variable {T' : Channel n (Bool × Bool) (Bool × Bool) S}

theorem axis_atom {μ : Law Bool} (h : T'.x = Axis.ofMask μ) (i : Bool × Bool) :
    T'.x.marginal.p i = μ.p i.2 / 2 := by
  rw [h]
  change (coin (1/2) (by norm_num) (by norm_num)).p i.1 * μ.p i.2 = _
  cases i.1 <;> norm_num [coin] <;> ring

theorem shape_of_light {μ : Law Bool} {a : Bool}
    (light : ∀ i, 1 / 2 ≤ T'.freq i → T'.x.marginal.p i < 0.39)
    (pos : 0 < T'.width (1 / 2))
    (axis : T'.x = Axis.ofMask μ) (small : μ.p a / 2 ≤ 0.11) :
    (∃ i, T'.Single (μ.p a / 2) i) ∨ T'.Double (μ.p a / 2) := by
  have little (i : Bool × Bool) (h : 1/2 ≤ T'.freq i) : i.2 = a := by
    have l := light i h
    rw [axis_atom axis] at l
    have b := μ.p.sum_eq_one
    rw [Fintype.sum_bool] at b
    cases e : i.2 <;> cases a <;> try rfl
    all_goals rw [e] at l; linarith
  obtain ⟨i,big⟩ := exists_mark pos
  by_cases only : ∀ j, 1/2 ≤ T'.freq j → j = i
  · exact Or.inl ⟨i,by rw [axis_atom axis,little _ big],
      fun j => ⟨only j,fun e => e.symm ▸ big⟩⟩
  push Not at only
  obtain ⟨j,l,ne⟩ := only
  have both (b : Bool) : 1/2 ≤ T'.freq (b,a) := by
    have e : i.1 ≠ j.1 := fun u => ne (Prod.ext u.symm ((little _ l).trans (little _ big).symm))
    have g : b = i.1 ∨ b = j.1 := by
      cases b <;> cases h : i.1 <;> cases k : j.1 <;> grind
    rcases g with r|r
    · rwa [show (b,a) = i from Prod.ext r (little _ big).symm]
    rwa [show (b,a) = j from Prod.ext r (little _ l).symm]
  right
  intro f
  rw [ProbDist.expect,Fintype.sum_prod_type]
  have term (b : Bool) : (∑ k, T'.x.marginal.p (b,k) *
      (T'.mark (1/2) (b,k) * f (T'.x.bit (b,k)))) = μ.p a / 2 * f b := by
    rw [Finset.sum_eq_single a]
    · rw [axis_atom axis,mark,ite_eq_left (both b),one_mul,axis]
      rfl
    · intro k _ nk
      rw [mark,ite_eq_right (fun h => nk (little _ h)),zero_mul,mul_zero]
    simp
  rw [Fintype.sum_bool,term,term,add_comm]

theorem Under.shape {μ : Law Bool} {a : Bool} (w : T'.Under t)
    (s : Screened n t θ) (cut : t ≤ 0.22)
    (axis : T'.x = Axis.ofMask μ) (small : μ.p a / 2 ≤ 0.11) :
    (∃ i, T'.Single (μ.p a / 2) i) ∨ T'.Double (μ.p a / 2) := by
  apply shape_of_light (fun _ => w.light s cut) _ axis small
  obtain ⟨i,hi⟩ := exists_mark (w.widths s cut).1.1
  exact (T'.x.marginal.pos i).trans_le
    (contains (by linarith only [hi,s.cut.1] : 1 / 2 ≤ T'.freq i))

theorem Under.shapes_at {μ : Law Bool} (w : T'.Under t)
    (s : Screened n t θ) (cut : t ≤ 0.22)
    (left : T'.x = Axis.ofMask μ) (right : T'.y = Axis.ofMask μ) :
    ∃ x ∈ Ioc (0 : ℝ) 0.11, (∃ b, μ.p b = 2 * x) ∧ ((∃ i, T'.Single x i) ∨ T'.Double x) ∧
      ((∃ j, T'.swap.Single x j) ∨ T'.swap.Double x) := by
  obtain ⟨a,ha⟩ := Finite.exists_min (fun i => μ.p i)
  have l : μ.p a / 2 ≤ 0.11 := by
    rcases (w.widths s cut).2 with u|v
    · obtain ⟨i,hi⟩ := exists_mark (w.widths s cut).1.1
      have e := contains hi
      rw [axis_atom left] at e
      linarith only [u,e,ha i.2]
    obtain ⟨j,hj⟩ := exists_mark (w.flip.widths s cut).1.1
    have e := contains hj
    rw [axis_atom (T' := T'.swap) right] at e
    linarith only [v,e,ha j.2]
  exact ⟨_,⟨half_pos (μ.pos a),l⟩,⟨a,by ring⟩,
    w.shape s cut left l,w.flip.shape s cut right l⟩

theorem Under.shapes {μ : Law Bool} (w : T'.Under n.target)
    (hn : n.p ∈ Icc (0.16010956 : ℝ) 0.16011) (cut : n.target ≤ 0.22)
    (left : T'.x = Axis.ofMask μ) (right : T'.y = Axis.ofMask μ) :
    ∃ x ∈ Ioc (0 : ℝ) 0.11, ((∃ i, T'.Single x i) ∨ T'.Double x) ∧
      ((∃ j, T'.swap.Single x j) ∨ T'.swap.Double x) := by
  have s : Screened n n.target 0.538 := ⟨by norm_num,by linarith only [hn.2],
    Scope.empty n hn,Scope.outer n hn,Scope.wide.flip n hn⟩
  obtain ⟨x,hx,_,l,r⟩ := w.shapes_at s cut left right
  exact ⟨x,hx,l,r⟩

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
