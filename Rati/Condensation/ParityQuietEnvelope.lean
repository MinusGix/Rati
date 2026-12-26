/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEntropy
import Rati.Condensation.ParityRareEvent

/-!
# A lower envelope for the unflagged rows

The cost of silence plus a nonnegative multiple of binary entropy
is concave. After subtracting a linear price, an unflagged row need
only pay for the marked columns on which it actually speaks. Compare
their contribution to that of a row made entirely of one bit.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

/-- Payment for a row with exceptional probability d and entropy price r. -/
def payment (r d : ℝ) := negMulLog (1 - d) + r * binEntropy d

/-- Subtract the uniform per-announcement price L. -/
def residual (r L d : ℝ) := payment r d - L * d

variable {r L θ d u v z q : ℝ}

theorem payment_concave (hr : 0 ≤ r) : ConcaveOn ℝ (Icc (0 : ℝ) 1) (payment r) :=
  Converse.F_concave.add (strictConcave_binEntropy.concaveOn.smul hr)

theorem residual_concave (hr : 0 ≤ r) (L : ℝ) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (residual r L) := by
  refine (payment_concave hr).sub (g := fun t => L * t) ⟨convex_Icc _ _,?_⟩
  intro a _ b _ x y _ _ _
  simp only [smul_eq_mul]
  apply le_of_eq
  ring

@[simp] theorem residual_zero (r L : ℝ) : residual r L 0 = 0 := by
  simp [residual,payment]

/-- Concavity between two known lower bounds. -/
theorem between {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f)
    (hu : 0 ≤ u) (hv : v ≤ 1) (hd : d ∈ Icc u v) (a : q ≤ f u) (b : q ≤ f v) :
    q ≤ f d := by
  have le := hd.1.trans hd.2
  have sub := (hf.convex_ge q).segment_subset (x := u) (y := v)
    ⟨⟨hu,le.trans hv⟩,a⟩ ⟨⟨hu.trans le,hv⟩,b⟩
  rw [segment_eq_Icc le] at sub
  exact (sub hd).2

/-- Every d in the unflagged interval above z can pay q.
The witness also makes this condition convex in the pair (z,q). -/
def Quiet (r L θ z q : ℝ) : Prop :=
  q ≤ residual r L θ ∧ ∃ w ∈ Icc (0 : ℝ) θ, w ≤ z ∧ q ≤ residual r L w

theorem Quiet.at (h : Quiet r L θ z q) (hr : 0 ≤ r) (t : θ ≤ 1)
    (hd : d ∈ Icc z θ) : q ≤ residual r L d := by
  obtain ⟨top,w,hw,le,a⟩ := h
  exact between (residual_concave hr L) hw.1 t ⟨le.trans hd.1,hd.2⟩ a top

theorem Quiet.of_min (t : 0 ≤ θ) (hz : 0 ≤ z) (a : q ≤ residual r L θ)
    (b : q ≤ residual r L (min z θ)) : Quiet r L θ z q :=
  ⟨a,min z θ,⟨le_min hz t,min_le_right _ _⟩,min_le_left _ _,b⟩

theorem Quiet.zero (t : 0 ≤ θ) (h : 0 ≤ residual r L θ) : Quiet r L θ 0 0 :=
  ⟨h,0,⟨le_rfl,t⟩,le_rfl,by simp⟩

theorem Quiet.average {A : Type} [Fintype A] {f g : A → ℝ}
    (hr : 0 ≤ r) (t : θ ≤ 1) (μ : ProbDist A ℝ)
    (h : ∀ a, Quiet r L θ (f a) (g a)) :
    Quiet r L θ (μ.expect f) (μ.expect g) := by
  choose w hw le cost using fun a => (h a).2
  have top := μ.expect_mono (g := fun _ => residual r L θ) (fun a => (h a).1)
  rw [ProbDist.expect_const] at top
  refine ⟨top,μ.expect w,⟨mean_nonneg _ (fun a => (hw a).1),?_⟩,μ.expect_mono le,?_⟩
  · simpa only [ProbDist.expect_const] using
      μ.expect_mono (g := fun _ => θ) (fun a => (hw a).2)
  apply (μ.expect_mono cost).trans
  exact (residual_concave hr L).le_map_sum (fun a _ => μ.nonneg a) μ.sum_eq_one
    (fun a _ => ⟨(hw a).1,(hw a).2.trans t⟩)

/-- Average the prices only over the marked columns, with their
original marginal weights. This also covers an empty flag. -/
theorem quiet_sum {A : Type} [Fintype A] (μ : Law A) (C g v : A → ℝ)
    (c : ∀ a, C a ∈ Icc (0 : ℝ) 1) (pos : ∀ a, 0 ≤ g a) (hr : 0 ≤ r)
    (t : θ ∈ Icc (0 : ℝ) 1) (base : 0 ≤ residual r L θ)
    (hd : μ.p.expect g ≤ θ)
    (pay : ∀ a, Quiet r L θ (μ.p.expect C * g a) (μ.p.expect C * v a)) :
    μ.p.expect (fun a => C a * v a) ≤ residual r L (μ.p.expect g) := by
  have nn := mean_nonneg μ.p pos
  have bound : μ.p.expect (fun a => C a * g a) ≤ μ.p.expect g :=
    μ.p.expect_mono fun a => mul_le_of_le_one_left (pos a) (c a).2
  rcases (mean_nonneg μ.p (fun a => (c a).1)).eq_or_lt with zero|lt
  · have vanish (a) : C a = 0 := by
      have le := Finset.single_le_sum (f := fun i => μ.p i * C i)
        (fun i _ => mul_nonneg (μ.p.nonneg i) (c i).1) (Finset.mem_univ a)
      exact le_antisymm (nonpos_of_mul_nonpos_right (le.trans zero.ge) (μ.pos a)) (c a).1
    simpa only [vanish,zero_mul,ProbDist.expect_const] using
      (show μ.p.expect (fun _ => (0 : ℝ)) ≤ residual r L (μ.p.expect g) by
        rw [ProbDist.expect_const]
        exact (Quiet.zero t.1 base).at hr t.2 ⟨nn,hd⟩)
  let ν : ProbDist A ℝ := {
    prob := fun a => μ.p a * C a / μ.p.expect C
    nonneg := fun a => div_nonneg (mul_nonneg (μ.p.nonneg a) (c a).1) lt.le
    sum_eq_one := by rw [← Finset.sum_div]; exact div_self lt.ne' }
  have rearrange (f : A → ℝ) :
      ν.expect (fun a => μ.p.expect C * f a) = μ.p.expect (fun a => C a * f a) := by
    apply Finset.sum_congr rfl
    intro a _
    change μ.p a * C a / μ.p.expect C * (μ.p.expect C * f a) = _
    rw [← mul_assoc,div_mul_cancel₀ _ lt.ne',mul_assoc]
  have h := Quiet.average (r := r) (L := L) (θ := θ)
    (f := fun a => μ.p.expect C * g a) (g := fun a => μ.p.expect C * v a) hr t.2 ν pay
  rw [rearrange,rearrange] at h
  exact h.at hr t.2 ⟨bound,hd⟩

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
