/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBlockKernel
import Rati.Condensation.ReferenceEntropy

/-!
# A sharp entropy bound for a binary posterior
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

variable (n : Noise)

/-- A bit from the pair, using the same indexing convention as the
original mask experiment. -/
def read (i : Bool) (w : Bool × Bool) := if i then w.2 else w.1

@[simp] theorem read_pair : reports read = id := rfl

/-- Conditional law of the two source bits given a bit b in the
symmetric triple with all three crossover probabilities equal to p. -/
def raised (b : Bool) : Law (Bool × Bool) where
  p := {
    prob := spike n b
    nonneg := by
      intro a
      unfold spike
      split <;> linarith only [n.pos,n.small]
    sum_eq_one := by
      cases b <;> norm_num [spike,Fintype.sum_prod_type] <;> ring }
  pos a := by
    change 0 < spike n b a
    unfold spike
    split <;> linarith only [n.pos,n.small]

theorem raised_side (b i j : Bool) : (raised n b).mass (read i) j = side n b j := by
  cases b <;> cases i <;> cases j <;>
    norm_num [Law.mass,raised,read,spike,side,Fintype.sum_prod_type] <;> ring

theorem raised_entropy (b i : Bool) : (raised n b).H (read i) = binEntropy n.p := by
  rw [Law.H_binary,raised_side]
  cases b <;> simp [side,binEntropy_one_sub]

namespace Certificate

variable (c : Certificate)

/-- The diagonal and off-diagonal costs in the support inequality. -/
def penalty (w : Bool × Bool) :=
  log c.scale - log (if w.1 = w.2 then 1 else c.off)

variable {E : Type} [Fintype E] (μ : Law E) (x y : E → Bool)

private theorem tilted_loss :
    let q := fun w => kernel c (μ.mass x) (μ.mass y) w / c.scale
    μ.p.expect (fun a => -log (q (x a,y a))) =
      c.price * (μ.H x + μ.H y) + μ.p.expect (fun a => penalty c (x a,y a)) := by
  dsimp only
  rw [Law.H,Law.H,ProbDist.expect,ProbDist.expect,← Finset.sum_add_distrib,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have z : 0 < (if x a = y a then 1 else c.off) := by
    split
    exacts [one_pos,c.off_mem.1]
  have p := μ.mass_pos x a
  have q := μ.mass_pos y a
  have l := mul_pos z (rpow_pos_of_pos p c.price)
  have r := rpow_pos_of_pos q c.price
  simp only [penalty,kernel,log_div (mul_pos l r).ne' c.scale_pos.ne',log_mul l.ne' r.ne',
    log_mul z.ne' (rpow_pos_of_pos p c.price).ne',log_rpow p,log_rpow q]
  ring

/-- Exact entropy support inequality for any two binary observations.
Equality selects one of just two posterior laws. -/
theorem support (table : Bool → Law (Bool × Bool))
    (sides : ∀ b i j, (table b).mass (read i) j = side c.t b j)
    (fit : ∀ b w, kernel c (side c.t b) (side c.t b) w = c.scale * (table b).p w) :
    let z := fun a => (x a,y a)
    let bound := c.price * (μ.H x + μ.H y) + μ.p.expect (penalty c ∘ z)
    μ.H z ≤ bound ∧ (μ.H z = bound ↔ ∃ b, μ.Push (table b) z) := by
  let z := fun a => (x a,y a)
  let u := μ.mass x
  let v := μ.mass y
  let k := kernel c u v
  let q := fun w => k w / c.scale
  obtain ⟨bound,tight⟩ := kernel_bound c (μ.mass_nonneg x) (μ.mass_nonneg y)
    (μ.mass_sum x) (μ.mass_sum y)
  have total : (∑ w, q w) ≤ 1 := by
    rw [show (∑ w, q w) = (∑ w, k w) / c.scale from (Finset.sum_div _ _ _).symm]
    exact (div_le_one c.scale_pos).mpr bound
  have pos (a : E) : 0 < q (z a) := by
    have h : 0 < (if x a = y a then 1 else c.off) := by
      split
      exacts [one_pos,c.off_mem.1]
    exact div_pos (mul_pos (mul_pos h (rpow_pos_of_pos (μ.mass_pos x a) _))
      (rpow_pos_of_pos (μ.mass_pos y a) _)) c.scale_pos
  obtain ⟨le,eq⟩ := μ.reference_entropy z q (fun w =>
    div_nonneg (kernel_nonneg c (μ.mass_nonneg x) (μ.mass_nonneg y) w) c.scale_pos.le) pos total
  have e : μ.p.expect (fun a => -log (q (z a))) =
      c.price * (μ.H x + μ.H y) + μ.p.expect (penalty c ∘ z) := tilted_loss c μ x y
  refine ⟨le.trans_eq e,?_,?_⟩
  · intro h
    have m := eq.mp (h.trans e.symm)
    have one : (∑ w, k w) / c.scale = 1 := by
      rw [Finset.sum_div]
      change (∑ w, q w) = 1
      rw [← m,μ.mass_sum]
    obtain ⟨same,peak⟩ := tight ((div_eq_one_iff_eq c.scale_pos.ne').mp one)
    have mode : ∃ b, u = side c.t b := by
      have t := μ.mass_sum x
      rw [Fintype.sum_bool] at t
      rcases peak with l|r
      · exact ⟨false,funext fun i => by cases i <;> simp [u,side,l]; linarith only [t,l]⟩
      · exact ⟨true,funext fun i => by cases i <;> simp [u,side,r]; linarith only [t,r]⟩
    obtain ⟨b,hb⟩ := mode
    refine ⟨b,fun w => ?_⟩
    change μ.mass z w = (table b).p w
    rw [m]
    change kernel c u v w / c.scale = _
    rw [← show u = v from same,hb,fit,mul_div_cancel_left₀ _ c.scale_pos.ne']
  rintro ⟨b,push⟩
  have l : u = side c.t b := funext fun i => (push.mass (read false) i).trans (sides b _ i)
  have r : v = side c.t b := funext fun i => (push.mass (read true) i).trans (sides b _ i)
  refine (eq.mpr ?_).trans e
  funext w
  change μ.mass z w = kernel c u v w / c.scale
  rw [l,r,fit,mul_div_cancel_left₀ _ c.scale_pos.ne']
  exact push w


end Certificate

/-- The diagonal and off-diagonal costs in the support inequality. -/
def penalty (w : Bool × Bool) :=
  log (scale n) - log (if w.1 = w.2 then 1 else off n)

variable {E : Type} [Fintype E] (μ : Law E) (x y : E → Bool)

/-- Exact entropy support inequality for any two binary observations.
Equality selects one of just two full-support posterior laws. -/
theorem support :
    let z := fun a => (x a,y a)
    let bound := price n * (μ.H x + μ.H y) + μ.p.expect (penalty n ∘ z)
    μ.H z ≤ bound ∧ (μ.H z = bound ↔ ∃ b, μ.Push (raised n b) z) :=
  (pinnedKernel n).support μ x y (raised n) (raised_side n) (kernel_spike n)

end Rati.Condensation.NoisyParity.Words
