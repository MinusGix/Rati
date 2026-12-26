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

/-- The diagonal and off-diagonal costs in the support inequality. -/
def penalty (w : Bool × Bool) :=
  log (scale n) - log (if w.1 = w.2 then 1 else off n)

variable {E : Type} [Fintype E] (μ : Law E) (x y : E → Bool)

private theorem tilted_loss :
    let q := fun w => kernel n (μ.mass x) (μ.mass y) w / scale n
    μ.p.expect (fun a => -log (q (x a,y a))) =
      price n * (μ.H x + μ.H y) + μ.p.expect (fun a => penalty n (x a,y a)) := by
  dsimp only
  rw [Law.H,Law.H,ProbDist.expect,ProbDist.expect,← Finset.sum_add_distrib,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have z : 0 < (if x a = y a then 1 else off n) := by
    split
    exacts [one_pos,(off_mem n).1]
  have p := μ.mass_pos x a
  have q := μ.mass_pos y a
  have l := mul_pos z (rpow_pos_of_pos p (price n))
  have r := rpow_pos_of_pos q (price n)
  simp only [penalty,kernel,log_div (mul_pos l r).ne' (scale_pos n).ne',log_mul l.ne' r.ne',
    log_mul z.ne' (rpow_pos_of_pos p (price n)).ne',log_rpow p,log_rpow q]
  ring

/-- Exact entropy support inequality for any two binary observations.
Equality selects one of just two full-support posterior laws. -/
theorem support :
    let z := fun a => (x a,y a)
    let bound := price n * (μ.H x + μ.H y) + μ.p.expect (penalty n ∘ z)
    μ.H z ≤ bound ∧ (μ.H z = bound ↔ ∃ b, μ.Push (raised n b) z) := by
  let z := fun a => (x a,y a)
  let u := μ.mass x
  let v := μ.mass y
  let k := kernel n u v
  let q := fun w => k w / scale n
  obtain ⟨bound,tight⟩ := kernel_bound n (μ.mass_nonneg x) (μ.mass_nonneg y)
    (μ.mass_sum x) (μ.mass_sum y)
  have total : (∑ w, q w) ≤ 1 := by
    rw [show (∑ w, q w) = (∑ w, k w) / scale n from (Finset.sum_div _ _ _).symm]
    exact (div_le_one (scale_pos n)).mpr bound
  have pos (a : E) : 0 < q (z a) := by
    have h : 0 < (if x a = y a then 1 else off n) := by
      split
      exacts [one_pos,(off_mem n).1]
    exact div_pos (mul_pos (mul_pos h (rpow_pos_of_pos (μ.mass_pos x a) _))
      (rpow_pos_of_pos (μ.mass_pos y a) _)) (scale_pos n)
  obtain ⟨le,eq⟩ := μ.reference_entropy z q (fun w =>
    div_nonneg (kernel_nonneg n (μ.mass_nonneg x) (μ.mass_nonneg y) w) (scale_pos n).le) pos total
  have e : μ.p.expect (fun a => -log (q (z a))) =
      price n * (μ.H x + μ.H y) + μ.p.expect (penalty n ∘ z) := tilted_loss n μ x y
  refine ⟨le.trans_eq e,?_,?_⟩
  · intro h
    have m := eq.mp (h.trans e.symm)
    have one : (∑ w, k w) / scale n = 1 := by
      rw [Finset.sum_div]
      change (∑ w, q w) = 1
      rw [← m,μ.mass_sum]
    obtain ⟨same,peak⟩ := tight ((div_eq_one_iff_eq (scale_pos n).ne').mp one)
    have mode : ∃ b, u = side n b := by
      have t := μ.mass_sum x
      rw [Fintype.sum_bool] at t
      rcases peak with l|r
      · exact ⟨false,funext fun i => by cases i <;> simp [u,side,l]; linarith only [t,l]⟩
      · exact ⟨true,funext fun i => by cases i <;> simp [u,side,r]; linarith only [t,r]⟩
    obtain ⟨b,hb⟩ := mode
    refine ⟨b,fun w => ?_⟩
    change μ.mass z w = spike n b w
    rw [m]
    change kernel n u v w / scale n = _
    rw [← show u = v from same,hb,kernel_spike,mul_div_cancel_left₀ _ (scale_pos n).ne']
  rintro ⟨b,push⟩
  have l : u = side n b := funext fun i => (push.mass (read false) i).trans (raised_side n b _ i)
  have r : v = side n b := funext fun i => (push.mass (read true) i).trans (raised_side n b _ i)
  refine (eq.mpr ?_).trans e
  funext w
  change μ.mass z w = kernel n u v w / scale n
  rw [l,r,kernel_spike,mul_div_cancel_left₀ _ (scale_pos n).ne']
  exact push w

end Rati.Condensation.NoisyParity.Words
