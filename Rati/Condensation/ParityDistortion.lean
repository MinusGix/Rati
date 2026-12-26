/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDistortionProduct
import Rati.Condensation.BlockDecision
import Rati.Condensation.BinaryPrediction

/-!
# The exact compression budget for mean bit prediction
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Distortion
open Real Set TwoReader Masks Rati.Learning

variable {E B : Type} [Fintype E] {μ : Law E} {z : E → Bool × Bool} {s : E → B}
    {t v : ℝ} (n : Noise)

/-- At and below the original crossover the optimizing auxiliary
attains the two entropy targets and the mean error target together. -/
theorem witness (ht : t ∈ Icc 0 n.p) : Witness n t (cost n.p t) := by
  have shared_case (hi : n.p < 2 * t * (1 - t)) : Witness n t (shared n.p t) := by
    have pos : 0 < t := by
      rcases ht.1.eq_or_lt with e|l
      · rw [← e] at hi
        linarith only [hi,n.pos]
      exact l
    let u : Interior := ⟨n,⟨t,pos,ht.2.trans_lt n.small⟩,hi⟩
    exact ⟨Triple,Bool,inferInstance,inferInstance,u.trial,source,label,fun b => (b,b),
      by decide,by decide,u.push,u.trial_cost ht.2,
      u.private_entropy,u.prediction⟩
  unfold cost
  split_ifs with a b
  · obtain rfl := ht.2.antisymm a
    rw [← shared_self]
    have pos : 0 < 1-2*n.p := by linarith only [n.small]
    exact shared_case (by linarith only [mul_pos n.pos pos])
  · exact product_witness n ht b
  exact shared_case (lt_of_not_ge b)

/-- A supporting line in the mean conditional entropy, valid
simultaneously for all finite extensions of the same source. -/
def Supports (t a : ℝ) : Prop :=
  ∀ {E B : Type} [Fintype E] {μ : Law E} {z : E → Bool × Bool}, μ.Push (square n) z →
    ∀ s : E → B, cost n.p t + a * (binEntropy t - privateTotal μ z s / 2) ≤
      meanHelp μ (fun i => read i ∘ z) s

theorem cost_shared (ht : t ≤ n.p) (hi : n.p < 2 * t * (1 - t)) :
    cost n.p t = shared n.p t := by
  unfold cost
  split
  next h =>
    obtain rfl := ht.antisymm h
    exact (shared_self n).symm
  exact ite_eq_right hi.not_ge

theorem cost_product (ht : t ≤ n.p) (lo : 2 * t * (1 - t) ≤ n.p) :
    cost n.p t = binEntropy n.p - binEntropy t := by
  have lt : t < n.p := ht.lt_of_ne (by
    rintro rfl
    linarith only [lo,mul_pos n.pos (show 0 < 1-2*n.p by linarith only [n.small])])
  rw [cost,ite_eq_right lt.not_ge,ite_eq_left lo]

/-- On the product branch the slope in entropy is −1. It stays
strictly negative up to and including the free prediction target p. -/
theorem support_at (ht : t ∈ Icc 0 n.p) : ∃ a ∈ Ioc (0 : ℝ) 1, Supports n t a := by
  rcases le_or_gt (2 * t * (1 - t)) n.p with lo|hi
  · refine ⟨1,⟨zero_lt_one,le_rfl⟩,?_⟩
    intro E B inst μ z push s
    rw [cost_product n ht.2 lo]
    linarith only [independent_floor push s]
  have pos : 0 < t := ht.1.lt_of_ne (by
    intro e
    rw [← e] at hi
    linarith only [hi,n.pos])
  let u : Interior := ⟨n,⟨t,pos,ht.2.trans_lt n.small⟩,hi⟩
  refine ⟨2*u.weight-1,⟨by linarith only [u.weight_mem.1],by linarith only [u.weight_mem.2]⟩,?_⟩
  intro E B inst μ z push s
  rw [cost_shared n ht.2 hi]
  convert u.supporting_line push s using 1
  change shared n.p t + _ = shared n.p t + (u.weight-1/2)*(2*binEntropy t-privateTotal μ z s)
  ring

/-- Converse using the sum of the conditional entropies. Neither
individual budget has to be fixed in advance. -/
theorem entropy_bound (push : μ.Push (square n) z) (ht : 0 ≤ t)
    (h : privateTotal μ z s ≤ 2 * binEntropy t) :
    cost n.p t ≤ tension μ (fun i => read i ∘ z) s := by
  rcases le_total n.p t with a|b
  · rw [cost,ite_eq_left a]
    exact (optimum_iff n push s).1
  obtain ⟨_,l,f⟩ := support_at n ⟨ht,b⟩
  refine le_trans ?_ (meanHelp_le _ _ _)
  exact (le_add_of_nonneg_right (mul_nonneg l.1.le
    (by linarith only [h] : 0 ≤ binEntropy t - privateTotal μ z s / 2))).trans (f push s)

private theorem error_nonneg (x : E → Bool) (q : E → B) (d : B → Bool) :
    0 ≤ μ.error x q d :=
  Finset.sum_nonneg (fun a _ => mul_nonneg (μ.p.nonneg a) (by dsimp; split <;> norm_num))

theorem mean_error (μ : Law E) (z : E → Bool × Bool) (s : E → B) (d : B → Bool × Bool) :
    μ.p.expect (fun a => loss (z a) (d (s a))) =
      (μ.error (read false ∘ z) s (Prod.fst ∘ d) +
        μ.error (read true ∘ z) s (Prod.snd ∘ d))/2 := by
  unfold Law.error ProbDist.expect
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : (z a).1 = (d (s a)).1 <;> by_cases e : (z a).2 = (d (s a)).2 <;>
    simp [loss,Law.miss,read,h,e] <;> ring

/-- Pooled binary Fano inequality. -/
theorem private_le_of_loss {d : B → Bool × Bool} (ht : t ≤ 1 / 2)
    (h : μ.p.expect (fun a => loss (z a) (d (s a))) ≤ t) :
    privateTotal μ z s ≤ 2 * binEntropy t := by
  let e := fun i => μ.error (read i ∘ z) s (read i ∘ d)
  have l (i) : 0 ≤ e i := error_nonneg _ _ _
  have r : (e false + e true)/2 ≤ t := (mean_error μ z s d).symm.trans_le h
  have p := strictConcave_binEntropy.concaveOn.2
    (show e false ∈ Icc (0:ℝ) 1 from ⟨l _,by linarith only [r,ht,l true]⟩)
    (show e true ∈ Icc (0:ℝ) 1 from ⟨l _,by linarith only [r,ht,l false]⟩)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at p
  rw [show 1/2*e false + 1/2*e true = (e false + e true)/2 by ring] at p
  have a := binEntropy_strictMonoOn.monotoneOn
    (show (e false + e true)/2 ∈ Icc (0:ℝ) (2⁻¹) from
      ⟨by linarith only [l true,l false],by linarith only [r,ht]⟩)
    (show t ∈ Icc (0:ℝ) (2⁻¹) from
      ⟨by linarith only [l true,l false,r],by linarith only [ht]⟩) r
  have g (i) : μ.given (read i ∘ z) s ≤ binEntropy (e i) := μ.binary_prediction _ _ _
  unfold privateTotal
  linarith only [p,a,g false,g true]

theorem prediction_bound (push : μ.Push (square n) z) {d : B → Bool × Bool} (ht : 0 ≤ t)
    (h : μ.p.expect (fun a => loss (z a) (d (s a))) ≤ t) :
    cost n.p t ≤ tension μ (fun i => read i ∘ z) s := by
  rcases le_total n.p t with a|b
  · rw [cost,ite_eq_left a]
    exact (optimum_iff n push s).1
  exact entropy_bound n push ht (private_le_of_loss (b.trans n.small.le) h)

/-- Allow any pair of guesses based on the entire common message.
The two private slots are reserved for the lossless readers. -/
def Predictable (v t : ℝ) : Prop :=
  ∃ e ≤ t, Playable (square n) read (fun _ : Unit => loss) v (fun _ => e)

theorem cost_iff (ht : 0 ≤ t) : Predictable n v t ↔ cost n.p t ≤ v := by
  constructor
  · rintro ⟨e,le,h⟩
    obtain ⟨F,_,ν,z,B,q,d,push,c,b⟩ := playable_iff.mp h
    exact (prediction_bound n push (s := q) (d := d) ht ((b ()).trans_le le)).trans c
  intro h
  let a := min t n.p
  have mem : a ∈ Icc 0 n.p := ⟨le_min ht n.pos.le,min_le_right _ _⟩
  have eq : cost n.p a = cost n.p t := by
    rcases le_total t n.p with le|le
    · rw [show a = t from min_eq_left le]
    simp [a,cost,le]
  obtain ⟨F,B,_,_,ν,z,q,d,_,_,push,c,_,e⟩ := witness n mem
  exact ⟨a,min_le_left _ _,playable_iff.mpr
    ⟨F,inferInstance,ν,z,B,q,d,push,c.trans_le (eq.trans_le h),fun _ => e⟩⟩

end Rati.Condensation.NoisyParity.Words.Distortion
