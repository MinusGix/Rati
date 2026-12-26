/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDistortionBound
import Rati.Condensation.BlockMasks

/-!
# Independent errors below the transition in prediction cost
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Distortion
open Real Set TwoReader Masks Rati.Learning

/-- The auxiliary and the two decisions on it, with the entropies
needed to compare logarithmic loss with binary mistakes. -/
def Witness (n : Noise) (t v : ℝ) : Prop :=
  ∃ (E B : Type) (_ : Fintype E) (_ : Fintype B) (μ : Law E) (z : E → Bool × Bool)
      (q : E → B) (d : B → Bool × Bool),
    Fintype.card E ≤ 16 ∧ Fintype.card B ≤ 4 ∧
    μ.Push (square n) z ∧ tension μ (fun i => read i ∘ z) q = v ∧
    (∀ i, μ.given (read i ∘ z) q = binEntropy t) ∧
    μ.p.expect (fun a => loss (z a) (d (q a))) = t

/-- Realize a finite simplex point on its positive support. This
allows vanishing crossover and deterministic error bits. -/
private theorem realize {A : Type} [Fintype A] (w : A → ℝ)
    (pos : ∀ a, 0 ≤ w a) (sum : ∑ a, w a = 1) :
    ∃ (E : Type) (_ : Fintype E) (μ : Law E) (e : E → A),
      Fintype.card E ≤ Fintype.card A ∧ μ.mass e = w := by
  have h : w ∈ Seed.weights A := by
    refine ⟨⟨pos,fun a => ?_⟩,mem_iInter.mpr (fun i => ?_)⟩
    · change w a ≤ 1
      rw [← sum]
      exact Finset.single_le_sum (fun a _ => pos a) (Finset.mem_univ a)
    cases i
    change Weighted.mass w (fun _ => ()) () = 1
    simpa [Weighted.mass] using sum
  obtain ⟨E,_,μ,e,m⟩ := Seed.support h
  exact ⟨E,inferInstance,μ,e,Fintype.card_le_of_injective e e.injective,m⟩

/-- Two guesses disagree with probability r. -/
def prior (r : ℝ) (a : Bool × Bool) := (if a.1 = a.2 then 1-r else r) / 2

/-- Each bit, independently, flips away from its guess with probability t. -/
def blur (t : ℝ) (b z : Bool) := if b = z then 1-t else t

theorem prior_law {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ (K : Type) (_ : Fintype K) (w : Law K) (b : K → Bool × Bool),
      Fintype.card K ≤ 4 ∧ w.mass b = prior r := by
  rw [show 4 = Fintype.card (Bool × Bool) by decide]
  apply realize
  · rintro ⟨i,j⟩
    unfold prior
    split <;> linarith only [hr.1,hr.2]
  norm_num [prior,Fintype.sum_prod_type]
  ring

theorem blur_law {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    ∃ (E : Type) (_ : Fintype E) (μ : Law E) (a : Bool → E → Bool),
      Fintype.card E ≤ 2 ∧ ∀ b, μ.mass (a b) = blur t b := by
  obtain ⟨E,_,μ,e,card,he⟩ := realize (fun b : Bool => if b then t else 1-t)
    (by intro b; split <;> linarith only [h.1,h.2]) (by simp)
  refine ⟨E,inferInstance,μ,fun b v => xor b (e v),by simpa using card,fun b => ?_⟩
  funext j
  have m : μ.mass (fun v => xor b (e v)) j = μ.mass e (xor b j) := by
    apply Finset.sum_congr rfl
    intro v _
    cases b <;> cases j <;> cases f : e v <;> simp [f]
  rw [m,he]
  cases b <;> cases j <;> simp [blur]

variable {E K : Type} [Fintype E] [Fintype K] {μ : Law E} {w : Law K}
    {a : Bool → E → Bool} {b : K → Bool × Bool} {n : Noise} {r t : ℝ}

def channel (a : Bool → E → Bool) (b : K → Bool × Bool)
    (z : Σ _ : K, E × E) :=
  Prod.map (a (b z.1).1) (a (b z.1).2) z.2

theorem channel_push (hw : w.mass b = prior r) (ha : ∀ i, μ.mass (a i) = blur t i)
    (mix : 2 * t * (1 - t) + (1 - 2 * t) ^ 2 * r = n.p) :
    (w.compound (fun _ => μ.prod μ)).Push (square n) (channel a b) := by
  rintro ⟨i,j⟩
  rw [Law.compound_mass]
  let f := fun c : Bool × Bool => blur t c.1 i * blur t c.2 j
  have eq (k) : (μ.prod μ).mass (fun v => channel a b ⟨k,v⟩) (i,j) = f (b k) := by
    change (μ.prod μ).mass (Prod.map (a (b k).1) (a (b k).2)) (i,j) = _
    rw [Law.prod_mass,ha,ha]
  simp_rw [eq]
  rw [ProbDist.expect,← w.group_on b Finset.univ (fun _ => Finset.mem_univ _) f,hw]
  cases i <;> cases j <;>
    norm_num [square,cell,prior,f,blur,Fintype.sum_prod_type] <;> linarith only [mix]

theorem channel_loss (ha : ∀ i, μ.mass (a i) = blur t i) (b : K → Bool × Bool) (w : Law K) :
    (w.compound (fun _ => μ.prod μ)).p.expect
      (fun v => loss (channel a b v) (b v.1)) = t := by
  rw [Law.compound_expect]
  refine Eq.trans ?_ (w.p.expect_const t)
  apply ProbDist.expect_congr
  intro k
  let g := Prod.map (a (b k).1) (a (b k).2)
  change (μ.prod μ).p.expect (fun v => loss (g v) (b k)) = t
  rw [ProbDist.expect,← (μ.prod μ).group_on g Finset.univ
    (fun _ => Finset.mem_univ _) (fun v => loss v (b k))]
  unfold g
  simp_rw [Law.prod_mass,ha]
  rcases h : b k with ⟨i,j⟩
  cases i <;> cases j <;>
    norm_num [loss,Law.miss,blur,Fintype.sum_prod_type] <;> ring

theorem blurred (ha : ∀ i, μ.mass (a i) = blur t i) (b : Bool) :
    μ.H (a b) = binEntropy t := by
  rw [Law.H_binary,ha]
  cases b <;> simp [blur,binEntropy_one_sub]

theorem channel_private (ha : ∀ i, μ.mass (a i) = blur t i) (b : K → Bool × Bool) (w : Law K)
    (i : Bool) : (w.compound (fun _ => μ.prod μ)).given (read i ∘ channel a b) Sigma.fst =
      binEntropy t := by
  rw [Law.compound_given]
  refine Eq.trans ?_ (w.p.expect_const _)
  apply ProbDist.expect_congr
  intro k
  cases i
  · exact ((μ.prod_fst μ).H (a (b k).1)).trans (blurred ha _)
  exact ((μ.prod_snd μ).H (a (b k).2)).trans (blurred ha _)

theorem channel_joint (ha : ∀ i, μ.mass (a i) = blur t i) (b : K → Bool × Bool) (w : Law K) :
    (w.compound (fun _ => μ.prod μ)).given (channel a b) Sigma.fst = 2 * binEntropy t := by
  rw [Law.compound_given]
  refine Eq.trans ?_ (w.p.expect_const _)
  apply ProbDist.expect_congr
  intro k
  change (μ.prod μ).H (Prod.map (a (b k).1) (a (b k).2)) = 2 * binEntropy t
  rw [Law.prod_H,blurred ha,blurred ha,two_mul]

/-- Draw a pair of guesses with crossover r, then pass each through
independent noise at rate t. Both endpoints, r = 0 and t = 0, are
included by using the actual positive support of each law. -/
theorem product_witness (n : Noise) (ht : t ∈ Icc 0 n.p) (low : 2 * t * (1 - t) ≤ n.p) :
    Witness n t (binEntropy n.p - binEntropy t) := by
  let r := (n.p-2*t*(1-t))/(1-2*t)^2
  have pos := sq_pos_of_pos (show 0 < 1-2*t by linarith only [ht.2,n.small])
  have good : r ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr low) pos.le,(div_le_iff₀ pos).mpr ?_⟩
    nlinarith only [n.small,sq_nonneg (1-2*t)]
  have mix : 2*t*(1-t) + (1-2*t)^2*r = n.p := by
    rw [show (1-2*t)^2*r = n.p-2*t*(1-t) from mul_div_cancel₀ _ pos.ne']
    ring
  obtain ⟨K,_,w,b,ck,hw⟩ := prior_law good
  obtain ⟨E,_,μ,a,ce,ha⟩ := blur_law (t := t) ⟨ht.1,by linarith only [ht.2,n.small]⟩
  have p := channel_push hw ha mix
  have ok := channel_private ha b w
  have le := binEntropy_strictMonoOn.monotoneOn
    (show t ∈ Icc (0:ℝ) (2⁻¹) from ⟨ht.1,by linarith only [ht.2,n.small]⟩)
    (show n.p ∈ Icc (0:ℝ) (2⁻¹) from ⟨n.pos.le,by linarith only [n.small]⟩) ht.2
  have card : Fintype.card (Σ _ : K, E × E) ≤ 16 := by
    rw [Fintype.card_sigma,Fintype.card_prod,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    exact Nat.mul_le_mul ck (Nat.mul_le_mul ce ce)
  refine ⟨_,_,_,_,_,_,_,b,card,ck,p,?_,ok,channel_loss ha b w⟩
  rw [tension,help_square p,help_square p,residualInfo,
    show reports (fun i => read i ∘ channel a b) = channel a b from rfl,ok,ok,
    channel_joint ha,max_self,max_eq_left (by linarith only [le])]
  ring

end Rati.Condensation.NoisyParity.Words.Distortion
