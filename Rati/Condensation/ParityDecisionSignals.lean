/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWordDecision

/-!
# Equal limiting bit errors and an invisible noise bit
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

variable (n : Noise)

/-- The same prediction is assessed once against each source bit. -/
def guesses (i : Bool) (z : Bool × Bool) (b : Bool) := Law.miss (read i z) b

theorem same_guess {t : Bool → ℝ}
    (ok : Feasible (square n) read guesses (binaryRate n.p) t) :
    t false = t true := by
  obtain ⟨K,_,w,b,a,_,h⟩ := (feasible_via_bit n _ _).mp ok
  rw [← h false,← h true]
  apply ProbDist.expect_congr
  intro k
  cases hb : b k <;> cases ha : a k <;>
    norm_num [raised,guesses,read,Law.miss,spike,ProbDist.expect,Fintype.sum_prod_type] <;> ring

/-- At any near-optimal cost every shared-message prediction rule
has similar error on the two readers. The cost slack is uniform over
all rules and lengths. -/
theorem similar_errors {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : ℕ}, 0 < k →
      ∀ {E B : Type} [Fintype E] {μ : Law E} {z : E → Fin k → Bool × Bool} {s : E → B},
      μ.Push ((square n).iid k) z →
      tension μ (fun i => words k read i ∘ z) s ≤ k * (binaryRate n.p + δ) →
      ∀ d : B → Fin k → Bool,
      |μ.mistakes (words k read false ∘ z) s d / k -
        μ.mistakes (words k read true ∘ z) s d / k| < ε := by
  have op : IsOpen {t : Bool → ℝ | |t false - t true| < ε} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨δ,hδ,c⟩ := feasible_open (μ := square n) (x := read) (loss := guesses)
    (v := binaryRate n.p) op (fun t ok => by
      change |t false - t true| < ε
      rwa [same_guess n ok,sub_self,abs_zero])
  refine ⟨δ,hδ,?_⟩
  intro k hk E B inst μ z s push h d
  let t := fun i => μ.mistakes (words k read i ∘ z) s d / k
  have a : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk : (0 : ℝ) < k).ne'
  exact c t (feasible_of_word hk push d h
    (fun i => (mul_div_cancel₀ (μ.mistakes (words k read i ∘ z) s d) a).symm))

/-- The target is now the noise bit, rather than either observation. -/
def noiseLoss (z : Bool × Bool) (guess : Bool) := Law.miss (xor z.1 z.2) guess

theorem noise_conditional (b guess : Bool) :
    (raised n b).p.expect (fun z => noiseLoss z guess) = if guess then 1-n.p else n.p := by
  cases b <;> cases guess <;>
    norm_num [raised,noiseLoss,spike,Law.miss,ProbDist.expect,Fintype.sum_prod_type] <;> ring

theorem noise_bayes : Bayes n noiseLoss (fun _ => false) := by
  intro b a
  rw [noise_conditional,noise_conditional]
  cases a <;> simp; linarith only [n.small]

theorem noise_bitLoss : bitLoss n noiseLoss (fun _ => false) = n.p := by
  rw [bitLoss,triple,Law.compound_expect]
  simp [source,noise_conditional]

/-- Even the best shared record at the limiting compression budget
does no better than always predicting agreement. -/
theorem noise_error :
    IsLeast {t | Playable (square n) read (fun _ : Unit => noiseLoss) (binaryRate n.p)
      (fun _ => t)} n.p := by
  have h := (noise_bayes n).minimum
  rw [noise_bitLoss] at h
  exact h

open Filter Topology

/-- Separate asymptotic Bayes error targets. The decision rules may
differ, and each can use all of the shared message at every position. -/
def LimitErrors (t : Bool → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ (E B : Type) (_ : Fintype E) (μ : Law E) (z : E → Fin k → Bool × Bool) (s : E → B),
      μ.Push ((square n).iid k) z ∧
      objective μ (fun i => words k read i ∘ z) s ≤ k * (binaryRate n.p + ε) ∧
      ∀ i, (∀ d : B → Fin k → Bool,
        k * (t i - ε) ≤ μ.mistakes (words k read i ∘ z) s d) ∧
        ∃ d : B → Fin k → Bool, μ.mistakes (words k read i ∘ z) s d ≤ k * (t i + ε)

theorem LimitErrors.equal {n : Noise} {t : Bool → ℝ} (h : LimitErrors n t) :
    t false = t true := by
  have band (ε : ℝ) (he : 0 < ε) : |t false - t true| ≤ 3 * ε := by
    obtain ⟨δ,hδ,u⟩ := similar_errors n he
    let a := min δ ε
    have ha : a ≤ ε := min_le_right _ _
    obtain ⟨k,hk,E,B,_,μ,z,s,push,c,r⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (h a (lt_min hδ he))).exists
    have kpos := (Nat.cast_pos.mpr hk : (0 : ℝ) < k)
    have le := (tension_le _ _ _).trans (c.trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (min_le_left δ ε) (binaryRate n.p)) kpos.le))
    have q := u hk push le
    obtain ⟨a₀,d₀,b₀⟩ := r false
    obtain ⟨a₁,d₁,b₁⟩ := r true
    rw [abs_le]
    have m₀ := (div_le_iff₀ kpos).mpr (b₀.trans_eq (mul_comm _ _))
    have m₁ := (div_le_iff₀ kpos).mpr (b₁.trans_eq (mul_comm _ _))
    have l₀ := (le_div_iff₀ kpos).mpr ((mul_comm (t false-a) (k : ℝ)).trans_le (a₀ d₁))
    have l₁ := (le_div_iff₀ kpos).mpr ((mul_comm (t true-a) (k : ℝ)).trans_le (a₁ d₀))
    constructor
    · linarith only [ha,m₀,l₁,(abs_lt.mp (q d₀)).1]
    linarith only [ha,m₁,l₀,(abs_lt.mp (q d₁)).2]
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  linarith only [pos,band (|t false - t true|/4) (by positivity)]

/-- No off-diagonal limiting pair is possible. Conversely every point
of the diagonal segment occurs. -/
theorem limit_errors_iff (t : Bool → ℝ) :
    LimitErrors n t ↔ t false = t true ∧ t false ∈ Icc n.p (1 / 2) := by
  have constant (e : t false = t true) : t = fun _ => t false := by
    funext i
    cases i
    · rfl
    exact e.symm
  constructor
  · intro h
    have e := h.equal
    refine ⟨e,(limit_error_iff _ _).mp ?_⟩
    rw [constant e] at h
    exact h
  rintro ⟨e,mem⟩
  rw [constant e]
  exact (limit_error_iff _ _).mpr mem

end Rati.Condensation.NoisyParity.Words
