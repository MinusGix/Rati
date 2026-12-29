/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDistortionCode
import Rati.Condensation.ParityBlockLink
import Rati.Condensation.DecisionStability
import Rati.Condensation.DecisionGap

/-!
# Sharp converse at every block length
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Distortion
open Real Set TwoReader Masks Rati.Learning

open Law

variable {k : ℕ} {t a v : ℝ} {n : Noise} {E B X : Type} [Fintype E]
    {μ : Law E} {z : E → Fin k → Bool × Bool}
    {x : Bool → E → X} {Y : Finset Bool → Type} {s : (I : Finset Bool) → E → Y I}

/-- Mean of the two conditional entropies of the unmasked words
given the common message. No normalization by word length. -/
def privateMean (μ : Law E) (z : E → Fin k → Bool × Bool) (q : E → B) :=
  (μ.given (words k read false ∘ z) q + μ.given (words k read true ∘ z) q) / 2

theorem Supports.word (h : Supports n t a) (ha : 0 ≤ a)
    (hk : 0 < k) (push : μ.Push ((square n).iid k) z) (q : E → B) :
    k * cost n.p t + a * (k * binEntropy t - privateMean μ z q) ≤
      meanHelp μ (fun i => words k read i ∘ z) q := by
  have : NeZero k := ⟨hk.ne'⟩
  let ρ := μ.prod (position k)
  let proj := fun w : E × Fin k => z w.1 w.2
  let r := sampledHistory (fun i w => reports read (z w i)) q
  obtain ⟨p,priv,c,_⟩ := sampled_statistics read push q
  have small : k * privateTotal ρ proj r / 2 ≤ privateMean μ z q := by
    rw [privateTotal,privateMean,mul_add]
    exact div_le_div_of_nonneg_right (add_le_add (priv false) (priv true)) (by norm_num)
  refine le_trans ?_ c
  have b := mul_le_mul_of_nonneg_left (h p r) (Nat.cast_nonneg k)
  change k * cost n.p t + _ ≤ k * meanHelp ρ (fun i => read i ∘ proj) r
  linarith only [b,mul_le_mul_of_nonneg_left small ha]

theorem Supports.refined (h : Supports n t a) (ha : 0 ≤ a)
    (hk : 0 < k) (push : μ.Push ((square n).iid k) z)
    (finer : ∀ i, Function.FactorsThrough (words k read i ∘ z) (x i))
    (same : info μ x ≤ info ((square n).iid k) (words k read)) (q : E → B) :
    k * cost n.p t + a * (k * binEntropy t - privateMean μ z q) ≤ meanHelp μ x q :=
  (h.word ha hk push q).trans (meanHelp_refinement μ q finer
    (same.trans_eq (info_pull push _).symm))

theorem Supports.slots (h : Supports n t a) (ha : 0 ≤ a)
    (hk : 0 < k) (push : μ.Push ((square n).iid k) z)
    (finer : ∀ i, Function.FactorsThrough (words k read i ∘ z) (x i))
    (same : info μ x ≤ info ((square n).iid k) (words k read)) (dec : Decodes x s) :
    k * cost n.p t + a * (k * binEntropy t - privateMean μ z (s Finset.univ)) ≤
      worst μ x s :=
  (h.refined ha hk push finer same _).trans ((meanHelp_le _ _ _).trans
    ((tension_le _ _ _).trans (lower μ dec)))

theorem mean_loss (μ : Law E) (z : E → Fin k → Bool × Bool) (q : E → B)
    (d : B → Fin k → Bool × Bool) :
    testLoss read μ z q d loss =
      (μ.mistakes (words k read false ∘ z) q (fun b => read false ∘ d b) +
       μ.mistakes (words k read true ∘ z) q (fun b => read true ∘ d b))/2 := by
  unfold testLoss mistakes ProbDist.expect
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  rw [← mul_add,← Finset.sum_add_distrib,← mul_div_assoc']
  simp only [loss,← Finset.sum_div]
  rfl

theorem mean_fano (ht : t ∈ Ioo (0 : ℝ) 1) (μ : Law E) (z : E → Fin k → Bool × Bool)
    (q : E → B) (d : B → Fin k → Bool × Bool) :
    privateMean μ z q ≤ k * binEntropy t +
      (log (1-t) - log t) * (testLoss read μ z q d loss - k * t) := by
  have h (i : Bool) :=
    μ.word_prediction (words k read i ∘ z) q (fun b => read i ∘ d b) ht
  rw [privateMean,mean_loss]
  linarith only [h false,h true]

theorem Supports.penalty (h : Supports n t a) (ha : 0 ≤ a) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hk : 0 < k) (push : μ.Push ((square n).iid k) z)
    (finer : ∀ i, Function.FactorsThrough (words k read i ∘ z) (x i))
    (same : info μ x ≤ info ((square n).iid k) (words k read))
    (q : E → B) (d : B → Fin k → Bool × Bool) :
    k * cost n.p t ≤ meanHelp μ x q +
      a * (log (1-t) - log t) * (testLoss read μ z q d loss - k * t) := by
  linarith only [h.refined ha hk push finer same q,
    mul_le_mul_of_nonneg_left (mean_fano ht μ z q d) ha]

/-- A lower bound on the total cost at length k, valid with any
private refinement preserving mutual information. -/
def Floor (n : Noise) (k : ℕ) (t v : ℝ) : Prop :=
  ∀ {E X : Type} [Fintype E] {μ : Law E} {z : E → Fin k → Bool × Bool},
    μ.Push ((square n).iid k) z →
    ∀ {x : Bool → E → X}, (∀ i, Function.FactorsThrough (words k read i ∘ z) (x i)) →
      info μ x ≤ info ((square n).iid k) (words k read) →
      ∀ {Y : Finset Bool → Type} {s : (I : Finset Bool) → E → Y I}, Decodes x s →
        ∀ d : Y Finset.univ → Fin k → Bool × Bool,
        testLoss read μ z (s Finset.univ) d loss ≤ k * t → v ≤ worst μ x s

/-- The gap comes before *all* the quantifiers over private masks,
hidden seeds, labels and rules. It depends only on p, t and k. -/
theorem uniform_gap (n : Noise) (ht : 0 < t) (hk : 0 < k) :
    ∃ ε : ℝ, 0 < ε ∧ Floor n k t (k * cost n.p t + ε) := by
  let ρ := (square n).iid k
  let y := words k read
  have len : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rcases le_or_gt n.p t with hi|lo
  · have same : singleRate ρ y = k * binaryRate n.p := by rw [singleRate_words,rate_eq]
    have pos : 0 < singleRate ρ y := same.symm ▸ mul_pos len (rate_pos n)
    have den := add_pos_of_pos_of_nonneg pos (privateSum_nonneg ρ y)
    have ne : ¬ HasPerfect y ρ := fun h => pos.ne' ((singleRate_zero_iff ρ y).mpr h)
    have gap := sub_pos.mpr (singleRate_lt_best ρ y ne)
    refine ⟨_,div_pos (mul_pos pos gap) den,?_⟩
    intro E X inst μ z push x finer eq Y s dec d budget
    rw [cost,ite_eq_left hi,← same]
    refine le_trans ?_ (best_le (x := x) μ.push_id dec)
    rw [← le_sub_iff_add_le',div_le_iff₀ den]
    exact refinement_gap ρ y push finer eq
  have mem : t ∈ Icc 0 n.p := ⟨ht.le,lo.le⟩
  have cap := lo.trans n.small
  have unit : t ∈ Ioo (0 : ℝ) 1 := ⟨ht,by linarith only [cap]⟩
  obtain ⟨a,ha,h⟩ := support_at n mem
  have pos : 0 < cost n.p t := by
    obtain ⟨F,B,_,_,ν,p,q,_,_,_,c,eq,_⟩ := witness n mem
    exact (rate_pos n).trans_le ((optimum_iff n c q).1.trans_eq eq)
  let w := a * (log (1-t) - log t)
  have pw : 0 ≤ w := mul_nonneg ha.1.le (sub_nonneg.mpr
    (log_le_log ht (by linarith only [cap])))
  let f := fun (z b : Fin k → Bool × Bool) =>
    w * ((∑ i, loss (reports read (z i)) (b i)) - k * t)
  have bound : MeanBound ρ y f (k * cost n.p t) := by
    intro F inst ν p pp q
    unfold f
    rw [ProbDist.expect_const_mul,ProbDist.expect_sub,ProbDist.expect_const]
    exact h.penalty ha.1.le unit hk pp (fun _ _ _ e => e) (info_pull pp y).le q id
  obtain ⟨ε,pe,m⟩ := bound.uniform (mul_pos len pos)
  refine ⟨ε,pe,?_⟩
  intro E X inst μ z push x finer eq Y s dec d budget
  refine (m push finer eq _ d ?_).trans (lower μ dec)
  unfold f
  rw [ProbDist.expect_const_mul,ProbDist.expect_sub,ProbDist.expect_const]
  exact mul_nonpos_of_nonneg_of_nonpos pw (sub_nonpos.mpr budget)

/-- Non-strict version includes zero error and inactive budgets. -/
theorem prediction_converse (ht : 0 ≤ t)
    (hk : 0 < k) (push : μ.Push ((square n).iid k) z)
    (finer : ∀ i, Function.FactorsThrough (words k read i ∘ z) (x i))
    (same : info μ x ≤ info ((square n).iid k) (words k read)) (dec : Decodes x s)
    (d : Y Finset.univ → Fin k → Bool × Bool)
    (budget : testLoss read μ z (s Finset.univ) d loss ≤ k * t) :
    k * cost n.p t ≤ worst μ x s := by
  have pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [mul_comm,← le_div_iff₀ pos]
  apply (cost_iff n ht).mp
  refine ⟨_,(div_le_iff₀ pos).mpr (budget.trans_eq (mul_comm _ _)),playable_iff.mpr ?_⟩
  exact feasible_of_slots hk push finer same dec (mul_div_cancel₀ _ pos.ne').ge d

/-- Any positive error budget leaves a strict finite gap, including
when the prediction constraint has stopped binding. -/
theorem strict_prediction (ht : 0 < t)
    (hk : 0 < k) (push : μ.Push ((square n).iid k) z)
    (finer : ∀ i, Function.FactorsThrough (words k read i ∘ z) (x i))
    (same : info μ x ≤ info ((square n).iid k) (words k read)) (dec : Decodes x s)
    (d : Y Finset.univ → Fin k → Bool × Bool)
    (budget : testLoss read μ z (s Finset.univ) d loss ≤ k * t) :
    k * cost n.p t < worst μ x s := by
  obtain ⟨ε,pos,gap⟩ := uniform_gap n ht hk
  exact (lt_add_of_pos_right _ pos).trans_le (gap push finer same dec d budget)

/-- The identity message costs at most the zero-error floor. -/
theorem identity_cost (n : Noise) (k : ℕ) :
    objective ((square n).iid k) (words k read) id ≤ k * cost n.p 0 := by
  let ρ := (square n).iid k
  let x := words k read
  have zero (i) : ρ.given (x i) id ≤ 0 :=
    ((ρ.given_zero_iff _ _).mpr (fun _ _ h => congrArg (x i) h)).le
  have hh : ρ.H id = k * (log 2 + binEntropy n.p) := by
    exact (ρ.H_congr (g := Law.word k id) (fun _ _ => Iff.rfl)).trans
      (((square n).iid_H k id).trans (congrArg ((k : ℝ) * ·) (pair_entropy n)))
  have j : ρ.H (reports x) = k * (log 2 + binEntropy n.p) :=
    (reports_words (square n) read k).trans (congrArg ((k : ℝ) * ·) (pair_entropy n))
  have m (i) : ρ.H (x i) = k * log 2 :=
    ((square n).iid_H k (read i)).trans (congrArg ((k : ℝ) * ·) (fair n i))
  refine (objective_le_of_rates ρ x id (zero false) (zero true) hh.le).trans ?_
  rw [m,m,j,cost_product n n.pos.le (by linarith only [n.pos]),binEntropy_zero]
  have pos := mul_nonneg (Nat.cast_nonneg k)
    (binEntropy_pos n.pos (by linarith only [n.small])).le
  rw [max_le_iff,max_le_iff]
  exact ⟨⟨by linarith only,by linarith only⟩,by linarith only [pos]⟩

/-- With zero mistakes the common record can just be the two words.
No covering overhead is needed. -/
theorem zero_code (n : Noise) (k : ℕ) : Code n k 0 (k * cost n.p 0) := by
  let ρ := (square n).iid k
  let x := words k read
  have zero (i) : ρ.given (x i) id ≤ 0 :=
    ((ρ.given_zero_iff _ _).mpr (fun _ _ h => congrArg (x i) h)).le
  refine ⟨_,_,inferInstance,ρ,id,id,id,ρ.push_id,identity_cost n k,?_⟩
  intro i
  constructor
  · simp [mistakes,words,Law.word,miss]
  simpa only [Function.comp_id,binEntropy_zero,mul_zero] using zero i

end Rati.Condensation.NoisyParity.Words.Distortion
