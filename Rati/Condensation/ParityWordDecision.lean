/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBlockDecoder
import Rati.Condensation.ParityWordFlip

/-!
# Decision costs at the optimal block rate
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

open Filter Topology

variable (n : Noise) {k : ℕ}

/-- A finite block with a common binary word as its shared label.
Reading that word literally gives error p for either parity. -/
theorem informative (k : ℕ) :
    ∃ s : (Fin k → Triple) → Fin k → Bool,
      let μ := (triple n).iid k
      let z := Law.word k source
      let x := fun i => words k read i ∘ z
      objective μ x s ≤ k * binaryRate n.p + Law.overhead 8 2 k ∧
      ∀ i, μ.mistakes (x i) s id = k * n.p := by
  obtain ⟨s,_,h,m⟩ := cover_losses (triple n) (fun i => read i ∘ source) label k
  rw [raw_worst,triple_cost,show Fintype.card Triple = 8 from by decide,Fintype.card_bool] at h
  refine ⟨s,h,fun i => ?_⟩
  have eq : (triple n).p.expect
      (fun a => Law.miss (read i (source a)) (label a)) = n.p := by
    refine Eq.trans ?_ (triple_error n i)
    apply ProbDist.expect_congr
    intro a
    by_cases e : read i (source a) = label a <;> simp [Law.miss,e]
  exact (m (fun w b => Law.miss (read i w) b)).trans (congrArg ((k : ℝ) * ·) eq)

/-- A shared record can be within two bits of the exact finite optimum
for the entire block, yet leave every position of either word fair,
even to a decoder with access to the entire record. -/
theorem blind (k : ℕ) :
    ∃ (E B : Type) (_ : Fintype E) (μ : Law E) (z : E → Fin k → Bool × Bool) (s : E → B),
      μ.Push ((square n).iid k) z ∧
      objective μ (fun i => words k read i ∘ z) s ≤ blockValue (square n) read k + 2*log 2 ∧
      ∀ i j (d : B → Bool), μ.error (fun a => words k read i (z a) j) s d = 1/2 := by
  obtain ⟨F,_,ν,p,B,q,_,push,_,opt⟩ := minimum ((square n).iid k) (words k read)
  rw [raw_worst] at opt
  let w := uniform Bool
  have m : w.p true = 1/2 := by norm_num [w,uniform,ProbDist.uniform_apply]
  have ent : w.H id = log 2 := by rw [Law.H_binary,w.push_id true,m,one_div,binEntropy_two_inv]
  refine ⟨F × Bool,B,inferInstance,ν.prod w,rotate p,q ∘ Prod.fst,rotate_push push w,
    (rotate_cost push q w).trans_eq ?_,?_⟩
  · rw [opt,ent]; rfl
  intro i j d
  rw [rotate_error,m]
  ring

/-- An interval containing the minimum number of bit errors of
each reader, using only the shared message. The two decision rules
may differ. Raw private words implement the objective exactly. -/
def Achieves (k : ℕ) (v l h : ℝ) : Prop :=
  ∃ (E B : Type) (_ : Fintype E) (μ : Law E) (z : E → Fin k → Bool × Bool) (s : E → B),
    μ.Push ((square n).iid k) z ∧
    objective μ (fun i => words k read i ∘ z) s ≤ v ∧
    ∀ i, (∀ d : B → Fin k → Bool, l ≤ μ.mistakes (words k read i ∘ z) s d) ∧
      ∃ d : B → Fin k → Bool, μ.mistakes (words k read i ∘ z) s d ≤ h

theorem achieves_all (hk : 0 < k) {t : ℝ} (ht : t ∈ Icc n.p (1 / 2)) :
    Achieves n k (k * binaryRate n.p + Law.overhead 8 2 k + 2*log 2)
      (k * t - sensitivity n * Law.overhead 8 2 k) (k * t) := by
  obtain ⟨s,h,c⟩ := informative n k
  let μ := (triple n).iid k
  let z := Law.word k source
  let x := fun i => words k read i ∘ z
  have push : μ.Push ((square n).iid k) z := (triple_push n).iid k
  have le : tension μ x s ≤ k * binaryRate n.p + Law.overhead 8 2 k :=
    (tension_le _ _ _).trans h
  have low (i) (d : (Fin k → Bool) → Fin k → Bool) :
      k * n.p - sensitivity n * Law.overhead 8 2 k ≤ μ.mistakes (x i) s d := by
    simpa only [add_sub_cancel_left] using prediction_floor n push hk le i d
  have pos : 0 ≤ sensitivity n * Law.overhead 8 2 k := by
    have b := low false id
    rw [show μ.mistakes (x false) s id = _ from c false] at b
    linarith only [b]
  rcases ht.1.eq_or_lt with eq|lt
  · subst t
    exact ⟨_,_,inferInstance,μ,z,s,push,h.trans (le_add_of_nonneg_right
      (mul_nonneg zero_le_two (log_nonneg (by norm_num)))),fun i => ⟨low i,id,(c i).le⟩⟩
  let a := (t-n.p)/(1-2*n.p)
  have den : 0 < 1-2*n.p := by linarith only [n.small]
  have ha : 0 < a := div_pos (sub_pos.mpr lt) den
  have hb : a ≤ 1/2 := (div_le_iff₀ den).mpr (by linarith only [ht.2])
  let w := toss a ⟨ha,by linarith only [hb]⟩
  have wt : w.p true = a := rfl
  have ent : w.H id ≤ log 2 := by rw [Law.H_binary]; exact binEntropy_le_log_two
  have target : (k : ℝ) * a + (1-2*a) * (k*n.p) = k*t := by
    have e : a*(1-2*n.p) = t-n.p := div_mul_cancel₀ _ den.ne'
    linarith only [congrArg ((k : ℝ) * ·) e]
  refine ⟨_,_,inferInstance,μ.prod w,rotate z,s ∘ Prod.fst,rotate_push push w,
    (rotate_cost push s w).trans (add_le_add h (by gcongr)),fun i => ⟨fun d => ?_,id,?_⟩⟩
  · rw [rotate_mistakes,wt]
    linarith only [target,mul_le_mul_of_nonneg_left (low i d) (show 0 ≤ 1-2*a by linarith),
      mul_nonneg ha.le pos]
  rw [rotate_mistakes,wt,show μ.mistakes (words k read i ∘ z) s id = _ from c i,target]

variable {n} {v l h : ℝ}

theorem Achieves.relax (ok : Achieves n k v l h) {v' l' h' : ℝ}
    (price : v ≤ v') (left : l' ≤ l) (right : h ≤ h') : Achieves n k v' l' h' := by
  obtain ⟨E,B,_,μ,z,s,push,c,r⟩ := ok
  refine ⟨E,B,inferInstance,μ,z,s,push,c.trans price,fun i => ?_⟩
  obtain ⟨low,d,e⟩ := r i
  exact ⟨fun g => left.trans (low g),d,e.trans right⟩

theorem Achieves.bounds (ok : Achieves n k v l h) (hk : 0 < k) :
    k * n.p - sensitivity n * (v - k * binaryRate n.p) ≤ h ∧ l ≤ k / 2 := by
  obtain ⟨E,B,_,μ,z,s,push,c,r⟩ := ok
  obtain ⟨low,d,e⟩ := r false
  refine ⟨(prediction_floor n push hk ((tension_le _ _ _).trans c) false d).trans e,?_⟩
  let u := words k read false ∘ z
  have both : μ.mistakes u s (fun _ _ => false) + μ.mistakes u s (fun _ _ => true) = k := by
    unfold Law.mistakes
    rw [← ProbDist.expect_add]
    have p (w : E) : (∑ j, Law.miss (u w j) false) + (∑ j, Law.miss (u w j) true) = k := by
      rw [← Finset.sum_add_distrib]
      have t (b : Bool) : Law.miss b false + Law.miss b true = 1 := by cases b <;> simp [Law.miss]
      simp [t]
    simp only [p,ProbDist.expect_const]
  linarith only [both,low (fun _ _ => false),low (fun _ _ => true)]

/-- For every tolerance and all sufficiently large lengths, a code
within that tolerance of the limiting cost has both optimal mean
prediction errors within that tolerance of t. -/
def LimitError (n : Noise) (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    Achieves n k (k * (binaryRate n.p + ε)) (k * (t-ε)) (k * (t+ε))

/-- Exact interval of possible limiting Bayes errors from the shared
message. Both readers achieve the specified error simultaneously. -/
theorem limit_error_iff (n : Noise) (t : ℝ) : LimitError n t ↔ t ∈ Icc n.p (1 / 2) := by
  constructor
  · intro ok
    have at_eps (ε : ℝ) (he : 0 < ε) :
        n.p - sensitivity n * ε ≤ t + ε ∧ t - ε ≤ 1/2 := by
      obtain ⟨k,hk,u⟩ := ((eventually_gt_atTop (0:ℕ)).and (ok ε he)).exists
      obtain ⟨a,b⟩ := u.bounds hk
      have pos := (Nat.cast_pos.mpr hk : (0 : ℝ) < k)
      constructor <;> apply le_of_mul_le_mul_left _ pos <;> linarith only [a,b]
    constructor
    · by_contra! e
      have p := add_pos (sensitivity_pos n) one_pos
      let ε := (n.p-t)/(2*(sensitivity n+1))
      have a := (at_eps ε (div_pos (by linarith only [e]) (by positivity))).1
      have eq : ε * (2*(sensitivity n + 1)) = n.p-t := div_mul_cancel₀ _ (by positivity)
      linarith only [a,eq,e]
    by_contra! e
    linarith only [(at_eps ((t-1/2)/2) (by linarith only [e])).2,e]
  intro range ε he
  have small := overhead_small 8 (k := 2) (by decide) (half_pos he)
  have err := overhead_small 8 (k := 2) (by decide) (div_pos he (sensitivity_pos n))
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (2*log 2 / (ε/2)))
  filter_upwards [eventually_gt_atTop 0,small,err,large] with k hk u w e
  apply (achieves_all n hk range).relax
  · have b := (div_lt_iff₀ (half_pos he)).mp e
    linarith only [u,b]
  · have g := mul_lt_mul_of_pos_right w (sensitivity_pos n)
    rw [mul_right_comm,div_mul_cancel₀ _ (sensitivity_pos n).ne'] at g
    linarith only [g]
  linarith only [mul_pos ((Nat.cast_pos.mpr hk : (0 : ℝ) < k)) he]

end Rati.Condensation.NoisyParity.Words
