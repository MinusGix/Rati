/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.TurnoverSupport

/-!
# Small accumulated cost under competing scores

A leader can stay ahead for a long time, so small normalized
shortfall at successive dates can be strongly dependent. We charge
survival at a geometric sequence of dates by a constant plus the
squared account margins against two distinguishable scores. The
fresh difference of their scores has a positive absolute first
moment, while both fresh margins have bounded second moments even
after conditioning on a rare past event. This makes the weighted
survival probability contract by a fixed factor.

Only second moments and predictability are needed for the block
estimates. The monotonicity used to nest the events comes from the
empirical leader rule.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Ensemble

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Learning Sequential Grid Sequential.Tail

variable {I X Ω : Type*} [Fintype I] [Nonempty I]
  [mx : MeasurableSpace X] [m : MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {hiid : IsIIDSample q Xs P}
  {G : X → I → ℝ} {b : ℕ → Ω → ProbDist I ℝ}
  {ν : ProbabilityMeasure (State I)}

namespace SmallCost

open Sequential.LogAverage

variable {r t : ℕ} {A : Set Ω}

section Scalar
omit [Nonempty I] [Fintype I]

def hedge (r : ℕ) (A : Set Ω) (w : ℕ → Ω → ℝ) (k : ℕ) :=
  if r ≤ k then A.indicator (w k) else 0

variable {w : ℕ → Ω → ℝ} {g : X → ℝ}

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem stake (h : Stake hiid w) (ha : MeasurableSet[past hiid r] A) :
    Stake hiid (hedge r A w) := by
  constructor
  · intro k
    unfold hedge
    split
    next hk =>
      have ht : Measurable[past hiid k] (A.indicator (fun _ => (1:ℝ))) :=
        measurable_const.indicator ((past hiid).mono hk _ ha)
      exact (ht.aestronglyMeasurable.mul (h.adapted k)).congr (.of_forall fun ω => by
        by_cases hA : ω ∈ A <;> simp [hA])
    exact aestronglyMeasurable_zero
  · intro k ω
    by_cases ht : r ≤ k
    · by_cases hu : ω ∈ A
      · simpa [hedge,ht,hu] using h.bound k ω
      simp [hedge,ht,hu]
    simp [hedge,ht]

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] m mx in
theorem splice (Xs : ℕ → Ω → X) (A : Set Ω) (w : ℕ → Ω → ℝ)
    (g : X → ℝ) (hr : 0 < r) (ht : r ≤ t) :
    earnings Xs (hedge r A w) g t = A.indicator (fun ω =>
      earnings Xs w g t ω - √r / √t * earnings Xs w g r ω) := by
  funext ω
  by_cases ha : ω ∈ A
  · rw [indicator_of_mem ha]
    have he : (∑ k ∈ Finset.range t, hedge r A w k ω * g (Xs k ω)) =
        (∑ k ∈ Finset.range t, w k ω * g (Xs k ω)) -
          ∑ k ∈ Finset.range r, w k ω * g (Xs k ω) := by
      rw [← Nat.add_sub_of_le ht,Finset.sum_range_add,Finset.sum_range_add]
      have hz : (∑ k ∈ Finset.range r, hedge r A w k ω * g (Xs k ω)) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          simp [hedge,not_le.mpr (Finset.mem_range.mp hk)]
      rw [hz,zero_add,add_sub_cancel_left]
      exact Finset.sum_congr rfl fun k _ => by simp [hedge,ha]
    simp only [earnings,he]
    have hp : 0 < t := hr.trans_le ht
    field_simp
  · have he (k : ℕ) : hedge r A w k ω = 0 := by
      by_cases h : r ≤ k <;> simp [hedge,h,ha]
    simp [earnings,ha,he]

theorem weighted (h : Stake hiid w) (hg : Measurable g)
    (h₂ : MemLp g 2 q) (h₀ : ∫ x, g x ∂q = 0)
    (ha : MeasurableSet[past hiid r] A) (t : ℕ) :
    (∫ ω, earnings Xs (hedge r A w) g t ω ^ 2 ∂P) ≤
      P.real A * ∫ x, g x ^ 2 ∂q := by
  have hs := stake h ha
  have hm : MeasurableSet A := (past hiid).le r _ ha
  have hu (k) : (∫ ω, hedge r A w k ω ^ 2 ∂P) ≤ P.real A := by
    have hi : MemLp (hedge r A w k) 2 P :=
      MemLp.of_bound (hs.meas k) 1 (.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hs.abs k ω)
    refine (integral_mono hi.integrable_sq ((integrable_const (1:ℝ)).indicator hm)
      (fun ω => ?_)).trans_eq (by simp [integral_indicator hm])
    by_cases hA : ω ∈ A
    · rw [indicator_of_mem hA]
      exact pow_le_one₀ (hs.bound k ω).1 (hs.bound k ω).2
    by_cases ht : r ≤ k <;> simp [hedge,hA,ht]
  have hv : 0 ≤ ∫ x, g x ^ 2 ∂q := integral_nonneg fun _ => sq_nonneg _
  simp only [earnings,div_pow,sq_sqrt (Nat.cast_nonneg _)]
  rw [integral_div,(isometry hiid hs.adapted hs.abs hg h₂ h₀ t).2]
  rcases eq_or_ne t 0 with ht|ht
  · rw [ht,Nat.cast_zero,div_zero]
    exact mul_nonneg measureReal_nonneg hv
  rw [div_le_iff₀ (by positivity),mul_comm _ (t:ℝ),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hv
  simpa using Finset.sum_le_sum (s := Finset.range t) fun k _ => hu k

end Scalar
omit [Nonempty I]
variable {i j : I}

def inc (i : I) (G : X → I → ℝ) (Xs : ℕ → Ω → X) (b : ℕ → Ω → ProbDist I ℝ)
    (r t : ℕ) (ω : Ω) :=
  margin i (state G Xs b t ω) - √r / √t * margin i (state G Xs b r ω)

def varianceCap (q : Measure X) (G : X → I → ℝ) (i : I) :=
  (Fintype.card I : ℝ) * ∑ j, ∫ x, (G x j - G x i)^2 ∂q

theorem inc_moments (h : Leader hiid G b) (hf : FairScores q G)
    (ha : MeasurableSet[past hiid r] A) (hr : 0 < r) (ht : r ≤ t) (i : I) :
    MemLp (inc i G Xs b r t) 2 P ∧
      (∫ ω in A, inc i G Xs b r t ω ∂P) = 0 ∧
      (∫ ω in A, inc i G Xs b r t ω ^ 2 ∂P) ≤ varianceCap q G i * P.real A := by
  have hm : MeasurableSet A := (past hiid).le r _ ha
  have hL := (h.margin_second hf i).choose_spec
  refine ⟨(hL t).1.sub ((hL r).1.const_mul _),?_⟩
  let w (j : I) k ω := b k ω j
  let g (j : I) x := G x j - G x i
  let f j := earnings Xs (hedge r A (w j)) (g j) t
  have hs (j) := stake (h.past j) ha
  have hu (j) : MemLp (f j) 2 P ∧ (∫ ω, f j ω ∂P) = 0 ∧
      (∫ ω, f j ω ^ 2 ∂P) ≤ P.real A * ∫ x, (g j x)^2 ∂q := by
    obtain ⟨hg,h₂,h₀⟩ := hf.diff j i
    obtain ⟨hp,he⟩ := (hs j).fair hg h₂ h₀
    exact ⟨(hp.choose_spec t).1,he t,weighted (h.past j) hg h₂ h₀ ha t⟩
  have he : A.indicator (inc i G Xs b r t) = fun ω => ∑ j, f j ω := by
    funext ω
    by_cases hz : ω ∈ A <;>
      simp [f,splice Xs A _ _ hr ht,hz,inc,margin_state,w,g,
        Finset.mul_sum,Finset.sum_sub_distrib]
  refine ⟨?_,?_⟩
  · rw [← integral_indicator hm,he,integral_finsetSum _ fun j _ =>
      (hu j).1.integrable (by norm_num)]
    exact Finset.sum_eq_zero fun j _ => (hu j).2.1
  rw [← integral_indicator hm]
  have he' : A.indicator (fun ω => inc i G Xs b r t ω ^ 2) =
      fun ω => (∑ j, f j ω)^2 := by
    funext ω
    have hx := congrFun he ω
    by_cases hz : ω ∈ A
    · rw [indicator_of_mem hz] at hx ⊢
      rw [hx]
    rw [indicator_of_notMem hz] at hx ⊢
    rw [← hx,zero_pow (by decide : 2 ≠ 0)]
  rw [he']
  have hi (j) := (hu j).1.integrable_sq
  have hJ := memLp_finsetSum Finset.univ (f := f) fun j _ => (hu j).1
  refine (integral_mono hJ.integrable_sq
    ((integrable_finsetSum Finset.univ fun j _ => hi j).const_mul (Fintype.card I : ℝ))
    (fun ω => ?_)).trans ?_
  · simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ => (1:ℝ)) (fun j => f j ω)
  rw [integral_const_mul,integral_finsetSum _ fun j _ => hi j,varianceCap,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [mul_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (hu j).2.2

section Fresh
omit [Fintype I]

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem fresh_block (hiid : IsIIDSample q Xs P)
    (ha : MeasurableSet[past hiid r] A) {f : (ℕ → X) → ℝ} (hf : Measurable f) :
    ∫ ω in A, f (Blocks.data Xs r ω) ∂P = P.real A * ∫ z, f z ∂Stream.law q := by
  have hm : MeasurableSet A := (past hiid).le r _ ha
  have hA : Measurable[past hiid r] (A.indicator (1 : Ω → ℝ)) :=
    measurable_const.indicator ha
  have hf' := Blocks.preserves hiid r
  have ht : IndepFun (A.indicator (1 : Ω → ℝ)) (f ∘ Blocks.data Xs r) P :=
    (independent_data hA).comp measurable_id hf
  have he := ht.integral_fun_mul_eq_mul_integral
    (hA.mono ((past hiid).le r) le_rfl).aestronglyMeasurable
    (hf.comp hf'.measurable).aestronglyMeasurable
  rw [integral_indicator_one hm] at he
  simp only [comp_apply] at he
  rw [← hf'.map_eq,integral_map hf'.measurable.aemeasurable hf.aestronglyMeasurable,
    ← he,← integral_indicator hm]
  exact integral_congr_ae (.of_forall fun ω => by
    by_cases hz : ω ∈ A <;> simp [hz])

open Stream.LIL

def upset (G : X → I → ℝ) (i j : I) (n : ℕ) (z : ℕ → X) :=
  max 0 (-total (fun x => G x i - G x j) n z / √n)

theorem upset_lower (hf : FairScores q G) (hne : ¬ (fun x => G x i) =ᵐ[q] fun x => G x j) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, 2*c ≤ ∫ z, upset G i j n z ∂Stream.law q := by
  obtain ⟨hm,h₂,h₀⟩ := hf.diff i j
  let g (_ : Unit) x := G x i - G x j
  have hn (l) : ¬ g l =ᵐ[q] 0 :=
    fun h => hne (h.mono fun _ hh => sub_eq_zero.mp hh)
  obtain ⟨ε,hε,hk⟩ := lower_tail (Stream.iid q) (fun _ => hm)
    (fun _ => h₂.integrable (by norm_num)) (fun _ => h₀) hn 0 le_rfl
  let u (_ : ℕ) (_ : ℕ → X) := ()
  have hu : Picks (Stream.iid q) u := by
    intro k l
    simp [u]
  refine ⟨ε/2,half_pos hε,?_⟩
  filter_upwards [hk] with n hn'
  rw [show 2 * (ε / 2) = ε by ring]
  simpa only [account,sub_zero,g,Stream.obs,upset,total]
    using hn' u hu

end Fresh

omit mx m [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem fresh_gap (G : X → I → ℝ) (Xs : ℕ → Ω → X) (b : ℕ → Ω → ProbDist I ℝ)
    (i j : I) (hr : 0 < r) (ht : r < t) (ω : Ω) :
    max 0 (inc i G Xs b r t ω - inc j G Xs b r t ω) =
      √(↑(t-r) : ℝ) / √t * upset G i j (t-r) (Blocks.data Xs r ω) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht.le
  have hp : 0 < n := by omega
  rw [Nat.add_sub_cancel_left,upset,mul_max_of_nonneg _ _ (by positivity),mul_zero]
  congr 1
  simp only [inc,margin,state,Prod.smul_snd,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,
    split_scores]
  simp only [scores,Finset.sum_apply,Stream.obs,Stream.LIL.total,Finset.sum_sub_distrib]
  field_simp
  ring

omit [IsProbabilityMeasure P] in
theorem gap_lower (hiid : IsIIDSample q Xs P) (hf : FairScores q G)
    (hne : ¬ (fun x => G x i) =ᵐ[q] fun x => G x j) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in atTop, ∀ t : ℕ, 2*r ≤ t → ∀ A : Set Ω,
      MeasurableSet[past hiid r] A → ∀ b : ℕ → Ω → ProbDist I ℝ,
      c * P.real A ≤ ∫ ω in A, max 0 (inc i G Xs b r t ω - inc j G Xs b r t ω) ∂P := by
  obtain ⟨c,hc,hk⟩ := upset_lower hf hne
  obtain ⟨N,hN⟩ := eventually_atTop.1 hk
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with r hN' hr t ht A hA b
  have hm : Measurable (upset G i j (t-r)) :=
    measurable_const.max ((Stream.LIL.measurable_total (hf.diff i j).1 _).neg.div_const _)
  have hp : r < t := by omega
  simp_rw [fresh_gap G Xs b i j hr hp]
  rw [integral_const_mul,fresh_block hiid hA hm,mul_left_comm,mul_comm c]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  have hq : 1/2 ≤ √(↑(t-r) : ℝ) / √t := by
    have ht' : 0 < t := by omega
    rw [div_le_div_iff₀ (by norm_num) (by positivity),one_mul,← sq_le_sq₀ (by positivity)
      (by positivity),mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast (by nlinarith [Nat.sub_add_cancel hp.le] : t ≤ (t-r)*2^2)
  exact (show c = 1/2*(2*c) by ring).trans_le
    (mul_le_mul hq (hN (t-r) (by omega)) (by positivity) (by positivity))

/-- Parameters for a quadratic charge. The same choice works for
all sufficiently long blocks, all predictable stakes and all levels. -/
structure Weights (c C : ℝ) where
  M : ℝ
  α : ℝ
  ρ : ℝ
  m : ℕ
  signal : 0 < c
  pos : 0 < α
  noise : 2 * α * C ≤ c/4
  base : 1/α ≤ M
  rate : 1/2 ≤ ρ
  strict : ρ < 1
  pay : ρ * M = M - c/4
  step : 2 ≤ m
  shrink : (2*α + 1/c) * (1/m) ≤ α/2

variable {c C : ℝ}

theorem weights (hc : 0 < c) (C : ℝ) : Nonempty (Weights c C) := by
  let α := c/(8*(|C|+1))
  let M := 1/α + c
  have hp : 0 < α := by unfold α; positivity
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨m,h⟩ := exists_nat_gt (max 2 ((2*α + 1/c)/(α/2)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  have hn : 2 ≤ m := by exact_mod_cast h₁.le
  refine ⟨M,α,1-c/4/M,m,hc,hp,?_,le_add_of_nonneg_right hc.le,?_,?_,?_,hn,?_⟩
  · have ht : 8*(|C|+1)*α = c := by unfold α; field_simp
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hp.le]
  · have he : c ≤ M := le_add_of_nonneg_left (by positivity)
    linarith [(div_le_iff₀ hm).mpr (show c/4 ≤ 1/2*M by linarith)]
  · exact sub_lt_self _ (by positivity)
  · rw [sub_mul,div_mul_cancel₀ _ hm.ne',one_mul]
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm (α/2)]
    exact (div_lt_iff₀ (by positivity)).mp h₂ |>.le

namespace Weights

variable (w : Weights c C)

theorem large : 0 < w.M := lt_of_lt_of_le (by have := w.pos; positivity) w.base

theorem positive : 0 < w.ρ := lt_of_lt_of_le (by norm_num) w.rate

def charge (x y : ℝ) := w.M + w.α * (x^2+y^2)

theorem lower (x y : ℝ) : w.M ≤ w.charge x y :=
  le_add_of_nonneg_right (mul_nonneg w.pos.le (by positivity))

theorem scale (hr : 0 < r) (ht : w.m * r ≤ t) :
    (2*w.α + 1/c) * (√r / √t)^2 ≤ w.α/2 := by
  have hm := w.step
  have hc := w.signal
  have hp := w.pos
  have hx : 0 < t := lt_of_lt_of_le (by positivity) ht
  apply le_trans _ w.shrink
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _),
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast ht

omit [Fintype I] in
theorem stay {x y u v s : ℝ}
    (hs : (2 * w.α + 1 / c) * s ^ 2 ≤ w.α / 2)
    (hu : -(c / 4) ≤ s * x + u) (hv : -(c / 4) ≤ s * y + v) :
    w.charge (s*x+u) (s*y+v) + max 0 (u-v) ≤
      w.ρ*w.charge x y + 3*c/4 + u + 2*w.α*(u^2+v^2) := by
  have hc := w.signal
  have hp := w.pos
  have h₀ (x z : ℝ) (hz : -(c/4) ≤ s*x+z) :
      0 ≤ z + c/2 + (1/c)*s^2*x^2 := by
    have h : 0 ≤ (s*x-c/2)^2 / c := by positivity
    rw [show (s*x-c/2)^2 / c = (1/c)*s^2*x^2 - s*x + c/4 by field_simp; ring] at h
    linarith only [h,hz]
  have hd : max 0 (u-v) ≤ u + c/2 + (1/c)*s^2*(x^2+y^2) := by
    exact max_le (by linarith only [h₀ x u hu,show 0 ≤ (1/c)*s^2*y^2 by positivity])
      (by linarith only [h₀ y v hv,show 0 ≤ (1/c)*s^2*x^2 by positivity])
  have hv' : (2*w.α+1/c)*s^2*(x^2+y^2) ≤ w.ρ*w.α*(x^2+y^2) :=
    mul_le_mul_of_nonneg_right
      (hs.trans (by linarith only [mul_le_mul_of_nonneg_right w.rate hp.le])) (by positivity)
  unfold charge
  linarith only [hd,hv',w.pay,
    mul_nonneg hp.le (sq_nonneg (s*x-u)),mul_nonneg hp.le (sq_nonneg (s*y-v))]

omit [Fintype I] in
theorem exit (x y u v : ℝ) :
    0 + max 0 (u-v) ≤ w.ρ*w.charge x y + 3*c/4 + u + 2*w.α*(u^2+v^2) := by
  have hc := w.signal
  have hp := w.pos
  have h (z : ℝ) : -z ≤ w.M + w.α*z^2 := by
    have h := div_nonneg (sq_nonneg (1+w.α*z)) hp.le
    rw [show (1+w.α*z)^2 / w.α = 1/w.α + 2*z + w.α*z^2 by field_simp; ring] at h
    linarith only [w.base,h,div_nonneg zero_le_one hp.le,mul_nonneg hp.le (sq_nonneg z)]
  have hu := mul_le_mul_of_nonneg_left (w.lower x y) w.positive.le
  rw [w.pay] at hu
  rw [zero_add]
  have he : 0 ≤ w.α*u^2 := by positivity
  have he' : 0 ≤ w.α*v^2 := by positivity
  exact max_le (by linarith only [h u,he,he',hu,hc]) (by linarith only [h v,he,he',hu,hc])

end Weights

def cost (w : Weights c C) (i j : I) (G : X → I → ℝ) (Xs : ℕ → Ω → X)
    (b : ℕ → Ω → ProbDist I ℝ) (n : ℕ) (ω : Ω) :=
  w.charge (margin i (state G Xs b n ω)) (margin j (state G Xs b n ω))

theorem bounded (w : Weights c C) (h : Leader hiid G b)
    (hf : FairScores q G) (i j : I) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, Integrable (cost w i j G Xs b n) P ∧
      (∫ ω, cost w i j G Xs b n ω ∂P) ≤ K := by
  obtain ⟨U,hu⟩ := h.margin_second hf i
  obtain ⟨V,hv⟩ := h.margin_second hf j
  have hp := w.pos
  have hm := w.large
  refine ⟨w.M + w.α*(|U|+|V|),by positivity,fun n => ?_⟩
  have hi := (hu n).1.integrable_sq
  have hj := (hv n).1.integrable_sq
  have hk := (hi.fun_add hj).const_mul w.α
  refine ⟨(integrable_const w.M).add hk,?_⟩
  unfold cost Weights.charge
  rw [integral_add (integrable_const _) hk,integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_add hi hj]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add ((hu n).2.trans (le_abs_self _)) ((hv n).2.trans (le_abs_self _))) hp.le)

section

variable [Nonempty I]

theorem solvent (i : I) (z : State I) (hz : shortfall z ≤ c / 4) :
    -(c/4) ≤ margin i z := by
  unfold shortfall at hz
  unfold margin
  linarith only [hz,show z.1 i ≤ Finset.univ.sup' Finset.univ_nonempty z.1 from
    Finset.le_sup' _ (Finset.mem_univ i)]

/-- A past event can be arbitrary. The smaller event has to force
low shortfall at the later date, but can use any extra information. -/
theorem contract (h : Leader hiid G b) (hf : FairScores q G)
    (w : Weights c (varianceCap q G i + varianceCap q G j))
    (hr : 0 < r) (ht : w.m * r ≤ t)
    (hA : MeasurableSet[past hiid r] A) {B : Set Ω} (hB : MeasurableSet B)
    (hsub : B ≤ᵐ[P] A)
    (hs : ∀ᵐ ω ∂P, ω ∈ B → shortfall (state G Xs b t ω) ≤ c / 4)
    (hgap : c * P.real A ≤ ∫ ω in A,
        max 0 (inc i G Xs b r t ω - inc j G Xs b r t ω) ∂P) :
    (∫ ω in B, cost w i j G Xs b t ω ∂P) ≤
      w.ρ * ∫ ω in A, cost w i j G Xs b r ω ∂P := by
  let u := inc i G Xs b r t
  let v := inc j G Xs b r t
  let f := cost w i j G Xs b
  have hrt := le_trans (Nat.le_mul_of_pos_left r (by have := w.step; omega)) ht
  obtain ⟨hu,he,hU⟩ := inc_moments h hf hA hr hrt i
  obtain ⟨hv,_,hV⟩ := inc_moments h hf hA hr hrt j
  obtain ⟨_,_,hg⟩ := bounded w h hf i j
  have hf' (k) : Integrable (f k) (P.restrict A) := (hg k).1.restrict
  have hw := ((hg t).1.indicator hB).restrict (s := A)
  have hi : Integrable u (P.restrict A) := (hu.integrable (by norm_num)).restrict
  have hj : Integrable v (P.restrict A) := (hv.integrable (by norm_num)).restrict
  have hx : Integrable (fun ω => max 0 (u ω - v ω)) (P.restrict A) :=
    (integrable_const (0:ℝ)).sup (hi.sub hj)
  have hy := (hu.integrable_sq.fun_add hv.integrable_sq).restrict (s := A)
  have hz := ((hf' r).const_mul w.ρ).fun_add (integrable_const (3*c/4))
  have hp : (∫ ω in A, B.indicator (f t) ω + max 0 (u ω - v ω) ∂P) ≤
      ∫ ω in A, w.ρ*f r ω + 3*c/4 + u ω + 2*w.α*(u ω^2+v ω^2) ∂P := by
    refine integral_mono_ae (hw.add hx) ((hz.fun_add hi).add (hy.const_mul _)) ?_
    filter_upwards [ae_restrict_of_ae hs] with ω hω
    let x := margin i (state G Xs b r ω)
    let y := margin j (state G Xs b r ω)
    by_cases hω' : ω ∈ B
    · rw [indicator_of_mem hω']
      have h₁ : √r / √t * x + u ω = margin i (state G Xs b t ω) :=
        add_sub_cancel _ _
      have h₂ : √r / √t * y + v ω = margin j (state G Xs b t ω) :=
        add_sub_cancel _ _
      have h' := w.stay (w.scale hr ht) (h₁.trans_ge (solvent i _ (hω hω')))
        (h₂.trans_ge (solvent j _ (hω hω')))
      rw [h₁,h₂] at h'
      exact h'
    rw [indicator_of_notMem hω']
    exact w.exit x y _ _
  have hinter : A ∩ B =ᵐ[P] B := by
    filter_upwards [hsub] with ω hω
    exact ⟨And.right,fun he' => ⟨hω he',he'⟩⟩
  dsimp only [u,v] at hp hx hi hj
  rw [integral_add hw hx,setIntegral_indicator hB,setIntegral_congr_set hinter,
    integral_add (hz.fun_add hi) (hy.const_mul _),integral_add hz hi,
    integral_add ((hf' r).const_mul w.ρ) (integrable_const _),setIntegral_const,
    smul_eq_mul,integral_const_mul,integral_const_mul,integral_add hu.integrable_sq.restrict
      hv.integrable_sq.restrict] at hp
  have hn := mul_le_mul_of_nonneg_left (add_le_add hU hV)
    (show 0 ≤ 2*w.α by have := w.pos; positivity)
  have he' := mul_le_mul_of_nonneg_right w.noise (measureReal_nonneg (μ := P) (s := A))
  change (∫ ω in B, f t ω ∂P) ≤ w.ρ * ∫ ω in A, f r ω ∂P
  linarith only [hp,he,hgap,hn,he']

end

/-- At the k-th geometric date after r, being below a fixed
multiple of √r has probability at most geometric in k. -/
def Decay (P : Measure Ω) (F : ℕ → Ω → ℝ) :=
  ∃ (m : ℕ) (a K ρ : ℝ), 2 ≤ m ∧ 0 < a ∧ 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ᶠ r : ℕ in atTop, ∀ k : ℕ, P.real {ω | F (m^k*r) ω ≤ a * √r} ≤ K * ρ^k

variable [Nonempty I]

theorem decay (h : Leader hiid G b) (hf : FairScores q G)
    (hne : ¬ (fun x => G x i) =ᵐ[q] fun x => G x j)
    {F : ℕ → Ω → ℝ} (hF : ∀ᵐ ω ∂P, Monotone (fun n => F n ω))
    (hM : ∀ n, AEStronglyMeasurable[past hiid n] (fun ω => F n ω / √n) P)
    (hS : ∀ n, ∀ᵐ ω ∂P, shortfall (state G Xs b n ω) ≤ F n ω / √n) :
    Decay P F := by
  obtain ⟨d,hd,hg⟩ := gap_lower hiid hf hne
  obtain ⟨N,hN⟩ := eventually_atTop.1 hg
  obtain ⟨w⟩ := weights hd (varianceCap q G i + varianceCap q G j)
  obtain ⟨K,hK,hk⟩ := bounded w h hf i j
  have hm := w.step
  have hw := w.large
  have hw' := w.positive
  refine ⟨w.m,d/4,K/w.M,w.ρ,hm,by positivity,by positivity,hw',w.strict,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with r hN' hr k
  let z := d/4 * √r
  let E n := {ω | (hM n).mk _ ω ≤ z / √n}
  have hE n : MeasurableSet[past hiid n] (E n) :=
    measurableSet_le (hM n).stronglyMeasurable_mk.measurable measurable_const
  have hE' n : MeasurableSet (E n) := (past hiid).le n _ (hE n)
  have he (n) (hn : 0 < n) : E n =ᵐ[P] {ω | F n ω ≤ z} := by
    filter_upwards [(hM n).ae_eq_mk] with ω hω
    simp only [E,mem_ofPred_eq,← hω,div_le_div_iff_of_pos_right
      (show 0 < √(n:ℝ) by positivity)]
  have hr' (l : ℕ) : r ≤ w.m^l*r := Nat.le_mul_of_pos_left _ (by positivity)
  let f := cost w i j G Xs b
  have hb (l : ℕ) : (∫ ω in E (w.m^l*r), f (w.m^l*r) ω ∂P) ≤ K * w.ρ^l := by
    induction l with
    | zero =>
      simp only [pow_zero,one_mul,mul_one]
      exact (setIntegral_le_integral (hk r).1
        (.of_forall fun ω => hw.le.trans (w.lower _ _))).trans (hk r).2
    | succ l ih =>
      let n := w.m^l*r
      let t := w.m^(l+1)*r
      have hn : 0 < n := hr.trans_le (hr' l)
      have ht : w.m * n ≤ t := by unfold t n; rw [pow_succ',mul_assoc]
      have hu : 2*n ≤ t := (Nat.mul_le_mul_right n hm).trans ht
      have hp : n ≤ t := by omega
      have ht' := hn.trans_le hp
      have hn' : N ≤ n := hN'.trans (hr' l)
      have hx : E t ≤ᵐ[P] E n := by
        filter_upwards [he n hn,he t ht',hF] with ω he₁ he₂ hω h₁
        exact he₁.mpr ((hω hp).trans (he₂.mp h₁))
      have hs : ∀ᵐ ω ∂P, ω ∈ E t → shortfall (state G Xs b t ω) ≤ d/4 := by
        filter_upwards [hS t,he t ht'] with ω hω he' he''
        exact hω.trans ((div_le_iff₀ (by positivity)).mpr ((he'.mp he'').trans
          (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr (hr' (l+1))))
            (by positivity))))
      refine (contract h hf w hn ht (hE n) (hE' t) hx hs (hN n hn' t hu _ (hE n) b)).trans ?_
      rw [pow_succ',← mul_assoc,mul_comm K,mul_assoc]
      exact mul_le_mul_of_nonneg_left ih hw'.le
  change P.real {ω | F (w.m^k*r) ω ≤ z} ≤ K/w.M * w.ρ^k
  rw [← measureReal_congr (he _ (hr.trans_le (hr' k))),div_mul_eq_mul_div,le_div_iff₀ hw]
  refine (setIntegral_ge_of_const_le (hE' _) (measure_ne_top P _)
    (fun ω _ => w.lower _ _) (hk _).1.integrableOn).trans (hb k)

end SmallCost

variable {D : I → Basin q} {a : I}

/-- Any predictable empirical leader incurs a polynomial lower-tail
bound under conflict of optimal log densities. -/
theorem Follows.small_cost (h : Follows D a hiid b)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference) :
    SmallCost.Decay P (switchingCost D a Xs b) := by
  obtain ⟨i,hg,hne⟩ := hc
  refine SmallCost.decay (i := i) (j := a) h.leader (fair_optimal D a hi h₂) ?_
    h.monotone h.regret_past (fun n => (h.shortfall n).symm.le)
  intro he
  apply hne
  filter_upwards [he] with z hz
  simp only [optimalScores,payoff,tied_self,(mem_tied D a i).mpr hg,↓reduceIte] at hz
  change (D i).reference z - (D a).reference z =
    (D a).reference z - (D a).reference z at hz
  exact sub_left_inj.mp hz

end Rati.SLT.Phase.Basin.Ensemble
