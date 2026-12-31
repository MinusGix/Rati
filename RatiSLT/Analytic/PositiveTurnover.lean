/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.LeaderLaw

/-!
# Zero turnover and incompatible minimum-loss references

For n and 4n on the same history, a small normalized leader shortfall
at the later date forces a small shortfall at the earlier one.
A past-measurable test of the latter has zero covariance with future
earnings. By passing to the weak limit, any mass at zero must have
zero average earnings relative to each reference. But on that event
the earnings equal the maximum score. All reference scores must
therefore agree, which is impossible for a nondegenerate contrast.

As a consequence, a genuine conflict implies divergence of total
posterior KL almost surely.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Ensemble

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Learning Sequential

variable {X Ω E : Type*} [mx : MeasurableSpace X] [m : MeasurableSpace Ω]
  [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure E}
  [IsProbabilityMeasure Q] {q : Measure X} [IsProbabilityMeasure q]
  {Xs : ℕ → Ω → X} {hiid : IsIIDSample q Xs P}

namespace NoMotion

def test (k : ℕ) (x : ℝ) := max (1 - k * max x 0) 0

theorem bounds (k x) : test k x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_right .., max_le (sub_le_self _ (by positivity)) zero_le_one⟩

theorem continuous_test (k) : Continuous (test k) := by unfold test; fun_prop

theorem nesting {x y : ℝ} (h : x ≤ 2 * y) (k : ℕ) : test (2*k) y ≤ test k x := by
  unfold test
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm 2,mul_assoc]
  exact max_le_max (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (max_le (by linarith [le_max_left y 0])
       (by positivity)) (Nat.cast_nonneg _)) _) le_rfl

theorem cutoff (x : ℝ) :
    Tendsto (fun k => test k x) atTop (𝓝 (if x ≤ 0 then 1 else 0)) := by
  by_cases hx : x ≤ 0
  · simp [test,hx]
  have hp := lt_of_not_ge hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/x)] with k hk
  simp only [test,max_eq_left hp.le,hx,↓reduceIte]
  exact (max_eq_right (sub_nonpos.mpr ((div_le_iff₀ hp).mp hk))).symm

private theorem compare {u v y K : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (h : v ≤ u) (hk : 0 < K) :
    v*y ≤ u*y + K*(u-v) + y^2 / K := by
  by_cases hy : -y ≤ K
  · have hs := mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr h)
    linarith [show 0 ≤ y^2 / K by positivity]
  have hp : 0 < -y := by linarith
  have hs := mul_le_mul_of_nonneg_left (show u-v ≤ 1 by linarith [hu.2,hv.1]) hp.le
  have hc : -y ≤ y^2/K := (le_div_iff₀ hk).mpr (by nlinarith)
  linarith [mul_nonneg hk.le (sub_nonneg.mpr h)]

variable {Y M : ℕ → Ω → ℝ} {V Z : E → ℝ}

theorem test_abs (k : ℕ) (x : ℝ) : |test k x| ≤ 1 :=
  (abs_of_nonneg (bounds k x).1).le.trans (bounds k x).2

theorem integrable_test (k : ℕ) (h : AEMeasurable V Q) :
    Integrable (fun z => test k (V z)) Q :=
  Integrable.mono' (integrable_const (1 : ℝ))
    (((continuous_test k).measurable.comp_aemeasurable h).aestronglyMeasurable)
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact test_abs ..)

theorem weighted (k : ℕ) (h : AEMeasurable V Q) (hz : Integrable Z Q) :
    Integrable (fun z => test k (V z) * Z z) Q :=
  hz.bdd_mul (integrable_test k h).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact test_abs ..)

theorem integral_limit (h : AEMeasurable V Q) (hz : Integrable Z Q) :
    Tendsto (fun k => ∫ z, test k (V z) * Z z ∂Q) atTop
      (𝓝 (∫ z, (if V z ≤ 0 then 1 else (0 : ℝ)) * Z z ∂Q)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => |Z z|)
    (fun k => (weighted k h hz).aestronglyMeasurable) hz.abs
    (fun k => .of_forall fun z => ?_) (.of_forall fun z => (cutoff _).mul_const _)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (test_abs ..)

theorem four : Tendsto (fun n : ℕ => 4 * n) atTop atTop :=
  tendsto_atTop_mono (fun i => by simp only [id_eq]; omega) tendsto_id

theorem twice : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
  tendsto_atTop_mono (fun i => by simp only [id_eq]; omega) tendsto_id

/-- Small Y at 4n dates forces small Y at n. Given any centered
account M contracting by 1/2 in conditional mean over this interval,
the account has nonpositive mean on the limiting zero event.
Only the test-specific moment identities are needed. -/
theorem bound (hs : Second P M) (hY : ∀ n, AEMeasurable (Y n) P)
    (hne : ∀ n, ∀ᵐ ω ∂P, Y n ω ≤ 2 * Y (4 * n) ω)
    (hf : ∀ k n, (∫ ω, NoMotion.test k (Y n ω) * M (4 * n) ω ∂P) =
      (∫ ω, NoMotion.test k (Y n ω) * M n ω ∂P) / 2)
    (hi : Integrable Z Q) (hv : AEMeasurable V Q)
    (ht : ∀ k, Tendsto (fun n => ∫ ω, NoMotion.test k (Y n ω) ∂P) atTop
      (𝓝 (∫ z, test k (V z) ∂Q)))
    (hw : ∀ k, Tendsto (fun n => ∫ ω, NoMotion.test k (Y n ω) * M n ω ∂P) atTop
      (𝓝 (∫ z, test k (V z) * Z z ∂Q))) :
    (∫ z, (if V z ≤ 0 then 1 else (0 : ℝ)) * Z z ∂Q) ≤ 0 := by
  obtain ⟨C,hC⟩ := hs
  have hM (n) := (hC n).1.integrable (by norm_num : (1:ENNReal) ≤ 2)
  let W k := ∫ z, test k (V z) * Z z ∂Q
  let T k := ∫ z, test k (V z) ∂Q
  have hk (K : ℝ) (hp : 0 < K) (k : ℕ) :
      W (2*k) ≤ W k / 2 + K * (T k - T (2*k)) + C / K := by
    refine le_of_tendsto_of_tendsto ((hw (2*k)).comp four)
      ((((hw k).div_const 2).add (((ht k).sub ((ht (2*k)).comp four)).const_mul K)).add_const _)
      (.of_forall fun n => ?_)
    simp only [Function.comp_apply,← hf k n]
    have ha := weighted k (hY n) (hM (4 * n))
    have hb := (integrable_test k (hY n)).sub (integrable_test (2*k) (hY (4 * n)))
    have hc := (hC (4 * n)).1.integrable_sq
    refine le_trans ?_ (add_le_add le_rfl (div_le_div_of_nonneg_right (hC (4 * n)).2 hp.le))
    rw [← integral_sub' (integrable_test k (hY n)) (integrable_test (2*k) (hY (4 * n))),
      ← integral_const_mul,← integral_add' ha (hb.const_mul K),← integral_div,
      ← integral_add' (ha.add (hb.const_mul K)) (hc.div_const K)]
    exact integral_mono_ae (weighted _ (hY _) (hM _))
      ((ha.add (hb.const_mul K)).add (hc.div_const K))
      ((hne n).mono fun ω he => compare (bounds ..) (bounds ..) (nesting he k) hp)
  let L := ∫ z, (if V z ≤ 0 then 1 else (0 : ℝ)) * Z z ∂Q
  have hW : Tendsto W atTop (𝓝 L) := integral_limit hv hi
  have hT := integral_limit hv (integrable_const (1 : ℝ))
  simp only [mul_one] at hT
  have hu (K : ℝ) (hp : 0 < K) : L ≤ L / 2 + C / K := by
    have he := le_of_tendsto_of_tendsto (hW.comp twice)
      (((hW.div_const 2).add ((hT.sub (hT.comp twice)).const_mul K)).add_const (C/K))
      (.of_forall (hk K hp))
    simpa only [sub_self,mul_zero,add_zero] using he
  have ha := ge_of_tendsto ((tendsto_const_nhds (x := L/2)).add
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_id))
    ((eventually_gt_atTop 0).mono fun K hp => hu K hp)
  change L ≤ 0
  linarith

end NoMotion

theorem sqrt_four (n : ℕ) : √(↑(4*n) : ℝ) = 2*√n := by
  rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
  norm_num

theorem Stake.four_mean {w : ℕ → Ω → ℝ} {g : X → ℝ} (h : Stake hiid w)
    (hm : Measurable g) (h₂ : MemLp g 2 q) (hg : ∫ x, g x ∂q = 0)
    {n : ℕ} {f : Ω → ℝ} (hf : AEStronglyMeasurable[Sequential.past hiid n] f P)
    (hb : ∀ ω, f ω ∈ Icc (0 : ℝ) 1) :
    (∫ ω, f ω * earnings Xs w g (4 * n) ω ∂P) =
      (∫ ω, f ω * earnings Xs w g n ω ∂P) / 2 := by
  let v (k : ℕ) ω := if n ≤ k then f ω else 0
  have hv : Stake hiid v := by
    constructor
    · intro k
      by_cases hk : n ≤ k
      · simp only [v,hk,↓reduceIte]
        exact hf.mono ((Sequential.past hiid).mono hk)
      simp only [v,hk,↓reduceIte]
      exact aestronglyMeasurable_const
    intro k ω
    unfold v
    split
    · exact hb _
    exact ⟨le_rfl,zero_le_one⟩
  have hi (k) : Integrable (fun ω => f ω * earnings Xs w g k ω) P :=
    ((h.fair hm h₂ hg).1.integrable k).bdd_mul
      (hf.mono ((Sequential.past hiid).le n)) (.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hb ω).1]
        exact (hb ω).2)
  have hz := ((hv.mul h).fair hm h₂ hg).2 (4*n)
  refine sub_eq_zero.mp ?_
  rw [← integral_div,← integral_sub (hi _) ((hi _).div_const 2),← hz]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  let a k := w k ω * g (Xs k ω)
  have hl : n ≤ 4*n := by omega
  have he : ∑ k ∈ Finset.range (4*n), v k ω * w k ω * g (Xs k ω) =
      f ω * (∑ k ∈ Finset.Ico n (4*n), a k) := by
    rw [← Finset.sum_range_add_sum_Ico _ hl,Finset.sum_eq_zero
      (s := Finset.range n) (fun k hk => by
        simp [v,(Finset.mem_range.mp hk).not_ge]),zero_add,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by
      simp [v,(Finset.mem_Ico.mp hk).1,a,mul_assoc]
  simp only [earnings,sqrt_four,he]
  rw [← Finset.sum_range_add_sum_Ico a hl]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

open Grid NoMotion

variable {I : Type*} [Fintype I] [Nonempty I] {D : I → Basin q} {a : I}
  {b : ℕ → Ω → ProbDist I ℝ} {G : X → I → ℝ} {ν : ProbabilityMeasure (State I)}

omit [IsProbabilityMeasure P] in
private theorem adapted_sum {J : Type*} {m' : MeasurableSpace Ω} (s : Finset J)
    {f : J → Ω → ℝ} (hf : ∀ j ∈ s, AEStronglyMeasurable[m'] (f j) P) :
    AEStronglyMeasurable[m'] (fun ω => ∑ j ∈ s, f j ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (aestronglyMeasurable_const :
      AEStronglyMeasurable[m'] (fun _ => (0 : ℝ)) P)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self ..)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] [Nonempty I] in
theorem Follows.regret_past (h : Follows D a hiid b) (n : ℕ) :
    AEStronglyMeasurable[Sequential.past hiid n] (regretScale D a Xs b n) P := by
  have hm (k) (hk : k ∈ Finset.range n) (i : I) :
      AEStronglyMeasurable[Sequential.past hiid n]
        (fun ω => b k ω i * (D i).reference (Xs k ω)) P :=
    (((h.past i).adapted k).mono ((Sequential.past hiid).mono (Finset.mem_range.mp hk).le)).mul
      ((D i).measurable_reference.comp
        (observed hiid (Finset.mem_range.mp hk))).aestronglyMeasurable
  refine (continuous_id.div_const (√n)).comp_aestronglyMeasurable
    (f := switchingCost D a Xs b n) ?_
  refine (bestLog_past D a hiid n).aestronglyMeasurable.sub ?_
  exact adapted_sum (Finset.range n)
    (f := fun k ω => ∑ j, b k ω j * (D j).reference (Xs k ω))
    (fun k hk => adapted_sum Finset.univ
      (f := fun i ω => b k ω i * (D i).reference (Xs k ω)) fun i _ => hm k hk i)

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] [Nonempty I] in
theorem Follows.scaling (h : Follows D a hiid b) (n : ℕ) :
    ∀ᵐ ω ∂P, regretScale D a Xs b n ω ≤ 2 * regretScale D a Xs b (4 * n) ω := by
  filter_upwards [h.monotone] with ω hh
  rw [regretScale,regretScale,sqrt_four,← div_div,mul_div_assoc',mul_div_cancel₀ _ two_ne_zero]
  exact div_le_div_of_nonneg_right
    (hh (show n ≤ 4*n by omega)) (sqrt_nonneg (n : ℝ))

/-- Earnings relative to a specified score coordinate. -/
def margin (i : I) (z : State I) := z.2 - z.1 i

omit [Fintype I] [Nonempty I] in
theorem continuous_margin (i : I) : Continuous (margin i) :=
  continuous_snd.sub ((continuous_apply i).comp continuous_fst)

omit [Nonempty I] mx m in
theorem margin_state (G : X → I → ℝ) (Xs : ℕ → Ω → X) (b : ℕ → Ω → ProbDist I ℝ)
    (n : ℕ) (ω : Ω) (i : I) :
    margin i (state G Xs b n ω) = ∑ j, earnings Xs (fun k z => b k z j)
      (fun x => G x j - G x i) n ω := by
  simp only [margin,state,Prod.smul_snd,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,
    earned,scores,Finset.sum_apply,earnings,div_eq_inv_mul]
  rw [← Finset.mul_sum,Finset.sum_comm (s := Finset.univ) (t := Finset.range n),
    ← mul_sub,← Finset.sum_sub_distrib]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
      (b k ω).sum_eq_one,one_mul])

omit [Nonempty I] in
theorem Grid.Leader.margin_second (h : Leader hiid G b) (hf : FairScores q G) (i : I) :
    Second P (fun n ω => margin i (state G Xs b n ω)) := by
  simp only [margin_state]
  refine Second.sum fun j => ?_
  obtain ⟨hm,h₂,h₀⟩ := hf.diff j i
  exact ((h.past j).fair hm h₂ h₀).1

omit [Nonempty I] in
theorem Grid.Leader.margin_mean (h : Leader hiid G b) (hf : FairScores q G)
    (i : I) {n : ℕ} {f : Ω → ℝ} (hu : AEStronglyMeasurable[Sequential.past hiid n] f P)
    (hp : ∀ ω, f ω ∈ Icc (0 : ℝ) 1) :
    (∫ ω, f ω * margin i (state G Xs b (4 * n) ω) ∂P) =
      (∫ ω, f ω * margin i (state G Xs b n ω) ∂P) / 2 := by
  let g j := fun x => G x j - G x i
  let u j := fun k ω => b k ω j
  have hw (k j) : Integrable (fun ω => f ω * earnings Xs (u j) (g j) k ω) P := by
    obtain ⟨hm,h₂,h₀⟩ := hf.diff j i
    exact (((h.past j).fair hm h₂ h₀).1.integrable k).bdd_mul
      (hu.mono ((Sequential.past hiid).le n)) (.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hp ω).1]
        exact (hp ω).2)
  simp only [margin_state,Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => hw _ j),
    integral_finsetSum _ (fun j _ => hw _ j),Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hm,h₂,h₀⟩ := hf.diff j i
  exact (h.past j).four_mean hm h₂ h₀ hu hp

theorem Grid.Leader.of_limit (h : Leader hiid G b) (hf : FairScores q G)
    (hν : Limit q G ν) :
    TendstoInDistribution (state G Xs b) atTop id (fun _ => P) (ν : Measure (State I)) := by
  obtain ⟨ρ,hr,ht⟩ := h.universal hf
  exact (hr.congr hν (fun _ => rfl)) ▸ ht

/-- At a limiting shortfall of zero the account agrees with every
individual cumulative score. -/
theorem Follows.zero_tie (h : Follows D a hiid b)
    (hν : Limit q (optimalScores D a) ν)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (i : I) :
    ∀ᵐ z ∂(ν : Measure (State I)), Ensemble.shortfall z = 0 → z.2 = z.1 i := by
  let S := state (optimalScores D a) Xs b
  let Y := regretScale D a Xs b
  let M n ω := margin i (S n ω)
  let Q := (ν : Measure (State I))
  have hf := fair_optimal D a hi h₂
  have hd := h.leader.of_limit hf hν
  have hs : Second P M := h.leader.margin_second hf i
  have hz : Integrable (margin i) Q :=
    (hs.tails.integrable_limit <| hd.continuous_comp (g := margin i) (continuous_margin i))
  have hy (n) : AEMeasurable (Y n) P := ((h.regret_past n).mono
    ((Sequential.past hiid).le n)).aemeasurable
  have hv : AEMeasurable Ensemble.shortfall Q :=
    continuous_shortfall.measurable.aemeasurable
  have he (k n) : (∫ ω, NoMotion.test k (Y n ω) * M (4 * n) ω ∂P) =
      (∫ ω, NoMotion.test k (Y n ω) * M n ω ∂P) / 2 :=
    h.leader.margin_mean hf i ((continuous_test k).comp_aestronglyMeasurable
      (h.regret_past n)) fun _ => bounds ..
  have hu := NoMotion.bound hs hy h.scaling he hz hv
  have hT (k) : Tendsto (fun n => ∫ ω, NoMotion.test k (Y n ω) ∂P) atTop
      (𝓝 (∫ z, NoMotion.test k (Ensemble.shortfall z) ∂Q)) := by
    have hc : Second P (fun _ _ => 1) := ⟨1,fun n => ⟨memLp_const _,by simp⟩⟩
    have ht := (h.regret_limit hν hi h₂).continuous_comp (continuous_test k)
    exact (hc.tails.of_abs_le (X := fun n ω => NoMotion.test k (Y n ω))
      (.of_forall fun n => .of_forall fun ω => test_abs ..)).tendsto_integral ht
  have hW (k) : Tendsto (fun n => ∫ ω, NoMotion.test k (Y n ω) * M n ω ∂P) atTop
      (𝓝 (∫ z, NoMotion.test k (Ensemble.shortfall z) * margin i z ∂Q)) := by
    have ht := hd.continuous_comp (((continuous_test k).comp continuous_shortfall).mul
      (continuous_margin i))
    have hh := hs.abs.tails.of_abs_le (X := fun n ω => NoMotion.test k (Y n ω) * M n ω)
      (.of_forall fun n => .of_forall fun ω => by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (test_abs ..))
    refine hh.tendsto_integral (ht.congr (fun n => ?_) EventuallyEq.rfl)
    filter_upwards [h.shortfall n] with ω hw
    exact congrArg (fun r => NoMotion.test k r * M n ω) hw.symm
  have hw := hu hT hW
  let F (z : State I) := (if Ensemble.shortfall z ≤ 0 then 1 else (0 : ℝ)) * margin i z
  have hp (z) : 0 ≤ F z := by
    unfold F Ensemble.shortfall margin
    split
    · rw [one_mul]
      exact sub_nonneg.mpr ((Finset.le_sup' z.1 (Finset.mem_univ i)).trans
        (sub_nonpos.mp ‹_›))
    simp
  have hF : Integrable F Q := by
    have hm := measurableSet_le (continuous_shortfall (I := I)).measurable
      (measurable_const (a := (0 : ℝ)))
    refine (hz.indicator hm).congr (.of_forall fun z => ?_)
    simp only [F,Set.indicator,mem_ofPred_eq,ite_mul,one_mul,zero_mul]
  have h0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hp) hF).mp
    (le_antisymm hw (integral_nonneg hp))
  filter_upwards [h0] with z he' hx
  simpa [F,hx,margin,sub_eq_zero] using he'

open scoped ProbabilityTheory

/-- Terminal scores in a conflict have no atom on the tie plane. -/
theorem limiting_separation (hν : Limit q (optimalScores D a) ν)
    (hiid : IsIIDSample q Xs P) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    {i : I} (he : (D i).loss = (D a).loss)
    (hne : ¬ (D i).reference =ᵐ[q] (D a).reference) :
    ∀ᵐ z ∂(ν : Measure (State I)), z.1 i ≠ z.1 a := by
  let f (z : State I) := z.1 i - z.1 a
  let g := (D i).contrast (D a)
  have hf : Continuous f := by unfold f; fun_prop
  have hs := (follows_leaders D a hiid).leader.of_limit (fair_optimal D a hi h₂) hν
  have hm : Measurable g := (D i).measurable_reference.sub (D a).measurable_reference
  have ht := centered_clt hm (h₂ i) hiid
  have he' : (∫ x, g x ∂q) = 0 := by rw [contrast_mean _ _ (hi i) (hi a), he, sub_self]
  have hw : (ν : Measure (State I)).map f = gaussianReal 0 Var[g; q].toNNReal := by
    have hu := hs.continuous_comp hf
    have hy : TendstoInDistribution (fun n ω =>
        f (state (optimalScores D a) Xs (leaders D a Xs) n ω)) atTop id (fun _ => P)
        (gaussianReal 0 Var[g; q].toNNReal) := by
      refine ht.congr (fun n => .of_forall fun ω => ?_) EventuallyEq.rfl
      rw [he']
      simp only [f,state,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,optimal_sum,
        (mem_tied D a i).mpr he,tied_self,↓reduceIte,sub_self,mul_zero,sub_zero,g,
        contrast_fitLog]
    exact (tendstoInDistribution_unique _ hu hy).trans Measure.map_id
  have hv := (D i).contrast_variance (D a) (hi i) (hi a) (h₂ i) he hne
  have hz : (ν : Measure (State I)).map f {0} = 0 := by
    rw [hw]
    exact gaussianReal_absolutelyContinuous _ (Real.toNNReal_pos.mpr hv).ne'
      (measure_singleton _)
  rw [ae_iff]
  rw [Measure.map_apply hf.measurable (measurableSet_singleton _)] at hz
  simpa only [f,preimage_ofPred_eq,preimage_singleton,ne_eq,not_not,sub_eq_zero] using hz

/-- Zero or strictly positive almost surely, with no partial mass
at zero. This statement concerns the limiting random variable. -/
theorem shortfall_positive (hν : Limit q (optimalScores D a) ν)
    (hiid : IsIIDSample q Xs P) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hconf : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference) :
    ∀ᵐ z ∂(ν : Measure (State I)), 0 < shortfall z := by
  obtain ⟨i,he,hne⟩ := hconf
  have h := (follows_leaders D a hiid).zero_tie hν hi h₂
  filter_upwards [h i, h a,limiting_separation hν hiid hi h₂ he hne,
    shortfall_nonneg hν hiid hi h₂] with z hi' ha hl hn
  exact lt_of_le_of_ne hn fun hz => hl ((hi' hz.symm).symm.trans (ha hz.symm))

theorem shortfall_zero_iff (hν : Limit q (optimalScores D a) ν)
    (hiid : IsIIDSample q Xs P) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) :
    (shortfall =ᵐ[(ν : Measure (State I))] 0) ↔
      ∀ i, (D i).loss = (D a).loss → (D i).reference =ᵐ[q] (D a).reference := by
  have h := follows_leaders D a hiid
  have hu := (h.budget hi h₂).1.tails.integrable_limit (h.regret_limit hν hi h₂)
  have hn := shortfall_nonneg hν hiid hi h₂
  rw [← integral_eq_zero_iff_of_nonneg_ae hn hu,
    le_antisymm_iff,and_iff_left (integral_nonneg_of_ae hn),← not_lt,
    shortfall_pos_iff hν hiid ha hi h₂]
  simp

variable {β : ℝ}

/-- A positive limiting variable forces every shrinking threshold
to be exceeded with high probability. Data-dependent thresholds are
allowed, even on the original stream. -/
theorem turnover_separated (D : I → Basin q) (a : I)
    (hiid : IsIIDSample q Xs P) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β)
    (hconf : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference) :
    Contact.Separated P (uncurry (turnover D β Xs)) := by
  obtain ⟨ν,hν,_⟩ := revision_limit D a hiid ha hi h₂ hβ
  refine Contact.Separated.of_weak (turnover_of_limit hν hiid ha hi h₂ hβ) ?_
  rw [Measure.map_apply continuous_shortfall.measurable (measurableSet_singleton _)]
  simpa only [preimage_singleton,ne_eq,not_not] using
    ae_iff.mp ((shortfall_positive hν hiid hi h₂ hconf).mono fun _ hz => hz.ne')

omit m [IsProbabilityMeasure q] in
theorem movement_mono (D : I → Basin q) (β : ℝ) (Xs : ℕ → Ω → X) (ω : Ω) :
    Monotone (fun n => movement D β Xs n ω) := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [movement,Finset.sum_range_succ]
  exact le_add_of_nonneg_right (change_nonneg ..)

/-- **Almost-sure unbounded total KL.** The conclusion is about
a single stream, without conditioning on eventual winners. -/
theorem movement_diverges (D : I → Basin q) (a : I)
    (hiid : IsIIDSample q Xs P) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β)
    (hconf : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference) :
    ∀ᵐ ω ∂P, Tendsto (fun n => movement D β Xs n ω) atTop atTop := by
  have h (k : ℕ) : ∀ᵐ ω ∂P, ∃ n, (k : ℝ) < movement D β Xs n ω := by
    have ht := ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hβ).comp
      (horizon (P := P))
    have hw := turnover_separated D a hiid ha hi h₂ hβ hconf _
      ((tendsto_const_nhds (x := (k : ℝ))).div_atTop ht)
    rw [ae_iff,← measureReal_eq_zero_iff]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
    rw [zero_add]
    obtain ⟨n, hn, hn'⟩ := ((eventually_inProbability.mp hw ε hε).and
      (eventually_gt_atTop 0)).exists
    refine (measureReal_mono ?_).trans hn
    intro ω hω hh
    change (k : ℝ) / (β * √n) < |turnover D β Xs n ω| at hh
    rw [abs_of_nonneg (turnover_nonneg D Xs hβ n ω)] at hh
    exact hω ⟨n,(div_lt_div_iff_of_pos_right (by positivity : 0 < β * √n)).mp hh⟩
  filter_upwards [ae_all_iff.mpr h] with ω hω
  refine tendsto_atTop.mpr fun t => ?_
  obtain ⟨k,hk⟩ := exists_nat_gt t
  obtain ⟨n,hn⟩ := hω k
  exact (eventually_ge_atTop n).mono fun _ hn' =>
    (hk.trans hn).le.trans (movement_mono D β Xs ω hn')

end Rati.SLT.Phase.Basin.Ensemble
