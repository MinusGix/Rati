/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.BlockLaw
import RatiSLT.Phase.Contact

/-!
# How much can a block leader lag?

At the start of each block hold softmax weights based on all past
scores measured in units of the square root of block length. Compare
with any current empirical leader at every date in that block.

For different one-step scores, joint exposure tends uniformly to zero
in late blocks, independently of block length. The current standardized
gap avoids small neighborhoods of zero by the scalar CLT. The omitted
part of that gap, including the full change since the last update, has
vanishing second moment. No density bound or third moment is needed.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Ensemble.Grid

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Sequential Learning

variable {I X Ω : Type*} [Fintype I] [Nonempty I] [mx : MeasurableSpace X]
  [m : MeasurableSpace Ω] {q : Measure X} [IsProbabilityMeasure q]
  {P : Measure Ω} [IsProbabilityMeasure P] {Xs : ℕ → Ω → X}
  {hiid : IsIIDSample q Xs P} {G : X → I → ℝ} {u : ℕ → Ω → ProbDist I ℝ}

/-- Finite vector of tied one-step scores, centered at any common
reference. Degenerate and repeated coordinates are allowed. -/
structure FairScores (q : Measure X) (G : X → I → ℝ) : Prop where
  meas : Measurable G
  two : ∀ i, MemLp (fun x => G x i) 2 q
  mean : ∀ i, ∫ x, G x i ∂q = 0

structure Leader (hiid : IsIIDSample q Xs P) (G : X → I → ℝ)
    (u : ℕ → Ω → ProbDist I ℝ) : Prop where
  past : ∀ i, Stake hiid (fun k ω => u k ω i)
  support : ∀ᵐ ω ∂P, ∀ k i, u k ω i ≠ 0 → ∀ j, scores G Xs k ω j ≤ scores G Xs k ω i

section Real

/-- Uniformity in b follows by testing arbitrary sequences of block
lengths and dates. This converts late-date estimates to an average
over any growing number of equal blocks. -/
private theorem late {f : ℕ → ℕ → ℝ} (hf : ∀ b k, f b k ∈ Icc 0 1)
    (ht : ∀ b t : ℕ → ℕ, (∀ j, 0 < b j) → (∀ j, j * b j ≤ t j) →
      Tendsto (fun j => f (b j) (t j)) atTop (𝓝 0))
    {b n : ℕ → ℕ} (hb : ∀ᶠ j in atTop, 0 < b j) (hn : ∀ j, j * b j ≤ n j) :
    Tendsto (fun j => (∑ k ∈ Finset.range (j*b j), f (b j) k) / n j)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp := half_pos hε
  have hU : ∃ M : ℕ, ∀ b k : ℕ, 0 < b → M*b ≤ k → f b k ≤ ε/2 := by
    by_contra! h
    choose b t hb ht' he using h
    obtain ⟨j,hj⟩ := ((ht b t hb ht').eventually_le_const hp).exists
    exact (he j).not_ge hj
  obtain ⟨M,hM⟩ := hU
  have hr := (tendsto_const_nhds (x := (M:ℝ))).div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hb,eventually_ge_atTop M,hr.eventually_lt_const hp,
    eventually_gt_atTop 0] with j hj hm hs h₀
  have hn' : 0 < n j := lt_of_lt_of_le (Nat.mul_pos h₀ hj) (hn j)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun k _ =>
    (hf _ k).1) (Nat.cast_nonneg _)), div_lt_iff₀ (by positivity)]
  let B := b j
  have hh : M*B ≤ j*B := Nat.mul_le_mul_right B hm
  have h₁ : (∑ k ∈ Finset.range (M*B), f B k) ≤ M * (B:ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.range (M*B)) fun k _ => (hf B k).2
  have h₂ : (∑ k ∈ Finset.range (j*B-M*B), f B (M*B+k)) ≤ n j * (ε/2) := by
    refine (Finset.sum_le_sum (fun k _ => hM B (M*B+k) hj (Nat.le_add_right _ _))).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Nat.sub_le ..).trans (hn j))) hp.le
  have h₃ := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp hs)
    (show (0:ℝ) < B by exact_mod_cast hj)
  have h₄ := mul_le_mul_of_nonneg_left
    (show j * (B:ℝ) ≤ n j by exact_mod_cast hn j) hp.le
  have h₅ := Finset.sum_range_add (f B) (M*B) (j*B-M*B)
  rw [Nat.add_sub_of_le hh] at h₅
  rw [h₅]
  linarith

private theorem fraction {b t : ℕ → ℕ} (hb : ∀ j, 0 < b j) (ht : ∀ j, j * b j ≤ t j) :
    Tendsto (fun j => (b j:ℝ) / t j) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hu : 0 < t j := lt_of_lt_of_le (Nat.mul_pos hj (hb j)) (ht j)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast ht j

theorem remainder {n : ℕ → ℕ} (hn : ∀ᶠ j in atTop, j * j ≤ n j) :
    Tendsto (fun j => (↑(n j - j*(n j/j)) : ℝ) / n j) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [hn,eventually_gt_atTop 0] with j hu hj
  have hp : 0 < n j := lt_of_lt_of_le (Nat.mul_pos hj hj) hu
  have hd : n j - j*(n j/j) < j := by
    rw [← Nat.mod_eq_sub_mul_div]
    exact Nat.mod_lt _ hj
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (Nat.mul_le_mul_right _ hd.le).trans hu

end Real

omit [Fintype I] [Nonempty I] [IsProbabilityMeasure q] in
theorem FairScores.coord (h : FairScores q G) (i : I) : Measurable (fun x => G x i) :=
  (measurable_pi_apply i).comp h.meas

omit [Fintype I] [Nonempty I] in
theorem FairScores.diff (h : FairScores q G) (i j : I) :
    Measurable (fun x => G x i - G x j) ∧ MemLp (fun x => G x i - G x j) 2 q ∧
      (∫ x, G x i - G x j ∂q) = 0 :=
  ⟨(h.coord i).sub (h.coord j),(h.two i).sub (h.two j),by
    rw [integral_sub ((h.two i).integrable (by norm_num)) ((h.two j).integrable (by norm_num)),
      h.mean,h.mean,sub_zero]⟩

omit [Fintype I] [Nonempty I] in
private theorem FairScores.separated (h : FairScores q G) (hiid : IsIIDSample q Xs P)
    (i j : I) (hne : ¬ (fun x => G x i) =ᵐ[q] fun x => G x j)
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) :
    Contact.Separated P (fun x =>
      (scores G Xs (t x.1) x.2 i - scores G Xs (t x.1) x.2 j) / √(t x.1)) := by
  obtain ⟨hm,h₂,h₀⟩ := h.diff i j
  let g x := G x i - G x j
  have hv : 0 < Var[g; q] := by
    by_contra! hz
    have he := ae_eq_integral_of_variance_eq_zero h₂ (hz.antisymm (variance_nonneg _ _))
    rw [h₀] at he
    exact hne (he.mono fun _ he' => sub_eq_zero.mp he')
  have hw := Blocks.along (centered_clt hm h₂ hiid) ht
  refine Contact.Separated.of_weak (Z := id) (Q := gaussianReal 0 Var[g; q].toNNReal)
    ?_ (by
      rw [Measure.map_id]
      exact gaussianReal_absolutelyContinuous _ (Real.toNNReal_pos.mpr hv).ne'
        (measure_singleton _))
  simpa only [scores,Finset.sum_apply,Finset.sum_sub_distrib,h₀,mul_zero,sub_zero,div_eq_inv_mul]
    using hw

omit mx m in
private theorem frozen_bound (G : X → I → ℝ) (Xs : ℕ → Ω → X) (i j : I) {B : ℕ}
    (hB : 0 < B) (t : ℕ) (ω : Ω) {ε : ℝ} (hε : 0 < ε)
    (he : ε ≤ frozen G Xs B t ω j) :
    scores G Xs (t/B*B) ω i - scores G Xs (t/B*B) ω j ≤ -log ε * √B := by
  have hu := (Real.log_le_iff_le_exp hε).mpr (he.trans (posterior_le_odds _ j i))
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hu
  field_simp at hu
  linarith

/-- A typical observation in any late block. Differences among
statistically distinct leaders are large relative to what has
changed since the last update. -/
theorem Leader.lag (h : Leader hiid G u) (hf : FairScores q G)
    (i j : I) (hne : ¬ (fun x => G x i) =ᵐ[q] fun x => G x j)
    (b t : ℕ → ℕ) (hb : ∀ k, 0 < b k) (ht : ∀ k, k * b k ≤ t k) :
    Tendsto (fun x => u (t x.1) x.2 i * frozen G Xs (b x.1) (t x.1) x.2 j)
      (inProbability P) (𝓝 0) := by
  have hu : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_mul_of_pos_right k (hb k)).trans (ht k)) tendsto_id
  let s k := t k / b k * b k
  have hs : Tendsto (fun k => (↑(t k - s k) : ℝ) / t k) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by positivity) (fun k =>
      div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)) (fraction hb ht)
    unfold s
    rw [Nat.mul_comm,← Nat.mod_eq_sub_mul_div]
    exact (Nat.mod_lt _ (hb k)).le
  let S k ω := scores G Xs k ω i - scores G Xs k ω j
  have hd : Tendsto (fun x => (S (t x.1) x.2 - S (s x.1) x.2) / √(t x.1))
      (inProbability P) (𝓝 0) := by
    have hc : Stake hiid (fun _ _ => 1) :=
      ⟨fun _ => aestronglyMeasurable_const,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩
    obtain ⟨hm,h₂,h₀⟩ := hf.diff i j
    simpa only [one_mul, Finset.sum_sub_distrib,S,scores,Finset.sum_apply] using
      hc.truncate hm h₂ h₀ (l := s) (n := t) (fun _ => Nat.div_mul_le_self ..) hs
  have he : Tendsto (fun x => √(b x.1) / √(t x.1)) (inProbability P) (𝓝 0) := by
    simpa only [sqrt_div (Nat.cast_nonneg _),sqrt_zero,comp_def] using
      (fraction hb ht).sqrt.comp (horizon (P := P))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hw := hd.abs.add (he.const_mul (-log ε))
  rw [abs_zero,mul_zero,add_zero] at hw
  have ha : ∀ᶠ x in inProbability P, u (t x.1) x.2 i ≠ 0 → 0 ≤ S (t x.1) x.2 :=
    eventually_of_ae (.of_forall fun k => h.support.mono fun _ hω hn =>
      sub_nonneg.mpr (hω (t k) i hn j))
  filter_upwards [ha,hf.separated hiid i j hne hu _ hw] with ⟨k,ω⟩ h₁ h₂
  rw [Real.dist_eq, sub_zero]
  change |u (t k) ω i * frozen G Xs (b k) (t k) ω j| < ε
  rw [abs_of_nonneg (mul_nonneg ((u ..).nonneg _) ((frozen ..).nonneg _))]
  by_contra! hh
  have hn : u (t k) ω i ≠ 0 := by intro hz; rw [hz,zero_mul] at hh; exact hε.not_ge hh
  have hp := h₁ hn
  have hh' : ε ≤ frozen G Xs (b k) (t k) ω j :=
    hh.trans (mul_le_of_le_one_left ((frozen ..).nonneg _) ((u ..).le_one _))
  have hb' : S (s k) ω ≤ -log ε * √(b k) := frozen_bound G Xs i j (hb k) (t k) ω hε hh'
  change |(S (t k) ω - S (s k) ω) / √(t k)| + -log ε * (√(b k) / √(t k)) <
    |S (t k) ω / √(t k)| at h₂
  rw [abs_of_nonneg (div_nonneg hp (sqrt_nonneg _)),← mul_div_assoc] at h₂
  have hm := div_le_div_of_nonneg_right hb' (sqrt_nonneg (↑(t k):ℝ))
  have hl := le_abs_self ((S (t k) ω - S (s k) ω) / √(t k))
  rw [sub_div] at h₂ hl
  linarith

private theorem Leader.pair (h : Leader hiid G u) (hf : FairScores q G)
    (i j : I) {b n : ℕ → ℕ} (hb : ∀ᶠ l in atTop, 0 < b l) (hn : ∀ l, l * b l ≤ n l) :
    Tendsto (fun x => (∑ k ∈ Finset.range (x.1*b x.1),
      u k x.2 i * frozen G Xs (b x.1) k x.2 j * (G (Xs k x.2) i - G (Xs k x.2) j))
        / √(n x.1)) (inProbability P) (𝓝 0) := by
  by_cases he : (fun x => G x i) =ᵐ[q] fun x => G x j
  · have hz : ∀ᵐ ω ∂P, ∀ k, G (Xs k ω) i = G (Xs k ω) j :=
      ae_all_iff.mpr fun k => (hiid.measurePreserving k).quasiMeasurePreserving.ae he
    refine tendsto_const_nhds.congr' (eventually_of_ae (.of_forall fun n => ?_))
    filter_upwards [hz] with ω hh
    simp [hh]
  let w B k ω := u k ω i * frozen G Xs B k ω j
  have hw (B) : Stake hiid (w B) := (h.past i).mul (frozen_stake hiid hf.meas B j)
  let f B k := ∫ ω, w B k ω ^ 2 ∂P
  have hi (B k) : Integrable (fun ω => w B k ω ^ 2) P := by
    have hL : MemLp (w B k) 2 P := MemLp.of_bound ((hw B).meas k) 1
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact (hw B).abs k ω)
    exact hL.integrable_sq
  have hp (B k ω) : w B k ω ^ 2 ∈ Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _,pow_le_one₀ ((hw B).bound _ _).1 ((hw B).bound _ _).2⟩
  have hu (B k) : f B k ∈ Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg fun ω => (hp B k ω).1,?_⟩
    simpa only [f,integral_const,probReal_univ,one_smul] using
      integral_mono (hi B k) (integrable_const (1:ℝ)) fun ω => (hp B k ω).2
  obtain ⟨hm,h₂,h₀⟩ := hf.diff i j
  refine Stake.triangular (v := fun l => w (b l)) (n := n) (stop := fun l => l * b l)
    (fun _ => hw _) hm h₂ h₀ (late hu ?_ hb hn)
  intro B t hB ht
  refine (Panel.integral_zero_iff (u := fun x => w (B x.1) (t x.1) x.2 ^ 2)
    (fun k => hi (B k) (t k)) (fun x => hp (B x.1) (t x.1) x.2)).mpr ?_
  have hv := (h.lag hf i j he B t hB ht).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hv
  exact hv

/-- Predictable score earned by a current empirical leader agrees
with block-frozen score through the last complete block. -/
theorem Leader.matched (h : Leader hiid G u) (hf : FairScores q G)
    {b n : ℕ → ℕ} (hb : ∀ᶠ l in atTop, 0 < b l) (hn : ∀ l, l * b l ≤ n l) :
    Tendsto (fun x => (earned G Xs u (x.1*b x.1) x.2 -
        earned G Xs (frozen G Xs (b x.1)) (x.1*b x.1) x.2) / √(n x.1))
      (inProbability P) (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => h.pair hf i j hb hn
  simp only [Finset.sum_const_zero] at ht
  refine ht.congr fun x => ?_
  simp only [← Finset.sum_div]
  congr 1
  have he (i) : (∑ j, ∑ k ∈ Finset.range (x.1*b x.1),
      u k x.2 i * frozen G Xs (b x.1) k x.2 j * (G (Xs k x.2) i - G (Xs k x.2) j)) =
      ∑ k ∈ Finset.range (x.1*b x.1), ∑ j,
      u k x.2 i * frozen G Xs (b x.1) k x.2 j * (G (Xs k x.2) i - G (Xs k x.2) j) :=
    Finset.sum_comm
  simp_rw [he]
  rw [Finset.sum_comm,earned,earned,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_sub,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
    ProbDist.sum_eq_one,one_mul]

omit [Fintype I] [Nonempty I] in
theorem FairScores.tail (hf : FairScores q G) (hiid : IsIIDSample q Xs P)
    {l n : ℕ → ℕ} (hl : ∀ j, l j ≤ n j)
    (hr : Tendsto (fun j => (↑(n j - l j) : ℝ) / n j) atTop (𝓝 0)) (i : I) :
    Tendsto (fun x => (scores G Xs (n x.1) x.2 i - scores G Xs (l x.1) x.2 i) /
      √(n x.1)) (inProbability P) (𝓝 0) := by
  have hc : Stake hiid (fun _ _ => 1) :=
    ⟨fun _ => aestronglyMeasurable_const,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩
  simpa only [one_mul,scores,Finset.sum_apply] using
    hc.truncate (hf.coord i) (hf.two i) (hf.mean i) hl hr

omit [Nonempty I] in
theorem earned_tail (hf : FairScores q G) (hu : ∀ i, Stake hiid (fun k ω => u k ω i))
    {l n : ℕ → ℕ} (hl : ∀ j, l j ≤ n j)
    (hr : Tendsto (fun j => (↑(n j - l j) : ℝ) / n j) atTop (𝓝 0)) :
    Tendsto (fun x => (earned G Xs u (n x.1) x.2 - earned G Xs u (l x.1) x.2) /
      √(n x.1)) (inProbability P) (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    (hu i).truncate (hf.coord i) (hf.two i) (hf.mean i) hl hr
  simp only [Finset.sum_const_zero] at ht
  refine ht.congr fun x => ?_
  simp only [← Finset.sum_div,Finset.sum_sub_distrib,earned]
  rw [Finset.sum_comm (s := Finset.univ),Finset.sum_comm (s := Finset.univ)]

/-- Couple the block recursion to a predictable leader on the same
data. This holds along every diagonal with at least k² observations
for k blocks. -/
theorem Leader.diagonal (h : Leader hiid G u) (hf : FairScores q G)
    {n : ℕ → ℕ} (hn : ∀ᶠ k in atTop, k * k ≤ n k) :
    TendstoInMeasure P (fun k => approx G Xs k (n k) - state G Xs u (n k)) atTop 0 := by
  let b k := n k / k
  have hb : ∀ᶠ k in atTop, 0 < b k := by
    filter_upwards [hn,eventually_gt_atTop 0] with k hk hp
    exact hp.trans_le ((Nat.le_div_iff_mul_le hp).mpr hk)
  have hl (k) : k * b k ≤ n k := Nat.mul_div_le ..
  let X (x : ℕ × Ω) := approx G Xs x.1 (n x.1) x.2 - state G Xs u (n x.1) x.2
  refine (tendsto_inProbability_iff (f := X) (a := 0)).mp ?_
  have h₁ : Tendsto (fun x => (X x).1) (inProbability P) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have ht := (hf.tail hiid hl (remainder hn) i).neg
    rw [neg_zero] at ht
    refine ht.congr fun x => ?_
    simp only [X,approx,state,b,Prod.fst_sub,Prod.smul_fst,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h₂ : Tendsto (fun x => (X x).2) (inProbability P) (𝓝 0) := by
    have ht := ((h.matched hf hb hl).add (earned_tail hf h.past hl (remainder hn))).neg
    rw [add_zero,neg_zero] at ht
    refine ht.congr fun x => ?_
    simp only [X,approx,state,b,Prod.snd_sub,Prod.smul_snd,smul_eq_mul]
    ring
  exact h₁.prodMk_nhds h₂

section Compact

omit [Nonempty I]

theorem Leader.second (h : Leader hiid G u) (hf : FairScores q G) :
    (∀ n, AEMeasurable (state G Xs u n) P) ∧
      Second P (fun n ω => ‖state G Xs u n ω‖) := by
  let Y (n : ℕ) (ω) := state G Xs u n ω
  let F (i : Option I) n ω := match i with
    | none => (Y n ω).2
    | some j => (Y n ω).1 j
  have hs (i) : Second P (F i) := by
    cases i with
    | some i =>
      have hw : Stake hiid (fun _ _ => 1) :=
        ⟨fun _ => aestronglyMeasurable_const, fun _ _ => ⟨zero_le_one,le_rfl⟩⟩
      have he : F (some i) = earnings Xs (fun _ _ => 1) (fun x => G x i) := by
        funext n ω
        simp only [F,Y,state,scores,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
          earnings,one_mul,div_eq_inv_mul]
      rw [he]
      exact (hw.fair (hf.coord i) (hf.two i) (hf.mean i)).1
    | none =>
      let f i := earnings Xs (fun k ω => u k ω i) (fun x => G x i)
      have he : F none = fun n ω => ∑ i, f i n ω := by
        funext n ω
        simp only [F,Y,state,earned,Prod.smul_snd,smul_eq_mul,f,earnings,
          div_eq_inv_mul]
        rw [Finset.sum_comm,Finset.mul_sum]
      rw [he]
      exact Second.sum fun i => ((h.past i).fair (hf.coord i) (hf.two i) (hf.mean i)).1
  have hm (n) : AEMeasurable (Y n) P :=
    ((aemeasurable_pi_iff (g := fun ω => (Y n ω).1)).mpr
      fun i => ((hs (some i)).integrable n).aemeasurable).prodMk
      ((hs none).integrable n).aemeasurable
  refine ⟨hm,(Second.sum (fun i => (hs i).abs)).mono (fun n =>
    (hm n).norm.aestronglyMeasurable) (fun n => .of_forall fun ω => ?_)⟩
  have hl (i) : |F i n ω| ≤ ∑ j, |F j n ω| :=
    Finset.single_le_sum (f := fun j => |F j n ω|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  rw [abs_of_nonneg (norm_nonneg _),Prod.norm_def,Real.norm_eq_abs]
  refine le_trans (max_le ?_ (hl none)) (le_abs_self _)
  apply (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hl none))).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact hl (some i)

theorem Leader.compact (h : Leader hiid G u) (hf : FairScores q G) :
    IsCompact (closure (range (fun n => push ((h.second hf).1 n)))) := by
  have hs := (h.second hf).2
  let C := hs.choose
  have hc := hs.choose_spec
  refine Grid.compact _ (C := 1+C) hs.integrable fun n => ?_
  have hu := (hc n).1.integrable_sq
  refine (integral_mono (hs.integrable n) ((integrable_const 1).add hu) (fun ω => ?_)).trans ?_
  · simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖state G Xs u n ω‖ - 1)]
  · rw [integral_add' (integrable_const _) hu,integral_const,probReal_univ,one_smul]
    exact add_le_add_right (hc n).2 _

end Compact

/-- The joint weak law of the vector of cumulative scores and
the amount earned by any empirical leader. The limiting probability
measure is characterized by an independent-increment recursion
involving only the vector CLT law. -/
theorem Leader.limit (h : Leader hiid G u) (hf : FairScores q G)
    {μ : ProbabilityMeasure (I → ℝ)}
    (ht : TendstoInDistribution (Blocks.sample G Xs 0) atTop id
      (fun _ => P) (μ : Measure (I → ℝ))) :
    ∃ ν : ProbabilityMeasure (State I), Tendsto (chain μ) atTop (𝓝 ν) ∧
      TendstoInDistribution (state G Xs u) atTop id (fun _ => P) (ν : Measure (State I)) :=
  identify (h.second hf).1 (fun k n => (approx_meas hiid hf.meas k n).aemeasurable)
    (h.compact hf) (fun _ => approx_limit hiid hf.meas ht) (fun _ => h.diagonal hf)

omit [Nonempty I] in
open Coordinates in
/-- Construct a centered Gaussian from the same finite-coordinate
empirical process that supplies the joint free-energy limit. -/
theorem FairScores.clt (hf : FairScores q G) (hiid : IsIIDSample q Xs P) :
    ∃ μ : ProbabilityMeasure (I → ℝ), Rotation.Matching q G (μ : Measure (I → ℝ)) ∧
      TendstoInDistribution (Blocks.sample G Xs 0) atTop id (fun _ => P)
        (μ : Measure (I → ℝ)) := by
  let f i x := G x i
  obtain ⟨Ω',mΩ',Q,hQ,⟨E⟩⟩ := convergence_of_empirical_process q
    (range (point (I := I))) (finite_range _).isCompact
    2 ⟨0,by norm_num⟩ (linear f) (Coordinates.measurable hf.coord)
    (ae_of_all _ fun x => (Coordinates.continuous f x).continuousOn) (analytic hf.two)
    Xs P hiid
  let ev (v : C(range (point (I := I)), ℝ)) (i : I) := v (atIndex i)
  have hm : Continuous ev := continuous_pi fun i => continuous_eval_const _
  have hw := E.tendsto.continuous_comp hm
  have ht : TendstoInDistribution (Blocks.sample G Xs 0) atTop (ev ∘ E.Ψlim)
      (fun _ => P) Q := by
    refine hw.congr (fun n => ?_) EventuallyEq.rfl
    filter_upwards [E.Ψ_ae_eq n] with ω hω
    funext i
    simp only [comp_apply,ev,hω,empiricalProcess,atIndex_apply,f,hf.mean,sub_zero,
      Blocks.sample_zero,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  let μ := push ht.aemeasurable_limit
  have hu : TendstoInDistribution (Blocks.sample G Xs 0) atTop id
      (fun _ => P) (μ : Measure (I → ℝ)) :=
    (weak_id ht.forall_aemeasurable μ).mpr ht.tendsto
  refine ⟨μ,Rotation.Matching.of_clt hiid hf.meas (memLp_pi_iff.mpr hf.two) ?_ ?_,hu⟩
  · ext i
    rw [eval_integral (fun j => (hf.two j).integrable (by norm_num)),hf.mean]
    rfl
  · exact hu.congr (fun n => .of_forall fun ω => Blocks.sample_zero ..) EventuallyEq.rfl

/-- The limiting state is specified entirely in terms of covariance.
The input law is the centered Gaussian matching G, and the state
law is the limit of its finite recursions. -/
structure Limit (q : Measure X) (G : X → I → ℝ)
    (ν : ProbabilityMeasure (State I)) : Prop where
  recursion : ∃ μ : ProbabilityMeasure (I → ℝ), Rotation.Matching q G (μ : Measure (I → ℝ)) ∧
    Tendsto (chain μ) atTop (𝓝 ν)

omit [IsProbabilityMeasure q] in
/-- The rule, stream and observation space may all differ. Equal
variances of all linear combinations identify the whole limit. -/
theorem Limit.congr {X' : Type*} [MeasurableSpace X'] {q' : Measure X'} {G' : X' → I → ℝ}
    {ν ρ : ProbabilityMeasure (State I)} (h : Limit q G ν) (h' : Limit q' G' ρ)
    (he : ∀ L : StrongDual ℝ (I → ℝ), Var[L ∘ G; q] = Var[L ∘ G'; q']) : ν = ρ := by
  obtain ⟨μ,hh,ht⟩ := h.recursion
  obtain ⟨μ',hh',ht'⟩ := h'.recursion
  have hm : μ = μ' := by
    apply Subtype.ext
    change (μ : Measure (I → ℝ)) = (μ' : Measure (I → ℝ))
    apply Measure.ext_of_charFunDual
    funext L
    rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,hh.dual,
      hh'.dual,he]
  subst μ'
  exact tendsto_nhds_unique ht ht'

/-- Universal joint law with no Gaussian or regularity premise. -/
theorem Leader.universal (h : Leader hiid G u) (hf : FairScores q G) :
    ∃ ν : ProbabilityMeasure (State I), Limit q G ν ∧
      TendstoInDistribution (state G Xs u) atTop id (fun _ => P) (ν : Measure (State I)) := by
  obtain ⟨μ,hm,ht⟩ := hf.clt hiid
  obtain ⟨ν,hν,hh⟩ := h.limit hf ht
  exact ⟨ν,⟨μ,hm,hν⟩,hh⟩

end Rati.SLT.Phase.Basin.Ensemble.Grid
