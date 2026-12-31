/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Calibration
import Rati.Learning.Information

/-!
# How much does the sample reveal about a posterior draw?

Hold the distribution of one draw fixed by adjusting the deterministic
log priors. Increasing the scale of the random scores lowers expected
Shannon entropy. Equality forces the same posterior on the *same*
score vector, even at infinite scale and with classes of identical scores.

The proof adds two variational inequalities before taking expectations.
This cancels the possibly nonintegrable random scores pointwise. The
remaining log prior terms cancel in expectation by calibration.
-/

noncomputable section
namespace Rati.SLT.Phase.Calibration

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Rati.Learning Gibbs Cooling

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {R : Setoid I} {u v : Pattern I} {x y p z : I → ℝ}

/-- Shannon entropy in nats, extended continuously off the simplex. -/
def uncertainty (x : I → ℝ) := ∑ i, negMulLog (x i)

theorem uncertainty_eq (p : ProbDist I ℝ) : uncertainty p.prob = entropy p := rfl

theorem uncertainty_continuous : Continuous (uncertainty (I := I)) := by
  unfold uncertainty
  fun_prop

/-- Conditional entropy of a label given the data, averaged over samples. -/
def remaining (P : Measure Ω) (Y : Ω → I → ℝ) := ∫ ω, uncertainty (Y ω) ∂P

namespace Comparison

def score (x g : I → ℝ) := ∑ i, x i * g i

def reward (x p z : I → ℝ) (a b : ℝ) :=
  a * uncertainty x + score x (log ∘ p) + b * score x z

def heat : Pattern I → ℝ
  | .bounded _ _ => 1
  | .diverging _ _ => 0

def amplitude : Pattern I → ℝ
  | .bounded c _ => c
  | .diverging _ _ => 1

def advantage (u : Pattern I) (z y : I → ℝ) :=
  reward (u.resolve z) u.base z (heat u) (amplitude u) -
    reward y u.base z (heat u) (amplitude u)

/-- Free-energy duality on the positive support of the base. -/
theorem soft_identity (hp : p ∈ simplex univ) (c : ℝ) (z : I → ℝ)
    (hy : y ∈ simplex univ) (hs : ∀ i, 0 < y i → 0 < p i) :
    log (∑ j, weighted p (c • z) j) - reward y p z 1 c =
      ∑ i, y i * log (y i / update p (c • z) i) := by
  let L := log (∑ j, weighted p (c • z) j)
  have h : L = ∑ i, y i * L := by rw [← Finset.sum_mul,hy.2.1,one_mul]
  change L - _ = _
  rw [h]
  simp only [reward,uncertainty,score,one_mul,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hy.1 i).eq_or_lt with he | hi
  · simp [← he]
  have hj := hs i hi
  rw [log_div hi.ne' ((update_pos_iff hp _ _).mpr hj).ne',Cooling.update,weighted,
    log_div (mul_pos hj (exp_pos _)).ne' (total_weight hp _).ne',
    log_mul hj.ne' (exp_pos _).ne',log_exp]
  simp only [comp_apply,Pi.smul_apply,smul_eq_mul,negMulLog,L]
  ring

theorem soft (hp : p ∈ simplex univ) (c : ℝ) (z : I → ℝ)
    (hy : y ∈ simplex univ) (hs : ∀ i, 0 < y i → 0 < p i) :
    0 ≤ advantage (.bounded c p) z y ∧
    (advantage (.bounded c p) z y = 0 → update p (c • z) = y) := by
  let x := update p (c • z)
  have hx := update_mem hp (c • z)
  let a : ProbDist I ℝ := ⟨y,hy.1,hy.2.1⟩
  let b : ProbDist I ℝ := ⟨x,hx.1,hx.2.1⟩
  have hab : AbsCont a b := fun i hi =>
    ((update_pos_iff hp _ i).mpr (hs i (lt_of_le_of_ne (hy.1 i) (Ne.symm hi)))).ne'
  have he : advantage (.bounded c p) z y = klDiv a b := by
    have h := soft_identity hp c z hx (fun i => (update_pos_iff hp _ i).mp)
    have hb := (klDiv_eq_zero_iff (AbsCont.refl b)).mpr rfl
    change log _ - _ = klDiv b b at h
    rw [hb] at h
    change reward x p z 1 c - reward y p z 1 c = _
    rw [← sub_eq_zero.mp h]
    exact soft_identity hp c z hy hs
  rw [he]
  exact ⟨klDiv_nonneg hab,fun h => congrArg ProbDist.prob ((klDiv_eq_zero_iff hab).mp h).symm⟩

/-- Equality for the unregularized maximization means support on
the maximizing face. -/
theorem hard (hp : p ∈ simplex univ) (hy : y ∈ simplex univ)
    (hs : ∀ i, 0 < y i → 0 < p i) {a : I} (ha : a ∈ leaders p z) :
    reward y p z 0 1 ≤ log (weighted p z a) ∧
    (reward y p z 0 1 = log (weighted p z a) → ∀ i, 0 < y i → i ∈ leaders p z) := by
  let L := log (weighted p z a)
  let d i := y i * (L - (log (p i) + z i))
  have h : L - reward y p z 0 1 = ∑ i, d i := by
    simp only [reward,zero_mul,zero_add,one_mul,score,comp_apply,d,mul_sub,mul_add,
      Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hy.2.1]
  have he (i) (hi : 0 < y i) : log (p i) + z i = log (weighted p z i) := by
    rw [weighted,log_mul (hs i hi).ne' (exp_pos _).ne',log_exp]
  have hd (i) (_ : i ∈ Finset.univ) : 0 ≤ d i := by
    rcases (hy.1 i).eq_or_lt with hi | hi
    · simp [d,← hi]
    exact mul_nonneg hi.le (sub_nonneg.mpr ((he i hi).trans_le
      (log_le_log (mul_pos (hs i hi) (exp_pos _)) (ha.2 i (mem_univ _)))))
  refine ⟨sub_nonneg.mp (h.symm ▸ Finset.sum_nonneg hd : 0 ≤ L - reward y p z 0 1),?_⟩
  intro heq i hi
  have hh := (Finset.sum_eq_zero_iff_of_nonneg hd).mp
    (h.symm.trans (sub_eq_zero.mpr heq.symm)) i (Finset.mem_univ i)
  have hw := (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hi.ne')).trans (he i hi)
  refine ⟨mem_univ _,fun j hj => (ha.2 j hj).trans ?_⟩
  exact (log_le_log_iff (mul_pos (leader_pos hp ha) (exp_pos _))
    (mul_pos (hs i hi) (exp_pos _))).mp hw.le

variable [Nonempty I]

theorem optimal (hu : u.Valid R) (hz : Regular R u.base z) (hy : y ∈ simplex univ)
    (hs : ∀ i, 0 < y i → 0 < u.base i) :
    0 ≤ advantage u z y ∧ (advantage u z y = 0 → u.resolve z = y ∨
      (u.regime = ⊤ ∧ ∀ i, 0 < y i → i ∈ leaders u.base z)) := by
  have hx := Pattern.resolve_mem hu hz
  cases u with
  | bounded c p =>
    have h := soft hu.2 c z hy hs
    exact ⟨h.1,fun he => Or.inl (h.2 he)⟩
  | diverging p q =>
    obtain ⟨a,ha⟩ := face_nonempty univ_nonempty (weighted p z)
    let x := (leaders p z).indicator q
    have he : reward x p z 0 1 = log (weighted p z a) := by
      have hw : ∀ i, x i * log (p i) + x i * z i = x i * log (weighted p z a) := by
        intro i
        by_cases hi : i ∈ leaders p z
        · rw [← mul_add,← face_eq hi ha,weighted,
            log_mul (leader_pos hu.1 hi).ne' (exp_pos _).ne',log_exp]
        simp [x,indicator_of_notMem hi]
      simp only [reward,zero_mul,zero_add,one_mul,score,comp_apply,
        ← Finset.sum_add_distrib,hw,← Finset.sum_mul]
      exact (congrArg (· * _) hx.2.1).trans (one_mul _)
    obtain ⟨h₁,h₂⟩ := hard hu.1 hy hs ha
    exact ⟨sub_nonneg.mpr (h₁.trans_eq he.symm),fun h =>
      Or.inr ⟨rfl,h₂ ((sub_eq_zero.mp h).symm.trans he)⟩⟩

def det (u v : Pattern I) := heat u * amplitude v - heat v * amplitude u

def offset (u v : Pattern I) (i : I) :=
  amplitude v * log (u.base i) - amplitude u * log (v.base i)

def value (u v : Pattern I) (x : I → ℝ) :=
  det u v * uncertainty x + score x (offset u v)

omit [Nonempty I] in
theorem value_eq (u v : Pattern I) (x : I → ℝ) :
    value u v x = det u v * uncertainty x +
      (amplitude v * score x (log ∘ u.base) - amplitude u * score x (log ∘ v.base)) := by
  simp only [value,score,offset,comp_apply,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,
    mul_left_comm (x _) (amplitude _)]

omit [Nonempty I] in
/-- The two opportunities to improve the allocation have the same
noise with opposite signs after rescaling. -/
theorem cancel (u v : Pattern I) (z : I → ℝ) :
    value u v (u.resolve z) - value u v (v.resolve z) =
      amplitude v * advantage u z (v.resolve z) +
        amplitude u * advantage v z (u.resolve z) := by
  simp only [value_eq,advantage,reward,det]
  ring

variable {Q : Measure (I → ℝ)} [IsProbabilityMeasure Q]

theorem integrate (H : RegularLaw R Q) (hu : u.Valid R) (f g : Pattern I) :
    Integrable (fun z => value f g (u.resolve z)) Q ∧
    ∫ z, value f g (u.resolve z) ∂Q = det f g * remaining Q u.resolve +
      score (center Q u) (offset f g) := by
  have hy := H.output hu (subset_univ _)
  have hi (i) := (integrable_coord u.measurable.aemeasurable hy i).mul_const (offset f g i)
  have hs : Integrable (fun z => score (u.resolve z) (offset f g)) Q :=
    integrable_finsetSum _ fun i _ => hi i
  have hh : Integrable (fun z => uncertainty (u.resolve z)) Q := by
    obtain ⟨M,hM⟩ := (compact_simplex (I := I) univ).exists_bound_of_continuousOn
      uncertainty_continuous.continuousOn
    exact Integrable.of_bound (uncertainty_continuous.measurable.comp
      u.measurable).aestronglyMeasurable M (hy.mono fun z => hM _)
  refine ⟨(hh.const_mul _).add hs,?_⟩
  simp only [value]
  rw [integral_add (hh.const_mul _) hs,integral_const_mul]
  simp only [score,integral_finsetSum _ (fun i _ => hi i),integral_mul_const,
    center,average,remaining]

theorem exchange (H : RegularLaw R Q) (hu : u.Valid R) (hv : v.Valid R)
    (hm : center Q u = center Q v) :
    ∀ᵐ z ∂Q, 0 ≤ advantage u z (v.resolve z) ∧
      (advantage u z (v.resolve z) = 0 → u.resolve z = v.resolve z ∨
        (u.regime = ⊤ ∧ ∀ i, 0 < v.resolve z i → i ∈ leaders u.base z)) := by
  have hy := H.output hv (subset_univ _)
  have hx := H.mean hu (Subset.rfl : {i | 0 < u.base i} ⊆ _)
  filter_upwards [H u.base,hy,ae_positive v.measurable.aemeasurable hy] with z hz h hy'
  apply optimal hu hz h
  intro i hi
  apply hx.2.2
  change 0 < center Q u i
  rw [hm]
  exact hy' i hi

omit [Nonempty I] in
theorem amplitude_nonneg (hu : u.Valid R) : 0 ≤ amplitude u := by
  cases u with
  | bounded _ _ => exact hu.1
  | diverging _ _ => exact zero_le_one

theorem integrated (H : RegularLaw R Q) (hu : u.Valid R) (hv : v.Valid R)
    (hm : center Q u = center Q v) :
    0 ≤ det u v * (remaining Q u.resolve - remaining Q v.resolve) ∧
    (det u v * (remaining Q u.resolve - remaining Q v.resolve) = 0 → 0 < amplitude v →
      ∀ᵐ z ∂Q, advantage u z (v.resolve z) = 0) := by
  let d z := value u v (u.resolve z) - value u v (v.resolve z)
  obtain ⟨hx,hx'⟩ := integrate H hu u v
  obtain ⟨hy,hy'⟩ := integrate H hv u v
  have he : ∫ z, d z ∂Q = det u v * (remaining Q u.resolve - remaining Q v.resolve) := by
    simp only [d, integral_sub hx hy, hx', hy', hm,add_sub_add_right_eq_sub,mul_sub]
  have ha := exchange H hu hv hm
  have hb := exchange H hv hu hm.symm
  have hd : 0 ≤ᵐ[Q] d := by
    filter_upwards [ha,hb] with z h₁ h₂
    exact (add_nonneg (mul_nonneg (amplitude_nonneg hv) h₁.1)
      (mul_nonneg (amplitude_nonneg hu) h₂.1)).trans_eq (cancel u v z).symm
  refine ⟨(integral_nonneg_of_ae hd).trans_eq he,fun h hpos => ?_⟩
  have hh := (integral_eq_zero_iff_of_nonneg_ae hd (hx.sub hy)).mp (he.trans h)
  filter_upwards [ha,hb,hh] with z h₁ h₂ hz
  apply le_antisymm _ h₁.1
  have hl : amplitude v * advantage u z (v.resolve z) ≤ 0 :=
    (le_add_of_nonneg_right (mul_nonneg (amplitude_nonneg hu) h₂.1)).trans_eq
      ((cancel u v z).symm.trans hz)
  exact nonpos_of_mul_nonpos_right hl hpos

omit [Nonempty I] in
theorem within_eq {i j : I} (hr : R i j) (p : I → ℝ) : within R p i = within R p j := by
  classical
  have hh (k) : R i k ↔ R j k :=
    ⟨R.trans' (R.symm' hr),R.trans' hr⟩
  ext k
  simp only [Calibration.within,hh]

/-- The mean also pins down which class wins on *each* sample
outside a null set. This requires equality in the deterministic
maximization problem, in addition to the conditional weights. -/
theorem joint_top (H : RegularLaw R Q) (hu : u.Valid R) (hv : v.Valid R)
    (hm : center Q u = center Q v) (ht : u.regime = ⊤) (ht' : v.regime = ⊤) :
    u.resolve =ᵐ[Q] v.resolve := by
  have hdet : det u v = 0 := by
    cases u <;> cases v <;> simp_all only [det,heat,zero_mul,sub_self,
      Pattern.regime,WithTop.coe_ne_top]
  have hpos : 0 < amplitude v := by
    cases v with
    | bounded _ _ => exact (WithTop.coe_ne_top ht').elim
    | diverging _ _ => exact one_pos
  have he := (integrated H hu hv hm).2 (by rw [hdet,zero_mul]) hpos
  have hx := H.conditional_weights hu ht
  have hy := H.conditional_weights hv ht'
  filter_upwards [exchange H hu hv hm,he,hx,hy,H u.base,H v.base] with z h hl hx' hy' hz hz'
  rcases h.2 hl with h | ⟨-,h⟩
  · exact h
  obtain ⟨i,hi⟩ := some_pos (Pattern.resolve_mem hu hz)
  obtain ⟨j,hj⟩ := some_pos (Pattern.resolve_mem hv hz')
  have hr : R i j := by
    cases u with
    | bounded _ _ => exact (WithTop.coe_ne_top ht).elim
    | diverging p q =>
      have ha : i ∈ leaders p z := by
        by_contra hn
        change 0 < (leaders p z).indicator q i at hi
        rw [indicator_of_notMem hn] at hi
        exact lt_irrefl _ hi
      have hb : j ∈ leaders p z := h j hj
      change Regular R p z at hz
      rw [hz.leaders_eq hu.1 ha] at hb
      exact hb.1
  rw [hx' i hi,hy' j hj,hm,within_eq hr]

omit [Nonempty I] in
theorem det_pos (hu : u.Valid R) (h : u.regime < v.regime) :
    0 < det u v ∧ 0 < amplitude v := by
  cases u with
  | diverging _ _ => exact (not_lt_of_ge le_top h).elim
  | bounded c p =>
    cases v with
    | bounded d q =>
      have hcd : c < d := WithTop.coe_lt_coe.mp h
      exact ⟨by simpa [det,heat,amplitude] using sub_pos.mpr hcd, hu.1.trans_lt hcd⟩
    | diverging _ _ => simp [det,heat,amplitude]

theorem compare (H : RegularLaw R Q) (hu : u.Valid R) (hv : v.Valid R)
    (hm : center Q u = center Q v) (h : u.regime < v.regime) :
    remaining Q v.resolve ≤ remaining Q u.resolve ∧
      (remaining Q v.resolve = remaining Q u.resolve → u.resolve =ᵐ[Q] v.resolve) := by
  obtain ⟨hd,hb⟩ := det_pos hu h
  obtain ⟨h₁,h₂⟩ := integrated H hu hv hm
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right h₁ hd),fun he => ?_⟩
  have ha := h₂ (by rw [he,sub_self,mul_zero]) hb
  filter_upwards [exchange H hu hv hm,ha] with z h₁' h₂'
  exact (h₁'.2 h₂').resolve_right fun ht => (not_lt_of_ge le_top (ht.1 ▸ h))

end Comparison

variable [Nonempty I] {Q : Measure (I → ℝ)} [IsProbabilityMeasure Q]

/-- At fixed scale a single unconditional draw also identifies the
coupling of the weights with the driving scores. -/
theorem RegularLaw.coupling (H : RegularLaw R Q) (hu : u.Valid R) (hv : v.Valid R)
    (he : u.regime = v.regime) (hm : center Q u = center Q v) :
    u.resolve =ᵐ[Q] v.resolve := by
  by_cases ht : u.regime = ⊤
  · exact Comparison.joint_top H hu hv hm ht (he.symm.trans ht)
  cases u with
  | diverging _ _ => exact (ht rfl).elim
  | bounded c p =>
    cases v with
    | diverging _ _ => exact (ht he).elim
    | bounded d q =>
      obtain rfl := WithTop.coe_eq_coe.mp he
      obtain rfl := finite_identify hu.2 hv.2 hm
      rfl

/-- No knowledge of the noise scale is necessary if one also knows
the conditional entropy of a single draw. -/
theorem RegularLaw.recover (H : RegularLaw R Q) (hu : u.Valid R) (hv : v.Valid R)
    (hm : center Q u = center Q v) (he : remaining Q u.resolve = remaining Q v.resolve) :
    u.resolve =ᵐ[Q] v.resolve := by
  rcases lt_trichotomy u.regime v.regime with h|h|h
  · exact (Comparison.compare H hu hv hm h).2 he.symm
  · exact H.coupling hu hv h hm
  · exact ((Comparison.compare H hv hu hm.symm h).2 he).symm

omit [Fintype I] [Nonempty I] in
theorem RegularLaw.constant_difference (H : RegularLaw R Q) {i j : I} {c : ℝ}
    (h : ∀ᵐ z ∂Q, z i - z j = c) : R i j := by
  obtain ⟨a,ha⟩ := h.exists
  let p k := exp (-a k)
  obtain ⟨z,hz,he⟩ := ((H p).and h).exists
  refine (hz.2 i j (exp_pos _) (exp_pos _) ?_).1
  simp only [weighted,p,← exp_add]
  congr 1
  linarith

theorem RegularLaw.single_class (H : RegularLaw R Q) (hu : u.Valid R) (hv : v.Valid R)
    (h : u.regime < v.regime) (he : u.resolve =ᵐ[Q] v.resolve) :
    OneClass R (center Q u) := by
  cases u with
  | diverging _ _ => exact (not_lt_of_ge le_top h).elim
  | bounded c p =>
    intro i j hi hj
    have hp := hu.2
    have hi' := (center_pos hp Q c i).mp hi
    have hj' := (center_pos hp Q c j).mp hj
    cases v with
    | diverging r t =>
      obtain ⟨z,hz,he'⟩ := ((H r).and he).exists
      apply hz.oneClass hv.1 t i j
      · rw [show (leaders r z).indicator t = _ from he'.symm]
        exact (update_pos_iff hp _ _).mpr hi'
      · rw [show (leaders r z).indicator t = _ from he'.symm]
        exact (update_pos_iff hp _ _).mpr hj'
    | bounded d r =>
      have hcd : c < d := WithTop.coe_lt_coe.mp h
      apply H.constant_difference (c := (log (p i / p j) - log (r i / r j)) / (d - c))
      filter_upwards [he] with z hz
      change Cooling.update p (c • z) = Cooling.update r (d • z) at hz
      have hl := update_log_odds hp c z hi' hj'
      have hi'' := (update_pos_iff hp (c • z) i).mpr hi'
      have hj'' := (update_pos_iff hp (c • z) j).mpr hj'
      rw [hz] at hi'' hj'' hl
      rw [update_log_odds hv.2 d z ((update_pos_iff hv.2 _ _).mp hi'')
        ((update_pos_iff hv.2 _ _).mp hj'')] at hl
      apply (eq_div_iff (sub_pos.mpr hcd).ne').mpr
      linarith

/-- Increasing the noise at fixed unconditional label frequencies
strictly decreases the conditional entropy, unless all positive
labels have exactly the same random score. -/
theorem RegularLaw.strict_entropy (H : RegularLaw R Q) (hu : u.Valid R) (hv : v.Valid R)
    (hm : center Q u = center Q v) (h : u.regime < v.regime)
    (hn : ¬ OneClass R (center Q u)) : remaining Q v.resolve < remaining Q u.resolve := by
  obtain ⟨hl,he⟩ := Comparison.compare H hu hv hm h
  exact hl.lt_of_ne fun hh => hn (H.single_class hu hv h (he hh))


omit [Nonempty I] in
/-- Expected entropy is a bounded continuous test on probability
vectors, including the boundary of the simplex. -/
theorem remaining_limit {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → I → ℝ} {W : Ω' → I → ℝ}
    (hY : ∀ n, ∀ᵐ ω ∂P, Y n ω ∈ simplex univ) (hW : ∀ᵐ z ∂μ, W z ∈ simplex univ)
    (h : TendstoInDistribution Y atTop W (fun _ => P) μ) :
    Tendsto (fun n => remaining P (Y n)) atTop (𝓝 (remaining μ W)) := by
  obtain ⟨M,hM⟩ := (compact_simplex (I := I) univ).exists_bound_of_continuousOn
    uncertainty_continuous.continuousOn
  let f : C((I → ℝ),ℝ) := ⟨fun x => max (-|M|) (min |M| (uncertainty x)),
    continuous_const.max (continuous_const.min uncertainty_continuous)⟩
  have hb x : f x ∈ Icc (-|M|) |M| := ⟨le_max_left _ _,
    max_le (neg_le_self (abs_nonneg _)) (min_le_left _ _)⟩
  let g := BoundedContinuousFunction.mkOfBound f (2 * |M|) fun x y => by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [(hb x).1,(hb x).2,(hb y).1,(hb y).2]
  have he (x) (hx : x ∈ simplex univ) : g x = uncertainty x := by
    have hl := abs_le.mp ((Real.norm_eq_abs _).symm.trans_le ((hM x hx).trans (le_abs_self M)))
    exact (congrArg (max (-|M|)) (min_eq_right hl.2)).trans (max_eq_right hl.1)
  have ht := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h g
  have hw : ∫ z, g (W z) ∂μ = remaining μ W := integral_congr_ae (hW.mono fun z => he (W z))
  rw [hw] at ht
  exact ht.congr fun n => integral_congr_ae ((hY n).mono fun ω => he (Y n ω))

end Rati.SLT.Phase.Calibration
