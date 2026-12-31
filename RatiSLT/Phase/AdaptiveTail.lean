/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Sequential

/-!
# A lower tail for prediction with a finite menu of fair scores

At every date choose a centered, nonzero integrable observation
function using only the past. The scaled account has a lower tail at
every fixed level, uniformly over these choices. The quantitative
statement is an expected positive part bound on the square-root scale.

A bounded predictable change of density favors negative increments.
Stop the change when its density crosses a constant. The density has
bounded second moment, so an appreciable fraction of it is still active
at every date. This costs no exponential moments of the observations
themselves.
-/

noncomputable section
namespace Rati.SLT.Phase.Sequential

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

namespace Tail

variable {I X Ω : Type*} [Finite I] [mx : MeasurableSpace X] [m : MeasurableSpace Ω]
  {q : Measure X} {P : Measure Ω}
  {Xs : ℕ → Ω → X} {hiid : IsIIDSample q Xs P}
  {u : ℕ → Ω → I} {g v : I → X → ℝ} {w : Ω → ℝ}
  {n : ℕ} {c t K δ : ℝ}

def Picks (hiid : IsIIDSample q Xs P) (u : ℕ → Ω → I) :=
  ∀ n i, MeasurableSet[past hiid n] {ω | u n ω = i}

/-- Accumulated (unscaled) earnings. -/
def account (u : ℕ → Ω → I) (g : I → X → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  ∑ k ∈ Finset.range n, g (u k ω) (Xs k ω)

theorem Picks.measurable (h : Picks hiid u) (hg : ∀ i, Measurable (g i))
    {k : ℕ} (hk : k < n) :
    Measurable[past hiid n] (fun ω => g (u k ω) (Xs k ω)) := by
  classical
  let := Fintype.ofFinite I
  have he : (fun ω => g (u k ω) (Xs k ω)) =
      fun ω => ∑ i, if u k ω = i then g i (Xs k ω) else 0 := by
    funext ω
    simp
  rw [he]
  let : MeasurableSpace Ω := past hiid n
  exact Finset.measurable_fun_sum _ fun i _ => Measurable.ite
    ((past hiid).mono hk.le _ (h k i)) ((hg i).comp (observed hiid hk)) measurable_const

theorem Picks.adapted (h : Picks hiid u) (hg : ∀ i, Measurable (g i)) (n) :
    Measurable[past hiid n] (account u g Xs n) :=
  Finset.measurable_fun_sum _ fun _ hk => h.measurable hg (Finset.mem_range.mp hk)

omit [Finite I] in
/-- Integrating a selected score against a past-measurable weight. -/
theorem Picks.update [Fintype I] (h : Picks hiid u) (hg : ∀ i, Measurable (g i))
    (hi : ∀ i, Integrable (g i) q) (hm : Measurable[past hiid n] w) (hw : Integrable w P) :
    Integrable (fun ω => w ω * g (u n ω) (Xs n ω)) P ∧
      (∫ ω, w ω * g (u n ω) (Xs n ω) ∂P) =
        ∑ i, (∫ ω, {z | u n z = i}.indicator w ω ∂P) * ∫ x, g i x ∂q := by
  classical
  let W i := {z | u n z = i}.indicator w
  have hW (i) : Integrable (W i) P := hw.indicator ((past hiid).le n _ (h n i))
  have hU (i) : Integrable (g i ∘ Xs n) P :=
    (hiid.measurePreserving n).integrable_comp_of_integrable (hi i)
  have hd (i) : IndepFun (W i) (g i ∘ Xs n) P :=
    new_factor hiid n (hg i) (hm.indicator (h n i))
  have he : (fun ω => w ω * g (u n ω) (Xs n ω)) =
      fun ω => ∑ i, (W i * (g i ∘ Xs n)) ω := by
    funext ω
    simp [W,indicator,ite_mul]
  rw [he]
  have hI (i) (_ : i ∈ Finset.univ) := (hd i).integrable_mul (hW i) (hU i)
  refine ⟨integrable_finsetSum _ hI,?_⟩
  rw [integral_finsetSum _ hI]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hd i).integral_mul_eq_mul_integral (hW i).aestronglyMeasurable
    (hU i).aestronglyMeasurable]
  have hu : ∫ ω, (g i ∘ Xs n) ω ∂P = ∫ x, g i x ∂q := by
    rw [Function.comp_def,← integral_map (hiid.measurePreserving n).measurable.aemeasurable
      (hg i).aestronglyMeasurable,(hiid.measurePreserving n).map_eq]
  rw [hu]

theorem Picks.fair (h : Picks hiid u) (hg : ∀ i, Measurable (g i))
    (hi : ∀ i, Integrable (g i) q) (he : ∀ i, ∫ x, g i x ∂q = 0)
    (hm : Measurable[past hiid n] w) (hw : Integrable w P) :
    Integrable (fun ω => w ω * g (u n ω) (Xs n ω)) P ∧
      (∫ ω, w ω * g (u n ω) (Xs n ω) ∂P) = 0 := by
  let := Fintype.ofFinite I
  obtain ⟨hi',hh⟩ := h.update hg hi hm hw
  exact ⟨hi',by rw [hh]; simp [he]⟩

theorem Picks.le (h : Picks hiid u) (hg : ∀ i, Measurable (g i))
    (hi : ∀ i, Integrable (g i) q) (hc : ∀ i, (∫ x, g i x ∂q) ≤ c)
    (hm : Measurable[past hiid n] w) (hw : Integrable w P) (hp : ∀ ω, 0 ≤ w ω) :
    Integrable (fun ω => w ω * g (u n ω) (Xs n ω)) P ∧
      (∫ ω, w ω * g (u n ω) (Xs n ω) ∂P) ≤ (∫ ω, w ω ∂P) * c := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨hi',hh⟩ := h.update hg hi hm hw
  refine ⟨hi',?_⟩
  have he : (∫ ω, w ω ∂P) = ∑ i, ∫ ω, {z | u n z = i}.indicator w ω ∂P := by
    rw [← integral_finsetSum _ fun i _ => hw.indicator ((past hiid).le n _ (h n i))]
    exact integral_congr_ae (.of_forall fun ω => by simp [indicator])
  rw [hh,he,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i)
    (integral_nonneg fun ω => indicator_nonneg (fun ω _ => hp ω) ω)

theorem Picks.integrable [IsProbabilityMeasure P] (h : Picks hiid u) (hg : ∀ i, Measurable (g i))
    (hi : ∀ i, Integrable (g i) q) (n : ℕ) : Integrable (account u g Xs n) P := by
  let := Fintype.ofFinite I
  refine integrable_finsetSum _ fun k _ => ?_
  simpa only [one_mul] using
    (h.update hg hi (n := k) measurable_const (integrable_const (1 : ℝ))).1

/-- A simultaneous bounded tilt of a finite menu of centered scores. -/
structure Tilt (q : Measure X) (g v : I → X → ℝ) (δ : ℝ) : Prop where
  mg : ∀ i, Measurable (g i)
  ig : ∀ i, Integrable (g i) q
  eg : ∀ i, ∫ x, g i x ∂q = 0
  mv : ∀ i, Measurable (v i)
  bound : ∀ i x, |v i x| ≤ 1
  ev : ∀ i, ∫ x, v i x ∂q = 0
  cross : ∀ i, (∫ x, v i x * g i x ∂q) ≤ -δ
  positive : 0 < δ

variable [IsProbabilityMeasure q]

omit [Finite I] in
theorem Tilt.iv (h : Tilt q g v δ) (i) : Integrable (v i) q :=
  (integrable_const (1 : ℝ)).mono' (h.mv i).aestronglyMeasurable
    (.of_forall fun x => by simpa using h.bound i x)

omit [Finite I] [IsProbabilityMeasure q] in
theorem Tilt.igv (h : Tilt q g v δ) (i) : Integrable (fun x => v i x * g i x) q :=
  (h.ig i).bdd_mul (c := 1) (h.mv i).aestronglyMeasurable
    (.of_forall fun x => by simpa using h.bound i x)

/-- Favoring one sign suffices, including with heavy tails. -/
theorem tilt [Nonempty I] (hg : ∀ i, Measurable (g i)) (hi : ∀ i, Integrable (g i) q)
    (he : ∀ i, ∫ x, g i x ∂q = 0) (hn : ∀ i, ¬ g i =ᵐ[q] 0) :
    ∃ v δ, Tilt q g v δ := by
  let := Fintype.ofFinite I
  let y (i) (x) : ℝ := if 0 < g i x then 1 else 0
  have my (i) : Measurable (y i) :=
    Measurable.ite (measurableSet_lt measurable_const (hg i)) measurable_const measurable_const
  have by' (i) (x) : y i x ∈ Icc 0 1 := by unfold y; split <;> simp
  have ay (i) : ∀ᵐ x ∂q, ‖y i x‖ ≤ 1 := .of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (by' i x).1]
    exact (by' i x).2
  have iy (i) : Integrable (y i) q :=
    (integrable_const (1 : ℝ)).mono' (my i).aestronglyMeasurable (ay i)
  let p i := ∫ x, y i x ∂q
  have pp (i) : p i ∈ Icc 0 1 := by
    refine ⟨integral_nonneg fun x => (by' i x).1,?_⟩
    simpa [p] using integral_mono (iy i) (integrable_const 1) fun x => (by' i x).2
  have ip (i) := (hi i).bdd_mul (my i).aestronglyMeasurable (ay i)
  let d i := ∫ x, y i x * g i x ∂q
  have pd (i) : 0 < d i := by
    have h0 (x) : 0 ≤ y i x * g i x := by
      unfold y
      split <;> simp only [one_mul,zero_mul] <;> linarith
    refine (integral_nonneg h0).lt_of_ne fun h => hn i ?_
    have hu := (integral_eq_zero_iff_of_nonneg_ae (.of_forall h0) (ip i)).mp h.symm
    have hv : 0 ≤ᵐ[q] -g i := by
      filter_upwards [hu] with x hx
      change y i x * g i x = 0 at hx
      simp only [Pi.zero_apply,Pi.neg_apply,neg_nonneg]
      by_contra! h
      simp [y,h,h.ne'] at hx
    have hw := (integral_eq_zero_iff_of_nonneg_ae hv (hi i).neg).mp
      (by simp only [Pi.neg_apply,integral_neg,he,neg_zero])
    filter_upwards [hw] with x hx
    simpa using hx
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_min_image d Finset.univ_nonempty
  refine ⟨fun i x => p i - y i x, d a, hg, hi, he,
    fun i => measurable_const.sub (my i),?_,?_,?_,pd a⟩
  · exact fun i x => abs_le.mpr ⟨by linarith [(pp i).1,(by' i x).2],
      by linarith [(pp i).2,(by' i x).1]⟩
  · intro i
    rw [integral_sub (integrable_const _) (iy i)]
    simp [p]
  · intro i
    simp_rw [sub_mul]
    rw [integral_sub ((hi i).const_mul _) (ip i),integral_const_mul,he,mul_zero,zero_sub]
    exact neg_le_neg (ha i (Finset.mem_univ _))

def active (K x : ℝ) := if x ≤ K then x else 0

/-- Stopped product density. -/
def weight (u : ℕ → Ω → I) (v : I → X → ℝ) (Xs : ℕ → Ω → X)
    (t K : ℝ) : ℕ → Ω → ℝ
  | 0, _ => 1
  | k+1, ω => weight u v Xs t K k ω +
    t * active K (weight u v Xs t K k ω) * v (u k ω) (Xs k ω)

/-- Admissible density parameters. -/
structure Change (hiid : IsIIDSample q Xs P) (u : ℕ → Ω → I)
    (g v : I → X → ℝ) (δ t K : ℝ) : Prop extends Tilt q g v δ where
  picks : Picks hiid u
  step : t ∈ Icc 0 1
  cap : 1 ≤ K

namespace Change

variable (h : Change hiid u g v δ t K)

local notation "D" => weight u v Xs t K
local notation "A" => (fun k ω => active K (D k ω))
local notation "M" => account u g Xs

include h
section
omit [IsProbabilityMeasure q]

omit [Finite I] in
theorem bounds (k) (ω) : D k ω ∈ Icc 0 (2*K) := by
  induction k with
  | zero => simp [weight]; linarith [h.cap]
  | succ k ih =>
    rw [weight]
    by_cases hd : D k ω ≤ K
    · rw [active,ite_eq_left hd]
      obtain ⟨hl,hu⟩ := abs_le.mp (h.bound (u k ω) (Xs k ω))
      have ht := mul_nonneg h.step.1 ih.1
      have hh := mul_le_mul_of_nonneg_right h.step.2 ih.1
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hl ht],
        by linarith [mul_le_mul_of_nonneg_left hu ht]⟩
    · simpa only [active,ite_eq_right hd,mul_zero,zero_mul,add_zero] using ih

omit [Finite I] in
theorem a_bounds (k) (ω) : A k ω ∈ Icc 0 (D k ω) := by
  have hu := (h.bounds k ω).1
  dsimp only [active]
  split <;> simp [hu]

theorem measurable (k) : Measurable[past hiid k] (D k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hm := ih.mono ((past hiid).mono k.le_succ) le_rfl
    exact hm.add ((measurable_const.mul (Measurable.ite
      (measurableSet_le hm measurable_const) hm measurable_const)).mul
        (h.picks.measurable h.mv k.lt_succ_self))

theorem am (k) : Measurable[past hiid k] (A k) :=
  Measurable.ite (measurableSet_le (h.measurable k) measurable_const)
    (h.measurable k) measurable_const

theorem mul {f : Ω → ℝ} (hf : Integrable f P) (k) :
    Integrable (fun ω => D k ω * f ω) P :=
  hf.bdd_mul (c := 2*K) ((h.measurable k).mono ((past hiid).le k) le_rfl).aestronglyMeasurable
    (.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (h.bounds k ω).1]
      exact (h.bounds k ω).2)

theorem amul {f : Ω → ℝ} (hf : Integrable f P) (k) :
    Integrable (fun ω => A k ω * f ω) P :=
  hf.bdd_mul (c := 2*K) ((h.am k).mono ((past hiid).le k) le_rfl).aestronglyMeasurable
    (.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (h.a_bounds k ω).1]
      exact (h.a_bounds k ω).2.trans (h.bounds k ω).2)

variable [IsProbabilityMeasure P]

theorem integrable (k) : Integrable (D k) P := by
  simpa using h.mul (integrable_const (μ := P) (1 : ℝ)) k

theorem ai (k) : Integrable (A k) P := by
  simpa using h.amul (integrable_const (μ := P) (1 : ℝ)) k

theorem sq (k) : Integrable (fun ω => D k ω ^ 2) P := by
  simpa only [_root_.sq] using h.mul (h.integrable k) k

end

variable [IsProbabilityMeasure P]

theorem mean (k) : ∫ ω, D k ω ∂P = 1 := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    obtain ⟨hI,hE⟩ := h.picks.fair h.mv h.toTilt.iv h.ev
      (w := fun ω => t * A k ω) (measurable_const.mul (h.am k)) ((h.ai k).const_mul t)
    simp only [weight]
    rw [integral_add (h.integrable k) hI,ih,hE,add_zero]

theorem second (k) : (∫ ω, D k ω ^ 2 ∂P) ≤ exp (k * t ^ 2) := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    obtain ⟨hI,hE⟩ := h.picks.fair h.mv h.toTilt.iv h.ev
      (w := fun ω => 2*t * (D k ω * A k ω)) (measurable_const.mul ((h.measurable k).mul (h.am k)))
        ((h.mul (h.ai k) k).const_mul (2*t))
    have hJ := (h.sq k).const_mul (t ^ 2+1)
    refine (integral_mono (h.sq (k+1)) (hJ.add hI) ?_).trans ?_
    · intro ω
      simp only [Pi.add_apply,weight]
      have hh : |A k ω * v (u k ω) (Xs k ω)| ≤ |D k ω| := by
        rw [abs_mul,abs_of_nonneg (h.a_bounds k ω).1,abs_of_nonneg (h.bounds k ω).1]
        exact (mul_le_of_le_one_right (h.a_bounds k ω).1 (h.bound _ _)).trans
          (h.a_bounds k ω).2
      have hv := mul_le_mul_of_nonneg_left (sq_le_sq.mpr hh) (sq_nonneg t)
      linarith only [hv]
    · simp only [Pi.add_apply]
      rw [integral_add hJ hI,hE,add_zero,integral_const_mul,Nat.cast_succ,
        add_mul (k : ℝ),one_mul,add_comm ((k : ℝ) * t ^ 2),Real.exp_add]
      exact mul_le_mul (Real.add_one_le_exp _) ih
        (integral_nonneg fun ω => sq_nonneg _) (Real.exp_pos _).le

theorem retained {k : ℕ} (hk : 2 * exp (k * t ^ 2) ≤ K) :
    1/2 ≤ ∫ ω, A k ω ∂P := by
  have hK : 0 < K := by linarith [h.cap]
  have he : (∫ ω, D k ω ∂P) ≤ ∫ ω, A k ω + D k ω ^ 2 / K ∂P := by
    refine integral_mono (h.integrable k) ((h.ai k).add ((h.sq k).div_const K)) fun ω => ?_
    simp only [active]
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i hd
      rw [zero_add,le_div_iff₀ hK]
      exact (mul_le_mul_of_nonneg_left (le_of_not_ge hd) (h.bounds k ω).1).trans_eq
        (_root_.sq _).symm
  rw [h.mean,integral_add (h.ai k) ((h.sq k).div_const K),integral_div] at he
  have hv : (∫ ω, D k ω ^ 2 ∂P) / K ≤ 1/2 := by
    rw [div_le_iff₀ hK]
    linarith [h.second k]
  linarith

/-- The amount of negative drift created by this change of measure. -/
theorem drift {k : ℕ} (hk : 2 * exp (k * t ^ 2) ≤ K) :
    (∫ ω, D k ω * M k ω ∂P) ≤ -(k : ℝ) * (t*δ/2) := by
  induction k with
  | zero => simp [account]
  | succ k ih =>
    have hk' : 2 * exp (k * t ^ 2) ≤ K := by
      refine le_trans (b := 2 * exp (((k+1 : ℕ) : ℝ) * t ^ 2)) ?_ hk
      gcongr
      exact Nat.le_succ k
    have hm := h.picks.adapted h.mg k
    have hi := h.picks.integrable h.mg h.ig k
    obtain ⟨hI,hE⟩ := h.picks.fair h.mg h.ig h.eg (h.measurable k) (h.integrable k)
    obtain ⟨hJ,hF⟩ := h.picks.fair h.mv h.toTilt.iv h.ev
      (w := fun ω => t * (A k ω * M k ω))
      (measurable_const.mul ((h.am k).mul hm)) ((h.amul hi k).const_mul t)
    obtain ⟨hL,hG⟩ := h.picks.le (g := fun i x => v i x * g i x)
      (fun i => (h.mv i).mul (h.mg i)) h.toTilt.igv h.cross
      (w := fun ω => t * A k ω) (measurable_const.mul (h.am k)) ((h.ai k).const_mul t)
      (fun ω => mul_nonneg h.step.1 (h.a_bounds k ω).1)
    rw [integral_const_mul] at hG
    have hDM := h.mul hi k
    have he : ∀ ω, D (k+1) ω * M (k+1) ω =
        D k ω * M k ω + D k ω * g (u k ω) (Xs k ω) +
        t * (A k ω * M k ω) * v (u k ω) (Xs k ω) +
        t * A k ω * (v (u k ω) (Xs k ω) * g (u k ω) (Xs k ω)) := by
      intro ω
      simp only [weight,account,Finset.sum_range_succ]
      ring
    simp_rw [he]
    erw [integral_add ((hDM.add hI).add hJ) hL,integral_add (hDM.add hI) hJ,
      integral_add hDM hI,hE,hF,Nat.cast_succ]
    linarith only [ih hk',hG,
      mul_le_mul_of_nonneg_left (h.retained hk') (mul_nonneg h.step.1 h.positive.le)]

theorem lower {k : ℕ} (hk : 2 * exp (k * t ^ 2) ≤ K) (R : ℝ) :
    k * (t*δ/2) / √k - R ≤
      2 * K * ∫ ω, max 0 (-M k ω / √k - R) ∂P := by
  have hi := h.picks.integrable h.mg h.ig k
  have hM := h.mul hi k
  have hL : Integrable (fun ω => -(D k ω * M k ω) / √k) P := hM.neg.div_const _
  have hR : Integrable (fun ω => D k ω * R) P := (h.integrable k).mul_const _
  have hU : Integrable (fun ω => max 0 (-M k ω / √k - R)) P :=
    (integrable_const 0).sup ((hi.neg.div_const _).sub (integrable_const _))
  have hb : (∫ ω, -(D k ω * M k ω) / √k - D k ω * R ∂P) ≤
      ∫ ω, 2*K * max 0 (-M k ω / √k - R) ∂P := by
    refine integral_mono (hL.sub hR) (hU.const_mul _) fun ω => ?_
    change -(D k ω * M k ω) / √k - D k ω * R ≤ 2*K * max 0 (-M k ω / √k - R)
    calc
      _ = D k ω * (-M k ω / √k - R) := by ring
      _ ≤ D k ω * max 0 (-M k ω / √k - R) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (h.bounds k ω).1
      _ ≤ _ := mul_le_mul_of_nonneg_right (h.bounds k ω).2 (le_max_left _ _)
  rw [integral_sub hL hR,integral_div,integral_neg,integral_mul_const,h.mean,one_mul,
    integral_const_mul] at hb
  refine le_trans (sub_le_sub ?_ le_rfl) hb
  exact div_le_div_of_nonneg_right (by linarith [h.drift hk]) (Real.sqrt_nonneg _)

end Change

/-- No predictable choice can avoid a fixed downside on the square-root
scale. The level, lower bound and starting time are independent of the
policy. The finite menu may contain unbounded, merely integrable scores. -/
theorem lower_tail [Nonempty I] [IsProbabilityMeasure P] (hiid : IsIIDSample q Xs P)
    (hg : ∀ i, Measurable (g i)) (hi : ∀ i, Integrable (g i) q)
    (he : ∀ i, ∫ x, g i x ∂q = 0) (hn : ∀ i, ¬ g i =ᵐ[q] 0)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k : ℕ in atTop, ∀ u : ℕ → Ω → I, Picks hiid u →
      ε ≤ ∫ ω, max 0 (-account u g Xs k ω / √k - R) ∂P := by
  obtain ⟨v,δ,h⟩ := tilt hg hi he hn
  let L := 2 * (R+1) / δ
  have hp := h.positive
  have hL : 0 < L := by unfold L; positivity
  let K := 2 * exp (L^2)
  have hK : 1 ≤ K := by
    unfold K
    linarith [Real.add_one_le_exp (L^2),sq_nonneg L]
  have hP : 0 < 2*K := by linarith
  refine ⟨1 / (2*K), by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (L^2))]
    with k hk
  intro u hu
  have hk' : 0 < (k : ℝ) := (sq_pos_of_pos hL).trans_le hk
  have hs := sqrt_pos_of_pos hk'
  let t := L / √k
  have hc : Change hiid u g v δ t K := by
    refine ⟨h,hu,⟨div_nonneg hL.le hs.le, (div_le_one hs).mpr ?_⟩,hK⟩
    exact Real.le_sqrt_of_sq_le hk
  have ht : k * t ^ 2 = L ^ 2 := by
    rw [show t = L / √k from rfl,div_pow,sq_sqrt hk'.le]
    field_simp
  have heq : k * (t*δ/2) / √k - R = 1 := by
    unfold t L
    field_simp
    rw [sq_sqrt hk'.le]
    ring
  rw [div_le_iff₀' hP,← heq]
  exact hc.lower (by rw [ht]) R

end Tail

end Rati.SLT.Phase.Sequential
