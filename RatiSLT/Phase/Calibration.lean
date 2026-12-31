/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Cooling

/-!
# Prescribing the mean of a random finite posterior

A deterministic additive shift of log weights calibrates their
expected Gibbs distribution to any target positive on a given face.
No moment or tail assumptions on the random scores are necessary.
We optimize the *change* in expected log evidence in a sufficiently
large compact box. Coordinate moves there suffice. We also determine
the shift up to an irrelevant common constant.

At every scale of the cooling classification this realizes every
possible mean posterior. At fixed scale the mean in turn determines
the full law, including in the diverging regime with singular noise.
-/

noncomputable section
namespace Rati.SLT.Phase.Calibration

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Gibbs
variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {A : Set I} {Z : Ω → I → ℝ} {p : I → ℝ}

def partition (A : Set I) (v : I → ℝ) := log (∑ i, weight A v i)

theorem compare (ha : A.Nonempty) (u v : I → ℝ) {c : ℝ} (h : ∀ i ∈ A, u i ≤ v i + c) :
    partition A u ≤ partition A v + c := by
  rw [partition,partition,log_le_iff_le_exp (total_pos ha _),exp_add,
    exp_log (total_pos ha _), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ A
  · simp only [weight,ite_eq_left hi,← exp_add,exp_le_exp]
    exact h i hi
  simp only [weight,ite_eq_right hi,zero_mul,le_refl]

theorem partition_shift (ha : A.Nonempty) (u v : I → ℝ) {c : ℝ}
    (h : ∀ i ∈ A, u i = v i + c) : partition A u = partition A v + c := by
  refine le_antisymm (compare ha u v fun i hi => (h i hi).le) ?_
  have hh := compare ha v u (c := -c) (fun i hi => by rw [h i hi,add_neg_cancel_right])
  linarith

theorem lipschitz (ha : A.Nonempty) (z : I → ℝ) :
    LipschitzWith 1 (fun v => partition A (z + v)) := by
  have hh (u v : I → ℝ) : partition A (z + u) ≤ partition A (z + v) + dist u v := by
    apply compare ha
    intro i _
    rw [Pi.add_apply,Pi.add_apply,add_assoc]
    have he := dist_le_pi_dist u v i
    rw [Real.dist_eq] at he
    linarith [(abs_le.mp he).2]
  refine LipschitzWith.mk_one fun x y => ?_
  rw [Real.dist_eq,abs_le]
  have hx := hh x y
  have hy := hh y x
  rw [dist_comm y] at hy
  constructor <;> linarith

theorem continuous (ha : A.Nonempty) : Continuous (partition A) := by
  simpa only [zero_add] using (lipschitz ha 0).continuous

/-- A bound on the change in the log evidence when the score of one
label is increased by d. Negative d is allowed. -/
theorem increment (ha : A.Nonempty) (u v : I → ℝ) (i : I) (d : ℝ)
    (hi : u i = v i + d) (he : ∀ j, j ≠ i → u j = v j) :
    partition A u - partition A v ≤ (exp d - 1) * Gibbs.law A v i := by
  have hh : (∑ j, weight A u j) - (∑ j, weight A v j) = (exp d - 1) * weight A v i := by
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · by_cases hm : i ∈ A
      · simp only [weight,ite_eq_left hm,hi,exp_add]
        ring
      simp [weight,hm]
    · intro j _ hj
      simp only [weight,he j hj,sub_self]
    simp
  rw [partition,partition,← log_div (total_pos ha _).ne' (total_pos ha _).ne']
  refine (log_le_sub_one_of_pos (div_pos (total_pos ha _) (total_pos ha _))).trans ?_
  rw [div_sub_one (total_pos ha _).ne',hh,Gibbs.law,mul_div_assoc]

/-- Relative log partition. Uniformly bounded in z for each v. -/
def changeLog (A : Set I) (v z : I → ℝ) :=
  partition A (z + v) - partition A z

theorem integrable_changeLog (ha : A.Nonempty) (hZ : AEMeasurable Z P) (v : I → ℝ) :
    Integrable (fun ω => changeLog A v (Z ω)) P := by
  have hc : Continuous (changeLog A v) :=
    ((continuous ha).comp (continuous_id.add continuous_const)).sub (continuous ha)
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable hZ).aestronglyMeasurable ‖v‖ ?_
  filter_upwards with ω
  simpa [changeLog,dist_eq_norm_sub] using
    (lipschitz ha (Z ω)).dist_le_mul v 0

theorem integrable_law (ha : A.Nonempty) (hZ : AEMeasurable Z P) (i : I) :
    Integrable (fun ω => Gibbs.law A (Z ω) i) P := by
  have hm := ((continuous_apply i).comp (Gibbs.continuous ha)).measurable.comp_aemeasurable hZ
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (Gibbs.nonneg ..)]
  exact Gibbs.le_one ha _ _

def potential (A : Set I) (Z : Ω → I → ℝ) (P : Measure Ω) (p v : I → ℝ) :=
  (∫ ω, changeLog A v (Z ω) ∂P) - Gibbs.mean p v

theorem continuous_potential (ha : A.Nonempty) (hZ : AEMeasurable Z P) (p : I → ℝ) :
    Continuous (potential A Z P p) := by
  have h : LipschitzWith 1 (fun v => ∫ ω, changeLog A v (Z ω) ∂P) := by
    refine LipschitzWith.mk_one fun u v => ?_
    rw [dist_eq_norm_sub,← integral_sub (integrable_changeLog ha hZ u)
      (integrable_changeLog ha hZ v)]
    have hb (ω) : ‖changeLog A u (Z ω) - changeLog A v (Z ω)‖ ≤ dist u v := by
      rw [changeLog,changeLog,sub_sub_sub_cancel_right,← dist_eq_norm_sub]
      simpa using (lipschitz ha (Z ω)).dist_le_mul u v
    simpa using (norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ hb))
  exact h.continuous.sub (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_apply i))

theorem potential_shift (ha : A.Nonempty) (hZ : AEMeasurable Z P)
    (hp : p ∈ simplex A) {u v : I → ℝ} {c : ℝ}
    (h : ∀ i ∈ A, u i = v i + c) :
    potential A Z P p u = potential A Z P p v := by
  have he : (fun ω => changeLog A u (Z ω)) = fun ω => changeLog A v (Z ω) + c := by
    ext ω
    rw [changeLog,changeLog,partition_shift ha (Z ω + u) (Z ω + v)
      (c := c) (fun i hi => by simp only [Pi.add_apply,h i hi,add_assoc])]
    ring
  have hh (i) : p i * u i = p i * v i + p i * c := by
    by_cases hi : i ∈ A
    · rw [h i hi,mul_add]
    have hz := le_antisymm (le_of_not_gt fun h => hi (hp.2.2 h)) (hp.1 i)
    simp [hz]
  rw [potential,potential,he,integral_add (integrable_changeLog ha hZ v) (integrable_const _)]
  simp only [integral_const,probReal_univ,one_smul,Gibbs.mean,hh,Finset.sum_add_distrib,
    ← Finset.sum_mul,hp.2.1,one_mul,add_sub_add_right_eq_sub]

def shares (A : Set I) (Z : Ω → I → ℝ) (P : Measure Ω) (v : I → ℝ) (i : I) :=
  ∫ ω, Gibbs.law A (Z ω + v) i ∂P

theorem sum_shares (ha : A.Nonempty) (hZ : AEMeasurable Z P) (v : I → ℝ) :
    ∑ i, shares A Z P v i = 1 := by
  simp only [shares]
  rw [← integral_finsetSum _ (fun i _ => integrable_law ha (Z := fun ω => Z ω + v)
    (hZ.add aemeasurable_const) i)]
  simp [Gibbs.total ha]

theorem potential_incr (ha : A.Nonempty) (hZ : AEMeasurable Z P) (p v u : I → ℝ)
    (i : I) (d : ℝ) (hi : u i = v i + d) (he : ∀ j, j ≠ i → u j = v j) :
    potential A Z P p u - potential A Z P p v ≤
      (exp d - 1) * shares A Z P v i - p i * d := by
  have hl : Gibbs.mean p u - Gibbs.mean p v = p i * d := by
    rw [Gibbs.mean,Gibbs.mean,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · rw [hi,mul_add,add_sub_cancel_left]
    · exact fun j _ hj => by rw [he j hj,sub_self]
    simp
  rw [potential,potential, sub_sub_sub_comm,hl,sub_le_sub_iff_right,
    ← integral_sub (integrable_changeLog ha hZ u) (integrable_changeLog ha hZ v),
    shares,← integral_const_mul]
  refine integral_mono ((integrable_changeLog ha hZ u).sub (integrable_changeLog ha hZ v))
    ((integrable_law ha (hZ.add aemeasurable_const) i).const_mul _) ?_
  intro ω
  dsimp only [Pi.sub_apply]
  rw [changeLog, changeLog, sub_sub_sub_cancel_right]
  exact increment ha _ _ _ d (by simp only [Pi.add_apply,hi,add_assoc])
    fun j hj => by simp only [Pi.add_apply,he j hj]

/-- An overrepresented label admits a strict descent step of
arbitrarily small magnitude. This avoids differentiating under
the integral and makes the box constraint explicit. -/
theorem descent (ha : A.Nonempty) (hZ : AEMeasurable Z P) (hp : p ∈ simplex A)
    {v : I → ℝ} {i : I} (hi : p i < shares A Z P v i)
    {a : ℝ} (h : a < v i) :
    ∃ u : I → ℝ, a < u i ∧ u i < v i ∧ (∀ j, j ≠ i → u j = v j) ∧
      potential A Z P p u < potential A Z P p v := by
  classical
  have hb : ∀ᶠ d in 𝓝[>] (0:ℝ), p i * exp d < shares A Z P v i :=
    (((continuous_const (y := p i)).mul continuous_exp).continuousWithinAt.tendsto).eventually
      (gt_mem_nhds (by simpa using hi))
  obtain ⟨d,hd,he,ha'⟩ := (eventually_mem_nhdsWithin.and (hb.and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sub_pos.mpr h))))).exists
  change 0 < d at hd
  let u := Function.update v i (v i - d)
  have hui : u i = v i - d := Function.update_self ..
  have hu (j : I) (hj : j ≠ i) : u j = v j := Function.update_of_ne hj _ _
  refine ⟨u, by rw [hui]; linarith, by rw [hui]; linarith, hu, sub_neg.mp ?_⟩
  have hneg : exp (-d) - 1 < 0 := sub_neg.mpr (exp_lt_one_iff.mpr (by linarith))
  refine lt_of_le_of_lt (potential_incr ha hZ p v u i (-d) hui hu) (sub_neg.mpr ?_)
  refine (mul_lt_mul_of_neg_left he hneg).trans_le ?_
  rw [exp_neg,sub_mul,one_mul,mul_left_comm,inv_mul_cancel₀ (exp_pos d).ne',mul_one]
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp d) (hp.1 i)]

/-- A box width controlled only by differences of scores. -/
theorem boundary (hZ : AEMeasurable Z P) (hp : ∀ i ∈ A, 0 < p i) :
    ∃ M > (0:ℝ), ∀ i ∈ A, ∀ j ∈ A, ∀ v : I → ℝ,
      v i = -M → v j = 0 → shares A Z P v i < p i := by
  let G (i j : I) (n : ℕ) (ω : Ω) := min 1 (exp (Z ω i - Z ω j - n))
  have hm (i j : I) (n : ℕ) : AEStronglyMeasurable (G i j n) P := by
    have hc : Continuous (fun x : I → ℝ => min 1 (exp (x i - x j - n))) := by fun_prop
    exact (hc.measurable.comp_aemeasurable hZ).aestronglyMeasurable
  have hb (i j : I) n ω : ‖G i j n ω‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (show 0 ≤ G i j n ω from le_min zero_le_one (exp_pos _).le)]
    exact min_le_left _ _
  have hl (i j : I) : Tendsto (fun n => ∫ ω, G i j n ω ∂P) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := P)]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1) (hm i j)
      (integrable_const _) (fun n => ae_of_all _ (hb i j n))
    filter_upwards with ω
    have hx := tendsto_exp_atBot.comp ((tendsto_const_nhds (x := Z ω i - Z ω j)).add_atBot
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    simpa only [G,sub_eq_add_neg,comp_apply,min_eq_right zero_le_one] using
      (tendsto_const_nhds (x := (1:ℝ))).min hx
  have hw : ∀ᶠ n in atTop, ∀ i ∈ A, ∀ j, (∫ ω, G i j n ω ∂P) < p i :=
    eventually_all.mpr fun i => eventually_all.mpr fun hi => eventually_all.mpr fun j =>
      (hl i j).eventually_lt_const (hp i hi)
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and hw).exists
  refine ⟨n,by positivity,fun i hi j hj v hvi hvj => lt_of_le_of_lt
    (integral_mono (integrable_law ⟨i,hi⟩ (hZ.add aemeasurable_const) i)
      (Integrable.of_bound (hm i j n) 1 (ae_of_all _ (hb i j n))) ?_) (h i hi j)⟩
  intro ω
  dsimp only [G]
  refine le_min (Gibbs.le_one ⟨i,hi⟩ _ _) ?_
  rw [show Z ω i - Z ω j - n = (Z ω + v) i - (Z ω + v) j from by
    simp only [Pi.add_apply,hvi,hvj]; ring, ← Gibbs.odds hi hj]
  exact le_div_self (Gibbs.nonneg ..) (Gibbs.pos hj _) (Gibbs.le_one ⟨i,hi⟩ _ _)

/-- Exact mean calibration on any face. The weights of the random
Gibbs family need not have integrable logarithms, or even first
moments before normalization. -/
theorem prescribe (hZ : AEMeasurable Z P) (hp : p ∈ simplex A)
    (hpos : ∀ i ∈ A, 0 < p i) : ∃ v, shares A Z P v = p := by
  obtain ⟨k,hk⟩ := Cooling.some_pos (show p ∈ simplex univ from ⟨hp.1,hp.2.1,subset_univ _⟩)
  have ha : A.Nonempty := ⟨k,hp.2.2 hk⟩
  obtain ⟨M,hM,hb⟩ := boundary hZ hpos
  let B := Icc (fun _ : I => -M) (0 : I → ℝ)
  have hB : (0 : I → ℝ) ∈ B := ⟨fun _ => neg_nonpos.mpr hM.le,le_rfl⟩
  obtain ⟨v,hv,hv'⟩ := isCompact_Icc.exists_isMinOn (show B.Nonempty from ⟨_,hB⟩)
    (continuous_potential ha hZ p).continuousOn
  obtain ⟨j,hj,hmax⟩ := face_nonempty ha v
  let w := A.indicator (fun i => v i - v j)
  have he (i) (hi : i ∈ A) : w i = v i + (-v j) := indicator_of_mem hi _
  have hw : w ∈ B := by
    have hh (i : I) : w i ∈ Icc (-M) 0 := by
      by_cases hi : i ∈ A
      · rw [he i hi]
        exact ⟨le_trans (hv.1 i) (le_add_of_nonneg_right (neg_nonneg.mpr (hv.2 j))),
          sub_nonpos.mpr (hmax i hi)⟩
      rw [show w i = 0 from indicator_of_notMem hi _]
      exact ⟨neg_nonpos.mpr hM.le,le_rfl⟩
    exact ⟨fun i => (hh i).1, fun i => (hh i).2⟩
  have hmin : IsMinOn (potential A Z P p) B w := by
    intro u hu
    exact (potential_shift ha hZ hp he).le.trans (hv' hu)
  have hle (i) : shares A Z P w i ≤ p i := by
    by_cases hi : i ∈ A
    swap
    · simpa only [shares, Gibbs.zero hi, integral_zero] using hp.1 i
    by_contra! h
    have hd : -M < w i := lt_of_le_of_ne (hw.1 i) (fun eq =>
      (hb i hi j hj w eq.symm (by rw [he j hj,add_neg_cancel])).not_ge h.le)
    obtain ⟨u,h₁,h₂,hu,hlt⟩ := descent ha hZ hp h hd
    refine (hmin (a := u) ?_).not_gt hlt
    constructor <;> intro l <;> by_cases hl : l = i
    · exact hl.symm ▸ h₁.le
    · rw [hu _ hl]
      exact hw.1 l
    · subst l
      exact h₂.le.trans (hw.2 i)
    rw [hu _ hl]
    exact hw.2 l
  have ht : ∑ i, shares A Z P w i = ∑ i, p i := (sum_shares ha hZ w).trans hp.2.1.symm
  exact ⟨w,funext fun i => (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp
    ht i (Finset.mem_univ _)⟩

/-- Increasing one log score by the maximal displacement strictly
increases its normalized weight unless every displacement is equal. -/
theorem strict {u v : I → ℝ} {i j : I} (hi : i ∈ A) (hj : j ∈ A) {c : ℝ}
    (h : ∀ k ∈ A, u k ≤ v k + c) (he : u i = v i + c) (hlt : u j < v j + c) :
    Gibbs.law A v i < Gibbs.law A u i := by
  have hw {k} (hk : k ∈ A) (v : I → ℝ) : weight A v k = exp (v k) := by
    simp only [weight,ite_eq_left hk]
  have hm : ∑ k, weight A u k < (∑ k, weight A v k) * exp c := by
    rw [Finset.sum_mul]
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j,Finset.mem_univ _,?_⟩
    · by_cases hk : k ∈ A
      · rw [hw hk,hw hk,← exp_add]
        exact exp_le_exp.mpr (h _ hk)
      simp [weight,hk]
    rw [hw hj,hw hj,← exp_add]
    exact exp_lt_exp.mpr hlt
  rw [Gibbs.law,Gibbs.law,div_lt_div_iff₀ (total_pos ⟨i,hi⟩ _) (total_pos ⟨i,hi⟩ _),
    hw hi,hw hi,he,exp_add,mul_assoc,mul_comm (exp c)]
  exact mul_lt_mul_of_pos_left hm (exp_pos _)

/-- Even one-draw unconditional frequencies identify every log odds
of the external prior at fixed likelihoods. -/
theorem identify (ha : A.Nonempty) (hZ : AEMeasurable Z P) {u v : I → ℝ}
    (h : shares A Z P v = shares A Z P u) :
    ∃ c, ∀ k ∈ A, u k = v k + c := by
  obtain ⟨i,hi,hmax⟩ := face_nonempty ha (u - v)
  let c := u i - v i
  have he (k) (hk : k ∈ A) : u k ≤ v k + c := by
    rw [add_comm]
    exact sub_le_iff_le_add.mp (hmax k hk)
  refine ⟨c,fun j hj => le_antisymm (he j hj) (le_of_not_gt fun hn => ?_)⟩
  have hl (ω : Ω) : Gibbs.law A (Z ω + v) i < Gibbs.law A (Z ω + u) i :=
    strict hi hj (c := c)
      (fun k hk => by simp only [Pi.add_apply,add_assoc]; exact add_le_add_right (he k hk) _)
      (by simp only [Pi.add_apply,c]; ring)
      (by simp only [Pi.add_apply,add_assoc]; exact add_lt_add_right hn _)
  have hh := (integral_eq_iff_of_ae_le (integrable_law ha (Z := fun ω => Z ω + v)
    (hZ.add aemeasurable_const) i) (integrable_law ha (Z := fun ω => Z ω + u)
    (hZ.add aemeasurable_const) i) (ae_of_all _ fun ω => (hl ω).le)).mp (congrFun h i)
  obtain ⟨ω,hω⟩ := hh.exists
  exact (hl ω).ne hω

/-! ## Mean posterior shares through a change of scale -/

open Cooling

/-- The unconditional law of one random posterior draw. -/
def average (P : Measure Ω) (Y : Ω → I → ℝ) (i : I) := ∫ ω, Y ω i ∂P

theorem integrable_coord {Y : Ω → I → ℝ} (hY : AEMeasurable Y P)
    (h : ∀ᵐ ω ∂P, Y ω ∈ simplex A) (i : I) : Integrable (fun ω => Y ω i) P := by
  refine Integrable.of_bound ((measurable_pi_apply i).comp_aemeasurable hY).aestronglyMeasurable
    1 ?_
  filter_upwards [h] with ω hw
  rw [norm_of_nonneg (hw.1 i)]
  exact (Finset.single_le_sum (s := Finset.univ) (fun j _ => hw.1 j)
    (Finset.mem_univ i)).trans_eq hw.2.1

theorem average_mem {Y : Ω → I → ℝ} (hY : AEMeasurable Y P)
    (h : ∀ᵐ ω ∂P, Y ω ∈ simplex A) : average P Y ∈ simplex A := by
  refine ⟨fun i => integral_nonneg_of_ae (h.mono fun _ hw => hw.1 i),?_,?_⟩
  · simp only [average]
    rw [← integral_finsetSum _ fun i _ => integrable_coord hY h i]
    exact (integral_congr_ae (h.mono fun _ hw => hw.2.1)).trans (by simp)
  intro i hi
  by_contra hn
  have hz : average P Y i = 0 :=
    integral_eq_zero_of_ae (h.mono fun _ hw =>
      le_antisymm (le_of_not_gt fun hp => hn (hw.2.2 hp)) (hw.1 i))
  exact (show 0 < average P Y i from hi).ne' hz

theorem ae_positive {Y : Ω → I → ℝ} (hY : AEMeasurable Y P)
    (h : ∀ᵐ ω ∂P, Y ω ∈ simplex A) :
    ∀ᵐ ω ∂P, ∀ i, 0 < Y ω i → 0 < average P Y i := by
  refine ae_all_iff.mpr fun i => ?_
  rcases ((average_mem hY h).1 i).eq_or_lt with hz | hp
  · have he := (integral_eq_zero_iff_of_nonneg_ae (h.mono fun _ hw => hw.1 i)
      (integrable_coord hY h i)).mp hz.symm
    filter_upwards [he] with ω hw hi
    exact (hi.ne' hw).elim
  exact ae_of_all _ fun _ _ => hp

variable [Nonempty I] {Q : Measure (I → ℝ)} [IsProbabilityMeasure Q]
  {u v : Pattern I} {R : Setoid I}

/-- The mean weights of a cooling pattern. -/
def center (Q : Measure (I → ℝ)) (u : Pattern I) := average Q u.resolve

def RegularLaw (R : Setoid I) (Q : Measure (I → ℝ)) : Prop :=
  ∀ p, ∀ᵐ z ∂Q, Regular R p z

omit [Nonempty I] in
theorem support {z : I → ℝ} (hu : u.Valid R) (hz : Regular R u.base z) :
    {i | 0 < u.resolve z i} ⊆ {i | 0 < u.base i} := by
  cases u with
  | bounded c p =>
    exact fun i hi => (update_pos_iff hu.2 (c • z) i).mp hi
  | diverging p q =>
    intro i hi
    apply leader_pos (z := z) hu.1
    by_contra hn
    change 0 < (leaders p z).indicator q i at hi
    rw [indicator_of_notMem hn] at hi
    exact lt_irrefl _ hi

omit [IsProbabilityMeasure Q] in
theorem RegularLaw.output (H : RegularLaw R Q) (hu : u.Valid R)
    (h : {i | 0 < u.base i} ⊆ A) : ∀ᵐ z ∂Q, u.resolve z ∈ simplex A := by
  filter_upwards [H u.base] with z hz
  have ht := Pattern.resolve_mem hu hz
  exact ⟨ht.1,ht.2.1,(support hu hz).trans h⟩

theorem RegularLaw.mean (H : RegularLaw R Q) (hu : u.Valid R)
    (h : {i | 0 < u.base i} ⊆ A) : center Q u ∈ simplex A :=
  average_mem u.measurable.aemeasurable (H.output hu h)

omit [Nonempty I] in
theorem same_block {x y q : I → ℝ} {i j : I}
    (hp : p ∈ simplex univ) (hx : Regular R p x) (hy : Regular R p y)
    (hr : R i j) (hi : 0 < (Pattern.diverging p q).resolve x i)
    (hj : 0 < (Pattern.diverging p q).resolve y j) :
    (Pattern.diverging p q).resolve x = (Pattern.diverging p q).resolve y := by
  have hin {z : I → ℝ} {k : I} (hk : 0 < (leaders p z).indicator q k) :
      k ∈ leaders p z := by
    by_contra hn
    rw [indicator_of_notMem hn] at hk
    exact lt_irrefl _ hk
  have hx' : j ∈ leaders p x := by
    refine ⟨mem_univ _,fun k hk => (hin hi).2 k hk |>.trans ?_⟩
    have h₁ := (hin hj).2 i (mem_univ _)
    simp only [weighted,hx.1 i j hr,hy.1 i j hr] at h₁ ⊢
    exact (mul_le_mul_iff_left₀ (exp_pos _)).mpr ((mul_le_mul_iff_left₀ (exp_pos _)).mp h₁)
  rw [Pattern.resolve,Pattern.resolve,hx.leaders_eq hp hx',hy.leaders_eq hp (hin hj)]

theorem RegularLaw.oneClass (H : RegularLaw R Q) (hu : u.Valid R)
    (h : OneClass R (center Q u)) :
    u.resolve =ᵐ[Q] fun _ => center Q u := by
  have hh := ae_positive u.measurable.aemeasurable (H.output hu (subset_univ _))
  have pair : ∀ᵐ x ∂Q, ∀ᵐ y ∂Q, u.resolve x = u.resolve y := by
    filter_upwards [H u.base,hh] with x hx he
    filter_upwards [H u.base,hh] with y hy hf
    cases u with
    | bounded c p =>
      have hp : OneClass R p := fun i j hi hj =>
        h i j (he i ((update_pos_iff hu.2 (c • x) i).mpr hi))
          (he j ((update_pos_iff hu.2 (c • x) j).mpr hj))
      exact (hp.update_eq hu.2 hx.1 c).trans (hp.update_eq hu.2 hy.1 c).symm
    | diverging p q =>
      change Regular R p x at hx
      change Regular R p y at hy
      obtain ⟨i,hi⟩ := some_pos (Pattern.resolve_mem hu hx)
      obtain ⟨j,hj⟩ := some_pos (Pattern.resolve_mem hu hy)
      have hr := h i j (he i hi) (hf j hj)
      exact same_block hu.1 hx hy hr hi hj
  filter_upwards [pair] with x hx
  ext i
  have he := integral_congr_ae (μ := Q) (f := fun _ => u.resolve x i)
    (g := fun y => u.resolve y i) (hx.mono fun y hy => congrFun hy i)
  simpa only [center,average,integral_const,probReal_univ,one_smul] using he

open scoped Classical in
/-- Normalize the mean shares inside the class of i. The value on
classes of weight zero can be arbitrary. -/
def within (R : Setoid I) (m : I → ℝ) (i j : I) :=
  if R i j then m j / ∑ k, if R i k then m k else 0 else 0

/-- Conditional on a label receiving positive limiting mass, all
weights are known. Only the unconditional means are needed. -/
theorem RegularLaw.conditional_weights (H : RegularLaw R Q) (hu : u.Valid R)
    (htop : u.regime = ⊤) :
    ∀ᵐ z ∂Q, ∀ i, 0 < u.resolve z i → u.resolve z = within R (center Q u) i := by
  classical
  cases u with
  | bounded _ _ => exact (WithTop.coe_ne_top htop).elim
  | diverging p q =>
    let u := Pattern.diverging p q
    let m := center Q u
    have he := ae_positive u.measurable.aemeasurable (H.output hu (subset_univ _))
    filter_upwards [H p,he] with x hx hh i hi
    have hp : 0 < m i := hh i hi
    have hs := Pattern.resolve_mem hu hx
    have hcross (j) (hr : R i j) : u.resolve x i * m j = u.resolve x j * m i := by
      simp only [m, center, average, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [H p] with y hy
      have hy' := Pattern.resolve_mem hu hy
      rcases (hy'.1 j).eq_or_lt with hj | hj
      · rcases (hy'.1 i).eq_or_lt with hi' | hi'
        · simp only [u,← hj,← hi',mul_zero]
        have ht := same_block hu.1 hx hy (R.refl' i) hi hi'
        simp only [u,ht,mul_comm]
      have ht := same_block hu.1 hx hy hr hi hj
      simp only [u,ht,mul_comm]
    let t := ∑ j, if R i j then m j else 0
    have h (j) : u.resolve x i * (if R i j then m j else 0) = u.resolve x j * m i := by
      by_cases hr : R i j
      · rw [ite_eq_left hr,hcross j hr]
      have hz : u.resolve x j = 0 := le_antisymm
        (le_of_not_gt fun h => hr (hx.oneClass hu.1 q i j hi h)) (hs.1 j)
      rw [ite_eq_right hr,hz,zero_mul,mul_zero]
    have ht : u.resolve x i * t = m i := by
      unfold t
      rw [Finset.mul_sum]
      simp only [h,← Finset.sum_mul,u,hs.2.1,one_mul]
    have ht' := pos_of_mul_pos_right (ht.symm ▸ hp) (hs.1 i)
    ext j
    change u.resolve x j = within R m i j
    have hh : within R m i j = (if R i j then m j else 0) / t := by
      unfold within
      split <;> simp [t]
    rw [hh,eq_div_iff ht'.ne']
    apply mul_left_cancel₀ (show u.resolve x i ≠ 0 from hi.ne')
    rw [mul_left_comm,ht,h]

/-- The entire law in the diverging regime is the finite mixture
of the normalized within-class means, with masses given by the
one-draw frequencies. The test need not be continuous. -/
theorem RegularLaw.integral (H : RegularLaw R Q) (hu : u.Valid R)
    (htop : u.regime = ⊤) (f : (I → ℝ) → ℝ) :
    ∫ z, f (u.resolve z) ∂Q = ∑ i, center Q u i * f (within R (center Q u) i) := by
  have hp := H.output hu (subset_univ _)
  let g i := f (within R (center Q u) i)
  have h : (fun z => f (u.resolve z)) =ᵐ[Q] (fun z => ∑ i, u.resolve z i * g i) := by
    filter_upwards [hp,H.conditional_weights hu htop] with z hz hw
    have hh (i) : u.resolve z i * g i = u.resolve z i * f (u.resolve z) := by
      rcases (hz.1 i).eq_or_lt with hi | hi
      · simp [← hi]
      rw [show g i = f (u.resolve z) from congrArg f (hw i hi).symm]
    simp only [hh,← Finset.sum_mul,hz.2.1,one_mul]
  rw [integral_congr_ae h,integral_finsetSum _ fun i _ =>
    (integrable_coord u.measurable.aemeasurable hp i).mul_const (g i)]
  simp only [integral_mul_const,center,average,g]

omit [Nonempty I] in
theorem center_pos (hp : p ∈ simplex univ) (Q : Measure (I → ℝ)) [IsProbabilityMeasure Q]
    (c : ℝ) (i : I) : 0 < center Q (.bounded c p) i ↔ 0 < p i := by
  have he (z) : (Pattern.bounded c p).resolve z ∈ simplex univ := update_mem hp _
  constructor
  · intro h
    by_contra hn
    have hz (z) : (Pattern.bounded c p).resolve z i = 0 :=
      le_antisymm (le_of_not_gt fun hi => hn ((update_pos_iff hp _ _).mp hi)) ((he z).1 i)
    simp [center,average,hz] at h
  intro hi
  have hh := ae_positive (Pattern.measurable _).aemeasurable (ae_of_all Q he)
  obtain ⟨z,hz⟩ := hh.exists
  exact hz i ((update_pos_iff hp _ _).mpr hi)

omit [Nonempty I] in
theorem as_law (hp : p ∈ simplex univ) (ha : ∀ i, 0 < p i ↔ i ∈ A) (z : I → ℝ) :
    Cooling.update p z = Gibbs.law A (z + (log ∘ p)) := by
  have he (i) : weighted p z i = weight A (z + (log ∘ p)) i := by
    by_cases hi : i ∈ A
    · simp only [weighted,weight,ite_eq_left hi,Pi.add_apply,comp_apply,exp_add,
        exp_log ((ha i).mpr hi),mul_comm]
    have hz := le_antisymm (le_of_not_gt (mt (ha i).mp hi)) (hp.1 i)
    simp [weighted,weight,hi,hz]
  ext i
  simp only [Cooling.update,he,Gibbs.law]

omit [Nonempty I] in
/-- At finite scale the mean recovers even the base distribution.
No integrability or nondegeneracy of the noise is needed. -/
theorem finite_identify {q : I → ℝ} {c : ℝ} (hp : p ∈ simplex univ) (hq : q ∈ simplex univ)
    (h : center Q (.bounded c p) = center Q (.bounded c q)) : p = q := by
  let A := {i | 0 < p i}
  have ha : A.Nonempty := some_pos hp
  have ht (i) : 0 < p i ↔ i ∈ A := Iff.rfl
  have hr (i) : 0 < q i ↔ i ∈ A := by
    rw [← center_pos hq Q c,h.symm,center_pos hp]
    exact Iff.rfl
  let Y (z : I → ℝ) := c • z
  have hh : shares A Y Q (log ∘ p) = shares A Y Q (log ∘ q) := by
    ext i
    simpa only [shares,center,average,Pattern.resolve,as_law hp ht,as_law hq hr,Y]
      using congrFun h i
  obtain ⟨d,hd⟩ := identify ha (show AEMeasurable Y Q by unfold Y; fun_prop) hh
  have he (i) : q i = p i * exp d := by
    by_cases hi : i ∈ A
    · have ht' := congrArg exp (hd i hi)
      simpa only [comp_apply,exp_add,exp_log ((ht i).mpr hi),exp_log ((hr i).mpr hi)] using ht'
    rw [le_antisymm (le_of_not_gt (mt (hr i).mp hi)) (hq.1 i),
      le_antisymm (le_of_not_gt (mt (ht i).mp hi)) (hp.1 i),zero_mul]
  have ht' := hq.2.1
  simp only [he,← Finset.sum_mul,hp.2.1,one_mul] at ht'
  exact funext fun i => by rw [he,ht',mul_one]

/-- At any fixed limiting noise scale, one unconditional draw
determines the entire distribution of the limiting random posterior. -/
theorem RegularLaw.identify (H : RegularLaw R Q) (hu : u.Valid R) (hv : v.Valid R)
    (he : u.regime = v.regime) (hm : center Q u = center Q v) :
    Q.map u.resolve = Q.map v.resolve := by
  by_cases ht : u.regime = ⊤
  · have : IsProbabilityMeasure (Q.map u.resolve) :=
      (Measure.isProbabilityMeasure_map_iff u.measurable.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (Q.map v.resolve) :=
      (Measure.isProbabilityMeasure_map_iff v.measurable.aemeasurable).mpr inferInstance
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map u.measurable.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map v.measurable.aemeasurable f.continuous.aestronglyMeasurable,
      H.integral hu ht,H.integral hv (he.symm.trans ht),hm]
  cases u with
  | diverging _ _ => exact (ht rfl).elim
  | bounded c p =>
    cases v with
    | diverging _ _ => exact (ht he).elim
    | bounded d q =>
      obtain rfl := WithTop.coe_eq_coe.mp he
      obtain rfl := finite_identify hu.2 hv.2 hm
      rfl

/-! ## Existence at every limiting scale -/

variable {s : ℕ → ℝ} {φ : ℕ → ℕ} {vₙ : ℕ → I → ℝ}

open scoped Classical in
/-- Every excluded label has a penalty diverging both unscaled
and relative to the noise. -/
def extend (A : Set I) (a : I) (v : ℕ → I → ℝ) (s : ℕ → ℝ) (n : ℕ) (i : I) :=
  if i ∈ A then v n i else v n a - (n:ℝ) * (1 + s n)

omit [Nonempty I] in
theorem negligible {a : I} (ha : a ∈ A) (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (v : ℕ → I → ℝ) (z : I → ℝ) :
    Tendsto (fun n => Gibbs.law univ (s n • z + extend A a v s n) -
      Gibbs.law A (s n • z + v n)) atTop (𝓝 0) := by
  refine Gibbs.tracks ⟨a,ha⟩ (subset_univ _) ?_ ?_
  · intro i hi
    refine Gibbs.vanishes (j := a) (mem_univ _) (mem_univ _) ?_
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [hs,tendsto_natCast_atTop_atTop.eventually_ge_atTop (z i - z a)]
      with n hn he
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,extend,ite_eq_left ha,ite_eq_right hi]
    nlinarith
  intro i hi j hj
  simp only [Pi.add_apply,extend,ite_eq_left hi,ite_eq_left hj,sub_self,tendsto_const_nhds]

omit [Nonempty I] in
theorem extend_support {a : I} (ha : a ∈ A) (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (hφ : Tendsto φ atTop atTop)
    (hu : u.Approaches R (s ∘ φ) (extend A a vₙ s ∘ φ)) :
    {i | 0 < u.base i} ⊆ A := by
  intro i hi
  by_contra hn
  have hne {w : ℕ → I → ℝ} {p : I → ℝ} (hp : 0 < p i)
      (hw : Tendsto (fun n => Gibbs.law univ (w n)) atTop (𝓝 p))
      (hgap : Tendsto (fun n => w n a - w n i) atTop atTop) : False :=
    hp.ne' (tendsto_nhds_unique (tendsto_pi_nhds.mp hw i)
      (Gibbs.vanishes (mem_univ i) (mem_univ a) hgap))
  have ht : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ
  cases u with
  | bounded c p =>
    refine hne hi hu.2 (tendsto_atTop_mono' _ ?_ ht)
    filter_upwards [hφ.eventually hs] with n hn'
    simp only [comp_apply,extend,ite_eq_left ha,ite_eq_right hn]
    nlinarith [Nat.cast_nonneg (α := ℝ) (φ n)]
  | diverging p q =>
    refine hne hi hu.2.1 (tendsto_atTop_mono' _ ?_ ht)
    filter_upwards [hu.1.eventually_gt_atTop 0] with n hn'
    change 0 < s (φ n) at hn'
    simp only [comp_apply,extend,ite_eq_left ha,ite_eq_right hn,← sub_div]
    rw [le_div_iff₀ hn']
    linarith [Nat.cast_nonneg (α := ℝ) (φ n)]

/-- Arbitrary mean shares, including zeros, at an arbitrary recurrent
scale. Calibrate at each finite date, then pass to a convergent pattern.
This step does not require invertible covariance or distinct scores. -/
theorem RegularLaw.realize (H : RegularLaw R Q) (hp : p ∈ simplex A)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n) {c : WithTop ℝ} (hc : Pattern.Visits s c) :
    ∃ u : Pattern I, u.regime = c ∧ u.Valid R ∧ {i | 0 < u.base i} ⊆ A ∧ center Q u = p := by
  let S := {i | 0 < p i}
  have hp' : p ∈ simplex S := ⟨hp.1,hp.2.1,subset_rfl⟩
  obtain ⟨a,ha⟩ := some_pos (show p ∈ simplex univ from ⟨hp.1,hp.2.1,subset_univ _⟩)
  have hm (n) : AEMeasurable (fun z : I → ℝ => s n • z) Q := by fun_prop
  choose v hv using fun n => prescribe (hm n) hp' (fun _ hi => hi)
  obtain ⟨u,hu,φ,hφ,h⟩ := hc.pattern R (extend S a v s) hs
  have hvalid := Pattern.valid h (hφ.eventually hs)
  refine ⟨u,hu,hvalid,(extend_support (show a ∈ S from ha) hs hφ h).trans hp.2.2,?_⟩
  let W n z := Gibbs.law S (s (φ n) • z + v (φ n))
  have hl : ∀ᵐ z ∂Q, Tendsto (fun n => W n z) atTop (𝓝 (u.resolve z)) := by
    filter_upwards [H u.base] with z hz
    have hh := Pattern.limit hvalid h hz (tendsto_id (x := atTop))
      (tendsto_const_nhds (x := z)) (tendsto_const_nhds (x := (0 : I → ℝ)))
      (Eventually.of_forall fun _ => hz.1)
    have hd := (negligible (show a ∈ S from ha) hs v z).comp hφ
    have hx : Tendsto (fun n =>
        Gibbs.law univ (s (φ n) • z + extend S a v s (φ n))) atTop (𝓝 (u.resolve z)) := by
      simpa only [add_zero,comp_apply,id_eq,add_comm] using hh
    simpa only [comp_apply,sub_sub_cancel,sub_zero,W] using hx.sub hd
  ext i
  have hS : S.Nonempty := ⟨a,ha⟩
  have hw (n) : AEStronglyMeasurable (fun z => W n z i) Q :=
    (((continuous_apply i).comp (Gibbs.continuous hS)).measurable.comp_aemeasurable
      ((hm (φ n)).add aemeasurable_const)).aestronglyMeasurable
  have hd (n) (z) : ‖W n z i‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Gibbs.nonneg ..)]
    exact Gibbs.le_one hS _ _
  have ht := tendsto_integral_of_dominated_convergence (fun _ => 1) hw
    (integrable_const _) (fun n => ae_of_all _ (hd n))
    (hl.mono fun _ hz => tendsto_pi_nhds.mp hz i)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => (congrFun (hv (φ n)) i).symm)

/-- Every distribution on the active face, and only those distributions,
arises as the mean of a pattern. -/
theorem RegularLaw.range_iff (H : RegularLaw R Q) (A : Set I) (p : I → ℝ)
    (c : WithTop ℝ) (hc : 0 ≤ c) :
    (∃ u : Pattern I, u.regime = c ∧ u.Valid R ∧ {i | 0 < u.base i} ⊆ A ∧ center Q u = p) ↔
      p ∈ simplex A := by
  refine ⟨fun ⟨u,_,hu,hs,he⟩ => he ▸ H.mean hu hs,fun hp => ?_⟩
  cases c using WithTop.recTopCoe with
  | top =>
    exact H.realize hp (s := fun n => n) (Eventually.of_forall fun n => Nat.cast_nonneg n)
      ⟨id,tendsto_id,tendsto_natCast_atTop_atTop⟩
  | coe r =>
    exact H.realize hp (s := fun _ => r) (Eventually.of_forall fun _ => WithTop.coe_le_coe.mp hc)
      ⟨id,tendsto_id,tendsto_const_nhds⟩

section Convergence

variable {Y : ℕ → Ω → I → ℝ}

omit [Nonempty I] in
/-- For random probability vectors a first coordinate moment is a
bounded continuous test on the simplex. -/
theorem average_limit {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsProbabilityMeasure μ] {W : Ω' → I → ℝ}
    (hY : ∀ n, ∀ᵐ ω ∂P, Y n ω ∈ simplex univ) (hW : ∀ᵐ z ∂μ, W z ∈ simplex univ)
    (h : TendstoInDistribution Y atTop W (fun _ => P) μ) :
    Tendsto (fun n => average P (Y n)) atTop (𝓝 (average μ W)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  let f : C((I → ℝ), ℝ) := ⟨fun p => max 0 (min 1 (p i)),by fun_prop⟩
  have hb (x) : f x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left (1 : ℝ) (x i))⟩
  let g := BoundedContinuousFunction.mkOfBound f 1 fun x y => by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [(hb x).1,(hb x).2,(hb y).1,(hb y).2]
  have he (x) (hx : x ∈ simplex univ) : g x = x i := by
    have h' := (Finset.single_le_sum (s := Finset.univ) (fun j _ => hx.1 j)
      (Finset.mem_univ i)).trans_eq hx.2.1
    exact (congrArg (max 0) (min_eq_right h')).trans (max_eq_right (hx.1 i))
  have ht := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h g
  have hw : ∫ z, g (W z) ∂μ = average μ W i := integral_congr_ae (hW.mono fun z => he (W z))
  rw [hw] at ht
  exact ht.congr fun n => integral_congr_ae ((hY n).mono fun ω => he (Y n ω))

theorem RegularLaw.average_iff (H : RegularLaw R Q) (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (h : Pattern.Describes R s vₙ Y P Pattern.resolve Q)
    (hy : ∀ n, ∀ᵐ ω ∂P, Y n ω ∈ simplex univ) (p : I → ℝ) :
    Tendsto (fun n => average P (Y n)) atTop (𝓝 p) ↔
      ∀ u, u.Recurrent R s vₙ → center Q u = p := by
  have H' (u : Pattern I) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
      (ha : u.Approaches R (s ∘ φ) (vₙ ∘ φ)) :
      Tendsto (fun n => average P (Y (φ n))) atTop (𝓝 (center Q u)) :=
    average_limit (fun n => hy (φ n))
      (H.output (Pattern.valid ha (hφ.eventually hs)) (subset_univ _)) (h u φ hφ ha)
  constructor
  · rintro ht u ⟨φ,hφ,ha⟩
    exact tendsto_nhds_unique (H' u φ hφ ha) (ht.comp hφ)
  intro hh
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨u,ψ,hψ,ha⟩ := Pattern.extract R (s := s ∘ φ) (vₙ ∘ φ) (hφ.eventually hs)
  have hk := hφ.comp hψ.tendsto_atTop
  exact ⟨ψ,(hh u ⟨φ ∘ ψ,hk,ha⟩) ▸ H' u (φ ∘ ψ) hk ha⟩

end Convergence

end Rati.SLT.Phase.Calibration
