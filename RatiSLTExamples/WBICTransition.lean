/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.MultiplicityDuel
import RatiSLTExamples.RadialCompetition

/-!
# A fixed-prior WBIC switch with an explicit law

Two independent sign observations drive two equally singular models.
An additional competitor has exactly one fewer logarithmic power.
All three densities are normalized and the prior odds are constant.
The winning score at β = w²/log n depends on the difference of the
two squared standardized vote counts. We compute the limit using two
independent standard normals, including the probability of observing
opposite decisions on a single sample and the location of all ties.

The models can have arbitrarily large dimension and multiplicity,
arbitrarily small learning coefficient, and positive excess over the
entropy of the source at every parameter.
-/

noncomputable section
namespace Rati.SLT.Signal.Temperature

open Phase Phase.Basin MeasureTheory ProbabilityTheory Filter Topology Real Set Function
open SingularLearningTheory Competition Reentry

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
private theorem history {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    {Y : ℕ → Ω → X} (h : IsIIDSample ρ Y ν) (n : ℕ) :
    MeasurePreserving (fun ω (i : Fin n) => Y i ω) ν (Measure.pi fun _ => ρ) := by
  refine ⟨Measurable.of_eval fun i => (h.measurePreserving i).measurable, ?_⟩
  have hi := h.indep.precomp (Fin.val_injective (n := n))
  have hh := hi.map_fun_eq_pi_map (fun i : Fin n =>
    (h.measurePreserving i.val).measurable.aemeasurable)
  exact hh.trans (congrArg Measure.pi (funext fun i : Fin n => (h.measurePreserving i.val).map_eq))

abbrev Pair := Observation × Observation

/-- Standardized signed count from one coordinate of the experiment. -/
def count (Y : ℕ → Ω → Observation) (n : ℕ) (ω : Ω) :=
  (√n)⁻¹ * ∑ i ∈ Finset.range n, vote true (Y i ω)

def counts (Z : ℕ → Ω → Pair) (n : ℕ) (ω : Ω) :=
  (count (fun i => Prod.fst ∘ Z i) n ω, count (fun i => Prod.snd ∘ Z i) n ω)

abbrev normal : Measure ℝ := gaussianReal 0 1
abbrev normals := normal.prod normal

theorem count_law {Y : ℕ → Ω → Observation} (h : IsIIDSample q Y ν) :
    TendstoInDistribution (count Y) atTop id (fun _ => ν) normal := by
  have hv : Var[vote true; q] = 1 := by
    rw [variance_of_integral_eq_zero (measurable_of_countable _).aemeasurable
      (vote_mean _), integral_q]
    norm_num [vote]
  unfold count
  simpa only [vote_mean, hv, mul_zero, sub_zero, toNNReal_one] using
    centered_clt (measurable_of_countable _) (Signal.memLp (vote true) 2) h

variable {Z : ℕ → Ω → Pair} (hiid : IsIIDSample (q.prod q) Z ν)

include hiid

omit [IsProbabilityMeasure ν] in
/-- The two count histories have independent laws at every sample
size, including under noncanonical implementations of the iid source. -/
theorem product_counts (n : ℕ) :
    ν.map (counts Z n) = (ν.map (count (fun i => Prod.fst ∘ Z i) n)).prod
      (ν.map (count (fun i => Prod.snd ∘ Z i) n)) := by
  have hh := (measurePreserving_arrowProdEquivProdArrow Observation Observation (Fin n)
    (fun _ => q) (fun _ => q)).comp (history hiid n)
  let f (x : Fin n → Observation) := (√n)⁻¹ * ∑ i, vote true (x i)
  let D := Measure.pi (fun _ : Fin n => q)
  have hm : MeasurePreserving f D (D.map f) := ⟨measurable_of_countable _, rfl⟩
  have hp : ν.map (counts Z n) = (D.map f).prod (D.map f) := by
    have he : counts Z n = Prod.map f f ∘ MeasurableEquiv.arrowProdEquivProdArrow
        Observation Observation (Fin n) ∘ (fun ω (i : Fin n) => Z i ω) := by
      ext ω
      · exact congrArg ((√n)⁻¹ * ·)
          (Fin.sum_univ_eq_sum_range (fun i => vote true (Z i ω).1) n).symm
      · exact congrArg ((√n)⁻¹ * ·)
          (Fin.sum_univ_eq_sum_range (fun i => vote true (Z i ω).2) n).symm
    rw [he]
    exact ((hm.prod hm).comp hh).map_eq
  have hmap : MeasurePreserving (counts Z n) ν ((D.map f).prod (D.map f)) := by
    refine ⟨?_, hp⟩
    have hm' (p : Pair → Observation) :
        Measurable (count (fun i => p ∘ Z i) n) := by
      refine measurable_const.mul (Finset.measurable_fun_sum
        (f := fun i ω => vote true (p (Z i ω))) (Finset.range n) fun i _ => ?_)
      exact (measurable_of_countable (vote true ∘ p)).comp (hiid.measurePreserving i).measurable
    exact (hm' Prod.fst).prodMk (hm' Prod.snd)
  have : IsProbabilityMeasure (D.map f) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  exact hp.trans (congrArg₂ Measure.prod (measurePreserving_fst.comp hmap).map_eq.symm
    (measurePreserving_snd.comp hmap).map_eq.symm)

/-- A joint limit, so the two quadratic gains can be subtracted. -/
theorem counts_law :
    TendstoInDistribution (counts Z) atTop id (fun _ => ν) normals := by
  have hL : IsIIDSample q (fun i => Prod.fst ∘ Z i) ν :=
    ⟨fun i => measurePreserving_fst.comp (hiid.measurePreserving i),
      hiid.indep.comp _ (fun _ => measurable_fst)⟩
  have hR : IsIIDSample q (fun i => Prod.snd ∘ Z i) ν :=
    ⟨fun i => measurePreserving_snd.comp (hiid.measurePreserving i),
      hiid.indep.comp _ (fun _ => measurable_snd)⟩
  have hl := count_law hL
  have hr := count_law hR
  refine ⟨fun n => (hl.forall_aemeasurable n).prodMk (hr.forall_aemeasurable n),
    aemeasurable_id, ?_⟩
  have ht := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (hl.tendsto.prodMk_nhds hr.tendsto)
  refine (tendsto_congr' (.of_forall fun n => ?_)).mp (ht.mono_right ?_)
  · exact Subtype.ext (product_counts hiid n).symm
  exact le_of_eq (congrArg _ (Subtype.ext
    (show (normal.map id).prod (normal.map id) = normals.map id by simp)))

def difference (a : ℝ) (z : ℝ × ℝ) := a * (z.1^2 - z.2^2)

theorem difference_law (a : ℝ) :
    TendstoInDistribution (fun n => difference a ∘ counts Z n) atTop
      (difference a) (fun _ => ν) normals :=
  (counts_law hiid).continuous_comp (g := difference a) (by unfold difference; fun_prop)

omit hiid

variable {a l r w : ℝ}

theorem continuous_difference (a : ℝ) : Continuous (difference a) := by unfold difference; fun_prop

/-- The gain law charges every nonempty positive interval. -/
theorem positive (ha : 0 < a) (hl : 0 ≤ l) (hlr : l < r) :
    0 < normals.real {z | difference a z ∈ Ioo l r} := by
  have hg : volume ≪ normal := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  have : normals.IsOpenPosMeasure := (hg.prod hg).isOpenPosMeasure
  refine ENNReal.toReal_pos (ne_of_gt ((isOpen_Ioo.preimage
    (continuous_difference a)).measure_pos normals ?_)) (measure_ne_top _ _)
  obtain ⟨s, hs, hs'⟩ := exists_between hlr
  refine ⟨(√(s/a), 0), ?_⟩
  change a * (√(s/a)^2 - 0^2) ∈ Ioo l r
  rw [sq_sqrt (div_nonneg (hl.trans hs.le) ha.le), sq, mul_zero, sub_zero,
    mul_div_cancel₀ _ ha.ne']
  exact ⟨hs, hs'⟩

/-- The upper tail of the gain, with the third basin's effective
charge b including its amplitude relative to a leader. -/
def chance (a b w : ℝ) := normals.real {z | b / w^2 < difference a z}

theorem strict_tail (ha : 0 < a) (hl : 0 ≤ l) (hlr : l < r) :
    normals.real {z | r < difference a z} < normals.real {z | l < difference a z} := by
  let U := {z | r < difference a z}
  let V := {z | difference a z ∈ Ioo l r}
  have hs : Disjoint U V := Set.disjoint_left.mpr fun _ hu hv => hu.not_ge hv.2.le
  have hh : U ∪ V ⊆ {z | l < difference a z} := by
    rintro _ (h | h)
    · exact hlr.trans h
    · exact h.1
  refine lt_of_lt_of_le ?_ (measureReal_mono hh)
  rw [measureReal_union hs (isOpen_Ioo.preimage (continuous_difference a)).measurableSet]
  exact lt_add_of_pos_right _ (positive ha hl hlr)

theorem strict_chance (ha : 0 < a) {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (chance a b) (Ioi 0) := by
  intro l hl r _ hlr
  have hl' : 0 < l := hl
  exact strict_tail ha (by positivity)
    (div_lt_div_of_pos_left hb (pow_pos hl' _) (pow_lt_pow_left₀ hlr hl'.le (by decide)))

/-- Ties of absolute Gaussian coordinates have zero mass. -/
theorem zero_null (ha : 0 < a) : normals.map (difference a) {0} = 0 := by
  rw [Measure.map_apply (continuous_difference a).measurable (measurableSet_singleton _),
    Measure.prod_apply ((continuous_difference a).measurable (measurableSet_singleton _))]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
  refine .of_forall fun x => measure_mono_null ?_
    (gaussianReal_absolutelyContinuous 0 one_ne_zero
      (((finite_singleton (-x)).insert x).measure_zero volume))
  intro y hy
  change a * (x^2 - y^2) = 0 at hy
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left ha.ne')
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he.symm)

/-- The symmetry comes from exchanging the two observations. -/
theorem half (ha : 0 < a) : normals.real {z | 0 < difference a z} = 1 / 2 := by
  have hh := zero_null ha
  have hs : (normals.map (difference a)).map (fun x => -x) = normals.map (difference a) := by
    rw [Measure.map_map measurable_neg (continuous_difference a).measurable,
      show (fun x : ℝ => -x) ∘ difference a = difference a ∘ Prod.swap by
        funext z; simp [difference]; ring,
      ← Measure.map_map (continuous_difference a).measurable measurable_swap,
      Measure.measurePreserving_swap.map_eq]
  have hm : IsProbabilityMeasure (normals.map (difference a)) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_difference a).measurable.aemeasurable).mpr
      inferInstance
  have hv := symmetric_half hs hh
  rw [measureReal_def, Measure.map_apply (continuous_difference a).measurable measurableSet_Ioi]
    at hv
  exact hv

theorem chance_range (ha : 0 < a) {b : ℝ} (hb : 0 < b) (hw : 0 < w) :
    0 < chance a b w ∧ chance a b w < 1 / 2 := by
  have hp : 0 < b / w^2 := by positivity
  have ht := strict_tail ha le_rfl hp
  rw [half ha] at ht
  exact ⟨lt_of_le_of_lt measureReal_nonneg
    (strict_tail ha hp.le (lt_add_one _)), ht⟩

section Models

variable {M N : Model} {c : ℝ}

/-- Two independent copies of the leading model and one delayed
model. All prices below are ordinary fixed prior charges. -/
def models (M N : Model) (c : ℝ) : Duel.Index → Basin (q.prod q) :=
  Duel.family (Copies.first (M.basin c)) (Copies.second (M.basin c)) (Copies.first (N.basin c))

theorem matched (hl : M.lam = N.lam) (hm : M.m = N.m + 1) (c : ℝ) :
    Duel.Matched (models M N c) :=
  Copies.matched (B := M.basin c) (E := N.basin c)
    (common (fun b : Bool => cond b M N) c true false) hl hm

theorem statistical (M N : Model) (hc : 0 ≤ c) (j : Duel.Index) :
    let B := models M N c j
    ∀ w ∈ B.W, (∀ x, 0 ≤ B.p w x) ∧ ∑ x, B.p w x = 1 := by
  have hs (M : Model) := Copies.statistical (M.basin c) fun w hw =>
    ⟨nonneg hc (M.geometry.bounded w hw), normalized _ _ _⟩
  match j with
  | some true => exact fun w hw => (hs M w hw).1
  | some false => exact fun w hw => (hs M w hw).2
  | none => exact fun w hw => (hs N w hw).1

variable (A : ∀ j, (models M N c j).Atlas) (E : (M.basin c).Atlas)
  (he : E.influence =ᵐ[q] 0)

include he

theorem influences : (A Duel.left).influence =ᵐ[q.prod q] (A Duel.right).influence :=
  Copies.linear_zero E _ _ he

omit [IsProbabilityMeasure ν] in
/-- A sample from the observation law has the same form as a sign
path on a single conull set, even for arbitrary source spaces. -/
theorem single_count {Y : ℕ → Ω → Observation} (h : IsIIDSample q Y ν) :
    ∀ᵐ ω ∂ν, ∀ n, E.quadraticScore Y (n, ω) = M.lam * (count Y n ω)^2 := by
  filter_upwards [ae_all_iff.mpr fun i =>
    (h.measurePreserving i).quasiMeasurePreserving.ae ae_first] with ω hω n
  let s (i : ℕ) := (Y i ω).2
  have hx (i) : Y i ω = sample i s := Prod.ext (hω i) rfl
  have hv : E.field Y (n, ω) = E.field sample (n, s) := by
    simp only [Atlas.field_eq, hx]
  rw [Atlas.quadraticScore, hv, ← Atlas.quadraticScore, quadratic_signal, variance_congr he,
    variance_zero, mul_zero, sub_zero]
  simp only [count, Reentry.balance, hx]

include hiid

omit [IsProbabilityMeasure ν] in
/-- Exact finite-sample formula. There is no unestimated chart
function in the statistic driving the transition. -/
theorem sample_gap :
    ∀ᵐ ω ∂ν, ∀ n, Duel.gap A Z (n, ω) = difference M.lam (counts Z n ω) := by
  let L := Copies.left (M.basin c)
  let R := Copies.right (M.basin c)
  filter_upwards [L.quadratic E (A Duel.left) hiid.measurePreserving,
    R.quadratic E (A Duel.right) hiid.measurePreserving,
    single_count E he (L.iid hiid), single_count E he (R.iid hiid)] with ω h₁ h₂ h₃ h₄ n
  rw [difference, mul_sub]
  exact congrArg₂ (· - ·) ((h₁ n).trans (h₃ n)) ((h₂ n).trans (h₄ n))

theorem gap_law :
    TendstoInDistribution (fun n ω => Duel.gap A Z (n, ω)) atTop
      (difference M.lam) (fun _ => ν) normals :=
  (difference_law hiid M.lam).congr (fun n =>
    (sample_gap hiid A E he).mono fun _ h => (h n).symm) .rfl

omit hiid he

/-- Each supported sign pair has the same reference mass. -/
theorem fixed_loss (M N : Model) (c : ℝ) (j : Duel.Index) :
    (models M N c j).loss = 2 * (log 2 + c) := by
  have hh (T : Model) {x : Observation} (hx : x.1 = true) :
      (T.basin c).p (T.basin c).w₀ x = exp (-c) / 2 := by
    rw [show x = (true, x.2) from Prod.ext hx rfl]
    exact Signal.reference T.geometry.zero c _
  have hs : (models M N c j).reference =ᵐ[q.prod q] fun _ => log (exp (-c)/2 * (exp (-c)/2)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_first,
      Measure.quasiMeasurePreserving_snd.ae ae_first] with x hx hy
    match j with
    | some true => exact congrArg log (congrArg₂ (· * ·) (hh M hy) (hh M hx))
    | some false => exact congrArg log (congrArg₂ (· * ·) (hh M hx) (hh M hy))
    | none => exact congrArg log (congrArg₂ (· * ·) (hh N hy) (hh N hx))
  change -(∫ x, (models M N c j).reference x ∂q.prod q) = _
  rw [integral_congr_ae hs, integral_const, probReal_univ, one_smul,
    log_mul (by positivity) (by positivity), log_div (exp_pos _).ne' (by norm_num), log_exp]
  ring

/-- The family includes realized experiments. -/
theorem realized (M N : Model) (j : Duel.Index) (x : Pair) :
    let B := models M N 0 j
    ENNReal.ofReal (B.p B.w₀ x) = q.prod q {x} := by
  dsimp only
  have ht (T : Model) (x y : Observation) :
      ENNReal.ofReal ((T.basin 0).p (T.basin 0).w₀ x * (T.basin 0).p (T.basin 0).w₀ y) =
        q {x} * q {y} := by
    erw [ENNReal.ofReal_mul (Signal.nonneg le_rfl (T.geometry.bounded _ T.geometry.mem) x)]
    exact congrArg₂ (· * ·) (realizes T.geometry.zero x) (realizes T.geometry.zero y)
  rw [show ({x} : Set Pair) = {x.1} ×ˢ {x.2} by simp, Measure.prod_prod]
  match j with
  | some true => exact (ht M x.2 x.1).trans (mul_comm _ _)
  | some false => exact ht M x.1 x.2
  | none => exact (ht N x.2 x.1).trans (mul_comm _ _)

/-- For every strictly positive offset, all basins give positive
mass to a common outcome of source probability zero at every
parameter. -/
theorem misspecified (M N : Model) (hc : 0 < c) :
    ∃ x : Pair, q.prod q {x} = 0 ∧ ∀ j, ∀ w ∈ (models M N c j).W,
      0 < (models M N c j).p w x := by
  let x : Observation := (false, true)
  have ht (T : Model) (w) (hw : w ∈ (T.basin c).W) :
      0 < (T.basin c).p w x := by
    have hv := (abs_le.mp (T.geometry.bounded _ hw)).1
    change 0 < (1 - exp (-c)) * ((1 + T.u w / 2) / 2)
    exact mul_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hc))) (by linarith)
  refine ⟨(x, x), ?_, ?_⟩
  · rw [show ({(x, x)} : Set Pair) = {x} ×ˢ {x} by simp, Measure.prod_prod,
      ← realizes M.geometry.zero x]
    simp [x, Signal.p]
  intro j
  match j with
  | some true | some false => exact fun w hw => mul_pos (ht M _ M.geometry.mem) (ht M w hw)
  | none => exact fun w hw => mul_pos (ht N _ N.geometry.mem) (ht N w hw)

end Models

/-- Arbitrary leading multiplicity d+2 and RLCT 1/(4i+8). -/
def experiment (d i : ℕ) (c : ℝ) :=
  models (crossing (d+1) i false) (crossing d i false) c

theorem geometry (d i : ℕ) (c : ℝ) (j : Duel.Index) :
    let B := experiment d i c j
    B.lam = pole i ∧ B.m = (if j = Duel.extra then d+1 else d+2) ∧
      B.loss = 2 * (log 2 + c) := by
  refine ⟨?_, ?_, fixed_loss _ _ c j⟩
  · match j with
    | some true | some false => exact crossing_lam (d+1) i false
    | none => exact crossing_lam d i false
  match j with
  | some true | some false => exact (crossing_geometry (d+1) i false).1
  | none => exact (crossing_geometry d i false).1

/-- Margin of one leader's posterior over its complement. -/
def margin (d i : ℕ) (c v : ℝ) (Z : ℕ → Ω → Pair) (x : ℕ × Ω) (w : ℝ) :=
  Duel.majority (experiment d i c) Z v x w

omit [MeasurableSpace Ω] in
theorem margin_eq (d i : ℕ) (c v : ℝ) (Z : ℕ → Ω → Pair)
    {n : ℕ} (hn : 1 < n) (ω : Ω) (w : ℝ) :
    margin d i c v Z (n, ω) w =
      2 * posterior (energies (experiment d i c) (w^2 / log n) Z (n, ω) +
        Duel.charges v) Duel.left - 1 := by
  rw [margin, Duel.majority_eq, Coexistence.empirical, Mixed.Axis.schedule,
    Mixed.Axis.wbic n w hn]

theorem pole_pos (i : ℕ) : 0 < pole i := by unfold pole; positivity

/-- The contribution to the majority test of the basin with
asymptotically zero probability. -/
def cost (d i : ℕ) (c v : ℝ) := Duel.toll (experiment d i c) v

theorem cost_pos (d i : ℕ) (c v : ℝ) : 0 < cost d i c v := Duel.toll_pos _ _

include hiid

private theorem setup (d i : ℕ) (c : ℝ) :
    let D := experiment d i c
    Duel.Matched D ∧ ∃ A : ∀ j, (D j).Atlas,
      (A Duel.left).influence =ᵐ[q.prod q] (A Duel.right).influence ∧
      (∀ᵐ ω ∂ν, ∀ n, Duel.gap A Z (n, ω) = difference (pole i) (counts Z n ω)) ∧
      TendstoInDistribution (fun n ω => Duel.gap A Z (n, ω)) atTop
        (difference (pole i)) (fun _ => ν) normals := by
  let M := crossing (d+1) i false
  let N := crossing d i false
  let A (j) := Classical.choice ((models M N c j).has_atlas)
  obtain ⟨E⟩ := (M.basin c).has_atlas
  have he : E.influence =ᵐ[q] 0 :=
    NormalCrossing.Monomial.odd_cancellation (powers (d+1) i false) 0 E
      (i := 0) (by simp [powers])
  have hl : M.lam = pole i := crossing_lam (d+1) i false
  have hm : M.m = N.m + 1 := (crossing_geometry (d+1) i false).1.trans
    (congrArg Nat.succ (crossing_geometry d i false).1.symm)
  refine ⟨matched (M := M) (N := N) (hl.trans (crossing_lam d i false).symm) hm c,
    A, influences A E he, ?_, ?_⟩
  · rw [← hl]
    exact sample_gap hiid A E he
  rw [← hl]
  exact gap_law hiid A E he

/-- The finite-prior majority curve is squeezed into an interval of
size 1/log n about zero. Its rescaled fluctuations have this explicit
sample approximation, uniformly on positive compact intervals. -/
theorem count_prediction (d i : ℕ) (c v : ℝ) (hl : 0 < l) (hlr : l ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in inProbability ν, ∀ w ∈ Icc l r,
      |log x.1 * margin d i c v Z x w -
        (w^2 * difference (pole i) (counts Z x.1 x.2) - cost d i c v) / 2| < ε := by
  obtain ⟨h, A, he, hs, _⟩ := setup hiid d i c
  filter_upwards [h.uniform hiid he v hl hlr hε,
    eventually_of_ae (p := fun x => Duel.gap A Z x = difference (pole i) (counts Z x.1 x.2))
      (.of_forall fun n => hs.mono fun _ hx => hx n)] with x hx hx' w hw
  rw [← hx']
  exact hx w hw

/-- The limiting majority probability is strictly increasing on the
WBIC scale and is always strictly between zero and one half. -/
theorem decision_curve (d i : ℕ) (c v : ℝ) :
    let f := chance (pole i) (cost d i c v)
    StrictMonoOn f (Ioi 0) ∧ ∀ w > 0, f w ∈ Ioo (0:ℝ) (1/2) ∧
      Tendsto (fun n => ν.real {ω | 0 < margin d i c v Z (n, ω) w}) atTop (𝓝 (f w)) := by
  obtain ⟨h, _, he, _, ht⟩ := setup hiid d i c
  exact ⟨strict_chance (pole_pos i) (cost_pos d i c v), fun w hw =>
    ⟨chance_range (pole_pos i) (cost_pos d i c v) hw, h.majority_law hiid he ht v hw⟩⟩

/-- Exact, strictly positive probability of a sign change on any
fixed nondegenerate WBIC interval. -/
theorem switch_probability (d i : ℕ) (c v : ℝ) (hl : 0 < l) (hlr : l < r) :
    let b := cost d i c v
    let p := normals.real {z | difference (pole i) z ∈ Ioo (b / r^2) (b / l^2)}
    0 < p ∧ Tendsto (fun n => ν.real {ω |
      (∃ w ∈ Icc l r, margin d i c v Z (n, ω) w < 0) ∧
      (∃ w ∈ Icc l r, 0 < margin d i c v Z (n, ω) w)}) atTop (𝓝 p) := by
  obtain ⟨h, _, he, _, ht⟩ := setup hiid d i c
  have hp := cost_pos d i c v
  exact ⟨positive (pole_pos i) (by positivity) (div_lt_div_of_pos_left hp (pow_pos hl 2)
    (pow_lt_pow_left₀ hlr hl.le (by decide))), h.switches hiid he ht v hl hlr.le⟩

/-- Every tie is close in squared multiplier to an observable
ratio based on the two vote counts from that training sample. -/
theorem root_location (d i : ℕ) (c v : ℝ) (hl : 0 < l) (hlr : l ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in inProbability ν, ∀ w ∈ Icc l r, margin d i c v Z x w = 0 →
      let score := difference (pole i) (counts Z x.1 x.2)
      0 < score ∧ |w^2 - cost d i c v / score| < ε := by
  obtain ⟨h, A, he, hs, _⟩ := setup hiid d i c
  filter_upwards [h.location hiid he v hl hlr hε,
    eventually_of_ae (p := fun x => Duel.gap A Z x = difference (pole i) (counts Z x.1 x.2))
      (.of_forall fun n => hs.mono fun _ hx => hx n)] with x hx hx' w hw heq
  dsimp only
  rw [← hx']
  exact hx w hw heq

section Exterior

open Mixed.Cooling

variable {b : ℕ × Ω → ℝ} (hb : MomentWindow (inProbability ν) b 1)

/-- Actual empirical majority for an arbitrary, possibly adaptive,
inverse temperature. -/
def leads (d i : ℕ) (c v : ℝ) (Z : ℕ → Ω → Pair) (b : ℕ × Ω → ℝ) (n : ℕ) :=
  {ω | 1 / 2 < posterior (energies (experiment d i c) (b (n, ω)) Z (n, ω) +
    Duel.charges v) Duel.left}

include hb

/-- The same pair of counts controls arbitrary changes of regime. -/
theorem adaptive_prediction (d i : ℕ) (c v : ℝ) :
    Tendsto (fun x => scale (1 / 2) b x *
      (2 * posterior (energies (experiment d i c) (b x) Z x + Duel.charges v) Duel.left - 1) -
        (share (1 / 2) b x * difference (pole i) (counts Z x.1 x.2) -
          (1 - share (1 / 2) b x) * cost d i c v) / 2) (inProbability ν) (𝓝 0) := by
  obtain ⟨h, A, he, hs, _⟩ := setup hiid d i c
  refine (h.cooling hiid he hb v).congr' ?_
  filter_upwards [eventually_of_ae (p := fun x =>
    Duel.gap A Z x = difference (pole i) (counts Z x.1 x.2))
    (.of_forall fun n => hs.mono fun _ hx => hx n)] with x hx
  rw [hx]
  rfl

theorem adaptive_curve (d i : ℕ) (c v : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : Tendsto (share (1 / 2) b) (inProbability ν) (𝓝 t)) :
    Tendsto (fun n => ν.real (leads d i c v Z b n)) atTop
      (𝓝 (normals.real {z | (1-t) * cost d i c v < t * difference (pole i) z})) := by
  obtain ⟨h, _, he, _, hz⟩ := setup hiid d i c
  refine h.adaptive hiid he hz hb v hs ht (fun _ => ?_) _ ?_
  · have hh := zero_null (pole_pos i)
    rw [Measure.map_apply (continuous_difference _).measurable (measurableSet_singleton _)] at hh
    exact ae_iff.mpr (measure_mono_null (fun _ hx => not_not.mp hx) hh)
  exact .of_forall fun _ => ⟨id, fun h => le_of_lt h⟩

/-- The phase diagram in the original sample-size coordinate.
The finite positive branch is strictly between the two exterior
values by `chance_range`. No power-law assumption is needed. -/
theorem cooling_diagram (d i : ℕ) (c v : ℝ) :
    let R (x : ℕ × Ω) := b x * log x.1
    let p (n : ℕ) := ν.real (leads d i c v Z b n)
    (Tendsto R (inProbability ν) (𝓝 0) → Tendsto p atTop (𝓝 0)) ∧
    (∀ t > 0, Tendsto R (inProbability ν) (𝓝 t) →
      Tendsto p atTop (𝓝 (chance (pole i) (cost d i c v) (√t)))) ∧
    (Tendsto R (inProbability ν) atTop → Tendsto p atTop (𝓝 (1 / 2))) := by
  intro R p
  have hp := cost_pos d i c v
  have he : (fun x => (b x) ^ (1 / (2 * (1/2 : ℝ))) * log x.1) = R := by
    funext x
    norm_num [R]
  have ha : 0 < (1/2 : ℝ) := by norm_num
  refine ⟨fun hr => ?_, fun t ht hr => ?_, fun hr => ?_⟩
  · have hs := Mixed.Cooling.finite ha hb (le_refl 0) (by rwa [he])
    rw [zero_div] at hs
    have hh := adaptive_curve hiid hb d i c v (left_mem_Icc.mpr zero_le_one) hs
    simpa [hp.not_gt] using hh
  · have hs := Mixed.Cooling.finite ha hb ht.le (by rwa [he])
    have hw : t / (1+t) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
    have hh := adaptive_curve hiid hb d i c v hw hs
    have hu : {z | (1 - t / (1+t)) * cost d i c v < t / (1+t) * difference (pole i) z} =
        {z | cost d i c v / (√t)^2 < difference (pole i) z} := by
      ext z
      simp only [mem_ofPred_eq, sq_sqrt ht.le, div_lt_iff₀' ht]
      field_simp
      constructor <;> intro hz <;> linarith
    rw [hu] at hh
    exact hh
  have hs := Mixed.Cooling.infinite ha hb (by rwa [he])
  have hh := adaptive_curve hiid hb d i c v (right_mem_Icc.mpr zero_le_one) hs
  simpa only [sub_self, zero_mul, one_mul, half (pole_pos i)] using hh

end Exterior

end Rati.SLT.Signal.Temperature
