/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.LocalPosterior
import RatiSLT.SublevelClosure

/-!
# Intrinsic logarithmic layers of a singularity

For a single analytic likelihood and a marked prior, retain the
points of global learning coefficient and local multiplicity at
least k. These nested compact sets are defined entirely by local
volume exponents. They detect **every** logarithmic transition of
a further analytic cost, even below the leading multiplicity.

The proof uses two experiments. Once the cost has been inserted,
a second insertion cannot remove any more of the surviving ties.
The first tilted experiment must therefore have a leading point
where the cost is positive. At such a point tilting does not
change the local type.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.MarkedAtlas.Family

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open scoped ENNReal
open Asymptotics Metric

variable {X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {B : Basin q} {J : Type*} [Fintype J] {u : J → (Fin B.d → ℝ) → ℝ}
  (A : Family B u) (r s : J → ℝ)

/-- A logarithmic layer consists of points of global coefficient
and local multiplicity at least the given threshold. -/
def locus (k : ℕ) : Set (Fin B.d → ℝ) :=
  {w | ∃ m ≥ k, HasLocalSingularityType B.excess (charge u r * B.φ) B.W w (A.lam r) m}

omit [IsProbabilityMeasure q] in
theorem nested : Antitone (A.locus r) := by
  rintro i j hij w ⟨m,hm,h⟩
  exact ⟨m,hij.trans hm,h⟩

theorem locus_support (hr : 0 ≤ r) {k w} (hw : w ∈ A.locus r k) :
    w ∈ (B.base.restrict B.W).support ∧ B.excess w = 0 := by
  obtain ⟨m,_,h⟩ := hw
  exact (A.marked_type_iff r hr).mp ⟨_,m,h⟩

theorem locus_subset (hr : 0 ≤ r) (k : ℕ) : A.locus r k ⊆ B.W :=
  fun _ hw => (Modification.original B).support_subset (A.locus_support r hr hw).1

theorem global_order (hr : 0 ≤ r) {w l m}
    (h : HasLocalSingularityType B.excess (charge u r * B.φ) B.W w l m) :
    MoreSingular (A.lam r) (A.mult r) l m := by
  let M := A.reweight r hr
  obtain ⟨_,hδ⟩ := (M.balls ((A.type_iff r hr).mp h)).exists
  rcases M.global_le hδ with h'|⟨h',hm⟩
  · exact .inl h'
  exact .inr ⟨h',Nat.cast_le.mp hm⟩

theorem locus_peak (hr : 0 ≤ r) : A.locus r (A.mult r) = (A.reweight r hr).peak := by
  ext w
  change _ ↔ HasLLCExponentsAt ((priorMeasure (charge u r * B.φ) univ).restrict B.W)
    B.excess w (A.lam r) (A.mult r)
  rw [← A.type_iff r hr]
  constructor
  · rintro ⟨m,hm,h⟩
    have hu := ((A.global_order r hr h).resolve_left (lt_irrefl _)).2
    rwa [hm.antisymm hu]
  exact fun h => ⟨_,le_rfl,h⟩

/-- Compactness at every multiplicity, including those that do not
contribute to the leading term of the original posterior. -/
theorem compact (hr : 0 ≤ r) (k : ℕ) : IsCompact (A.locus r k) := by
  have hc : IsClosed ((B.base.restrict B.W).support ∩ B.excess ⁻¹' {0}) := by
    exact (B.standing.conditionI.continuousOn_K.mono (Modification.original B).support_subset)
      |>.preimage_isClosed_of_isClosed Measure.isClosed_support isClosed_singleton
  have hi : closure (A.locus r k) ⊆ (B.base.restrict B.W).support ∩ B.excess ⁻¹' {0} :=
    closure_minimal (fun _ hw => A.locus_support r hr hw) hc
  refine B.standing.compact.of_isClosed_subset (isClosed_of_closure_subset ?_)
    (A.locus_subset r hr k)
  intro w hw
  obtain ⟨l,_,m,_,h⟩ := A.local_type r hr (hi hw).1 (hi hw).2
  have he := HasLocalSingularityType.eventually_moreSingular B.standing.compact.measurableSet
    (fun _ hw => mul_nonneg (A.charge_nonneg r hw) (B.prior.nonneg hw))
    (((A.charge_continuous r hr).mul B.prior.continuousOn).aemeasurable
      B.standing.compact.measurableSet) h
  obtain ⟨y,⟨_,hk,h'⟩,hy⟩ := ((mem_closure_iff_frequently.mp hw).and_eventually he).exists
  have hl : A.lam r ≤ l := (A.global_order r hr h).elim le_of_lt fun h => h.1.le
  obtain ⟨he,hm⟩ := (hy _ _ h').resolve_left hl.not_gt
  exact ⟨m,hk.trans hm,he ▸ h⟩

omit [Fintype J] in
private theorem compare {ρ σ : (Fin B.d → ℝ) → ℝ} {E : Set (Fin B.d → ℝ)}
    (he : MeasurableSet E) (hf : priorMeasure σ univ B.W ≠ ∞)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ w ∈ B.W ∩ E, ρ w ≤ C * σ w) :
    sublevelVol (priorMeasure ρ univ) (B.W ∩ E) B.excess
      =O[𝓝[>] (0 : ℝ)] sublevelVol (priorMeasure σ univ) (B.W ∩ E) B.excess := by
  refine IsBigO.of_bound C (Eventually.of_forall fun ε => ?_)
  rw [Real.norm_of_nonneg (sublevelVol_nonneg _ _ _ _),
    Real.norm_of_nonneg (sublevelVol_nonneg _ _ _ _),
    sublevelVol,sublevelVol,← ENNReal.toReal_ofReal hc,← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top hf (measure_mono (inter_subset_left.trans inter_subset_left)))) ?_
  have hm := (B.standing.compact.measurableSet.inter he).inter
    (measurableSet_le B.excess_measurable (measurable_const (a := ε)))
  rw [priorMeasure,priorMeasure,Measure.restrict_univ,withDensity_apply _ hm,
    withDensity_apply _ hm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hm] with w hw
  exact (ENNReal.ofReal_le_ofReal (h w hw.1)).trans_eq (ENNReal.ofReal_mul hc)

include A in
/-- Positive costs are units locally. This remains true for
arbitrary real powers and at boundary points. -/
theorem unit_iff (hr : 0 ≤ r) (hs : 0 ≤ s) {w l m} (hw : w ∈ B.W)
    (hp : 0 < charge u s w) :
    HasLocalSingularityType B.excess (charge u (r+s) * B.φ) B.W w l m ↔
      HasLocalSingularityType B.excess (charge u r * B.φ) B.W w l m := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhdsWithin_iff.mp
    ((A.charge_continuous s hs w hw).preimage_mem_nhdsWithin
      (Ioi_mem_nhds (half_lt_self hp)))
  obtain ⟨C,hC⟩ := B.standing.compact.exists_bound_of_continuousOn (A.charge_continuous s hs)
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC w hw)
  apply eventually_congr
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hm : MeasurableSet (B.W ∩ closedBall w ε) :=
    B.standing.compact.measurableSet.inter measurableSet_closedBall
  have hi (p : J → ℝ) (hp : 0 ≤ p) :=
    isSingularityType_iff (K := B.excess) (lam := l) (m := m) hm
      (φ := charge u p * B.φ)
      (fun _ h => mul_nonneg (A.charge_nonneg p h.1) (B.prior.nonneg h.1))
      ((((A.charge_continuous p hp).mul B.prior.continuousOn).mono
        inter_subset_left).aemeasurable hm)
  rw [hi r hr,hi _ (add_nonneg hr hs)]
  have he (x) (hx : x ∈ B.W) :
      (charge u (r+s) * B.φ) x = charge u s x * (charge u r * B.φ) x := by
    simp only [Pi.mul_apply,A.charge_add r s hr hs hx]
    ring
  have h' (x) (hx : x ∈ B.W) : 0 ≤ (charge u r * B.φ) x :=
    mul_nonneg (A.charge_nonneg r hx) (B.prior.nonneg hx)
  have ht : sublevelVol (priorMeasure (charge u (r+s) * B.φ) univ)
      (B.W ∩ closedBall w ε) B.excess =Θ[𝓝[>] (0 : ℝ)]
      sublevelVol (priorMeasure (charge u r * B.φ) univ) (B.W ∩ closedBall w ε) B.excess := by
    refine ⟨compare measurableSet_closedBall (A.finite_prior r hr) hc fun x hx => ?_,
      compare measurableSet_closedBall (A.finite_prior _ (add_nonneg hr hs))
        (inv_nonneg.mpr (half_pos hp).le) fun x hx => ?_⟩
    · rw [he x hx.1]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC x hx.1)) (h' x hx.1)
    rw [he x hx.1,le_inv_mul_iff₀ (half_pos hp)]
    exact mul_le_mul_of_nonneg_right (le_of_lt (show charge u s w / 2 < charge u s x from
      hb ⟨closedBall_subset_ball hε.2 hx.2,hx.1⟩)) (h' x hx.1)
  exact ⟨fun h => ht.symm.trans h,fun h => ht.trans h⟩

/-- Detect persistence on the leading locus using one canonical
experiment. This comparison makes no assertion that the support
of an atlas weight is the full chart. -/
theorem persistent_locus (hr : 0 ≤ r) (hs : 0 ≤ s) :
    A.remaining r s = A.mult r ↔ ∃ w ∈ A.locus r (A.mult r), 0 < charge u s w := by
  let M := A.reweight r hr
  have hw : Modification.Window (Stream.law q) (fun _ => 1) (fun x => (x.1 : ℝ)) :=
    Modification.Window.const one_pos
  have ht : Tendsto (fun x => (x.1 : ℝ)) (inProbability (Stream.law q)) atTop :=
    tendsto_natCast_atTop_atTop.comp horizon
  have he := M.test_zero_iff (A.classified r hr) (Stream.iid q) hw ht
    (A.charge_continuous s hs) (fun _ h => A.charge_nonneg s h)
  have hv : A.remaining r s < A.mult r ↔ ∀ w ∈ M.peak, charge u s w = 0 :=
    (A.rare_iff r s hr hs (Stream.iid q) hw).symm.trans
      (tendsto_inProbability_iff.symm.trans he)
  rw [A.locus_peak r hr,le_antisymm_iff,and_iff_right (A.remaining_le r s hs),
    ← not_lt,hv]
  push Not
  exact exists_congr fun w => and_congr_right fun h =>
    ⟨fun hn => lt_of_le_of_ne (A.charge_nonneg s (M.peak_subset h)) (Ne.symm hn),
      fun hp => hp.ne'⟩

omit [IsProbabilityMeasure q] in
/-- If the coefficient survives a tilt then a second insertion
preserves the entire multiplicity of the tilted problem. -/
theorem absorbs (hs : 0 ≤ s) (h : 0 < A.remaining r s) :
    A.remaining (r+s) s = A.mult (r+s) := by
  have he := (A.remaining_pos r s hs).mp h
  rw [← A.remaining_of_eq r s he]
  calc
    _ = A.remaining r (s+s) := by simp only [remaining,survivors,he,add_assoc]
    _ = _ := (A.remaining_congr r s hs (add_nonneg hs hs) (fun i => by
      simp only [Pi.add_apply]; constructor <;> intro <;> linarith)).symm

/-- The exact number of surviving chart ties is the highest
local multiplicity at the original coefficient where the cost
is positive. If there is no such point the number is zero. -/
theorem intrinsic (hr : 0 ≤ r) (hs : 0 ≤ s) {k : ℕ} (hk : 0 < k) :
    k ≤ A.remaining r s ↔ ∃ w ∈ A.locus r k, 0 < charge u s w := by
  constructor
  · intro h
    have hp := hk.trans_le h
    have he := (A.remaining_pos r s hs).mp hp
    obtain ⟨w,hw,hg⟩ := (A.persistent_locus (r+s) s (add_nonneg hr hs) hs).mp
      (A.absorbs r s hs hp)
    have hx := A.locus_subset _ (add_nonneg hr hs) _ hw
    obtain ⟨m,hm,hl⟩ := hw
    rw [he] at hl
    rw [A.remaining_of_eq r s he] at h
    exact ⟨w,⟨m,h.trans hm,(A.unit_iff r s hr hs hx hg).mp hl⟩,hg⟩
  rintro ⟨w,hw,hg⟩
  have hx := A.locus_subset r hr k hw
  obtain ⟨m,hm,hl⟩ := hw
  have ho := A.global_order (r+s) (add_nonneg hr hs) ((A.unit_iff r s hr hs hx hg).mpr hl)
  obtain ⟨he,h'⟩ := ho.resolve_left (A.lam_mono r s hs).not_gt
  rw [A.remaining_of_eq r s he]
  exact hm.trans h'

/-- Equality of the vanishing tests on the resolved and intrinsic
sets. No equality between the sets themselves is required. -/
theorem detects (hr : 0 ≤ r) (hs : 0 ≤ s) {k : ℕ} (hk : 0 < k) :
    (∀ w ∈ A.stratum r k, charge u s w = 0) ↔
      ∀ w ∈ A.locus r k, charge u s w = 0 := by
  have h := (A.stratum_iff r s hs k).symm.trans (A.intrinsic r s hr hs hk)
  have h' := not_congr h
  push Not at h'
  refine Iff.trans (forall_congr' fun w => forall_congr' fun hw => ?_) (h'.trans ?_)
  · exact ⟨fun he => he.le,fun he =>
      he.antisymm (A.charge_nonneg s (A.stratum_optimal r hk hw).1)⟩
  exact forall_congr' fun w => forall_congr' fun hw =>
    ⟨fun he => he.antisymm (A.charge_nonneg s (A.locus_subset r hr k hw)),fun he => he.le⟩

/-- A single formula for arbitrary real logarithmic credit, including
zero and negative credit. The local multiplicity is always positive. -/
theorem passes_locus (hr : 0 ≤ r) (hs : 0 ≤ s) (t : ℝ) :
    A.Passes (r+s) (A.lam r) t ↔ ∀ w ∈ A.locus r (max 1 ⌈t⌉₊), charge u s w = 0 := by
  let k := max 1 ⌈t⌉₊
  have hk : 0 < k := lt_max_iff.mpr (.inl one_pos)
  have hv : A.remaining r s < k ↔ ∀ w ∈ A.locus r k, charge u s w = 0 := by
    rw [← not_le,A.intrinsic r s hr hs hk]
    push Not
    exact forall_congr' fun w => forall_congr' fun hw =>
      ⟨fun h => h.antisymm (A.charge_nonneg s (A.locus_subset r hr k hw)),fun h => h.le⟩
  refine Iff.trans ?_ hv
  rw [A.passes_iff]
  rcases (A.lam_mono r s hs).lt_or_eq with h|h
  · rw [(A.strict_increase r s hs).mp h]
    exact iff_of_true (.inl h) hk
  rw [A.remaining_of_eq r s h.symm,or_iff_right h.not_lt,and_iff_right h]
  have hp : 1 ≤ A.mult (r+s) := A.mult_pos _
  unfold k
  rw [lt_max_iff,or_iff_right hp.not_gt,Nat.lt_ceil]

/-- The volume law for a second reweighting holds under the same
prior measure used by the sublevel filtration. -/
theorem second (hr : 0 ≤ r) (hs : 0 ≤ s) :
    HasLLCExponentsOn (weightedPrior (priorMeasure (charge u r * B.φ) univ)
      (charge u s)) B.W B.excess (A.lam (r+s)) (A.mult (r+s)) := by
  have hw := B.standing.compact.measurableSet
  have he : (weightedPrior (priorMeasure (charge u r * B.φ) univ) (charge u s)).restrict B.W =
      (priorMeasure (charge u (r+s) * B.φ) univ).restrict B.W := by
    rw [weightedPrior,priorMeasure,priorMeasure,Measure.restrict_univ,
      restrict_withDensity hw,restrict_withDensity hw,restrict_withDensity hw,
      ← withDensity_mul₀
        (((A.charge_continuous r hr).mul B.prior.continuousOn).aemeasurable hw).ennreal_ofReal
        ((A.charge_continuous s hs).aemeasurable hw).ennreal_ofReal]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hw] with w h
    simp only [Pi.mul_apply,A.charge_add r s hr hs h]
    rw [← ENNReal.ofReal_mul (mul_nonneg (A.charge_nonneg r h) (B.prior.nonneg h)),
      mul_right_comm]
  have hv : sublevelVol (weightedPrior (priorMeasure (charge u r * B.φ) univ) (charge u s))
      B.W B.excess = sublevelVol (priorMeasure (charge u (r+s) * B.φ) univ) B.W B.excess := by
    funext ε
    rw [sublevelVol,sublevelVol,inter_comm,← Measure.restrict_apply' hw,he,
      Measure.restrict_apply' hw,inter_comm]
  rw [HasLLCExponentsOn,hv]
  exact A.volume_law _ (add_nonneg hr hs)

theorem bill_locus (hr : 0 ≤ r) (hs : 0 ≤ s) (t : ℝ) :
    Sublevel.Bounded (weightedPrior (priorMeasure (charge u r * B.φ) univ)
      (charge u s)) B.W B.excess (A.lam r) t ↔
    ∀ w ∈ A.locus r (max 1 ⌈t⌉₊), charge u s w = 0 := by
  rw [Sublevel.threshold (A.second r s hr hs),← A.passes_iff,A.passes_locus r s hr hs]

include A in
theorem region (hr : 0 ≤ r) : Sublevel.Region (priorMeasure (charge u r * B.φ) univ)
    B.W B.excess := ⟨B.standing.compact,A.finite_prior r hr,B.excess_measurable⟩

/-- The local loci are unchanged by computing the same prior on
a different marked resolution. -/
theorem independent (hr : 0 ≤ r) {L : Type*} [Fintype L] {v : L → (Fin B.d → ℝ) → ℝ}
    (C : Family B v) (p : L → ℝ) (hp : 0 ≤ p) (he : charge v p = charge u r) :
    C.lam p = A.lam r ∧ C.locus p = A.locus r := by
  have hv := C.volume_law p hp
  rw [he] at hv
  have hl := (hv.unique (A.volume_law r hr)).1
  exact ⟨hl,funext fun k => by rw [locus,locus,he,hl]⟩

/-- One collection of compact sets tests *all* analytic functions.
Only the underlying prior is fixed. The proof can resolve each
function separately, then remove that auxiliary resolution. -/
theorem analytic_layer (hr : 0 ≤ r) (f : C(Fin B.d → ℝ, ℝ))
    (ha : AnalyticOnNhd ℝ f univ) (t : ℝ) :
    f ∈ (A.region r hr).ideal (A.lam r) t ↔ ∀ w ∈ A.locus r (max 1 ⌈t⌉₊), f w = 0 := by
  by_cases hn : ∃ w, f w ≠ 0
  · let v := fun i : Option J => i.elim (Sublevel.Region.square f) u
    have hv : ∀ i, Admissible (excessLoss q B.p B.w₀) B.W (v i) := by
      rintro (_|i)
      · exact Admissible.square ha hn
      exact A.mark i
    obtain ⟨C⟩ := exists_of_admissible (B := B) hv
    let p := fun i : Option J => i.elim 0 r
    let z := fun i : Option J => i.elim (1 : ℝ) (fun _ => 0)
    have hp : 0 ≤ p := by
      rintro (_|i)
      · exact le_rfl
      exact hr i
    have hz : 0 ≤ z := by
      rintro (_|i)
      · exact zero_le_one
      exact le_rfl
    have he : charge v p = charge u r := by
      ext w
      simp [charge,Fintype.prod_option,v,p]
    have hg : charge v z = Sublevel.Region.square f := by
      ext w
      simp [charge,Fintype.prod_option,v,z]
    obtain ⟨hc,hl⟩ := A.independent r hr C p hp he
    have h := C.bill_locus p z hp hz t
    rw [he,hg,hc,hl] at h
    rw [Sublevel.Region.mem_iff,h]
    simp only [Sublevel.Region.square,sq_eq_zero_iff]
  push Not at hn
  have he : f = 0 := ContinuousMap.ext hn
  rw [he]
  exact iff_of_true (Ideal.zero_mem _) (fun _ _ => rfl)

/-- The closed set testing the continuous ideal is the same
intrinsic layer used by the analytic test. -/
theorem forbidden_locus (hr : 0 ≤ r) (t : ℝ) :
    (A.region r hr).forbidden (A.lam r) t = A.locus r (max 1 ⌈t⌉₊) := by
  ext w
  let R := A.region r hr
  constructor
  · intro h
    have hs := (A.supported r hr).support_mono (R.forbidden_support _ _ h)
    have hk := R.forbidden_zero B.standing.conditionI.continuousOn_K
      B.standing.rfv.excessLoss_nonneg h
    obtain ⟨l,_,m,hm,hl⟩ := A.local_type r hr hs hk
    have ha := ((R.forbidden_iff ((A.type_iff r hr).mp hl)).mp h)
    have hu : A.lam r ≤ l := (A.global_order r hr hl).elim le_of_lt fun h => h.1.le
    obtain ⟨he,ht⟩ := ha.resolve_left hu.not_gt
    exact ⟨m,max_le hm (Nat.ceil_le.mpr ht),he ▸ hl⟩
  rintro ⟨m,hm,hl⟩
  have he := (A.type_iff r hr).mp hl
  exact (R.forbidden_iff he).mpr (.inr ⟨rfl,Nat.ceil_le.mp ((le_max_right _ _).trans hm)⟩)

/-- At the leading coefficient closure introduces no new globally
real analytic functions, for any choice of logarithmic credit. -/
theorem analytic_saturated (hr : 0 ≤ r) (f : C(Fin B.d → ℝ, ℝ))
    (ha : AnalyticOnNhd ℝ f univ) (t : ℝ) :
    f ∈ ((A.region r hr).ideal (A.lam r) t).closure ↔ f ∈ (A.region r hr).ideal (A.lam r) t := by
  rw [Sublevel.Region.ideal_closure,A.forbidden_locus r hr,A.analytic_layer r hr f ha]

end Rati.SLT.Phase.Basin.MarkedAtlas.Family

namespace Rati.SLT.Phase.Basin

open MeasureTheory SingularLearningTheory Set MarkedAtlas

variable {X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  (B : Basin q)

/-- No choice of atlas enters the definition. -/
def layer (k : ℕ) : Set (Fin B.d → ℝ) :=
  {w | ∃ m ≥ k, HasLocalSingularityType B.excess B.φ B.W w B.lam m}

theorem trivial_family :
    ∃ A : Family B (fun _ : Empty => 0), A.locus 0 = B.layer := by
  obtain ⟨A⟩ := Family.exists_of_admissible (B := B)
    (u := fun _ : Empty => 0) (fun i => i.elim)
  have hu : Family.charge (fun _ : Empty => (0 : (Fin B.d → ℝ) → ℝ)) 0 = 1 := by
    funext w
    simp [Family.charge]
  exact ⟨A,funext fun _ => by rw [Family.locus,layer,A.zero.1,hu,one_mul]⟩

theorem compact_layer (k : ℕ) : IsCompact (B.layer k) := by
  obtain ⟨A,h⟩ := B.trivial_family
  rw [← h]
  exact A.compact 0 le_rfl k

/-- The exact logarithmic sublevel ideal, on all real analytic
observables, is the vanishing ideal of a single compact layer. -/
theorem analytic_ideal (f : C(Fin B.d → ℝ, ℝ)) (ha : AnalyticOnNhd ℝ f univ) (t : ℝ) :
    f ∈ B.sublevelRegion.ideal B.lam t ↔ ∀ w ∈ B.layer (max 1 ⌈t⌉₊), f w = 0 := by
  obtain ⟨A,h⟩ := B.trivial_family
  have hu : Family.charge (fun _ : Empty => (0 : (Fin B.d → ℝ) → ℝ)) 0 = 1 := by
    funext w
    simp [Family.charge]
  have ht := A.analytic_layer 0 le_rfl f ha t
  rw [Sublevel.Region.mem_iff,A.zero.1,hu,one_mul,h] at ht
  exact ht

end Rati.SLT.Phase.Basin

namespace Rati.SLT.Phase.Basin.Modification

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {B : Basin q} (M : B.Modification)

theorem region : Sublevel.Region (priorMeasure M.density univ) B.W B.excess :=
  ⟨B.standing.compact,M.finite,B.excess_measurable⟩

/-- Membership at the global pair is exactly the local obstruction
to the original, unweighted budget. Exponents may be real. -/
theorem peak_forbidden (hc : M.Classified) :
    M.region.forbidden M.lam M.mult = M.peak := by
  ext w
  constructor
  · intro h
    obtain ⟨l,m,hl⟩ := hc.localize w (M.region.forbidden_support _ _ h)
      (M.region.forbidden_zero B.standing.conditionI.continuousOn_K
        B.standing.rfv.excessLoss_nonneg h)
    obtain ⟨_,hb⟩ := (M.balls hl).exists
    have ht := M.global_le hb
    have hf := (M.region.forbidden_iff hl).mp h
    obtain ⟨he,hm⟩ := hf.resolve_left ((ht.elim le_of_lt fun h => h.1.le).not_gt)
    have hu := (ht.resolve_left (by rw [he]; exact lt_irrefl _)).2
    rw [he,hu.antisymm hm] at hl
    exact hl
  exact fun h => (M.region.forbidden_iff h).mpr (.inr ⟨rfl,le_rfl⟩)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {b t : ℕ × Ω → ℝ}

/-- The closed critical ideal is the kernel of posterior
mean-square evaluation in probability. No power law for the
observable is assumed. -/
theorem posterior_ideal (hc : M.Classified) (hiid : IsIIDSample q Xs P) (hw : Window P b t)
    (ht : Tendsto t (inProbability P) atTop) (f : C(Fin B.d → ℝ, ℝ)) :
    TendstoInMeasure P
      (fun n ω => temperedCost B.p B.W M.density (fun w => f w ^ 2) (b (n,ω)) Xs n ω)
      atTop (fun _ => 0) ↔ f ∈ (M.region.ideal M.lam M.mult).closure := by
  rw [Sublevel.Region.ideal_closure,M.peak_forbidden hc]
  refine tendsto_inProbability_iff.symm.trans
    ((M.test_zero_iff hc hiid hw ht (f.continuous.pow 2).continuousOn
      (fun _ _ => sq_nonneg _)).trans ?_)
  exact forall_congr' fun _ => forall_congr' fun _ => sq_eq_zero_iff

end Rati.SLT.Phase.Basin.Modification

namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  (B : Basin q)

/-- At any logarithmic credit the continuous closure is the
vanishing ideal of the same intrinsic layer. -/
theorem closed_ideal (f : C(Fin B.d → ℝ, ℝ)) (t : ℝ) :
    f ∈ (B.sublevelRegion.ideal B.lam t).closure ↔
      ∀ w ∈ B.layer (max 1 ⌈t⌉₊), f w = 0 := by
  obtain ⟨A,h⟩ := B.trivial_family
  have hu : MarkedAtlas.Family.charge (fun _ : Empty => (0 : (Fin B.d → ℝ) → ℝ)) 0 = 1 := by
    funext w
    simp [MarkedAtlas.Family.charge]
  have hv := A.forbidden_locus 0 le_rfl t
  rw [A.zero.1,h] at hv
  rw [Sublevel.Region.ideal_closure,← hv]
  unfold Sublevel.Region.forbidden
  rw [hu,one_mul]

/-- For analytic functions no closure is needed in the posterior
mean-square criterion. The same threshold applies for every
adaptive inverse temperature on the stated window. -/
theorem posterior_analytic [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xs : ℕ → Ω → X} {b t : ℕ × Ω → ℝ} (hiid : IsIIDSample q Xs P)
    (hw : Modification.Window P b t) (ht : Tendsto t (inProbability P) atTop)
    (f : C(Fin B.d → ℝ, ℝ)) (ha : AnalyticOnNhd ℝ f univ) :
    TendstoInMeasure P
      (fun n ω => temperedCost B.p B.W B.φ (fun w => f w ^ 2) (b (n,ω)) Xs n ω)
      atTop (fun _ => 0) ↔ f ∈ B.sublevelRegion.ideal B.lam B.m := by
  refine ((Modification.original B).posterior_ideal (Modification.classified B)
    hiid hw ht f).trans ?_
  exact (B.closed_ideal f B.m).trans (B.analytic_ideal f ha B.m).symm

end Rati.SLT.Phase.Basin
