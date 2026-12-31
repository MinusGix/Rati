/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.ContactRank
import RatiSLT.Analytic.Moderate

/-!
# A single challenger against a whole group

Let Uₙ(a) be the energy of a rival minus that of group member a.
The log odds of the group against the rival are log ∑ exp Uₙ(a).
At a common deterministic margin d the possible normalized limits
form an interval. Its lower endpoint subtracts the distance to the
convex hull. Its upper endpoint adds the largest pairwise width.

At the lower endpoint zero a leading-order trace is inconclusive.
The finer rank test settles both alternatives, even with nonunique
nearest mixtures. An exposed score gives a second sufficient
criterion using just the first-order trace and scalar overshoots.
-/

noncomputable section

namespace Rati.SLT.Phase.Stream.LIL.Hull

open MeasureTheory ProbabilityTheory Filter Topology Real Set Function SingularLearningTheory

variable {A X Ω : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  [Fintype A] [Nonempty A] {G : A → X → ℝ} {d : ℝ}

/-- Unnormalized log odds of a union against a single rival. -/
def aggregate (u : A → ℝ) := log (∑ a, exp (u a))

def peak (u : A → ℝ) := Finset.univ.sup' Finset.univ_nonempty u

theorem peak_continuous : Continuous (peak (A := A)) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty (fun i _ => continuous_apply i)

theorem peak_exists (u : A → ℝ) : ∃ i, peak u = u i := by
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
  exact ⟨a,ha⟩

theorem le_peak (u : A → ℝ) (a : A) : u a ≤ peak u :=
  Finset.le_sup' _ (Finset.mem_univ a)

theorem bounds (u : A → ℝ) :
    peak u ≤ aggregate u ∧ aggregate u ≤ peak u + log (Fintype.card A) := by
  have hp : 0 < ∑ a, exp (u a) :=
    Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
  rw [aggregate, le_log_iff_exp_le hp, log_le_iff_le_exp hp, exp_add, exp_log (by positivity)]
  constructor
  · obtain ⟨a,ha⟩ := peak_exists u
    rw [ha]
    exact Finset.single_le_sum (f := fun i => exp (u i))
      (fun _ _ => (exp_pos _).le) (Finset.mem_univ a)
  exact (Finset.sum_le_sum (g := fun _ => exp (peak u)) fun a _ =>
    exp_le_exp.mpr (le_peak u a)).trans_eq (by simp [mul_comm])

theorem aggregate_limit {u : ℕ → A → ℝ} {r : ℕ → ℝ} {z : A → ℝ}
    (hr : Tendsto r atTop atTop)
    (hu : ∀ a, Tendsto (fun n => u n a / r n) atTop (𝓝 (z a))) :
    Tendsto (fun n => aggregate (u n) / r n) atTop (𝓝 (peak z)) := by
  have h : Tendsto (fun n => peak (u n) / r n) atTop (𝓝 (peak z)) := by
    refine ((peak_continuous.tendsto z).comp (tendsto_pi_nhds.mpr hu)).congr' ?_
    filter_upwards [hr.eventually_gt_atTop 0] with n hn
    obtain ⟨a,ha⟩ := peak_exists (fun i => u n i / r n)
    obtain ⟨b,hb⟩ := peak_exists (u n)
    exact le_antisymm (ha.trans_le (div_le_div_of_nonneg_right (le_peak _ _) hn.le))
      ((congrArg (· / r n) hb).trans_le (le_peak (fun i => u n i / r n) b))
  have h' := h.add ((tendsto_const_nhds (x := log (Fintype.card A))).div_atTop hr)
  rw [add_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h h' ?_ ?_
  · exact (hr.eventually_gt_atTop 0).mono fun n hn =>
      div_le_div_of_nonneg_right (bounds _).1 hn.le
  filter_upwards [hr.eventually_gt_atTop 0] with n hn
  rw [← add_div]
  exact div_le_div_of_nonneg_right (bounds _).2 hn.le

/-- Largest individual standard deviation. -/
def widest (q : Measure X) (G : A → X → ℝ) :=
  peak fun a => √(cross q (G a) (G a))

/-- Support function of the active scores, in energy units. -/
def margin (d : ℝ) (y : A → ℝ) := peak fun a => d - y a

theorem margin_zero (d : ℝ) : margin d (0 : A → ℝ) = d := by
  obtain ⟨a,ha⟩ := peak_exists (fun _ : A => d)
  simpa only [margin, Pi.zero_apply, sub_zero] using ha

theorem margin_continuous (d : ℝ) : Continuous (margin (A := A) d) :=
  peak_continuous.comp (continuous_pi fun i => continuous_const.sub (continuous_apply i))

variable (hG : ∀ a, Score q (G a))

include hG

theorem margin_bounds (d : ℝ) {y : A → ℝ} (hy : y ∈ ellipsoid q G) :
    margin d y ∈ Icc (d - width q G) (d + widest q G) := by
  constructor
  · have he : d - margin d y ≤ width q G := (minimax hG).2
      ⟨y,hy,fun i => sub_le_comm.mp (le_peak (fun j => d - y j) i)⟩
    exact sub_le_comm.mp he
  obtain ⟨a,ha⟩ := peak_exists (fun a => d - y a)
  obtain ⟨u,rfl,hv⟩ := (ellipsoid_iff hG).mp hy
  have he := cross_bound (hG a) (combination_score hG u) hv
  have hz : |gram q G u a| ≤ widest q G := by
    rw [gram_eq hG, ← sqrt_sq_eq_abs]
    exact (sqrt_le_sqrt he).trans (le_peak _ _)
  exact ha.trans_le (by linarith [(abs_le.mp hz).1])

theorem endpoints (d : ℝ) :
    d - width q G ∈ margin d '' ellipsoid q G ∧
    d + widest q G ∈ margin d '' ellipsoid q G := by
  constructor
  · obtain ⟨y,hy,he⟩ := (minimax hG).1
    exact ⟨y,hy,le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun a _ => sub_le_sub_left (he a) _)
      (margin_bounds hG d hy).1⟩
  classical
  obtain ⟨a,ha⟩ := peak_exists (fun a => √(cross q (G a) (G a)))
  have hh : |(-widest q G)| ≤
      √(cross q (combination G (Pi.single a 1)) (combination G (Pi.single a 1))) := by
    rw [point, abs_neg, widest, ha, abs_of_nonneg (sqrt_nonneg _)]
  obtain ⟨y,hy,he⟩ := (project hG _).mpr hh
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at he
  refine ⟨y,hy, (margin_bounds hG d hy).2.antisymm ?_⟩
  exact le_trans (le_of_eq (show d + widest q G = d - y a by linarith))
    (le_peak (fun i => d - y i) a)

theorem margin_image (d : ℝ) :
    margin d '' ellipsoid q G = Icc (d - width q G) (d + widest q G) := by
  apply Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    exact margin_bounds hG d hy
  intro x hx
  suffices ∃ y ∈ ellipsoid q G, x ∈ uIcc d (margin d y) by
    obtain ⟨y,hy,he⟩ := this
    let g : ℝ → ℝ := fun t => margin d (fun i => t * y i)
    have hg : Continuous g := (margin_continuous _).comp (by fun_prop)
    have h₀ : g 0 = d := by simpa [g, Pi.zero_def] using (margin_zero (A := A) d)
    have h₁ : g 1 = margin d y := by simp [g]
    rw [← h₁, ← h₀] at he
    obtain ⟨t,ht,rfl⟩ := intermediate_value_uIcc hg.continuousOn he
    rw [uIcc_of_le zero_le_one] at ht
    exact ⟨_,contract hy (by rw [abs_of_nonneg ht.1]; exact ht.2),rfl⟩
  rcases le_total x d with h|h
  · obtain ⟨y,hy,hv⟩ := (endpoints hG d).1
    exact ⟨y,hy,mem_uIcc.mpr (.inr ⟨hv.trans_le hx.1,h⟩)⟩
  obtain ⟨y,hy,hv⟩ := (endpoints hG d).2
  exact ⟨y,hy,mem_uIcc.mpr (.inl ⟨h,hx.2.trans_eq hv.symm⟩)⟩


omit hG

variable {b : ℕ → ℝ} {z U : ℕ → A → ℝ}

/-- All comparisons use the same temperature and normalized drift.
The deterministic corrections and vanishing errors are member-specific. -/
def Comparisons (b : ℕ → ℝ) (z U : ℕ → A → ℝ) (d : ℝ) :=
  ∀ a, ∃ v, Drift b v d ∧ Follows b v (fun n => z n a) (fun n => U n a)

omit [Fintype A] [Nonempty A] in
theorem Comparisons.limit (H : Comparisons b z U d) (hb : Moderate b)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {y : A → ℝ}
    (hy : Tendsto (z ∘ φ) atTop (𝓝 y)) (a : A) :
    Tendsto (fun k => U (φ k) a / (b (φ k) * radius (φ k))) atTop (𝓝 (d - y a)) := by
  obtain ⟨v,hv,h⟩ := H a
  unfold Follows at h
  have ht := ((h.div_atTop hb.grows).comp hφ).add
    ((hv.limit.comp hφ).sub (tendsto_pi_nhds.mp hy a))
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hφ.eventually (hb.grows.eventually_gt_atTop 0)] with k hk
  change 0 < b (φ k) * radius (φ k) at hk
  simp only [comp_apply, sub_div, mul_div_cancel_left₀ _ hk.ne', sub_add_cancel]

include hG in
/-- Every subsequential limit of the normalized log odds, including
the entire asymmetric interval when there are several members. -/
theorem Comparisons.interval (H : Comparisons b z U d) (hb : Moderate b)
    (ht : CompactTrace z (ellipsoid q G)) :
    CompactTrace (fun n => aggregate (U n) / (b n * radius n))
      (Icc (d - width q G) (d + widest q G)) := by
  rw [← margin_image hG]
  refine ht.image fun y _ φ hφ hy => ?_
  exact aggregate_limit (u := U ∘ φ) (hb.grows.comp hφ.tendsto_atTop)
    (H.limit hb hφ.tendsto_atTop hy)

include hG in
theorem Comparisons.protect (H : Comparisons b z U d) (hb : Moderate b)
    (ht : CompactTrace z (ellipsoid q G)) (hd : width q G < d) :
    Tendsto (fun n => aggregate (U n)) atTop atTop := by
  refine tendsto_atTop.mpr fun M => ht.eventually ?_
  intro y hy φ hφ hu
  have he : 0 < margin d y := (sub_pos.mpr hd).trans_le (margin_bounds hG d hy).1
  have hv := aggregate_limit (u := U ∘ φ) (hb.grows.comp hφ.tendsto_atTop)
    (H.limit hb hφ.tendsto_atTop hu)
  filter_upwards [((hb.grows.comp hφ.tendsto_atTop).atTop_mul_pos he hv).eventually_ge_atTop M,
    hφ.tendsto_atTop.eventually (hb.grows.eventually_gt_atTop 0)] with n hn hn'
  exact hn.trans_eq (mul_div_cancel₀ _ hn'.ne')

/-- A finite bound for every sufficiently late date. It can be used
with a different binding member on each date. -/
private theorem force {y x v : ℕ → ℝ} (hb : Moderate b) (hv : Drift b v d)
    (hx : Follows b v y x) (r : ℝ) :
    ∃ K : ℝ, ∀ᶠ n in atTop, K < time n * (y n - d) → x n ≤ r := by
  obtain ⟨M,hM⟩ := hv.window
  obtain ⟨c,hc,he⟩ := hb.lower
  unfold Follows at hx
  refine ⟨M + (|r|+1)/c,?_⟩
  filter_upwards [hM,he,hx.eventually_lt_const zero_lt_one,
    time_top.eventually_gt_atTop 0,hb.grows.eventually_gt_atTop 0] with n hm hu hz hp hr hn
  have h : (|r|+1)/c < time n * (y n - v n / (b n * radius n)) := by
    linarith only [hn, (abs_le.mp hm).2]
  have hw := pos_of_mul_pos_right (lt_trans (by positivity) h) hp.le
  have hh := ((div_lt_iff₀ hc).mp h).trans_le (show _ ≤ b n * radius n *
      (y n - v n / (b n * radius n)) by
    rw [mul_right_comm, mul_comm (time _), mul_comm _ (y _ - _)]
    linarith only [mul_le_mul_of_nonneg_right hu hw.le])
  rw [mul_sub,mul_div_cancel₀ _ hr.ne'] at hh
  linarith only [hh,hz,neg_le_abs r]

private theorem negative {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {y x v : ℕ → ℝ} (hb : Moderate b) (hv : Drift b v d) (hx : Follows b v y x)
    (ho : Tendsto (fun n => time (φ n) * (y (φ n) - d)) atTop atTop) :
    Tendsto (x ∘ φ) atTop atBot := by
  refine tendsto_atBot.mpr fun r => ?_
  obtain ⟨K,hK⟩ := force hb hv hx r
  filter_upwards [hφ.eventually hK,ho.eventually_gt_atTop K] with k he hk using he hk

private theorem aggregate_low {φ : ℕ → ℕ}
    (hs : ∀ a, Tendsto (fun k => U (φ k) a) atTop atBot) :
    Tendsto (fun k => aggregate (U (φ k))) atTop atBot := by
  refine tendsto_atBot.mpr fun r => ?_
  filter_upwards [eventually_all.mpr fun a =>
    (hs a).eventually_le_atBot (r - log (Fintype.card A))] with k hk
  exact (bounds _).2.trans (add_le_of_le_sub_right
    (Finset.sup'_le Finset.univ_nonempty _ fun a _ => hk a))

/-- Escape along a common subsequence, even when the normalized
log odds have lower endpoint zero. -/
theorem Comparisons.displacement (C : Comparisons b z U d) (hb : Moderate b)
    (he : Displaces d z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => aggregate (U (φ k))) atTop atBot := by
  choose ψ hψ hs using fun n : ℕ => frequently_atTop.mp (he n) n
  obtain ⟨φ,hφ,h⟩ := strictMono_subseq_of_id_le hψ
  refine ⟨ψ ∘ φ,h,aggregate_low fun a => ?_⟩
  obtain ⟨v,hv,hx⟩ := C a
  exact negative h.tendsto_atTop hb hv hx
    ((tendsto_atTop_mono (g := fun n => time (ψ n) * (z (ψ n) a - d))
      (fun n => (hs n a).le) tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop)

/-- At a resistant contact every outside share vanishes relative to
the group even though the normalized gap gets arbitrarily small. -/
theorem Comparisons.resistance (C : Comparisons b z U d) (hb : Moderate b)
    (he : Resists d z) : Tendsto (fun n => aggregate (U n)) atTop atTop := by
  refine tendsto_atTop.mpr fun r => ?_
  have hs (a : A) : ∃ K : ℝ, ∀ᶠ n in atTop,
      time n * (z n a - d) < -K → r ≤ U n a := by
    obtain ⟨v,hv,hx⟩ := C a
    obtain ⟨K,hK⟩ := force hb hv.neg hx.neg (-r)
    refine ⟨K,hK.mono fun n hn h => ?_⟩
    exact neg_le_neg_iff.mp (hn (by simp only [Pi.neg_apply]; linarith only [h]))
  choose K hk using hs
  filter_upwards [eventually_all.mpr hk, he (peak K)] with n hn hh
  obtain ⟨a,ha⟩ := hh
  exact (hn a (ha.trans_le (neg_le_neg (le_peak K a)))).trans
    ((le_peak (U n) a).trans (bounds _).1)

include hG in
/-- A simultaneous strict advantage makes the whole union lose. -/
theorem Comparisons.escape (H : Comparisons b z U d) (hb : Moderate b)
    (ht : CompactTrace z (ellipsoid q G)) (hd : d < width q G) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => aggregate (U (φ k))) atTop atBot := by
  obtain ⟨y,hy,h⟩ := (minimax hG).1
  obtain ⟨φ,hφ,hz⟩ := ht.reach y hy
  refine ⟨φ,hφ,aggregate_low fun a => ?_⟩
  obtain ⟨v,hv,hx⟩ := H a
  exact negative hφ.tendsto_atTop hb hv hx
    ((time_top.comp hφ.tendsto_atTop).atTop_mul_pos (sub_pos.mpr (hd.trans_le (h a)))
      ((tendsto_pi_nhds.mp hz a).sub_const d))


/-- A sample has the correct joint trace, retains every almost sure
identity between scores, and realizes sharp one-sided excursions. -/
structure Observed (q : Measure X) (G : A → X → ℝ) (z : ℕ → A → ℝ) : Prop where
  trace : CompactTrace z (ellipsoid q G)
  exact : ∀ a b, G a =ᵐ[q] G b → ∀ n, z n a = z n b
  sharp : ∀ a, Extremes (fun n => z n a) √(cross q (G a) (G a))

omit [Nonempty A] in
include hG in
theorem observed [MeasurableSpace Ω] {P : Measure Ω} {Xs : ℕ → Ω → X}
    (hiid : IsIIDSample q Xs P) (h₃ : ∀ a, MemLp (G a) 3 q) :
    ∀ᵐ ω ∂P, Observed q G (vector G (fun k => Xs k ω)) := by
  have he : ∀ᵐ ω ∂P, ∀ a b, G a =ᵐ[q] G b → ∀ k, G a (Xs k ω) = G b (Xs k ω) :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => ae_all_iff.mpr fun h =>
      ae_all_iff.mpr fun k => (hiid.measurePreserving k).quasiMeasurePreserving.ae h
  filter_upwards [iid_trace hiid hG, he, ae_all_iff.mpr fun a =>
    iid_extremes hiid (hG a) (h₃ a)] with ω hω hr hs
  refine ⟨hω, ?_, fun a => (hs a).1⟩
  intro a b h n
  exact congrArg (· / radius n) (Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) =>
    hr a b h i)

private theorem subsequence {f : ℕ → ℝ} (h : ∀ K : ℝ, ∃ᶠ n in atTop, K < f n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop atTop := by
  choose ψ hψ he using fun n : ℕ => frequently_atTop.mp (h n) n
  obtain ⟨φ,hφ,h⟩ := strictMono_subseq_of_id_le hψ
  exact ⟨_,h,(tendsto_atTop_mono (g := f ∘ ψ) (fun n => (he n).le)
    tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop⟩

omit [Nonempty A] in
include hG in
/-- At an exposed critical contact all members lose on one subsequence,
even if the exposed reference occurs several times. -/
theorem Observed.critical (H : Observed q G z) (hd : 0 < width q G)
    {a : A} (ha : Exposed q G a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, Tendsto
      (fun k => time (φ k) * (z (φ k) i - width q G)) atTop atTop := by
  have he := H.sharp a
  rw [← of_exposed hG ha] at he
  obtain ⟨φ,hφ,h⟩ := subsequence (he.high hd)
  obtain ⟨y,hy,ψ,hψ,ht⟩ := H.trace.select φ hφ
  let χ := φ ∘ ψ
  have hχ : StrictMono χ := hφ.comp hψ
  have ho : Tendsto (fun n => time (χ n) * (z (χ n) a - width q G)) atTop atTop :=
    h.comp hψ.tendsto_atTop
  have hh : width q G ≤ y a := by
    refine ge_of_tendsto (tendsto_pi_nhds.mp ht a) ?_
    filter_upwards [ho.eventually_gt_atTop 0,
      hχ.tendsto_atTop.eventually (time_top.eventually_gt_atTop 0)] with n hn hp
    exact (sub_pos.mp (pos_of_mul_pos_right hn hp.le)).le
  obtain ⟨u,rfl,hv⟩ := (ellipsoid_iff hG).mp hy
  rw [gram_eq hG] at hh
  refine ⟨χ,hχ,fun i => ?_⟩
  rcases strict_contact hG ha hd (combination_score hG _) hv hh i with hia|hi
  · simp_rw [H.exact i a hia]
    exact ho
  rw [← gram_eq hG] at hi
  exact (time_top.comp hχ.tendsto_atTop).atTop_mul_pos (sub_pos.mpr hi)
    ((tendsto_pi_nhds.mp ht i).sub_const _)

include hG in
theorem Comparisons.critical (C : Comparisons b z U d) (hb : Moderate b)
    (H : Observed q G z) (hd : 0 < d) (he : d = width q G)
    {a : A} (ha : Exposed q G a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => aggregate (U (φ k))) atTop atBot := by
  subst d
  obtain ⟨φ,hφ,ht⟩ := H.critical hG hd ha
  refine ⟨φ,hφ,aggregate_low fun i => ?_⟩
  obtain ⟨v,hv,hx⟩ := C i
  exact negative hφ.tendsto_atTop hb hv hx (ht i)

end Rati.SLT.Phase.Stream.LIL.Hull
