/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.SquareLaw

/-!
# The covariance ellipsoid of an entire family of likelihood contrasts

One almost-sure event describes every subsequential limit of the
normalized joint walk. The ellipsoid is defined by testing all linear
combinations against their population variances. We also characterize it
as the image of centered unit L² directions, and it suffices to use the
span of the original scores. This treatment includes exact affine
dependencies among competing reference predictions.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter Topology Set Function

/-- A relatively compact sequence together with its exact cluster set.
The extraction form allows a second, possibly data-dependent, sequence
to be studied along the very same indices. -/
structure CompactTrace {E : Type*} [TopologicalSpace E] (u : ℕ → E) (S : Set E) : Prop where
  select : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ z ∈ S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    Tendsto (u ∘ φ ∘ ψ) atTop (𝓝 z)
  reach : ∀ z ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 z)

namespace CompactTrace

variable {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
  {u : ℕ → E} {S : Set E} (H : CompactTrace u S)
include H

theorem nonempty : S.Nonempty := by
  obtain ⟨z, hz, _⟩ := H.select id strictMono_id
  exact ⟨z,hz⟩

theorem cluster_iff [FirstCountableTopology E] [T2Space E] {z : E} :
    MapClusterPt z atTop u ↔ z ∈ S := by
  constructor
  · intro h
    obtain ⟨φ, hφ, ht⟩ := h.tendsto_subseq
    obtain ⟨w, hw, ψ, hψ, hu⟩ := H.select φ hφ
    rwa [tendsto_nhds_unique (ht.comp hψ.tendsto_atTop) hu]
  intro h
  obtain ⟨φ, hφ, ht⟩ := H.reach z h
  exact MapClusterPt.of_comp hφ.tendsto_atTop ht.mapClusterPt

theorem image {v : ℕ → Y} {f : E → Y}
    (h : ∀ z ∈ S, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (u ∘ φ) atTop (𝓝 z) → Tendsto (v ∘ φ) atTop (𝓝 (f z))) :
    CompactTrace v (f '' S) := by
  constructor
  · intro φ hφ
    obtain ⟨z, hz, ψ, hψ, hu⟩ := H.select φ hφ
    exact ⟨f z, mem_image_of_mem f hz, ψ, hψ, h _ hz _ (hφ.comp hψ) hu⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨φ, hφ, ht⟩ := H.reach z hz
  exact ⟨φ, hφ, h _ hz _ hφ ht⟩

theorem eventually {p : ℕ → Prop}
    (h : ∀ z ∈ S, ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (u ∘ φ) atTop (𝓝 z) → ∀ᶠ n in atTop, p (φ n)) :
    ∀ᶠ n in atTop, p n := by
  by_contra hh
  obtain ⟨φ, hφ, he⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
  obtain ⟨z, hz, ψ, hψ, hu⟩ := H.select φ hφ
  obtain ⟨k, hk⟩ := (h _ hz _ (hφ.comp hψ) hu).exists
  exact he _ hk

theorem limit_iff [T2Space E] {z : E} :
    Tendsto u atTop (𝓝 z) ↔ ∀ w ∈ S, w = z := by
  constructor
  · intro ht w hw
    obtain ⟨φ, hφ, hu⟩ := H.reach w hw
    exact tendsto_nhds_unique hu (ht.comp hφ.tendsto_atTop)
  intro h
  exact tendsto_def.mpr fun _ hs =>
    H.eventually fun w hw _ _ ht => (h w hw ▸ ht : Tendsto _ _ (𝓝 z)).eventually hs

end CompactTrace
end Rati.SLT.Phase

noncomputable section
namespace Rati.SLT.Phase.Stream.LIL

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {X I : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {f h : X → ℝ} {n : ℕ} {a b c ε : ℝ}

variable [Fintype I] {F : I → X → ℝ} {y : I → ℝ}

def combination (F : I → X → ℝ) (u : I → ℝ) (x : X) := ∑ i, u i * F i x

/-- All scalar variance inequalities. This definition works unchanged
when the covariance matrix has a kernel. -/
def ellipsoid (q : Measure X) (F : I → X → ℝ) :=
  {y : I → ℝ | ∀ u : I → ℝ, (∑ i, u i * y i)^2 ≤
    cross q (combination F u) (combination F u)}

theorem combination_score (hF : ∀ i, Score q (F i)) (u : I → ℝ) :
    Score q (combination F u) := by
  have h i := (hF i).scale (u i)
  refine ⟨Finset.measurable_fun_sum _ fun i _ => (h i).measurable,
    memLp_finsetSum _ (fun i _ => (h i).second), ?_⟩
  have hu i : Integrable (fun x => u i * F i x) q := (h i).integrable
  unfold combination
  rw [integral_finsetSum _ fun i _ => hu i]
  exact Finset.sum_eq_zero fun i _ => (h i).zero

omit [MeasurableSpace X] in
theorem reading_combination (F : I → X → ℝ) (u : I → ℝ) (z : ℕ → X) (n : ℕ) :
    reading (combination F u) n z = ∑ i, u i * vector F z n i := by
  unfold reading total combination
  rw [Finset.sum_comm, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum, mul_div_assoc]; rfl

omit [IsProbabilityMeasure q] in
theorem cross_combination (hF : ∀ i, Score q (F i)) (hh : Score q h) (u : I → ℝ) :
    cross q (combination F u) h = ∑ i, u i * cross q (F i) h := by
  have hi (i : I) : Integrable (fun x => u i * (F i x * h x)) q :=
    ((hF i).second.integrable_mul hh.second).const_mul _
  simp only [cross, combination, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_const_mul]

/-- Action of the covariance matrix. -/
def gram (q : Measure X) (F : I → X → ℝ) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun u i := ∑ j, u j * cross q (F j) (F i)
  map_add' u v := by ext i; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a u := by ext i; simp [Finset.mul_sum, mul_assoc]

omit [IsProbabilityMeasure q] in
theorem gram_eq (hF : ∀ i, Score q (F i)) (u : I → ℝ) (i : I) :
    gram q F u i = cross q (F i) (combination F u) :=
  (cross_combination hF (hF i) u).symm.trans (cross_comm ..)

theorem norm_gram (hF : ∀ i, Score q (F i)) (u : I → ℝ) :
    cross q (combination F u) (combination F u) = ∑ i, u i * gram q F u i := by
  rw [cross_combination hF (combination_score hF u)]
  simp only [gram_eq hF]

omit [IsProbabilityMeasure q] in
theorem cross_bound (hf : Score q f) (hh : Score q h) (hv : cross q h h ≤ 1) :
    cross q f h ^ 2 ≤ cross q f f := by
  let a := cross q f h
  have he := cross_nonneg q (fun x => f x + -a * h x)
  rw [cross_combine hf hh, cross_comm q h f] at he
  change cross q f f + 2 * -a * a + (-a)^2 * cross q h h ≥ 0 at he
  change a^2 ≤ _
  linarith only [he, mul_le_mul_of_nonneg_left hv (sq_nonneg a)]

theorem direction_mem (hF : ∀ i, Score q (F i)) (hh : Score q h) (hv : cross q h h ≤ 1) :
    (fun i => cross q (F i) h) ∈ ellipsoid q F := by
  intro u
  rw [← cross_combination hF hh]
  exact cross_bound (combination_score hF u) hh hv

/-- Only directions in the span of the observed scores are needed. -/
theorem ellipsoid_iff (hF : ∀ i, Score q (F i)) :
    y ∈ ellipsoid q F ↔ ∃ u, gram q F u = y ∧
      cross q (combination F u) (combination F u) ≤ 1 := by
  classical
  constructor
  · intro hy
    have hr : y ∈ LinearMap.range (gram q F) := by
      by_contra he
      obtain ⟨g, hg, hk⟩ := Submodule.exists_le_ker_of_notMem he
      let u := fun i => g (Pi.single i 1)
      have eq (v : I → ℝ) : g v = ∑ i, u i * v i := by
        have hv : (∑ i : I, v i • (Pi.single i 1 : I → ℝ)) = v := by
          ext i
          simp [Finset.sum_apply, Pi.single_apply]
        calc
          g v = g (∑ i, v i • (Pi.single i 1 : I → ℝ)) := congrArg g hv.symm
          _ = _ := by simp [u, map_sum, mul_comm]
      have h₀ : g (gram q F u) = 0 := hk ⟨u,rfl⟩
      have hb := hy u
      rw [← eq, norm_gram hF, ← eq, h₀] at hb
      exact (sq_pos_of_ne_zero hg).not_ge hb
    obtain ⟨u, rfl⟩ := hr
    refine ⟨u,rfl,?_⟩
    have hb := hy u
    rw [← norm_gram hF] at hb
    nlinarith
  rintro ⟨u, rfl, hu⟩
  rw [show gram q F u = _ from funext (gram_eq hF u)]
  exact direction_mem hF (combination_score hF u) hu


/-- The support function is attained in the direction of the linear
combination itself, with the zero direction covering degeneracies. -/
theorem extreme (hF : ∀ i, Score q (F i)) (u : I → ℝ) :
    ∃ y ∈ ellipsoid q F,
      ∑ i, u i * y i = √(cross q (combination F u) (combination F u)) := by
  let g := combination F u
  let s := √(cross q g g)
  have hs : s ^ 2 = cross q g g := sq_sqrt (cross_nonneg ..)
  have hg : Score q g := combination_score hF u
  have hv : cross q (fun x => s⁻¹ * g x) (fun x => s⁻¹ * g x) ≤ 1 := by
    rw [cross_scale, ← hs, ← mul_pow]
    by_cases hz : s = 0
    · simp [hz]
    rw [inv_mul_cancel₀ hz, one_pow]
  refine ⟨_, direction_mem hF (hg.scale _) hv, ?_⟩
  rw [← cross_combination hF (hg.scale _)]
  change (∫ x, g x * (s⁻¹ * g x) ∂q) = s
  simp_rw [mul_left_comm (g _) s⁻¹]
  rw [integral_const_mul, show ∫ x, g x * g x ∂q = s^2 from hs.symm]
  by_cases hz : s = 0
  · simp [hz]
  rw [sq, inv_mul_cancel_left₀ hz]

private theorem above (hF : ∀ i, Score q (F i)) (u : I → ℝ) :
    ∀ᵐ z ∂law q, ∀ y, MapClusterPt y atTop (vector F z) →
      (∑ i, u i * y i)^2 ≤ ∑ i, u i * gram q F u i := by
  let a := √(cross q (combination F u) (combination F u))
  have he (k : ℕ) := (combination_score hF u).upper
    (lt_add_of_pos_right a (show (0:ℝ) < 1/(k+1) by positivity))
  filter_upwards [ae_all_iff.mpr he] with z hz y hy
  have hh : |∑ i, u i * y i| ≤ a := by
    by_contra! h
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    have hd : a + 1 / ((k:ℝ)+1) < |∑ i, u i * y i| := by linarith
    have ht : Continuous (fun v : I → ℝ => |∑ i, u i * v i|) := by fun_prop
    obtain ⟨n, hn, hw⟩ := ((hy.frequently (ht.continuousAt.eventually_const_lt hd)).and_eventually
      (hz k)).exists
    rw [reading_combination] at hw
    exact hw.not_gt hn
  rw [← norm_gram hF]
  have hs := sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2
  exact hs.trans_eq (sq_sqrt (cross_nonneg ..))

private theorem outer (hF : ∀ i, Score q (F i)) :
    ∀ᵐ z ∂law q, ∀ y, MapClusterPt y atTop (vector F z) → y ∈ ellipsoid q F := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense (I → ℝ)
  filter_upwards [(ae_ball_iff hs).mpr (fun u _ => above hF u)] with z hz y hy
  have hg := (gram q F).continuous_of_finiteDimensional
  have ht : Continuous (fun u : I → ℝ => ∑ i, u i * gram q F u i) := by fun_prop
  have hc : IsClosed {u : I → ℝ | (∑ i, u i * y i)^2 ≤ ∑ i, u i * gram q F u i} :=
    isClosed_le (by fun_prop) ht
  intro u
  rw [norm_gram hF]
  exact hc.closure_subset_iff.mpr (fun v hv => hz v hv y hy) (hd u)

private theorem inner (hF : ∀ i, Score q (F i)) (hy : y ∈ ellipsoid q F) :
    ∀ᵐ z ∂law q, MapClusterPt y atTop (vector F z) := by
  obtain ⟨u, rfl, hv⟩ := (ellipsoid_iff hF).mp hy
  let r (k : ℕ) := 1 - 1 / ((k:ℝ)+1)
  have he (k) : r k ^ 2 < 1 := by
    have ha : 0 < 1 / ((k:ℝ)+1) := by positivity
    have hb : 1 / ((k:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr
      (le_add_of_nonneg_left (by positivity))
    unfold r
    nlinarith
  have hc (k) := cluster hF ((combination_score hF u).scale (r k)) (by
    rw [cross_scale]
    exact (mul_le_of_le_one_right (sq_nonneg _) hv).trans_lt (he k))
  have hr : Tendsto r atTop (𝓝 1) := by
    have ht : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht)
  filter_upwards [ae_all_iff.mpr hc] with z hz
  have hh (k : ℕ) : (fun i => cross q (F i) (fun x => r k * combination F u x)) =
      r k • gram q F u := by
    ext i
    rw [Pi.smul_apply, smul_eq_mul, gram_eq hF]
    unfold cross
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm ..)
  have ht := hr.smul (tendsto_const_nhds (x := gram q F u))
  rw [one_smul] at ht
  have his : IsClosed {y | MapClusterPt y atTop (vector F z)} := isClosed_setOfPred_clusterPt
  exact his.mem_of_tendsto ht (.of_forall fun k => by rw [← hh]; exact hz k)

/-- The vector compact law of the iterated logarithm. All limits are
taken on a single probability-one event. Arbitrary observation spaces
and degenerate covariance are allowed. -/
theorem compact_law (hF : ∀ i, Score q (F i)) :
    ∀ᵐ z ∂law q, CompactTrace (vector F z) (ellipsoid q F) := by
  let b := fun i => √(cross q (F i) (F i)) + 1
  have hu (i) := (hF i).upper (show √(cross q (F i) (F i)) < b i from lt_add_one _)
  obtain ⟨s, hs, hc, hd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    (ellipsoid q F)).exists_countable_dense_subset
  filter_upwards [outer hF, (ae_ball_iff hc).mpr fun y hy => inner hF (hs hy),
    ae_all_iff.mpr hu] with z hz he hu
  constructor
  · intro φ hφ
    have hu' : ∀ᶠ n in atTop, vector F z n ∈ Icc (-b) b := by
      filter_upwards [eventually_all.mpr hu] with n hn
      exact ⟨fun i => (abs_lt.mp (hn i)).1.le, fun i => (abs_lt.mp (hn i)).2.le⟩
    obtain ⟨w, _, ψ, hψ, ht⟩ := (isCompact_Icc (a := -b) (b := b)).tendsto_subseq'
      (x := vector F z ∘ φ) (hφ.tendsto_atTop.eventually hu').frequently
    exact ⟨w, hz _ (MapClusterPt.of_comp (hφ.comp hψ).tendsto_atTop ht.mapClusterPt),
      ψ, hψ, ht⟩
  intro y hy
  have his : IsClosed {y | MapClusterPt y atTop (vector F z)} := isClosed_setOfPred_clusterPt
  have h : MapClusterPt y atTop (vector F z) :=
    his.closure_subset_iff.mpr (fun y hy => he y hy) (hd hy)
  exact h.tendsto_subseq

/-- Transfer to any iid realization. -/
theorem iid_trace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Xs : ℕ → Ω → X}
    (hiid : IsIIDSample q Xs P) (hF : ∀ i, Score q (F i)) :
    ∀ᵐ ω ∂P, CompactTrace (vector F (fun i => Xs i ω)) (ellipsoid q F) :=
  (preserving hiid).quasiMeasurePreserving.ae (compact_law hF)

end Rati.SLT.Phase.Stream.LIL
