/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.GibbsFamily
import RatiSLT.Phase.Joint

/-!
# Selection by successive random scores

Consider a finite Gibbs family. Its log weights have any finite
hierarchy of diverging, separated scales, then an order-one term.
At each scale retain the maximizers on the previous face. The terminal
weights on the surviving face determine **both** the limiting posterior
and the log partition after subtracting the best diverging score.

Weak convergence alone can lose the next scale at a tie. The needed
stability is automatic for deterministic scores. For random scores,
we require almost every limiting tie to be an exact sample tie. This
allows singular Gaussian covariances and duplicated alternatives.

The continuous mapping argument uses the empirical constraints on
the inputs. Continuity in directions that break exact ties is unnecessary.
-/

noncomputable section
namespace Rati.SLT.Phase

open MeasureTheory Filter Topology Set Real

variable {Ω Ω' E I α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]

section Mapping

variable {F : Type*} [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E]
  [MeasurableSpace F] [PseudoMetricSpace F] [BorelSpace F]
  {Y : ℕ → Ω → E} {Z : Ω' → E} {g : ℕ → E → F} {G : E → F} {C : Set E}

/-- Extended mapping theorem on a common set of admissible inputs.
The maps can vary with the date and may have different limits on
different faces of the support. -/
theorem moving_map (h : TendstoInDistribution Y atTop Z (fun _ => P) Q)
    (hc : ∀ n, ∀ᵐ ω ∂P, Y n ω ∈ C)
    (hm : ∀ n, Measurable (g n)) (hG : AEMeasurable (G ∘ Z) Q)
    (ht : ∀ᵐ ω ∂Q, Tendsto (Function.uncurry g) (atTop ×ˢ 𝓝[C] Z ω) (𝓝 (G (Z ω)))) :
    TendstoInDistribution (fun n => g n ∘ Y n) atTop (G ∘ Z) (fun _ => P) Q := by
  have ha (n) := (hm n).comp_aemeasurable (h.forall_aemeasurable n)
  refine ⟨ha,hG,tendsto_of_forall_isClosed_limsup_le' fun S hs => ?_⟩
  change limsup (fun n => P.map (g n ∘ Y n) S) atTop ≤ Q.map (G ∘ Z) S
  let K (N : ℕ) := closure {y ∈ C | ∃ n ≥ N, g n y ∈ S}
  have hk (N) : IsClosed (K N) := isClosed_closure
  have hd : Antitone K := by
    intro i j hij
    apply closure_mono
    rintro y ⟨hy,n,hn,hn'⟩
    exact ⟨hy,n,hij.trans hn,hn'⟩
  have hlim := tendsto_measure_iInter_atTop (μ := Q.map Z)
    (fun n => (hk n).measurableSet.nullMeasurableSet) hd ⟨0,measure_ne_top _ _⟩
  refine le_trans (ge_of_tendsto hlim (Eventually.of_forall fun N => ?_)) ?_
  · refine le_trans (limsup_le_limsup ?_)
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto (hk N))
    filter_upwards [eventually_ge_atTop N] with n hn
    change P.map (g n ∘ Y n) S ≤ P.map (Y n) (K N)
    rw [Measure.map_apply_of_aemeasurable (ha n) hs.measurableSet,
      Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) (hk N).measurableSet]
    apply measure_mono_ae
    filter_upwards [hc n] with ω hω he
    exact subset_closure ⟨hω,n,hn,he⟩
  · rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit
      (MeasurableSet.iInter fun n => (hk n).measurableSet),
      Measure.map_apply_of_aemeasurable hG hs.measurableSet]
    apply measure_mono_ae
    filter_upwards [ht] with ω hw he
    by_contra hn
    obtain ⟨u,hu,v,hv,hsub⟩ := mem_prod_iff.mp (hw (hs.isOpen_compl.mem_nhds hn))
    obtain ⟨N,hN⟩ := mem_atTop_sets.mp hu
    obtain ⟨t,hto,htω,htv⟩ := mem_nhdsWithin.mp hv
    obtain ⟨y,hyt,hy,n,hny,hys⟩ := mem_closure_iff_nhds.mp
      (show Z ω ∈ K N from mem_iInter.mp he N) t (hto.mem_nhds htω)
    exact hsub (a := (n,y)) ⟨hN n hny,htv ⟨hyt,hy⟩⟩ hys

end Mapping

namespace Gibbs

/-- One diverging scale and a continuous vector of log-weight coefficients. -/
structure Layer (E I : Type*) [TopologicalSpace E] where
  scale : ℕ → ℝ
  score : E → I → ℝ
  continuous : Continuous score

namespace Layer

variable [TopologicalSpace E] {L : List (Layer E I)} {z : E} {A : Set I}
  {l : Filter α} {n : α → ℕ} {y : α → E}

/-- Strict separation without a prescribed rate or monotonicity. -/
def Separated : List (Layer E I) → Prop
  | [] => True
  | a :: t => Tendsto a.scale atTop atTop ∧
    (∀ b ∈ t, Tendsto (fun k => b.scale k / a.scale k) atTop (𝓝 0)) ∧ Separated t

/-- The diverging part of the log weights. -/
def leading : List (Layer E I) → ℕ → E → I → ℝ
  | [], _, _, _ => 0
  | a :: t, m, x, i => a.scale m * a.score x i + leading t m x i

theorem continuous_leading (L : List (Layer E I)) (m : ℕ) (i : I) :
    Continuous (fun x => leading L m x i) := by
  induction L with
  | nil => exact continuous_const
  | cons a t ih => exact (continuous_const.mul ((continuous_apply i).comp a.continuous)).add ih

/-- Lexicographic maximizers, preserving the whole final face. -/
def survivors : List (Layer E I) → Set I → E → Set I
  | [], S, _ => S
  | a :: t, S, x => survivors t (face S (a.score x)) x

theorem subset (L : List (Layer E I)) (A : Set I) (z : E) : survivors L A z ⊆ A := by
  induction L generalizing A with
  | nil => exact Subset.rfl
  | cons a t ih => exact fun _ hi => (ih _ hi).1

theorem exist [Finite I] (L : List (Layer E I)) (ha : A.Nonempty) (z : E) :
    (survivors L A z).Nonempty := by
  induction L generalizing A with
  | nil => exact ha
  | cons a t ih => exact ih (face_nonempty ha _)

/-- At a tie in a limiting coefficient, the sample scores agree exactly. -/
def Stable (L : List (Layer E I)) (l : Filter α) (y : α → E) (z : E) : Prop :=
  ∀ a ∈ L, ∀ i j, a.score z i = a.score z j → ∀ᶠ x in l, a.score (y x) i = a.score (y x) j

theorem tied (h : Stable L l y z) (n : α → ℕ) {i j : I}
    (hi : i ∈ survivors L A z) (hj : j ∈ survivors L A z) :
    ∀ᶠ x in l, leading L (n x) (y x) i = leading L (n x) (y x) j := by
  induction L generalizing A with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons a t ih =>
    have h₀ := face_eq (subset t (face A (a.score z)) z hi) (subset t _ z hj)
    filter_upwards [h a (by simp) i j h₀,
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) hi hj] with x hx he
    simp only [leading,hx,he]

private theorem negligible (hn : Tendsto n l atTop) (hy : Tendsto y l (𝓝 z))
    (s : ℕ → ℝ) (hs : ∀ a ∈ L, Tendsto (fun k => a.scale k / s k) atTop (𝓝 0))
    (i : I) : Tendsto (fun x => leading L (n x) (y x) i / s (n x)) l (𝓝 0) := by
  induction L with
  | nil => simp only [leading,zero_div]; exact tendsto_const_nhds
  | cons a t ih =>
    have hm := ((hs a (by simp)).comp hn).mul
      (((continuous_apply i).comp a.continuous).continuousAt.tendsto.comp hy)
    have ht := hm.add (ih fun k hk => hs k (List.mem_cons_of_mem _ hk))
    rw [zero_mul,zero_add] at ht
    simpa only [Function.comp_def,leading,add_div,div_mul_eq_mul_div] using ht

/-- Every eliminated alternative loses by a diverging amount against
each survivor. The first layer on which they differ determines the gap. -/
theorem gap (hs : Separated L) (hn : Tendsto n l atTop) (hy : Tendsto y l (𝓝 z))
    (ht : Stable L l y z) {i j : I} (hi : i ∈ survivors L A z)
    (hj : j ∈ A) (ho : j ∉ survivors L A z) :
    Tendsto (fun x => leading L (n x) (y x) i - leading L (n x) (y x) j) l atTop := by
  induction L generalizing A with
  | nil => exact (ho hj).elim
  | cons a t ih =>
    obtain ⟨ha,hb,hc⟩ := hs
    have h₁ := subset t (face A (a.score z)) z hi
    by_cases he : j ∈ face A (a.score z)
    · refine (ih hc (fun k hk => ht k (List.mem_cons_of_mem _ hk)) hi he ho).congr' ?_
      filter_upwards [ht a (by simp) i j (face_eq h₁ he)] with x hx
      simp only [leading,hx,add_sub_add_left_eq_sub]
    have hlt : a.score z j < a.score z i :=
      lt_of_not_ge fun h => he ⟨hj,fun k hk => (h₁.2 k hk).trans h⟩
    have hc' (k) := (((continuous_apply k).comp a.continuous).continuousAt.tendsto.comp hy).add
      (negligible hn hy a.scale hb k)
    have hm := (hc' i).sub (hc' j)
    simp only [add_zero,Function.comp_def] at hm
    have hu := ha.comp hn
    refine (hu.atTop_mul_pos (sub_pos.mpr hlt) hm).congr' ?_
    filter_upwards [hu.eventually_gt_atTop 0] with x hx
    change 0 < a.scale (n x) at hx
    simp only [leading,Function.comp_def,mul_sub,mul_add,
      mul_div_cancel₀ _ (ne_of_gt hx)]

variable [Fintype I] [Nonempty I]

def best (L : List (Layer E I)) (m : ℕ) (x : E) :=
  Finset.univ.sup' Finset.univ_nonempty (leading L m x)

theorem eventually_best (hs : Separated L) (hn : Tendsto n l atTop) (hy : Tendsto y l (𝓝 z))
    (ht : Stable L l y z) {i : I} (hi : i ∈ survivors L univ z) :
    ∀ᶠ x in l, best L (n x) (y x) = leading L (n x) (y x) i := by
  have h (j : I) : ∀ᶠ x in l, leading L (n x) (y x) j ≤ leading L (n x) (y x) i := by
    by_cases hj : j ∈ survivors L univ z
    · exact (tied ht n hj hi).mono fun _ hx => hx.le
    exact ((gap hs hn hy ht hi (mem_univ j) hj).eventually_ge_atTop 0).mono fun _ hx =>
      sub_nonneg.mp hx
  filter_upwards [eventually_all.mpr h] with x hx
  exact le_antisymm (Finset.sup'_le _ _ fun j _ => hx j)
    (Finset.le_sup' (leading L (n x) (y x)) (Finset.mem_univ i))

/-- Log weights after subtracting the largest leading score. -/
def adjusted (L : List (Layer E I)) (r : E → I → ℝ) (m : ℕ) (x : E) (i : I) :=
  leading L m x i - best L m x + r x i

/-- Entire posterior and negative log evidence after leading centering. -/
def output (L : List (Layer E I)) (r : E → I → ℝ) (m : ℕ) (x : E) :=
  (law univ (adjusted L r m x), -log (∑ i, exp (adjusted L r m x i)))

/-- Random terminal mixture and free energy, supported on the last face. -/
def limit (L : List (Layer E I)) (r : E → I → ℝ) (x : E) :=
  (law (survivors L univ x) (r x), -log (∑ i, weight (survivors L univ x) (r x) i))

/-- Compute the two statistics directly from free energies with a
common additive term c. -/
theorem output_eq (L : List (Layer E I)) (r : E → I → ℝ) (m : ℕ) (x : E)
    (F : I → ℝ) (c : ℝ) (h : ∀ i, F i = c - leading L m x i - r x i) :
    output L r m x = ((posterior F).prob, totalEnergy F + best L m x - c) := by
  let k := c - best L m x
  have he (i) : exp (adjusted L r m x i) = exp (-F i) * exp k := by
    rw [← exp_add,h,adjusted]
    congr 1
    unfold k
    ring
  refine Prod.ext (funext fun i => ?_) ?_
  · simp only [output,law,weight,mem_univ,ite_true,he,← Finset.sum_mul,posterior_apply]
    exact mul_div_mul_right _ _ (exp_pos _).ne'
  · have hp : 0 < ∑ i, exp (-F i) :=
      Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty
    simp only [output,he,← Finset.sum_mul,log_mul hp.ne' (exp_pos k).ne',log_exp,
      totalEnergy,groupEnergy,k]
    ring

variable {r : E → I → ℝ}

theorem continuous_output (L : List (Layer E I)) (hr : Continuous r) (m : ℕ) :
    Continuous (output L r m) := by
  have hb : Continuous (best L m) :=
    Continuous.finset_sup'_apply _ fun i _ => continuous_leading L m i
  have ha (i : I) : Continuous fun x => adjusted L r m x i :=
    ((continuous_leading L m i).sub hb).add ((continuous_apply i).comp hr)
  refine ((Gibbs.continuous univ_nonempty).comp (continuous_pi ha)).prodMk
    ((continuous_finsetSum _ fun i _ => (ha i).rexp).log ?_).neg
  intro x
  exact (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty).ne'

/-- Deterministic convergence along any filter satisfying the stability
condition. The normalization is exact, even on multi-way ties. -/
theorem tendsto_output (hs : Separated L) (hr : Continuous r) (hn : Tendsto n l atTop)
    (hy : Tendsto y l (𝓝 z)) (ht : Stable L l y z) :
    Tendsto (fun x => output L r (n x) (y x)) l (𝓝 (limit L r z)) := by
  obtain ⟨i,hi⟩ := exist L univ_nonempty z
  have hb := eventually_best hs hn hy ht hi
  have he (j : I) : Tendsto (fun x => exp (adjusted L r (n x) (y x) j)) l
      (𝓝 (weight (survivors L univ z) (r z) j)) := by
    have hj := ((continuous_apply j).comp hr).continuousAt.tendsto.comp hy
    by_cases h : j ∈ survivors L univ z
    · rw [weight,ite_eq_left h]
      refine hj.rexp.congr' ?_
      filter_upwards [hb,tied ht n h hi] with x hx he
      simp only [adjusted,hx,he,sub_self,zero_add,Function.comp_def]
    rw [weight,ite_eq_right h]
    have hd := tendsto_neg_atTop_atBot.comp (gap hs hn hy ht hi (mem_univ j) h)
    refine (tendsto_exp_atBot.comp (hd.atBot_add hj)).congr' ?_
    filter_upwards [hb] with x hx
    simp only [adjusted,hx,Function.comp_def,neg_sub]
  have hv := tendsto_finsetSum Finset.univ fun j _ => he j
  have hp := (total_pos ⟨i,hi⟩ (r z)).ne'
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun j => ?_) (hv.log hp).neg
  simp only [law,weight,mem_univ,ite_true]
  exact (he j).div hv hp

end Layer

namespace Layer

variable [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E] [Fintype I] [Nonempty I]
  {Y : ℕ → Ω → E} {Z : Ω' → E} {L : List (Layer E I)} {r : E → I → ℝ}

/-- Constraints retained by every empirical observation. -/
def constraints (L : List (Layer E I)) (P : Measure Ω) (Y : ℕ → Ω → E) : Set E :=
  {z | ∀ a ∈ L, ∀ i j, (∀ n, ∀ᵐ ω ∂P, a.score (Y n ω) i = a.score (Y n ω) j) →
    a.score z i = a.score z j}

/-- Continuity of the weak limit is required only along the constraints. -/
def ExactTies (L : List (Layer E I)) (P : Measure Ω) (Y : ℕ → Ω → E)
    (Q : Measure Ω') (Z : Ω' → E) : Prop :=
  ∀ᵐ ω ∂Q, ∀ a ∈ L, ∀ i j, a.score (Z ω) i = a.score (Z ω) j →
    ∀ n, ∀ᵐ ψ ∂P, a.score (Y n ψ) i = a.score (Y n ψ) j

/-- Retain any jointly convergent side statistic through the random
selection of a face. It can be singularly dependent on every score. -/
theorem selection_joint {F : Type*} [MeasurableSpace F] [PseudoMetricSpace F]
    [BorelSpace F] [SecondCountableTopology F] {U : ℕ → Ω → F} {V : Ω' → F}
    (h : TendstoInDistribution (fun n ω => (Y n ω, U n ω)) atTop
      (fun ω => (Z ω, V ω)) (fun _ => P) Q)
    (hs : Separated L) (hr : Continuous r) (ht : ExactTies L P Y Q Z) :
    TendstoInDistribution (fun n ω => (output L r n (Y n ω), U n ω)) atTop
      (fun ω => (limit L r (Z ω), V ω)) (fun _ => P) Q := by
  let g (n : ℕ) (x : E × F) := (output L r n x.1, x.2)
  have hm (n) : Measurable (g n) :=
    (((continuous_output L hr n).comp continuous_fst).prodMk continuous_snd).measurable
  refine moving_map (Y := fun n ω => (Y n ω, U n ω)) (Z := fun ω => (Z ω, V ω))
    (C := Prod.fst ⁻¹' constraints L P Y) (g := g)
    (G := fun x => (limit L r x.1, x.2)) h ?_ hm ?_ ?_
  · intro m
    change ∀ᵐ ω ∂P, ∀ a ∈ {k | k ∈ L}, ∀ i j, _ → _
    rw [ae_ball_iff (List.finite_toSet L).countable]
    intro a _
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun he => he m
  · refine aemeasurable_of_tendsto_metrizable_ae atTop
      (fun n => (hm n).comp_aemeasurable h.aemeasurable_limit) ?_
    filter_upwards with ω
    have hd := tendsto_output hs hr (tendsto_id (x := atTop))
      (tendsto_const_nhds (x := Z ω)) (fun _ _ _ _ he => Eventually.of_forall fun _ => he)
    exact hd.prodMk_nhds (tendsto_const_nhds (x := V ω))
  filter_upwards [ht] with ω hw
  have hy : Tendsto Prod.snd (atTop (α := ℕ) ×ˢ
      𝓝[Prod.fst ⁻¹' constraints L P Y] (Z ω, V ω)) (𝓝 (Z ω, V ω)) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  refine (tendsto_output hs hr tendsto_fst hy.fst_nhds ?_).prodMk_nhds hy.snd_nhds
  intro a ha i j he
  filter_upwards [tendsto_snd.eventually eventually_mem_nhdsWithin] with x hx
  exact hx a ha i j (hw a ha i j he)

/-- Joint posterior and free energy law for an arbitrary hierarchy
of random competing scores. Limiting ties and singular input laws
are allowed, including perfectly dependent terminal corrections. -/
theorem selection (h : TendstoInDistribution Y atTop Z (fun _ => P) Q)
    (hs : Separated L) (hr : Continuous r) (ht : ExactTies L P Y Q Z) :
    TendstoInDistribution (fun m => output L r m ∘ Y m) atTop
      (limit L r ∘ Z) (fun _ => P) Q := by
  have hu := h.continuous_comp (continuous_id.prodMk (continuous_const (y := ())))
  exact (selection_joint (U := fun _ _ => ()) (V := fun _ => ()) hu hs hr ht).continuous_comp
    continuous_fst

end Layer
end Gibbs
end Rati.SLT.Phase
