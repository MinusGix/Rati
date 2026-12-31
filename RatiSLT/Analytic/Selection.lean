/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Field
import RatiSLT.Analytic.Critical
import RatiSLT.Phase.Selection

/-!
# Full posterior law at positive limiting inverse temperature

The extensive loss, centered likelihood fluctuations, RLCT and
multiplicity successively expose faces of a finite family. At the
last face the weights are the local stochastic integrals in a single
common Wat09 field. Correlation with the Gaussian that selected this
face is preserved. The same integral sum supplies the order-one part
of the *global* free energy, centered at the best empirical score.

An arbitrary log prior adjustment is allowed at each scale, including
a square-root shift of the Gaussian selection regions. The inverse
temperature may depend on the sample and need only converge in
probability to a positive constant.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory ProbabilityTheory Real Set SingularLearningTheory Gibbs
open scoped ProbabilityTheory

variable {I X Ω Ω' : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {Xs : ℕ → Ω → X}
  {β : ℝ} {b : ℕ × Ω → ℝ} (D : I → Basin q) (a : I)

/-- A tilt on each of the four diverging scales and a fixed log mass.
A positive entry favors that basin. The default is no adjustment. -/
structure TiltProfile (I : Type*) where
  base : I → ℝ := 0
  root : I → ℝ := 0
  power : I → ℝ := 0
  logPower : I → ℝ := 0
  mass : I → ℝ := 0

namespace TiltProfile

variable (u : TiltProfile I)

def bonus (n : ℕ) (β : ℝ) (i : I) :=
  n * β * u.base i + √n * u.root i + log n * u.power i + log (log n) * u.logPower i

/-- Actual tilted local free energies, with all prior masses included. -/
def costs (b : ℕ × Ω → ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) (i : I) :=
  (D i).energy (b x) Xs x - u.bonus x.1 (b x) i - u.mass i

/-- Same leading score as the tilted free energies, computable from
the empirical fits, the exponents and the diverging part of the tilt. -/
def benchmark (b : ℕ × Ω → ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) (i : I) :=
  b x * (x.1 * (D i).fit Xs x) + (D i).penalty x.1 - u.bonus x.1 (b x) i

/-- Joint statistic with no anchor or chart choices in its definition. -/
def result [Fintype I] [Nonempty I] (b : ℕ × Ω → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  let F := u.costs D b Xs (n, ω)
  ((posterior F).prob, totalEnergy F -
    Finset.univ.inf' Finset.univ_nonempty (u.benchmark D b Xs (n, ω)))

/-- Left coordinates are centered reference contrasts against the
anchor. Right coordinates are free energy residuals. -/
abbrev Input (I : Type*) := ((I ⊕ I → ℝ) × ℝ)

def lossLayer : Layer (Input I) I where
  scale n := n
  score x i := x.2 * (u.base i - (D i).loss)
  continuous := continuous_pi fun _ => continuous_snd.mul continuous_const

def gaussianLayer : Layer (Input I) I where
  scale n := √n
  score x i := x.2 * x.1 (.inl i) + u.root i
  continuous := continuous_pi fun _ =>
    (continuous_snd.mul ((continuous_apply _).comp continuous_fst)).add continuous_const

def rlctLayer : Layer (Input I) I where
  scale n := log n
  score _ i := u.power i - (D i).lam
  continuous := continuous_const

def multLayer : Layer (Input I) I where
  scale n := log (log n)
  score _ i := u.logPower i + ((D i).m : ℝ) - 1
  continuous := continuous_const

def layers := [u.lossLayer D, u.gaussianLayer, u.rlctLayer D, u.multLayer D]

def terminal (x : Input I) (i : I) := u.mass i - x.1 (.inr i)

/-- Minimum loss, then highest Gaussian score, smallest learning
coefficient, finally highest multiplicity (all with the stated shifts). -/
def winners (β : ℝ) (z : I ⊕ I → ℝ) :=
  Layer.survivors (u.layers D) univ (z,β)

/-- Limit posterior and the global stochastic correction. -/
def law [Fintype I] [Nonempty I] (β : ℝ) (z : I ⊕ I → ℝ) :=
  Layer.limit (u.layers D) u.terminal (z,β)

omit [IsProbabilityMeasure q] in
theorem positive_iff [Fintype I] [Nonempty I] (β : ℝ) (z : I ⊕ I → ℝ) (i : I) :
    0 < (u.law D β z).1 i ↔ i ∈ u.winners D β z := Gibbs.pos_iff ..

private theorem divide_chain {s t r : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (h : Tendsto (fun n => r n / t n) atTop (𝓝 0))
    (k : Tendsto (fun n => t n / s n) atTop (𝓝 0)) :
    Tendsto (fun n => r n / s n) atTop (𝓝 0) := by
  have hm := h.mul k
  rw [zero_mul] at hm
  refine hm.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  exact div_mul_div_cancel₀ hn.ne'

omit [IsProbabilityMeasure q] in
theorem separated : Layer.Separated (u.layers D) := by
  have h := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₁ : Tendsto (fun n : ℕ => √n / n) atTop (𝓝 0) := by
    simp only [sqrt_div_self]
    exact h.inv_tendsto_atTop
  have h₂ := divide_chain h log_div_sqrt h₁
  have h₃ := divide_chain Profile.log_top Profile.logLog_div_log h₂
  have h₄ := divide_chain Profile.log_top Profile.logLog_div_log log_div_sqrt
  simp only [layers,Layer.Separated,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨tendsto_natCast_atTop_atTop,⟨h₁,h₂,h₃⟩,h,⟨log_div_sqrt,h₄⟩,
    Profile.log_top,Profile.logLog_div_log,tendsto_log_atTop.comp Profile.log_top⟩

end TiltProfile

/-- All contrasts and residuals in one common sample. -/
def readings (b : ℕ × Ω → ℝ) (Xs : ℕ → Ω → X) :=
  fluctuations D (fun i => (D i).contrast (D a)) (fun _ => b) Xs

variable {Z : Ω' → I ⊕ I → ℝ}

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
theorem reading_diff (hint : ∀ i, Integrable (D i).reference q)
    (b : ℕ × Ω → ℝ) (Xs : ℕ → Ω → X) (i j : I) (n : ℕ) (ω : Ω) :
    readings D a b Xs n ω (.inl i) - readings D a b Xs n ω (.inl j) =
      (√n)⁻¹ * (∑ k ∈ Finset.range n, (D i).contrast (D j) (Xs k ω) -
        n * ∫ x, (D i).contrast (D j) x ∂q) := by
  simp only [readings,fluctuations,Sum.elim_inl,Response.statistic,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,contrast_sum,
    contrast_mean _ _ (hint _) (hint _)]
  ring

/-- Only zero-variance contrasts can tie at a specified level with
positive probability. Such a tie is at zero and is exact for every
sample size. This includes misspecified constant likelihood ratios. -/
theorem exact_reference_ties [Finite I] (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q) (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (h : TendstoInDistribution (readings D a b Xs) atTop Z (fun _ => P) Q)
    (i j : I) (t : ℝ) :
    ∀ᵐ ω ∂Q, Z ω (.inl i) - Z ω (.inl j) = t → t = 0 ∧
      ∀ n, ∀ᵐ ψ ∂P, readings D a b Xs n ψ (.inl i) = readings D a b Xs n ψ (.inl j) := by
  have hl := contrast_memLp D a i j h₂
  have hd := h.continuous_comp
    ((continuous_apply (Sum.inl i)).sub (continuous_apply (Sum.inl j)))
  have hc := centered_clt (f := (D i).contrast (D j))
    ((D i).measurable_reference.sub (D j).measurable_reference) hl hiid
  have he := tendstoInDistribution_unique _ (hd.congr
    (fun n => ae_of_all _ (reading_diff D a hint b Xs i j n)) EventuallyEq.rfl) hc
  rw [Measure.map_id] at he
  by_cases h₀ : Var[(D i).contrast (D j); q] = 0 ∧ t = 0
  · refine ae_of_all _ fun _ _ => ⟨h₀.2,fun n => ?_⟩
    have ha := ae_eq_integral_of_variance_eq_zero hl h₀.1
    filter_upwards [ae_all_iff.mpr fun k =>
      (hiid.measurePreserving k).quasiMeasurePreserving.ae ha] with ω hω
    rw [← sub_eq_zero,reading_diff D a hint]
    simp [hω]
  have hz : gaussianReal 0 Var[(D i).contrast (D j); q].toNNReal {t} = 0 := by
    by_cases hv : Var[(D i).contrast (D j); q] = 0
    · have ht : t ≠ 0 := fun ht => h₀ ⟨hv,ht⟩
      simp [hv,gaussianReal_zero_var,ht.symm]
    have hp := lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hv)
    exact gaussianReal_absolutelyContinuous _ (toNNReal_pos.mpr hp).ne' (measure_singleton _)
  rw [← he,Measure.map_apply_of_aemeasurable hd.aemeasurable_limit
    (measurableSet_singleton _)] at hz
  rw [ae_iff]
  exact measure_mono_null (fun ω hω => by simpa using (not_imp.mp hω).1) hz

namespace TiltProfile

variable (u : TiltProfile I)

/-- Under square-integrable reference contrasts the empirical ties
are exact on every surviving simultaneous face. -/
theorem exact_ties [Fintype I] (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q) (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (h : TendstoInDistribution (readings D a b Xs) atTop Z (fun _ => P) Q) (hβ : 0 < β) :
    Layer.ExactTies (u.layers D) P (fun n ψ => (readings D a b Xs n ψ,b (n, ψ)))
      Q (fun ω => (Z ω,β)) := by
  have he := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    exact_reference_ties D a hiid hint h₂ h i j ((u.root j - u.root i) / β)
  filter_upwards [he] with ω hw k hk i j heq n
  simp only [layers,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact ae_of_all _ fun ψ => congrArg (fun r => b (n, ψ) * r)
      (mul_left_cancel₀ hβ.ne' heq)
  · change β * Z ω (.inl i) + u.root i = β * Z ω (.inl j) + u.root j at heq
    obtain ⟨hz,ha⟩ := hw i j ((eq_div_iff hβ.ne').mpr (by linarith))
    have hu := sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hβ.ne')
    filter_upwards [ha n] with ψ hψ
    simp only [gaussianLayer,hψ,hu]
  · exact ae_of_all _ fun _ => heq
  · exact ae_of_all _ fun _ => heq

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
theorem scale_stat (hint : ∀ i, Integrable (D i).reference q)
    (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (i : I) :
    √n * Response.statistic q Xs ((D i).contrast (D a)) n ω =
      n * (D a).fit Xs (n, ω) - n * (D i).fit Xs (n, ω) -
        n * ((D a).loss - (D i).loss) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  simp only [Response.statistic,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,contrast_sum,contrast_mean _ _ (hint _) (hint _),
    mul_inv_cancel_left₀ (by positivity : √(n : ℝ) ≠ 0)]
  ring

variable [Fintype I] [Nonempty I]

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
theorem result_eq (hint : ∀ i, Integrable (D i).reference q) (b : ℕ × Ω → ℝ)
    (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    Layer.output (u.layers D) u.terminal n (readings D a b Xs n ω,b (n, ω)) =
      u.result D b Xs n ω := by
  let x := (readings D a b Xs n ω,b (n, ω))
  let c := b (n, ω) * (n * (D a).fit Xs (n, ω) - n * (D a).loss)
  have hlead (i) : u.benchmark D b Xs (n, ω) i =
      c - Layer.leading (u.layers D) n x i := by
    simp only [benchmark,c,penalty,bonus,layers,Layer.leading,lossLayer,gaussianLayer,
      rlctLayer,multLayer,x,readings,fluctuations,Sum.elim_inl]
    linear_combination b (n, ω) * scale_stat D a hint Xs n ω i
  have hf (i) : u.costs D b Xs (n, ω) i =
      c - Layer.leading (u.layers D) n x i - u.terminal x i := by
    rw [← hlead,costs,energy_eq,benchmark]
    simp only [terminal,x,readings,fluctuations,Sum.elim_inr]
    ring
  have hi : Finset.univ.inf' Finset.univ_nonempty (u.benchmark D b Xs (n, ω)) =
      c - Layer.best (u.layers D) n x := by
    obtain ⟨i,hi,hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (Layer.leading (u.layers D) n x)
    unfold Layer.best
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun j hj => ?_)
    · rw [hs,← hlead]
      exact Finset.inf'_le _ hi
    rw [hlead]
    exact sub_le_sub_left (Finset.le_sup' _ hj) _
  rw [Layer.output_eq _ _ _ _ _ c hf,result,hi]
  exact Prod.ext rfl (by dsimp [x]; ring)

/-- A common joint fluctuation law suffices for every tilt. -/
theorem selection (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q) (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (h : TendstoInDistribution (readings D a b Xs) atTop Z (fun _ => P) Q) (hβ : 0 < β)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) (hb : Tendsto b (inProbability P) (𝓝 β)) :
    TendstoInDistribution (u.result D b Xs) atTop (u.law D β ∘ Z) (fun _ => P) Q := by
  have h' := h.prodMk_of_tendstoInMeasure_const _ _ _ (tendsto_inProbability_iff.mp hb) hm
  have hr : Continuous u.terminal :=
    continuous_pi fun _ => continuous_const.sub ((continuous_apply _).comp continuous_fst)
  have hs := Layer.selection h' (u.separated D) hr (u.exact_ties D a hiid hint h₂ h hβ)
  exact hs.congr (fun n => ae_of_all _ (u.result_eq D a hint b Xs n)) EventuallyEq.rfl

end TiltProfile

variable [Fintype I] [Nonempty I]

/-- **Complete fixed-temperature phase law**, including coexistence.
A single positive limiting temperature suffices even when the actual
temperature is adaptive. The same Gaussian field and the same residual
coordinates work for every tilted prior. Any choice of resolution atlas
is allowed. The input exists for every basin by `has_atlas`. -/
theorem full_limit (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q) (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hβ : 0 < β) (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (hb : Tendsto b (inProbability P) (𝓝 β)) (A : ∀ i, (D i).Atlas) :
    let R := responses D (fun i => (D i).contrast (D a)) (fun _ => b) A hiid
      (fun i => (D i).measurable_reference.sub (D a).measurable_reference)
      h₂ (fun _ => hβ) (fun _ => hm) (fun _ => hb)
    let F := fun k => (R k).block
    ∃ (Q : Measure C(LocalField.Domain F, ℝ)) (_ : IsProbabilityMeasure Q)
      (E : EmpiricalProcessLimit q (LocalField.observations F) Xs P Q),
      let Z := Response.evaluate R ∘ E.Ψlim
      TendstoInDistribution (readings D a b Xs) atTop Z (fun _ => P) Q ∧
      ∀ u : TiltProfile I, TendstoInDistribution (u.result D b Xs) atTop
        (u.law D β ∘ Z) (fun _ => P) Q := by
  obtain ⟨Q,hQ,E,h⟩ := coupled D (fun i => (D i).contrast (D a)) (fun _ => b) A hiid
    (fun i => (D i).measurable_reference.sub (D a).measurable_reference)
    h₂ (fun _ => hβ) (fun _ => hm) (fun _ => hb)
  exact ⟨Q,hQ,E,h,fun u => u.selection D a hiid hint h₂ h hβ hm hb⟩

namespace TiltProfile

variable (u : TiltProfile I)

/-- The effective tilt in a transition window. The prior is fixed
at its design temperature β. The actual temperature moves by
`s / √n + t log n / n + r log log n / n + c / n + o(1/n)`. -/
def window (s t r c : ℝ) : TiltProfile I :=
  { base := u.base
    root := fun i => u.root i - s * u.base i
    power := fun i => u.power i - t * u.base i
    logPower := fun i => u.logPower i - r * u.base i
    mass := fun i => u.mass i - c * u.base i }

/-- Posterior under the prior designed at β, evaluated at the
possibly data-dependent temperature b. -/
def observed (β : ℝ) (b : ℕ × Ω → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  (posterior (fun i => (D i).energy (b (n, ω)) Xs (n, ω) -
    u.bonus n β i - u.mass i)).prob

omit [IsProbabilityMeasure q] in
private theorem posterior_transfer {G : ℕ × Ω → I → ℝ} {V : Ω' → I → ℝ}
    (ht : TendstoInDistribution (fun n ω => (posterior (G (n, ω))).prob) atTop V
      (fun _ => P) Q) (F : ℕ × Ω → I → ℝ)
    (hdiff : ∀ i, Tendsto (fun x => F x i - G x i) (inProbability P) (𝓝 0))
    (hm : ∀ n, AEMeasurable (fun ω => (posterior (F (n, ω))).prob) P) :
    TendstoInDistribution (fun n ω => (posterior (F (n, ω))).prob) atTop V (fun _ => P) Q := by
  have hv : Tendsto (fun x => (posterior (F x)).prob - (posterior (G x)).prob)
      (inProbability P) (𝓝 0) := by
    simp only [Gibbs.posterior_eq]
    refine Gibbs.tracks (u := fun x => -F x) (v := fun x => -G x)
      univ_nonempty Subset.rfl ?_ ?_
    · exact fun _ h => (h trivial).elim
    intro i _ j _
    have h' := (hdiff j).sub (hdiff i)
    rw [sub_zero] at h'
    exact h'.congr fun x => by simp only [Pi.neg_apply]; ring
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ ht
    (tendsto_inProbability_iff.mp hv) hm

omit [Fintype I] [Nonempty I] in
private theorem window_error (s t r c f b β : ℝ) (n : ℕ) (i : I) :
    (n * (b - β) - √n * s - log n * t - log (log n) * r - c) * u.base i =
      f - u.bonus n β i - u.mass i -
        (f - (u.window s t r c).bonus n b i - (u.window s t r c).mass i) := by
  simp only [bonus,window]
  ring

/-- **Nested temperature windows**. Successive shifts affect the
Gaussian cell, RLCT, multiplicity, then the final order-one mixture.
All terms can be present at once. There is no independence assumption
on the perturbation of the temperature. -/
theorem crossing (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q) (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (h : TendstoInDistribution (readings D a b Xs) atTop Z (fun _ => P) Q)
    (hβ : 0 < β) (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (hb : Tendsto b (inProbability P) (𝓝 β))
    {s t r c : ℝ} (hw : Tendsto (fun x : ℕ × Ω => x.1 * (b x - β) - √x.1 * s -
      log x.1 * t - log (log x.1) * r) (inProbability P) (𝓝 c)) :
    TendstoInDistribution (u.observed D β b Xs) atTop
      (fun ω => ((u.window s t r c).law D β (Z ω)).1) (fun _ => P) Q := by
  let w := u.window s t r c
  have ht := (w.selection D a hiid hint h₂ h hβ hm hb).continuous_comp continuous_fst
  let F (x : ℕ × Ω) (i : I) := (D i).energy (b x) Xs x - u.bonus x.1 β i - u.mass i
  have hdiff (i : I) : Tendsto (fun x => F x i - w.costs D b Xs x i)
      (inProbability P) (𝓝 0) := by
    have hv := (hw.sub_const c).mul_const (u.base i)
    rw [sub_self,zero_mul] at hv
    exact hv.congr fun x => u.window_error s t r c ((D i).energy (b x) Xs x) (b x) β x.1 i
  have hbase : TendstoInDistribution (fun n ω => (posterior (w.costs D b Xs (n, ω))).prob)
      atTop (fun ω => (w.law D β (Z ω)).1) (fun _ => P) Q := ht
  refine posterior_transfer (G := w.costs D b Xs) hbase F hdiff fun n => ?_
  have hf (i : I) : AEMeasurable (fun ω => F (n, ω) i) P :=
    ((adaptive_energy_measurable (D i).standing.measurable
      ((D i).prior.continuousOn.integrableOn_compact (D i).standing.compact) hiid
      (hm n) n).sub_const (u.bonus n β i)).sub_const (u.mass i)
  refine AEMeasurable.of_eval fun i => ?_
  simp only [posterior_apply]
  exact (hf i).neg.exp.div (Finset.aemeasurable_fun_sum _ fun j _ => (hf j).neg.exp)

end TiltProfile

/-- The physical posterior without moving priors. Negative log masses
are denoted by v, as in `trajectory`. -/
def fixedMass (D : I → Basin q) (v : I → ℝ) (β : ℝ) (z : I ⊕ I → ℝ) :=
  (({ mass := -v } : TiltProfile I).law D β z).1

theorem fixed_posterior (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q) (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    {u : ℕ → ℝ} (h : TendstoInDistribution (readings D a (fun x => u x.1) Xs) atTop Z
      (fun _ => P) Q) (hβ : 0 < β) (hu : Tendsto u atTop (𝓝 β)) (v : I → ℝ) :
    TendstoInDistribution (fun n ω => trajectory D Xs ω u v n) atTop
      (fixedMass D v β ∘ Z) (fun _ => P) Q := by
  have ht := (TiltProfile.selection D a { mass := -v } hiid hint h₂ h hβ
    (fun n => aemeasurable_const (b := u n)) (hu.comp horizon)).continuous_comp continuous_fst
  refine ht.congr (fun n => ae_of_all _ fun ω => ?_) EventuallyEq.rfl
  apply congrArg (fun F : I → ℝ => (posterior F).prob)
  funext i
  simp only [TiltProfile.costs,TiltProfile.bonus,Pi.zero_apply,Pi.neg_apply,mul_zero,
    add_zero,sub_zero,sub_neg_eq_add,path,energies,Pi.add_apply]

omit [IsProbabilityMeasure P] in
open Rati.SLT.Phase.Stream in
/-- Every point of the full posterior's limiting support recurs on
almost every iid stream, simultaneously. Rare excursions can add other
cluster points. -/
theorem fixed_recurrent {u : ℕ → ℝ} (v : I → ℝ)
    (h : TendstoInDistribution (fun n ω => trajectory D obs ω u v n) atTop
      (fixedMass D v β ∘ Z) (fun _ => Stream.law q) Q) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ p ∈ (Q.map (fixedMass D v β ∘ Z)).support,
      MapClusterPt p atTop (trajectory D Xs ω u v) := by
  have hs : Symmetric (fun x => trajectory D obs x.2 u v x.1) := by
    intro n e he ω ω' hω
    exact congrArg (fun F => (posterior (F + v)).prob)
      (Stream.energies (fun _ => D) u n e he ω ω' hω)
  filter_upwards [(Stream.preserving hiid).quasiMeasurePreserving.ae (hs.dense h)]
    with ω hw
  exact hw

end Rati.SLT.Phase.Basin
