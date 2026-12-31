/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.LossSplit
import RatiSLT.Phase.JointSupport

/-!
# Exact empirical itineraries and recurrent mixtures under fixed priors

Split one singular parameter prior into finitely many labeled
components. Their fixed densities add to the same loss-weighted
prior. They are compared on each data prefix using their actual
evidence.

Every sequence of mixtures can be prescribed up to vanishing error
on a deterministic sample calendar. Over the entire sample stream
the possible limit sets in this family are precisely the compact
connected subsets of the simplex. If all components must have the
exponents of the total, the sets must be in the relative interior,
and this condition suffices.

These results allow continuous factors vanishing at the optimum.
Individual factors need not be analytic, and the statements do not
prescribe the trajectory of an optimization algorithm.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Modification.Split

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {I : Type*} [Fintype I]

/-- A uniformly continuous partition of the unit mass on the
real phase axis. -/
structure Allocation (I : Type*) [Fintype I] where
  path : ℝ → I → ℝ
  uniform : UniformContinuous path
  simplex : ∀ x, path x ∈ Gibbs.simplex univ

namespace Allocation

variable (A : Allocation I)

def curve (i : I) : Curve where
  apply x := A.path x i
  uniform := uniformContinuous_pi.mp A.uniform i
  range x := Nodes.range (A.simplex x) i

theorem partition (x : ℝ) :
    (∑ i, (A.curve i).factor x) = x := by
  change ∑ i, x * A.path (phase x) i = x
  rw [← Finset.mul_sum,(A.simplex _).2.1,mul_one]

/-- The deterministic set of mixtures recurrent arbitrarily far
out on the continuous phase axis. -/
def limits := {p | MapClusterPt p atTop A.path}

theorem sample {x : ℕ → ℝ} (ht : Tendsto x atTop atTop)
    (hd : Tendsto (fun n => dist (x n) (x (n + 1))) atTop (𝓝 0)) :
    CompactTrace (A.path ∘ x) A.limits :=
  sample_trace (Gibbs.compact_simplex _) A.uniform A.simplex ht hd

theorem ordinary :
    CompactTrace (fun n : ℕ => A.path (log (log n))) A.limits :=
  A.sample (tendsto_log_atTop.comp Profile.log_top) logLog_steps

theorem shape : IsCompact A.limits ∧ IsConnected A.limits ∧ A.limits ⊆ Gibbs.simplex univ := by
  refine ⟨A.ordinary.compact,A.ordinary.connected (step_limit A.uniform logLog_steps),?_⟩
  intro p hp
  obtain ⟨φ,_,ht⟩ := A.ordinary.reach p hp
  exact (Gibbs.compact_simplex _).isClosed.mem_of_tendsto ht (.of_forall fun _ => A.simplex _)

theorem positive_iff (i : I) :
    (∃ d > (0 : ℝ), ∀ᶠ x in atTop, d ≤ A.path x i) ↔ ∀ p ∈ A.limits, 0 < p i := by
  constructor
  · rintro ⟨d,hd,h⟩ p hp
    obtain ⟨φ,hφ,ht⟩ := A.ordinary.reach p hp
    exact hd.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_pi_nhds.mp ht i) (((tendsto_log_atTop.comp
        Profile.log_top).comp hφ.tendsto_atTop).eventually h))
  intro hp
  obtain ⟨p,hm,hp'⟩ := A.ordinary.compact.exists_isMinOn A.ordinary.nonempty
    (continuous_apply i).continuousOn
  refine ⟨_,half_pos (hp _ hm),?_⟩
  by_contra! hn
  obtain ⟨q,hq,hq'⟩ := ((Gibbs.compact_simplex (univ : Set I)).inter_right
    (isClosed_le (continuous_apply i)
      (continuous_const (y := p i / 2)))).exists_mapClusterPt_of_frequently
    (f := A.path) (hn.mono fun x h => ⟨A.simplex x,h.le⟩)
  exact (not_lt.mpr (show p i ≤ q i from hp' (show q ∈ A.limits from hq')))
    (hq.2.trans_lt (half_lt_self (hp _ hm)))

/-- Interpolation at prescribed real nodes. The choice of nodes
can be made independently of both the labels and the data. -/
def interpolate (s : Nodes) (a : ℕ → I → ℝ) (ha : ∀ k, a k ∈ Gibbs.simplex univ) :
    Allocation I := ⟨s.path a,s.uniform a ha,s.simplex a ha⟩

theorem design (s : Nodes) {S : Set (I → ℝ)} (hc : IsCompact S) (hs : IsConnected S)
    (hm : S ⊆ Gibbs.simplex univ) : ∃ A : Allocation I, A.limits = S := by
  obtain ⟨a,ha,hh,hd⟩ := CompactTrace.walk hc hs
  let A := interpolate s a (fun k => hm (ha k))
  exact ⟨A,A.ordinary.unique (s.trace a (fun k => hm (ha k)) ha hh hd
    (tendsto_log_atTop.comp Profile.log_top) logLog_steps)⟩

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω}
  {B : Basin q} (M : B.Modification) {Xs : ℕ → Ω → X}

omit [IsProbabilityMeasure q] in
/-- Pointwise additivity of the component densities, including
at zero loss. -/
theorem density (w : Fin B.d → ℝ) :
    (∑ i, M.piece (A.curve i) w) = (B.excess * M.density) w := by
  simp only [piece,Pi.mul_apply,comp_apply,← Finset.sum_mul,partition]

/-- The components all have the same volume exponents as their sum. -/
def Common : Prop :=
  ∀ i, HasLLCExponentsOn (priorMeasure (M.piece (A.curve i)) univ)
    B.W B.excess (M.lam+1) M.mult

theorem common_iff (h : 0 < M.lam) :
    A.Common M ↔ ∀ p ∈ A.limits, ∀ i, 0 < p i := by
  unfold Common
  simp_rw [M.piece_law _ h]
  exact ⟨fun hg p hp i => (A.positive_iff i).mp (hg i) p hp,
    fun hp i => (A.positive_iff i).mpr fun p hm => hp p hm i⟩

/-- Vector of empirical posterior shares at the specified sample. -/
def shares (β : ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) (i : I) :=
  M.share (A.curve i) β Xs x

omit [MeasurableSpace Ω] in
/-- Normalization is exact at every valid sample, including at time
zero. Individual components may have zero evidence. -/
theorem normalized {x : ℕ × Ω} (hv : B.Valid Xs x) {β : ℝ}
    (h : 0 < M.lam) : A.shares M β Xs x ∈ Gibbs.simplex univ := by
  have hp := M.value_pos hv β
  have hp' := (M.byLoss h).value_pos hv β
  let b := fun _ : ℕ × Ω => β
  let ν := M.post b Xs x
  let g i := (A.curve i).factor ∘ B.excess
  have hpr : IsProbabilityMeasure ν := M.probability (b := b) hv hp
  have he (i) : A.shares M β Xs x i = (∫ w, g i w ∂ν) / (∫ w, B.excess w ∂ν) := by
    have he' := M.share_eq (b := b) (A.curve i) hv hp one_pos
    simp only [one_mul,div_one] at he'
    exact he'
  have hi i : Integrable (g i) ν :=
    M.integrable_test ((A.curve i).continuous.comp_continuousOn
      B.standing.conditionI.continuousOn_K) x
  have hd : 0 < ∫ w, B.excess w ∂ν := by
    rw [← M.test_integral (b := b) hv hp]
    exact div_pos hp' hp
  refine ⟨fun i => ?_,?_,subset_univ _⟩
  · rw [he]
    refine div_nonneg (integral_nonneg_of_ae ?_) hd.le
    filter_upwards [M.post_ae b Xs x] with w hw
    exact mul_nonneg (B.standing.rfv.excessLoss_nonneg w hw) ((A.curve i).range _).1
  simp_rw [he]
  rw [← Finset.sum_div,← integral_finsetSum _ (fun i _ => hi i)]
  simp only [g,comp_apply,partition,div_self hd.ne']

/-- Shares along any temperature sequence on a single stream. -/
def history (β : ℕ → ℝ) (Xs : ℕ → Ω → X) (ω : Ω) (n : ℕ) :=
  A.shares M (β n) Xs (n, ω)

/-- The index type is fixed. A single full-measure set works for all
splittings, base modifications and temperature schedules. -/
theorem stream (I : Type*) [Fintype I] (B : Basin q) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ (M : B.Modification), 0 < M.lam → ∀ β : ℕ → ℝ,
      Tendsto (fun n => n * β n) atTop atTop →
      Tendsto (fun n => β n * log (log n) / log (n * β n)) atTop (𝓝 0) →
      (∀ n, ∀ A : Allocation I, A.history M β Xs ω n ∈ Gibbs.simplex univ) ∧
      ∀ A : Allocation I, Tendsto (fun n => dist (A.path (log (log (n * β n))))
        (A.history M β Xs ω n)) atTop (𝓝 0) := by
  filter_upwards [B.ae_valid hiid,tracks B hiid] with ω hv hw M h β ht hb
  refine ⟨fun n A => A.normalized M (hv n) h,?_⟩
  intro A
  have h' : Tendsto (fun n => A.history M β Xs ω n - A.path (log (log (n * β n))))
      atTop (𝓝 0) := tendsto_pi_nhds.mpr fun i => hw M h β ht hb (A.curve i)
  simpa only [norm_zero,dist_eq_norm,norm_sub_rev] using h'.norm

/-- Prescribe the successive mixtures, up to an error tending to
zero, on a strictly increasing deterministic calendar. The chosen
allocation works for every admissible base prior on this basin.
No lower bound on the target coordinates is needed. -/
theorem itinerary (I : Type*) [Fintype I] (B : Basin q) (hiid : IsIIDSample q Xs P)
    {β : ℕ → ℝ} (ht : Tendsto (fun n => n * β n) atTop atTop)
    (hb : Tendsto (fun n => β n * log (log n) / log (n * β n)) atTop (𝓝 0)) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ a : ℕ → I → ℝ, (∀ k, a k ∈ Gibbs.simplex univ) →
      ∃ A : Allocation I, (∀ k, A.path (log (log (N k * β (N k)))) = a k) ∧
      ∀ᵐ ω ∂P, ∀ (M : B.Modification), 0 < M.lam →
        Tendsto (fun k => dist (a k) (A.history M β Xs ω (N k))) atTop (𝓝 0) ∧
        ((∀ i, ∃ d > (0 : ℝ), ∀ k, d ≤ a k i) → A.Common M) := by
  obtain ⟨s,N,hN,hs⟩ := Nodes.sample (tendsto_log_atTop.comp (tendsto_log_atTop.comp ht))
  refine ⟨N,hN,fun a ha => ?_⟩
  let A := interpolate s a ha
  have hn k : A.path (log (log (N k * β (N k)))) = a k := by
    have he : s.time k = log (log (N k * β (N k))) := congrFun hs k
    rw [← he]
    exact s.path_at a k
  refine ⟨A,hn,?_⟩
  filter_upwards [stream I B hiid] with ω hw M h
  constructor
  · have hh := ((hw M h β ht hb).2 A).comp hN.tendsto_atTop
    simpa only [comp_def,hn] using hh
  intro hd i
  obtain ⟨d,h₁,h₂⟩ := hd i
  exact (M.piece_law _ h).mpr ⟨d,h₁,.of_forall (s.bound a h₂)⟩

/-- The same exact compact trace on one event, even when the
temperature rule is selected from the entire sample path. -/
theorem recurrent (I : Type*) [Fintype I] (B : Basin q) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ (M : B.Modification), 0 < M.lam → ∀ β : ℕ → ℝ,
      Tendsto (fun n => n * β n) atTop atTop →
      Tendsto (fun n => β n * log (log n) / log (n * β n)) atTop (𝓝 0) →
      Tendsto (fun n => dist (log (log (n * β n)))
        (log (log ((n + 1 : ℕ) * β (n + 1))))) atTop (𝓝 0) →
      ∀ A : Allocation I, CompactTrace (A.history M β Xs ω) A.limits := by
  filter_upwards [stream I B hiid] with ω hw M h β ht hb hd A
  have ht' : Tendsto (fun n => log (log (n * β n))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp ht)
  exact (A.sample ht' hd).transfer ((hw M h β ht hb).2 A)

theorem fixed (I : Type*) [Fintype I] (B : Basin q) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ M : B.Modification, 0 < M.lam → ∀ A : Allocation I,
      CompactTrace (A.history M (fun _ => 1) Xs ω) A.limits := by
  filter_upwards [recurrent I B hiid] with ω hw M h
  apply hw M h
  · simpa only [mul_one] using (tendsto_natCast_atTop_atTop (R := ℝ))
  · simpa only [mul_one,one_mul] using Profile.logLog_div_log
  simpa only [mul_one] using logLog_steps

/-- The exact labels retaining the full pair of exponents are
those that never disappear in a recurring mixture. -/
theorem exponents (h : 0 < M.lam) (i : I) :
    HasLLCExponentsOn (priorMeasure (M.piece (A.curve i)) univ) B.W B.excess
      (M.lam + 1) M.mult ↔ ∀ p ∈ A.limits, 0 < p i :=
  (M.piece_law (A.curve i) h).trans (A.positive_iff i)

section Ordinary

variable [IsProbabilityMeasure P] {S : Set (I → ℝ)}

/-- For any fixed split, recurrence of a prescribed set under the
ordinary empirical posterior is a deterministic test. -/
theorem trace_iff (hiid : IsIIDSample q Xs P) (h : 0 < M.lam) :
    (∀ᵐ ω ∂P, CompactTrace (A.history M (fun _ => 1) Xs ω) S) ↔ A.limits = S := by
  constructor
  · intro hs
    obtain ⟨ω,hw,he⟩ := ((fixed I B hiid).and hs).exists
    exact (hw M h A).unique he
  rintro rfl
  exact (fixed I B hiid).mono fun _ hw => hw M h A

/-- Complete classification. The sample size is the original
integer time, with no subsampling or change of inverse temperature.
The subset J specifies exactly which labels retain the full pair
of exponents of the total prior. -/
theorem classification (hiid : IsIIDSample q Xs P) (h : 0 < M.lam) (J : Set I) :
    (∃ A : Allocation I, (∀ᵐ ω ∂P, CompactTrace (A.history M (fun _ => 1) Xs ω) S) ∧
      ∀ i, i ∈ J ↔ HasLLCExponentsOn (priorMeasure (M.piece (A.curve i)) univ)
        B.W B.excess (M.lam + 1) M.mult) ↔
    IsCompact S ∧ IsConnected S ∧ S ⊆ Gibbs.simplex univ ∧
      ∀ i, i ∈ J ↔ ∀ p ∈ S, 0 < p i := by
  constructor
  · rintro ⟨A,hs,hj⟩
    rw [← (A.trace_iff M hiid h).mp hs]
    exact ⟨A.shape.1,A.shape.2.1,A.shape.2.2,fun i => (hj i).trans (A.exponents M h i)⟩
  rintro ⟨hc,hs,hm,hj⟩
  obtain ⟨s,_⟩ := Nodes.sample Profile.log_top
  obtain ⟨A,he⟩ := design s hc hs hm
  refine ⟨A,(A.trace_iff M hiid h).mpr he,fun i => ?_⟩
  rw [A.exponents M h,he,hj]

/-- Even with the exponents fixed separately on every component,
any compact connected set in the relative interior is attainable. -/
theorem tied_iff (hiid : IsIIDSample q Xs P) (h : 0 < M.lam) :
    (∃ A : Allocation I, A.Common M ∧
      ∀ᵐ ω ∂P, CompactTrace (A.history M (fun _ => 1) Xs ω) S) ↔
    IsCompact S ∧ IsConnected S ∧ S ⊆ Gibbs.simplex univ ∧ ∀ p ∈ S, ∀ i, 0 < p i := by
  constructor
  · rintro ⟨A,ha,hs⟩
    rw [← (A.trace_iff M hiid h).mp hs]
    exact ⟨A.shape.1,A.shape.2.1,A.shape.2.2,(A.common_iff M h).mp ha⟩
  rintro ⟨hc,hs,hm,hp⟩
  obtain ⟨s,_⟩ := Nodes.sample Profile.log_top
  obtain ⟨A,he⟩ := design s hc hs hm
  exact ⟨A,(A.common_iff M h).mpr (by rwa [he]),(A.trace_iff M hiid h).mpr he⟩

end Ordinary

/-! ## What is learnable from changing mixtures? -/

open Rati.Learning Rati.Condensation Rati.Condensation.CommonRecovery
open JointSupport

open scoped Classical in
/-- Ordinary posterior draw distribution. The default at invalid
samples is immaterial on the common full-measure event. -/
def draw (h : 0 < M.lam) (Xs : ℕ → Ω → X) (ω : Ω) (n : ℕ) : ProbDist I ℝ :=
  if hv : B.Valid Xs (n, ω) then
    let hp := A.normalized M (β := 1) hv h
    ⟨_,hp.1,hp.2.1⟩
  else ⟨_,(A.simplex 0).1,(A.simplex 0).2.1⟩

omit [MeasurableSpace Ω] in
theorem draw_eq (h : 0 < M.lam) {ω : Ω} {n : ℕ} (hv : B.Valid Xs (n, ω)) :
    (A.draw M h Xs ω n).prob = A.history M (fun _ => 1) Xs ω n := by
  rw [draw,dite_eq_left hv]
  rfl

theorem draws (I : Type*) [Fintype I] (B : Basin q) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ (M : B.Modification) (h : 0 < M.lam) (A : Allocation I),
      CompactTrace (fun n => (A.draw M h Xs ω n).prob) A.limits := by
  filter_upwards [B.ae_valid hiid,fixed I B hiid] with ω hv hw M h A
  simpa only [A.draw_eq M h (hv _)] using! hw M h A

/-- Exact attainable families of groups recurrent with simultaneous
positive mass, determined by fixed priors. -/
theorem supports {L : Set (Set I)} :
    (∃ A : Allocation I, faces A.limits = L) ↔ JointSupport.Connected L := by
  constructor
  · rintro ⟨A,rfl⟩
    exact connected A.shape.2.1 A.shape.2.2
  intro h
  obtain ⟨s,_⟩ := Nodes.sample Profile.log_top
  obtain ⟨A,he⟩ := design s (compact h) (path_connected h).isConnected (subset _)
  exact ⟨A,by rw [he,realize h]⟩

variable {R Θ : Type} {Z : R → Type} [∀ r, Fintype (Z r)]

/-- The learnable part determined entirely by the deterministic
phase profile, simultaneously for all readers on one stream. -/
theorem learnable (I : Type*) [Fintype I] (B : Basin q) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ (M : B.Modification) (h : 0 < M.lam) (A : Allocation I)
      (D : Finset R) (K : ∀ r, Θ → Channel I (Z r) ℝ),
      learnablePart D (JointSupport.reader (A.draw M h Xs ω) K) =
        components D (overlapGraph K (faces A.limits)) := by
  filter_upwards [draws I B hiid] with ω hw M h A D K
  exact JointSupport.common _ _ _ (hw M h A)

/-- A concrete hierarchy of allocations, all with the same
underlying prior. The integer parameter bounds how many labels can
coexist in a subsequential limit. -/
theorem sparse [Nonempty I] {k : ℕ} (hk : 2 ≤ k) :
    ∃ A : Allocation I, A.limits = JointSupport.region (skeleton I k) := by
  have h := skeleton_connected I hk
  obtain ⟨s,_⟩ := Nodes.sample Profile.log_top
  exact design s (compact h) (path_connected h).isConnected (subset _)

/-- A single family indexed by k ≥ 2. All one-label marginal traces
are the closed unit interval, and every family of noisy one-draw
readers has exactly the same learnable part across k. Nonetheless,
a binary-output state exclusion experiment has vanishing error
precisely when the size of the queried group exceeds k.

The schedule, total prior, sample stream and statistical model are
identical at every level. Only the fixed partition of prior mass
among the labels changes. -/
theorem hierarchy (I : Type*) [Fintype I] [Nontrivial I] [DecidableEq I]
    (B : Basin q) (hiid : IsIIDSample q Xs P) :
    ∃ A : ∀ k : ℕ, 2 ≤ k → Allocation I, ∀ᵐ ω ∂P,
      ∀ (M : B.Modification) (h : 0 < M.lam) (k : ℕ) (hk : 2 ≤ k),
        let w := (A k hk).draw M h Xs ω
        (∀ i, CompactTrace (fun n => w n i) (Icc (0 : ℝ) 1)) ∧
        (∀ (D : Finset R) (K : ∀ r, Θ → Channel I (Z r) ℝ),
          learnablePart D (JointSupport.reader w K) = components D (overlapGraph K univ)) ∧
        ∀ T : Set I, CanExclude (mixed w (query T)) ↔ k < T.ncard := by
  have hA (k : ℕ) (hk : 2 ≤ k) := sparse (I := I) hk
  choose A ha using hA
  refine ⟨A,?_⟩
  filter_upwards [draws I B hiid] with ω hw M h k hk
  have ht := hw M h (A k hk)
  rw [ha] at ht
  have hh := realize (skeleton_connected I hk)
  refine ⟨fun i => ?_,fun D K => ?_,fun T => ?_⟩
  · rw [← skeleton_marginal hk i]
    exact ht.image fun _ _ _ _ hp => tendsto_pi_nhds.mp hp i
  · rw [JointSupport.common D _ K ht,hh]
    refine CommonRecovery.congr _ fun _ _ _ _ => ?_
    have he : JointSupport.edge (skeleton I k) = JointSupport.edge univ :=
      funext fun i => funext fun j => propext
        ⟨fun _ => mem_univ _,fun _ => skeleton_edge hk i j⟩
    unfold overlapGraph link
    rw [he]
  rw [← not_iff_not,query_iff ht,hh,not_lt]
  rfl

end Allocation

end Rati.SLT.Phase.Basin.Modification.Split
