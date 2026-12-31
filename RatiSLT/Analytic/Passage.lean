/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.FutureBound

/-!
# First and permanent changes of posterior odds on one data stream

At a deterministic starting date n, hold a loss differential and a
temperature fixed while more data arrive. Both basins can be singular.
The uncharged reference likelihoods must agree on the data support.
The differential may depend on n and the temperature may also be
estimated at n.

There is no monotonicity hypothesis. We locate the first weak crossing,
the first date of permanent strict preference on the infinite future,
and every date between them. The same asymptotic expansion holds at all
bounded target log odds, with a single random displacement for all
these passages. The joint limit law retains the correlations between
the resolution fields of all the competing basins.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

namespace Passage

/-- Use zero when the predicate is never true. The high probability
conclusions below exclude that convention. -/
private def hit (p : ℕ → Prop) := sInf {k | p k}

private theorem measurable_hit {α : Type*} [MeasurableSpace α] {p : α → ℕ → Prop}
    (hm : ∀ k, MeasurableSet {x | p x k}) : Measurable (fun x => hit (p x)) := by
  classical
  let q (x : α) (k : ℕ) := p x k ∨ ¬ ∃ j, p x j
  have he (x) : ∃ k, q x k := by
    by_cases h : ∃ j, p x j
    · exact ⟨_, .inl h.choose_spec⟩
    exact ⟨0, .inr h⟩
  have hq (k) : MeasurableSet {x | q x k} := by
    convert (hm k).union (MeasurableSet.iUnion hm).compl using 1
    ext x
    simp [q]
  have eq : (fun x => hit (p x)) = fun x => Nat.find (he x) := by
    funext x
    by_cases h : ∃ j, p x j
    · exact le_antisymm (Nat.sInf_le ((Nat.find_spec (he x)).resolve_right (not_not.mpr h)))
        (Nat.find_min' (he x) (.inl (Nat.sInf_mem (s := {k | p x k}) h)))
    have h₀ : Nat.find (he x) = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (he x) (.inr h))
    have h' : {k | p x k} = ∅ := Set.eq_empty_of_forall_notMem (not_exists.mp h)
    simp [hit, h', h₀]
  rw [eq]
  exact measurable_find he hq

/-- First weak preference for the challenger, starting at index 0. -/
def first (r : ℝ) (f : ℕ → ℝ) := hit fun k => r ≤ f k

/-- First date of permanent strict preference on the infinite future. -/
def permanent (r : ℝ) (f : ℕ → ℝ) := hit fun k => ∀ j ≥ k, r < f j

theorem measurable_first (r : ℝ) : Measurable (first r) :=
  measurable_hit (p := fun (f : ℕ → ℝ) k => r ≤ f k)
    fun k => measurableSet_le measurable_const (measurable_pi_apply k)

theorem measurable_permanent (r : ℝ) : Measurable (permanent r) := by
  refine measurable_hit (p := fun (f : ℕ → ℝ) k => ∀ j ≥ k, r < f j) fun k => ?_
  simp_rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (measurable_pi_apply j)

variable {H : ℕ} {r z d ε : ℝ} {f : ℕ → ℝ}

/-- Both dates exist, and all returns and ties occur inside the
reported interval. The upper bound H can be any certified cutoff. -/
structure Bracket (r : ℝ) (f : ℕ → ℝ) (H : ℕ) : Prop where
  pos : 0 < first r f
  before : ∀ k < first r f, f k < r
  reached : r ≤ f (first r f)
  ordered : first r f ≤ permanent r f
  bounded : permanent r f ≤ H
  previous : f (permanent r f - 1) ≤ r
  after : ∀ k ≥ permanent r f, r < f k

theorem bracket (hs : f 0 < r) (he : ∀ k ≥ H, r < f k) : Bracket r f H := by
  have hr : r ≤ f (first r f) :=
    Nat.sInf_mem (s := {k | r ≤ f k}) ⟨H, (he H le_rfl).le⟩
  have hf : 0 < first r f := Nat.pos_of_ne_zero fun h => hs.not_ge (h ▸ hr)
  have hp : ∀ j ≥ permanent r f, r < f j :=
    Nat.sInf_mem (s := {k | ∀ j ≥ k, r < f j}) ⟨H, he⟩
  have ho : first r f ≤ permanent r f :=
    Nat.sInf_le (s := {k | r ≤ f k}) (hp _ le_rfl).le
  refine ⟨hf, fun k hk => lt_of_not_ge fun h => hk.not_ge
    (Nat.sInf_le (s := {k | r ≤ f k}) h), hr, ho,
    Nat.sInf_le (s := {k | ∀ j ≥ k, r < f j}) he, ?_, hp⟩
  by_contra! h
  have hh : permanent r f ≤ permanent r f - 1 := by
    apply Nat.sInf_le (s := {k | ∀ j ≥ k, r < f j})
    intro j hj
    by_cases hj' : j = permanent r f - 1
    · rwa [hj']
    exact hp j (by omega)
  omega

/-- Overshoots cost at most one step of the approximating affine path.
No bound on individual increments of the observed path is assumed. -/
theorem Bracket.locate (h : Bracket r f H)
    (hd : 0 ≤ d) (ha : ∀ k ≤ H, |f k - (k * d - z)| < ε) :
    ∀ k ∈ Icc (first r f) (permanent r f), |k * d - z - r| < ε + d := by
  intro k hk
  have hb := h.bounded
  have hp : 1 ≤ permanent r f := h.pos.trans_le h.ordered
  have he := (abs_lt.mp (ha _ (h.ordered.trans hb))).2
  have hl := (abs_lt.mp (ha (permanent r f - 1) (by omega))).1
  rw [Nat.cast_sub hp, Nat.cast_one] at hl
  rw [abs_lt]
  constructor
  · have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.1) hd
    linarith only [h.reached, he, hh, hd]
  · have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.2) hd
    linarith only [h.previous, hl, hh]

end Passage


variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {Xs : ℕ → Ω → X} {B C : Basin q} {d : ℕ → ℝ} {H : ℕ → ℕ} {l u β ε : ℝ}

/-- A sample-size experiment. Fix the tempered loss gap d(n) throughout
the experiment starting at n. Its step size vanishes, while the
width in units of log odds diverges on both sides of the transition. -/
structure Sweep (B C : Basin q) (d : ℕ → ℝ) (H : ℕ → ℕ) : Prop where
  short : Tendsto (fun n => (H n : ℝ) / n) atTop (𝓝 0)
  fine : Tendsto d atTop (𝓝 0)
  early : Tendsto (fun n => B.deficit C (d n) n) atTop atTop
  late : Tendsto (fun n => H n * d n - B.deficit C (d n) n) atTop atTop

/-- The random centering of all passages measured in log-odds units. -/
def remainingGap (B C : Basin q) (β : ℝ) (Xs : ℕ → Ω → X) (d : ℕ → ℝ) (x : ℕ × Ω) :=
  B.deficit C (d x.1) x.1 - B.residual β Xs x + C.residual β Xs x

/-- The infinite continuation from the observed prefix. -/
def sweepPath (B C : Basin q) (β : ℝ) (Xs : ℕ → Ω → X) (d : ℕ → ℝ) (x : ℕ × Ω) (k : ℕ) :=
  B.streamOdds C β Xs (d x.1) (x.1 + k, x.2)

namespace Sweep

variable (s : B.Sweep C d H)
include s

omit [IsProbabilityMeasure q] in
theorem le_start : ∀ᶠ n in atTop, H n ≤ n := by
  filter_upwards [s.short.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with n h hn
  exact_mod_cast ((div_lt_one (by positivity : 0 < (n:ℝ))).mp h).le

omit [IsProbabilityMeasure q] in
theorem width : Tendsto (fun n => H n * d n) atTop atTop :=
  (s.late.atTop_add_atTop s.early).congr fun _ => sub_add_cancel _ _

omit [IsProbabilityMeasure q] in
theorem positive : ∀ᶠ n in atTop, 0 < d n := by
  filter_upwards [s.width.eventually_gt_atTop 0] with n hn
  exact pos_of_mul_pos_right hn (Nat.cast_nonneg _)

omit [IsProbabilityMeasure q] in
theorem drift : Tendsto (fun n => n * d n) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ s.width
  filter_upwards [s.positive, s.le_start] with n hn h
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hn.le

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (hiid : IsIIDSample q Xs P) (hr : B.reference =ᵐ[q] C.reference)

include hiid hr

omit s [IsProbabilityMeasure q] in
private theorem identity :
    ∀ᶠ x in inProbability P, ∀ (n : ℕ) (β t : ℝ),
      B.streamOdds C β Xs t (n, x.2) =
      B.relativeEnergy β Xs (n, x.2) - C.relativeEnergy β Xs (n, x.2) + n * t :=
  eventually_of_ae (.of_forall fun _ => B.stream_identity C hiid hr)

/-- The affine approximation is valid at every intermediate date,
including data-dependent and anticipative choices of k and β. -/
theorem path (hl : 0 < l) (hu : l ≤ u) (hε : 0 < ε) :
    ∀ᶠ x in inProbability P, ∀ β ∈ Icc l u, ∀ k ≤ H x.1,
      |B.sweepPath C β Xs d x k - (k * d x.1 - B.remainingGap C β Xs d x)| < ε := by
  have hv (D : Basin q) : ∀ᶠ x in inProbability P, D.Valid Xs x :=
    eventually_of_ae (.of_forall fun n => (D.ae_valid hiid).mono fun _ h => h n)
  filter_upwards [B.local_stability hiid s.short hl hu (half_pos hε),
    C.local_stability hiid s.short hl hu (half_pos hε), identity hiid hr,
    hv B, hv C] with x hb hc he hvb hvc β hβ k hk
  have h₁ := hb k hk β hβ
  have h₂ := hc k hk β hβ
  rw [hvb.relativeEnergy_eq, abs_lt] at h₁
  rw [hvc.relativeEnergy_eq, abs_lt] at h₂
  rw [sweepPath, he, Nat.cast_add, remainingGap, deficit, abs_lt]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

theorem start (hl : 0 < l) (hu : 0 < u) (r : ℝ) :
    ∀ᶠ x in inProbability P, ∀ β ∈ Icc l u, B.sweepPath C β Xs d x 0 < r := by
  have ha : Tendsto (fun n => B.deficit C (d n) n / 4) atTop atTop :=
    s.early.atTop_div_const (by norm_num)
  filter_upwards [B.future_bound hiid hl hu ha, C.future_bound hiid hl hu ha,
    identity hiid hr, horizon.eventually (eventually_gt_atTop 0),
    horizon.eventually (s.early.eventually_gt_atTop (-2*r))] with x hb hc he hn hh β hβ
  have h₁ := (abs_le.mp (hb x.1 le_rfl β hβ)).2
  have h₂ := (abs_le.mp (hc x.1 le_rfl β hβ)).1
  rw [sweepPath, add_zero, he]
  simp only [div_self (Nat.cast_ne_zero.mpr hn.ne' : (x.1 : ℝ) ≠ 0), mul_one, deficit] at h₁ h₂ hh
  linarith only [h₁, h₂, hh]

/-- Uniform first and permanent crossing law. Every touch and
recrossing lies between these dates. The threshold and temperature
can both be chosen after seeing the stream. -/
theorem passage (hl : 0 < l) (hu : l ≤ u) (R : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in inProbability P, ∀ β ∈ Icc l u, ∀ r ∈ Icc (-R) R,
      let f := B.sweepPath C β Xs d x
      Passage.Bracket r f (H x.1) ∧
      ∀ k ∈ Icc (Passage.first r f) (Passage.permanent r f),
        |k * d x.1 - B.remainingGap C β Xs d x - r| < ε := by
  have hp := hl.trans_le hu
  filter_upwards [s.start hiid hr hl hp (-R),
    B.no_return C hiid hr hl hp s.le_start s.drift s.late R,
    s.path hiid hr hl hu (half_pos hε), horizon.eventually s.positive,
    horizon.eventually (s.fine.eventually (gt_mem_nhds (half_pos hε)))]
    with x h₀ h₁ ha hd hs β hβ r hr
  have hb : Passage.Bracket r (B.sweepPath C β Xs d x) (H x.1) :=
    Passage.bracket ((h₀ β hβ).trans_le hr.1) fun k hk => hr.2.trans_lt (h₁ k hk β hβ)
  exact ⟨hb, fun k hk => (hb.locate hd.le (ha β hβ) k hk).trans
    (by change d x.1 < ε/2 at hs; linarith only [hs])⟩

end Sweep


namespace Passage

/-- A measurable selection anywhere between the two observable dates.
The selector can use the whole future path. -/
structure Choice (r : ℝ) where
  date : (ℕ → ℝ) → ℕ
  measurable : Measurable date
  between : ∀ {f H}, Bracket r f H → date f ∈ Icc (first r f) (permanent r f)

def arrival (r : ℝ) : Choice r where
  date := first r
  measurable := measurable_first r
  between h := ⟨le_rfl, h.ordered⟩

def settlement (r : ℝ) : Choice r where
  date := permanent r
  measurable := measurable_permanent r
  between h := ⟨h.ordered, le_rfl⟩

variable {r : ℝ} {b : ℕ × Ω → ℝ}

/-- Displacement in log-odds units from the deterministic starting
deficit. Subtracting the threshold r as well leaves the same random
quantity at all thresholds. -/
def location (B C : Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (d : ℕ → ℝ)
    (t : Choice r) (x : ℕ × Ω) :=
  t.date (B.sweepPath C (b x) Xs d x) * d x.1 - B.deficit C (d x.1) x.1

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_sweepPath (B C : Basin q) (hiid : IsIIDSample q Xs P)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) (n : ℕ) :
    AEMeasurable (fun ω => B.sweepPath C (b (n, ω)) Xs d (n, ω)) P := by
  have he (D : Basin q) (m : ℕ) :
      AEMeasurable (fun ω => D.energy (b (n, ω)) Xs (m, ω)) P :=
    adaptive_energy_measurable D.standing.measurable D.prior_integrable hiid (hm n) m
  exact AEMeasurable.of_eval fun k => ((he B (n+k)).sub (he C (n+k))).add_const
    (((n+k : ℕ) : ℝ) * d n)

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_location (B C : Basin q) (hiid : IsIIDSample q Xs P)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) (t : Choice r) (n : ℕ) :
    AEMeasurable (fun ω => location B C Xs b d t (n, ω)) P := by
  have hf := measurable_sweepPath (d := d) B C hiid hm n
  have hg : Measurable (fun k : ℕ => k * d n - B.deficit C (d n) n) :=
    measurable_of_countable _
  exact hg.comp_aemeasurable (t.measurable.comp_aemeasurable hf)

theorem location_error (s : B.Sweep C d H) (hiid : IsIIDSample q Xs P)
    (hr : B.reference =ᵐ[q] C.reference) (hp : 0 < β)
    (hb : Tendsto b (inProbability P) (𝓝 β)) (t : Choice r) :
    Tendsto (fun x => location B C Xs b d t x -
      (r + C.residual (b x) Xs x - B.residual (b x) Xs x)) (inProbability P) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hk := half_lt_self hp
  filter_upwards [s.passage hiid hr (half_pos hp) (show β / 2 ≤ 2 * β by linarith) |r| hε,
    hb.eventually (Icc_mem_nhds hk (by linarith : β < 2 * β))] with x he hx
  obtain ⟨h, ha⟩ := he _ hx r ⟨neg_abs_le _, le_abs_self _⟩
  rw [Real.dist_eq, sub_zero, location]
  convert ha _ (t.between h) using 2
  unfold remainingGap
  ring

theorem field_error (s : B.Sweep C d H) (hiid : IsIIDSample q Xs P)
    (hr : B.reference =ᵐ[q] C.reference) (hp : 0 < β)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) (hb : Tendsto b (inProbability P) (𝓝 β))
    (t : Choice r) (A : B.Atlas) (E : C.Atlas) :
    Tendsto (fun x => location B C Xs b d t x -
      (r + E.terminal β (E.field Xs x) - A.terminal β (A.field Xs x)))
        (inProbability P) (𝓝 0) := by
  have hh := ((location_error s hiid hr hp hb t).add
    (E.terminal_error hiid hp hm hb)).sub (A.terminal_error hiid hp hm hb)
  rw [zero_add, sub_zero] at hh
  exact hh.congr fun x => by ring

variable {I J : Type*} [Fintype I] [Finite J]
  {D : I → Basin q} {A : ∀ i, (D i).Atlas} {μ : Measure (ChartSpace A)}
  [IsProbabilityMeasure μ]

/-- Joint first and last passage law for any finite list of pairwise
comparisons, thresholds and temperatures on a common iid stream.
For each comparison the temperature is frozen at its starting date.
All limits are functions of the same Gaussian field. -/
theorem joint (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)
    (i j : J → I) {d : J → ℕ → ℝ} {H : J → ℕ → ℕ}
    (s : ∀ k, (D (i k)).Sweep (D (j k)) (d k) (H k))
    (hr : ∀ k, (D (i k)).reference =ᵐ[q] (D (j k)).reference)
    {b : J → ℕ × Ω → ℝ} {β : J → ℝ}
    (hp : ∀ k, 0 < β k) (hm : ∀ k n, AEMeasurable (fun ω => b k (n, ω)) P)
    (hb : ∀ k, Tendsto (b k) (inProbability P) (𝓝 (β k)))
    {r : J → ℝ} (t : ∀ k, Choice (r k)) :
    TendstoInDistribution (fun n ω k =>
      location (D (i k)) (D (j k)) Xs (b k) (d k) (t k) (n, ω)) atTop
      (fun z k => r k + (A (j k)).terminal (β k) (z (j k)) -
        (A (i k)).terminal (β k) (z (i k))) (fun _ => P) μ := by
  let := Fintype.ofFinite J
  let f (z : ChartSpace A) (k : J) := r k + (A (j k)).terminal (β k) (z (j k)) -
    (A (i k)).terminal (β k) (z (i k))
  have ht (k : J) (v : I) : Continuous (fun z : ChartSpace A =>
      (A v).terminal (β k) (z v)) :=
    ((A v).terminal_continuous (hp k)).comp (continuous_apply v)
  have hc : Continuous f := continuous_pi fun k =>
    (continuous_const.add (ht k (j k))).sub (ht k (i k))
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (h.limit.continuous_comp hc) ?_
    (fun n => AEMeasurable.of_eval fun k =>
      measurable_location _ _ hiid (hm k) (t k) n)
  exact (tendsto_inProbability_iff (f := fun x k =>
    location (D (i k)) (D (j k)) Xs (b k) (d k) (t k) x -
    f (fields A Xs x.1 x.2) k) (a := 0)).mp (tendsto_pi_nhds.mpr fun k =>
      field_error (s k) hiid (hr k) (hp k) (hm k) (hb k) (t k) _ _)

end Passage


namespace Sweep

variable (B C : Basin q)

omit [IsProbabilityMeasure q] in
theorem advantage :
    Tendsto (fun n => C.penalty n - B.penalty n) atTop atTop ↔
      B.lam < C.lam ∨ B.lam = C.lam ∧ C.m < B.m := by
  have hh := (Profile.gap_iff (Profile.basin 1 0 B.lam B.m)
    (Profile.basin 1 0 C.lam C.m)).trans (Profile.basin_ahead_iff one_pos)
  simpa [Profile.score, Profile.basin, penalty] using hh

/-- Choose any growing cushion that is negligible compared with
the complexity advantage. Start that many log units ahead and
allow twice that much evidence to arrive. -/
def rate (w : ℕ → ℝ) (n : ℕ) := (C.penalty n - B.penalty n - w n) / n

def length (w : ℕ → ℝ) (n : ℕ) : ℕ := ⌈2 * w n / rate B C w n⌉₊

omit [IsProbabilityMeasure q] in
theorem design (hc : B.lam < C.lam ∨ B.lam = C.lam ∧ C.m < B.m)
    {w : ℕ → ℝ} (hw : Tendsto w atTop atTop)
    (hs : Tendsto (fun n => w n / (C.penalty n - B.penalty n)) atTop (𝓝 0)) :
    B.Sweep C (rate B C w) (length B C w) := by
  let g (n : ℕ) := C.penalty n - B.penalty n
  have hg : Tendsto g atTop atTop := (advantage B C).mpr hc
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n => (g n - w n) / g n) atTop (𝓝 1) := by
    have hh := tendsto_const_nhds (x := (1:ℝ)) |>.sub hs
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hg.eventually_gt_atTop 0] with n h'
    rw [sub_div, div_self h'.ne']
  have ht := Profile.gap_of_linear hg h one_pos
  have hr : ∀ᶠ n in atTop, 0 < rate B C w n := by
    filter_upwards [ht.eventually_gt_atTop 0, hn.eventually_gt_atTop 0] with n h₁ h₂
    exact div_pos h₁ h₂
  have he : ∀ᶠ n in atTop, B.deficit C (rate B C w n) n = w n := by
    filter_upwards [hn.eventually_gt_atTop 0] with n h₁
    rw [deficit, rate, mul_div_cancel₀ _ h₁.ne', sub_sub_cancel]
  refine ⟨?_, ?_, hw.congr' (he.mono fun _ h => h.symm), ?_⟩
  · have hz := ((hs.div h one_ne_zero).const_mul 2).add
      (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hn)
    simp only [zero_div, mul_zero, add_zero] at hz
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (.of_forall fun _ => by positivity) ?_
    filter_upwards [hr, hw.eventually_gt_atTop 0, hn.eventually_gt_atTop 0,
      hg.eventually_gt_atTop 0, ht.eventually_gt_atTop 0] with n hp hw' hn' hg' ht'
    have hh := (Nat.ceil_lt_add_one (div_pos (mul_pos two_pos hw') hp).le).le
    refine (div_le_div_of_nonneg_right hh hn'.le).trans_eq ?_
    change (2 * w n / ((g n - w n) / n) + 1) / n =
      2 * (w n / g n / ((g n - w n) / g n)) + 1 / n
    field_simp
  · have hg' : Tendsto (fun n => g n / n) atTop (𝓝 0) := by
      have h₁ : Tendsto (fun n => B.penalty n / n) atTop (𝓝 0) := Profile.penalty_div ..
      have h₂ : Tendsto (fun n => C.penalty n / n) atTop (𝓝 0) := Profile.penalty_div ..
      simpa only [g, sub_div, sub_zero] using h₂.sub h₁
    rw [← one_mul (0:ℝ)]
    refine (h.mul hg').congr' ?_
    filter_upwards [hg.eventually_gt_atTop 0] with n hn
    exact div_mul_div_cancel₀ hn.ne'
  · refine tendsto_atTop_mono' _ ?_ hw
    filter_upwards [he, hr] with n he' hp
    rw [he', le_sub_iff_add_le, ← two_mul]
    exact (div_le_iff₀ hp).mp (Nat.le_ceil _)

omit [IsProbabilityMeasure q] in
/-- Sharp criterion, including a transition driven entirely by
multiplicity at equal RLCT. -/
theorem exists_iff :
    (∃ d H, B.Sweep C d H) ↔ B.lam < C.lam ∨ B.lam = C.lam ∧ C.m < B.m := by
  rw [← advantage]
  constructor
  · rintro ⟨d, H, s⟩
    exact (s.early.atTop_add_atTop s.drift).congr fun _ => sub_add_cancel _ _
  intro h
  have hw := tendsto_sqrt_atTop.comp h
  refine ⟨_, _, design B C ((advantage B C).mp h) hw ?_⟩
  refine hw.inv_tendsto_atTop.congr' ?_
  filter_upwards [h.eventually_gt_atTop 0] with n hn
  simp only [Pi.inv_apply, comp_apply]
  rw [eq_div_iff hn.ne', inv_mul_eq_div, div_sqrt]

end Sweep

end Rati.SLT.Phase.Basin
