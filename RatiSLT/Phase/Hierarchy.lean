/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.PanelWidths
import RatiSLT.Phase.Hidden
import Rati.Learning.LabelLimit

/-!
# Nested disclosure in a family of experiments

Fix a null state b. Suppose for each other state i there is a width
Wᵢ at which i can be distinguished from b but every later state
is still indistinguishable from b. Assume pairwise total variation
is monotone in width, as for iid reports of a hidden posterior.

Then every pair has the transition of its earlier member against b,
uniformly over all widths. At *any* width the entire finite experiment
can be simulated to vanishing error by revealing the resolved labels,
keeping one binary comparison, and pooling the remaining states.
The reverse simulation holds as well. No common rate, deterministic
limit curve, or monotonicity in the training horizon is assumed.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel

open Rati.Learning Rati.Condensation.CommonRecovery Filter Topology Set Function

variable {Θ Γ : Type*} [LinearOrder Γ] {Y : ℕ → ℕ → Type*} [∀ n m, Fintype (Y n m)]
  {K : ∀ n m, Channel Θ (Y n m) ℝ} {b : Θ} {rank : Θ → Γ} {W : Θ → ℕ → ℕ}

/-- A row distance as a function of training horizon and observation
width. The alphabet may depend on both indices. -/
def gap (K : ∀ n m, Channel Θ (Y n m) ℝ) (i j : Θ) (n m : ℕ) :=
  tvDist (K n m i) (K n m j)

/-- Earlier states separate from b before later ones are detectable. -/
structure Hierarchy (K : ∀ n m, Channel Θ (Y n m) ℝ) (b : Θ) (rank : Θ → Γ)
    (W : Θ → ℕ → ℕ) : Prop where
  mono : ∀ i j n, Monotone (gap K i j n)
  distinct : Injective rank
  last : ∀ i, i ≠ b → rank i < rank b
  exposed : ∀ i, i ≠ b → Tendsto (fun n => gap K i b n (W i n)) atTop (𝓝 1)
  hidden : ∀ i j, rank i < rank j → Tendsto (fun n => gap K j b n (W i n)) atTop (𝓝 0)

namespace Hierarchy

variable (h : Hierarchy K b rank W) {i j : Θ}

/-- A deterministic bound obtained at a single reference width.
It controls the whole pairwise curve and approximate ordering of
the two distances to baseline. -/
theorem compare_at (hmono : ∀ i j n, Monotone (gap K i j n))
    (i j b : Θ) (n r m : ℕ) :
    let e := 1 - gap K i b n r + gap K j b n r
    |gap K i j n m - gap K i b n m| ≤ e ∧
    gap K j b n m ≤ gap K i b n m + e := by
  let d (x y : Θ) (m) := gap K x y n m
  have pos (x y : Θ) (l) : 0 ≤ d x y l := tvDist_nonneg _ _
  have le (x y : Θ) (l) : d x y l ≤ 1 := tvDist_le_one _ _
  have symm (x y : Θ) (l) : d x y l = d y x l := tvDist_symm _ _
  have tri (x y z : Θ) (l) : d x z l ≤ d x y l + d y z l := tvDist_triangle _ _ _
  have mono (x y : Θ) {u v} (hu : u ≤ v) : d x y u ≤ d x y v := hmono _ _ _ hu
  change |d i j m - d i b m| ≤ 1 - d i b r + d j b r ∧ d j b m ≤ d i b m + _
  rcases le_total m r with hn|hn
  · have hh := mono j b hn
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩
    · linarith only [tri i j b m, hh, le i b r]
    · linarith only [tri i b j m, symm j b m, hh, le i b r]
    linarith only [hh, le i b r, pos i b m]
  have hh := mono i b hn
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith only [mono i j hn, tri i j b r, le i b m]
  · linarith only [hh, le i j m, pos j b r]
  linarith only [hh, le j b m, pos j b r]

def error (K : ∀ n m, Channel Θ (Y n m) ℝ) (b : Θ) (W : Θ → ℕ → ℕ)
    (i j : Θ) (n : ℕ) :=
  1 - gap K i b n (W i n) + gap K j b n (W i n)

def disclosed (K : ∀ n m, Channel Θ (Y n m) ℝ) (b : Θ) (N : ℕ → ℕ) (i : Θ) :=
  Tendsto (fun n => gap K i b n (N n)) atTop (𝓝 1)

include h

theorem earlier_ne (hij : rank i < rank j) : i ≠ b := by
  rintro rfl
  exact hij.not_ge (le_of_eq_or_lt ((eq_or_ne j i).imp (congrArg _) (h.last _)))

theorem error_zero (hij : rank i < rank j) :
    Tendsto (error K b W i j) atTop (𝓝 0) := by
  have ht := ((h.exposed i (h.earlier_ne hij)).const_sub 1).add (h.hidden i j hij)
  rw [sub_self, zero_add] at ht
  exact ht

theorem uniform (hij : rank i < rank j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m, |gap K i j n m - gap K i b n m| < ε ∧
      gap K j b n m < gap K i b n m + ε := by
  filter_upwards [(h.error_zero hij).eventually_lt_const hε] with n hn m
  obtain ⟨he, hd⟩ := compare_at h.mono i j b n (W i n) m
  exact ⟨he.trans_lt hn, hd.trans_lt (add_lt_add_right hn _)⟩

theorem pair_iff (hij : rank i < rank j) (N : ℕ → ℕ) (r : ℝ) :
    Tendsto (fun n => gap K i j n (N n)) atTop (𝓝 r) ↔
      Tendsto (fun n => gap K i b n (N n)) atTop (𝓝 r) := by
  have ht : Tendsto (fun n => gap K i j n (N n) - gap K i b n (N n)) atTop (𝓝 0) :=
    Metric.tendsto_nhds.mpr fun _ hε => (h.uniform hij hε).mono fun n hn => by
      rw [Real.dist_eq, sub_zero]
      exact (hn _).1
  exact ⟨fun he => by simpa only [sub_zero, sub_sub_cancel] using he.sub ht,
    fun he => by simpa only [zero_add, sub_add_cancel] using ht.add he⟩

theorem ordered (hij : rank i < rank j) {N : ℕ → ℕ} (hj : disclosed K b N j) :
    disclosed K b N i := by
  have ht := Tendsto.sub hj (h.error_zero hij)
  rw [sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr (compare_at h.mono i j b n (W i n) (N n)).2)
    fun _ => tvDist_le_one _ _

/-- Each disclosed state is a singleton. All other states form a
single unresolved class, even for oscillating choices of width. -/
theorem separates_iff (N : ℕ → ℕ) (i j : Θ) :
    Tendsto (fun n => gap K i j n (N n)) atTop (𝓝 1) ↔
      i ≠ j ∧ (disclosed K b N i ∨ disclosed K b N j) := by
  rcases lt_trichotomy (rank i) (rank j) with hij|he|hji
  · rw [h.pair_iff hij, and_iff_right (ne_of_apply_ne rank hij.ne)]
    exact ⟨Or.inl, fun he => he.elim id (h.ordered hij)⟩
  · obtain rfl := h.distinct he
    simp [gap, tvDist_self]
  have ht : gap K i j = gap K j i := funext fun _ => funext fun _ => tvDist_symm _ _
  rw [ht, h.pair_iff hji, and_iff_right (ne_of_apply_ne rank hji.ne.symm)]
  exact ⟨Or.inr, fun he => he.elim (h.ordered hji) id⟩

section Partial

open Classical in
/-- The largest label recoverable at a specified schedule. -/
def partition (K : ∀ n m, Channel Θ (Y n m) ℝ) (b : Θ) (N : ℕ → ℕ) (i : Θ) : Option Θ :=
  if disclosed K b N i then some i else none

omit h [LinearOrder Γ] in
theorem partition_ne (K : ∀ n m, Channel Θ (Y n m) ℝ) (b : Θ) (N : ℕ → ℕ) (i j : Θ) :
    partition K b N i ≠ partition K b N j ↔
      i ≠ j ∧ (disclosed K b N i ∨ disclosed K b N j) := by
  by_cases he : i = j
  · simp [he]
  by_cases hi : disclosed K b N i <;> by_cases hj : disclosed K b N j <;>
    simp [partition, he, hi, hj]

variable [Fintype Θ] [Nonempty Θ] [DecidableEq Θ] [∀ n m, Nonempty (Y n m)]

omit [∀ n m, Nonempty (Y n m)] in
theorem learns (N : ℕ → ℕ) :
    Tendsto (fun n => (K n (N n)).deficiency (Channel.ofDet (partition K b N))) atTop (𝓝 0) :=
  Channel.label_recovery_iff.mpr fun i j hij =>
    (h.separates_iff N i j).mpr ((partition_ne _ _ _ _ _).mp hij)

/-- The recovered label captures the full experiment precisely
away from partial detection. This also covers irregular schedules. -/
theorem limit_iff (N : ℕ → ℕ) :
    Channel.LimitExperiment (fun n => K n (N n)) (Channel.ofDet (partition K b N)) ↔
    ∀ i, disclosed K b N i ∨ Tendsto (fun n => gap K i b n (N n)) atTop (𝓝 0) := by
  rw [Channel.limit_iff_label, and_iff_right (Channel.label_recovery_iff.mp (h.learns N))]
  constructor
  · intro he i
    refine or_iff_not_imp_left.mpr fun hi => he i b ?_
    have hb : ¬ disclosed K b N b := by simp [disclosed, gap, tvDist_self]
    simp only [partition, ite_eq_right hi, ite_eq_right hb]
  intro hs i j he
  change Tendsto (fun n => gap K i j n (N n)) atTop (𝓝 0)
  rcases eq_or_ne i j with rfl|hne
  · simp [gap, tvDist_self]
  have hn : ¬ (disclosed K b N i ∨ disclosed K b N j) :=
    fun hv => (partition_ne _ _ _ _ _).mpr ⟨hne, hv⟩ he
  rcases lt_or_gt_of_ne (h.distinct.ne hne) with hij|hji
  · exact (h.pair_iff hij N 0).mpr ((hs i).resolve_left (not_or.mp hn).1)
  have ht : gap K i j = gap K j i := funext fun _ => funext fun _ => tvDist_symm _ _
  rw [ht]
  exact (h.pair_iff hji N 0).mpr ((hs j).resolve_left (not_or.mp hn).2)

end Partial

/-! ## All widths, including partial detection -/

section Uniform

/-- The largest prefix whose separating widths have all been
reached. No compatibility among the chosen widths is necessary. -/
def Resolved (rank : Θ → Γ) (W : Θ → ℕ → ℕ) (b : Θ) (n m : ℕ) (i : Θ) :=
  i ≠ b ∧ ∀ j, rank j ≤ rank i → W j n ≤ m

open Classical in
def label (rank : Θ → Γ) (W : Θ → ℕ → ℕ) (b : Θ) (n m : ℕ) (i : Θ) : Option Θ :=
  if Resolved rank W b n m i then some i else none

/-- Only the earliest unresolved alternative still needs its row. -/
def Active (rank : Θ → Γ) (W : Θ → ℕ → ℕ) (b : Θ) (n m : ℕ) (i : Θ) :=
  i ≠ b ∧ m < W i n ∧ ∀ j, rank j < rank i → W j n ≤ m

open Classical in
def residual (K : ∀ n m, Channel Θ (Y n m) ℝ) (b : Θ) (rank : Θ → Γ) (W : Θ → ℕ → ℕ)
    (n m : ℕ) : Channel Θ (Y n m) ℝ :=
  ⟨fun i => if Active rank W b n m i then K n m i else K n m b⟩

def reduced [Fintype Θ] [DecidableEq Θ] (K : ∀ n m, Channel Θ (Y n m) ℝ) (b : Θ)
    (rank : Θ → Γ) (W : Θ → ℕ → ℕ) (n m : ℕ) :=
  (residual K b rank W n m).withLabel (label rank W b n m)

theorem active_unique {n m : ℕ} (hi : Active rank W b n m i) (hj : Active rank W b n m j) :
    i = j := by
  rcases lt_trichotomy (rank i) (rank j) with he|he|he
  · exact (hi.2.1.not_ge (hj.2.2 i he)).elim
  · exact h.distinct he
  exact (hj.2.1.not_ge (hi.2.2 j he)).elim

omit h in
theorem label_ne (rank : Θ → Γ) (W : Θ → ℕ → ℕ) (b : Θ) (n m : ℕ) (i j : Θ) :
    label rank W b n m i ≠ label rank W b n m j ↔
      i ≠ j ∧ (Resolved rank W b n m i ∨ Resolved rank W b n m j) := by
  by_cases he : i = j
  · simp [he]
  by_cases hi : Resolved rank W b n m i <;> by_cases hj : Resolved rank W b n m j <;>
    simp [label, he, hi, hj]

variable {n m : ℕ} {ε : ℝ}

/-- Knowledge of the errors at the finitely many separating
widths controls every other width. -/
def Accurate (K : ∀ n m, Channel Θ (Y n m) ℝ) (b : Θ) (rank : Θ → Γ) (W : Θ → ℕ → ℕ)
    (n : ℕ) (ε : ℝ) := ∀ i j, rank i < rank j → error K b W i j n ≤ ε

theorem early_bound (ha : Accurate K b rank W n ε) (hij : rank i < rank j)
    (hl : label rank W b n m i ≠ label rank W b n m j) :
    1 - gap K i j n m ≤ ε := by
  have he : W i n ≤ m :=
    ((label_ne _ _ _ _ _ _ _).mp hl).2.elim (fun hi => hi.2 i le_rfl) (fun hj => hj.2 i hij.le)
  refine le_trans ?_ (ha i j hij)
  unfold error
  have ht : gap K i b n (W i n) ≤ gap K i j n (W i n) + gap K j b n (W i n) :=
    tvDist_triangle _ _ _
  linarith only [ht, h.mono i j n he]

theorem retained_bound (ha : Accurate K b rank W n ε) (hε : 0 ≤ ε)
    (hne : i ≠ j) (hl : label rank W b n m i = label rank W b n m j) :
    tvDist (residual K b rank W n m i) (K n m i) ≤ ε := by
  classical
  have hr : ¬ Resolved rank W b n m i :=
    fun hi => (label_ne _ _ _ _ _ _ _).mpr ⟨hne, .inl hi⟩ hl
  change tvDist (if Active rank W b n m i then _ else _) _ ≤ _
  split
  · rw [tvDist_self]
    exact hε
  next hn =>
    rcases eq_or_ne i b with rfl|hi
    · rw [tvDist_self]
      exact hε
    have hex : ∃ l, rank l < rank i ∧ m < W l n := by
      by_contra! he
      apply hr
      refine ⟨hi, fun l hli => ?_⟩
      rcases hli.eq_or_lt with hy|hy
      · obtain rfl := h.distinct hy
        exact le_of_not_gt fun ht => hn ⟨hi, ht, he⟩
      exact he _ hy
    obtain ⟨l, hel, hw⟩ := hex
    rw [tvDist_symm]
    refine (h.mono i b n hw.le).trans (le_trans ?_ (ha l i hel))
    exact le_add_of_nonneg_left (sub_nonneg.mpr (tvDist_le_one _ _))

variable [Fintype Θ] [Nonempty Θ] [DecidableEq Θ] [∀ n m, Nonempty (Y n m)]

omit [Fintype Θ] [Nonempty Θ] [DecidableEq Θ] [∀ n m, Nonempty (Y n m)] in
theorem accurate [Finite Θ] (hε : 0 < ε) : ∀ᶠ n in atTop, Accurate K b rank W n ε := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : rank i < rank j
  · exact ((h.error_zero hij).eventually_le_const hε).mono fun _ hn _ => hn
  exact .of_forall fun _ he => (hij he).elim

omit [∀ n m, Nonempty (Y n m)] in
theorem decoding_error (ha : Accurate K b rank W n ε) (hε : 0 ≤ ε) (m : ℕ) :
    (K n m).deficiency (Channel.ofDet (label rank W b n m)) ≤ Fintype.card Θ * ε := by
  apply Channel.simulates_iff_deficiency.mp
  refine Channel.simulates_label fun i => ?_
  have hc : ∑ _ : Θ, ε = Fintype.card Θ * ε := by simp
  rw [← hc, Channel.labelBound]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · exact hε
  next hl =>
    rcases lt_or_gt_of_ne (h.distinct.ne (ne_of_apply_ne _ hl)) with he|he
    · exact h.early_bound ha he hl
    rw [tvDist_symm]
    exact h.early_bound ha he (Ne.symm hl)

/-- Finite-horizon, distribution-free bound. The first direction
pays for decoding and replacing pooled rows. In reverse one only
pays for replacing rows. -/
theorem bounds (ha : Accurate K b rank W n ε) (hε : 0 ≤ ε) (m : ℕ) :
    (K n m).deficiency (reduced K b rank W n m) ≤ (Fintype.card Θ + 1 : ℝ) * ε ∧
    (reduced K b rank W n m).deficiency (K n m) ≤ ε := by
  have hr := Channel.replacement (K := K n m) (L' := residual K b rank W n m)
    (f := label rank W b n m) hε fun _ _ => h.retained_bound ha hε
  rw [add_mul, one_mul]
  exact ⟨hr.1.trans (add_le_add (h.decoding_error ha hε m) le_rfl), hr.2⟩

/-- Simultaneous two-way simulation, uniform over the entire
integer width axis. Even at a transition there is at most one
unresolved binary experiment left. -/
theorem reduction (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ m, (K n m).deficiency (reduced K b rank W n m) < ε ∧
      (reduced K b rank W n m).deficiency (K n m) < ε := by
  let c : ℝ := Fintype.card Θ + 1
  have hc : 1 ≤ c := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hp : 0 < c := zero_lt_one.trans_le hc
  have he := div_pos (half_pos hε) hp
  filter_upwards [h.accurate he] with n hn m
  obtain ⟨hl, hr⟩ := h.bounds hn he.le m
  have ht : c * (ε/2 / c) < ε := by rw [mul_div_cancel₀ _ hp.ne']; exact half_lt_self hε
  exact ⟨hl.trans_lt ht, hr.trans_lt ((le_mul_of_one_le_left he.le hc).trans_lt ht)⟩

end Uniform
end Hierarchy

namespace Hierarchy

section Readers

variable {R Θ A : Type} {U : R → ℕ → Type} [∀ i n, Fintype (U i n)]
  {F : ∀ i n, Channel Θ (U i n) ℝ} {b : Θ} {V : R → Θ → Prop} {S : Finset R}

/-- Each reader can have a different order of revelation. It is
enough to have one common null state. -/
structure Nested (S : Finset R) (F : ∀ i n, Channel Θ (U i n) ℝ) (b : Θ)
    (V : R → Θ → Prop) : Prop where
  null : ∀ i ∈ S, ¬ V i b
  separation : ∀ i ∈ S, ∀ x y,
    Tendsto (fun n => tvDist (F i n x) (F i n y)) atTop (𝓝 1) ↔
      x ≠ y ∧ (V i x ∨ V i y)

variable (g : Nested S F b V)

include g

/-- A question need only distinguish its non-null answers. -/
theorem Nested.factors_iff (f : Θ → A) :
    FactorsThrough f (learnablePart S F) ↔ ∀ x, f x ≠ f b → ∀ i ∈ S, V i x := by
  rw [learnablePart, factors]
  constructor
  · intro h x hx i hi
    have ht : ¬ persistent F i x b := fun e => hx (h i hi x b e)
    exact ((g.separation i hi x b).mp (not_not.mp ht)).2.resolve_right (g.null i hi)
  intro h i hi x y hxy
  by_contra he
  apply hxy
  refine (g.separation i hi x y).mpr ⟨ne_of_apply_ne f he, ?_⟩
  by_cases hx : f x = f b
  · exact .inr (h y (fun hy => he (hx.trans hy.symm)) i hi)
  exact .inl (h x hx i hi)

theorem Nested.learns_iff [Fintype Θ] [Nonempty Θ] [Fintype A] [Nonempty A] [DecidableEq A]
    (f : Θ → A) :
    Learns S F f ↔ ∀ x, f x ≠ f b → ∀ i ∈ S, V i x := by
  rw [Rati.Condensation.CommonRecovery.learns_iff, g.factors_iff]

/-- The common part singles out exactly the states disclosed to
every reader. All remaining states are joined through the null,
possibly by different readers. -/
theorem Nested.common (x y : Θ) :
    learnablePart S F x = learnablePart S F y ↔
    x = y ∨ (¬ ∀ i ∈ S, V i x) ∧ (¬ ∀ i ∈ S, V i y) := by
  classical
  let f (t : Θ) := if ∀ i ∈ S, V i t then some t else none
  have hf : FactorsThrough f (learnablePart S F) := by
    refine (g.factors_iff f).mpr fun t ht => ?_
    by_contra he
    have hb : ¬ ∀ i ∈ S, V i b := fun hg => he fun i hi => (g.null i hi (hg i hi)).elim
    exact ht (by simp [f, he, hb])
  have hc (x : Θ) (hx : ¬ ∀ i ∈ S, V i x) :
      learnablePart S F x = learnablePart S F b :=
    by_contra fun he => hx ((g.factors_iff _).mp (fun _ _ ha => ha) x he)
  refine ⟨fun h => ?_, fun h => h.elim (congrArg _) fun ⟨hx, hy⟩ => (hc x hx).trans (hc y hy).symm⟩
  have he := hf h
  dsimp only [f] at he
  split at he
  · split at he
    · exact .inl (Option.some.inj he)
    contradiction
  next hx =>
    split at he
    · contradiction
    next hy => exact .inr ⟨hx, hy⟩

end Readers
end Hierarchy

/-! ## From individual response orders to the full hierarchy -/

section Panels

open MeasureTheory Real

variable {Ω Z : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype Z] {t : ℕ → ℝ} {s : ℕ × Ω → ℝ} {u : ℕ → ℕ} {k : ℕ}

/-- Exposure is width times a single-report scale. The same
definition works for a rare symbol and a perturbation of an existing
symbol. The two cases give different scales. -/
structure Exposure (D : ℕ → Source P Z) (p : ProbDist Z ℝ) (s : ℕ × Ω → ℝ) : Prop where
  one : ∀ N, Separates D (fixed P (fun _ => p)) N ↔
    Tendsto (fun x => (N x.1 : ℝ) * s x) (inProbability P) atTop
  zero : ∀ N, Tendsto (fun n => tvDist (observations D N n)
    (observations (fixed P (fun _ => p)) N n)) atTop (𝓝 0) ↔
    Tendsto (fun x => (N x.1 : ℝ) * s x) (inProbability P) (𝓝 0)

/-- Only the leading term of the log exposure needs to be
deterministic. Subleading random terms can be unbounded. -/
structure LogScale (P : Measure Ω) [IsProbabilityMeasure P] (s : ℕ × Ω → ℝ)
    (t : ℕ → ℝ) (r : ℝ) : Prop where
  grows : Tendsto t atTop atTop
  positive : ∀ᶠ x in inProbability P, 0 < s x
  rate : Tendsto (fun x => log (s x) / t x.1) (inProbability P) (𝓝 (-r))

/-- A deterministic width on the same logarithmic axis. -/
structure LogWidth (u : ℕ → ℕ) (t : ℕ → ℝ) (r : ℝ) : Prop where
  positive : ∀ᶠ n in atTop, 0 < u n
  rate : Tendsto (fun n => log (u n) / t n) atTop (𝓝 r)

variable {r c : ℝ}

omit [Fintype Z] in
theorem LogWidth.round (ht : Tendsto t atTop atTop) (hc : 0 < c) :
    LogWidth (rounded (fun n => exp (-(t n * c))) 1) t c := by
  have hz := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (ht.atTop_mul_const hc))
  let a (n) := exp (-(t n * c))
  obtain ⟨hu, he⟩ := rounding (s := a) hz (.of_forall fun _ => exp_pos _) one_pos
  have hp := hu.eventually_gt_atTop 0
  refine ⟨hp, ?_⟩
  have hs := ((he.log one_ne_zero).div_atTop ht).add_const c
  rw [zero_add] at hs
  refine hs.congr' ?_
  filter_upwards [hp, ht.eventually_gt_atTop 0] with n hn hg
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp, add_div, neg_div,
    mul_div_cancel_left₀ _ hg.ne', add_assoc, neg_add_cancel, add_zero]

namespace LogScale

variable (h : LogScale P s t r)

include h

theorem pow (k : ℕ) : LogScale P (fun x => s x ^ k) t (k * r) where
  grows := h.grows
  positive := h.positive.mono fun _ hx => pow_pos hx _
  rate := by simpa only [log_pow, mul_div_assoc, mul_neg] using h.rate.const_mul (k : ℝ)

/-- True at any varying width with the specified log growth. -/
theorem budget (hw : LogWidth u t c) :
    Tendsto (fun x => log ((u x.1 : ℝ) * s x) / t x.1) (inProbability P) (𝓝 (c - r)) := by
  rw [sub_eq_add_neg]
  refine ((hw.rate.comp horizon).add h.rate).congr' ?_
  filter_upwards [h.positive, horizon.eventually hw.positive] with x hx hp
  rw [log_mul (by positivity) hx.ne', add_div]
  rfl

theorem above (hw : LogWidth u t c) (hc : r < c) :
    Tendsto (fun x => (u x.1 : ℝ) * s x) (inProbability P) atTop := by
  have ht := (h.grows.comp horizon).atTop_mul_pos (sub_pos.mpr hc) (h.budget hw)
  refine (tendsto_exp_atTop.comp ht).congr' ?_
  filter_upwards [h.positive, horizon.eventually hw.positive,
    horizon.eventually (h.grows.eventually_gt_atTop 0)] with x hx hp hu
  simp only [comp_apply]
  rw [mul_div_cancel₀ _ hu.ne', exp_log (by positivity)]

theorem below (hw : LogWidth u t c) (hc : c < r) :
    Tendsto (fun x => (u x.1 : ℝ) * s x) (inProbability P) (𝓝 0) := by
  have ht := (h.grows.comp horizon).atTop_mul_pos (neg_pos.mpr (sub_neg.mpr hc)) (h.budget hw).neg
  refine (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).congr' ?_
  filter_upwards [h.positive, horizon.eventually hw.positive,
    horizon.eventually (h.grows.eventually_gt_atTop 0)] with x hx hp hu
  simp only [comp_apply, mul_neg, neg_neg]
  rw [mul_div_cancel₀ _ hu.ne', exp_log (by positivity)]

end LogScale

/-- All the rows at one training horizon and width. -/
def array (D : Θ → ℕ → Source P Z) (n m : ℕ) := family (fun i => D i n) m

/-- This deterministic width lies strictly between consecutive
integer exponents. -/
def intermediate (t : ℕ → ℝ) (k : ℕ) :=
  rounded (fun n => exp (-(t n * (k + (1 : ℝ) / 2)))) 1

/-- Endpoints for a single null and arbitrary distinct response
orders. No relation between the hidden laws of the rows is needed. -/
structure Ordered (D : Θ → ℕ → Source P Z) (b : Θ) (p : ProbDist Z ℝ)
    (s : Θ → ℕ × Ω → ℝ) (t : ℕ → ℝ) (k : Θ → ℕ) : Prop where
  baseline : D b = fixed P (fun _ => p)
  response : ∀ i, i ≠ b → Exposure (D i) p (s i)
  scale : ∀ i, i ≠ b → LogScale P (s i) t (k i)
  distinct : Injective k
  last : ∀ i, i ≠ b → k i < k b

namespace Ordered

variable {D : Θ → ℕ → Source P Z} {p : ProbDist Z ℝ} {a : Θ → ℕ × Ω → ℝ}
  {d : Θ → ℕ} (g : Ordered D b p a t d)

include g

theorem one (i : Θ) (hi : i ≠ b) (N : ℕ → ℕ) :
    Hierarchy.disclosed (array D) b N i ↔
      Tendsto (fun x => (N x.1 : ℝ) * a i x) (inProbability P) atTop := by
  rw [← (g.response i hi).one N, ← g.baseline]
  rfl

theorem zero (i : Θ) (hi : i ≠ b) (N : ℕ → ℕ) :
    Tendsto (fun n => gap (array D) i b n (N n)) atTop (𝓝 0) ↔
      Tendsto (fun x => (N x.1 : ℝ) * a i x) (inProbability P) (𝓝 0) := by
  rw [← (g.response i hi).zero N, ← g.baseline]
  rfl

theorem hierarchy : Hierarchy (array D) b d (intermediate t ∘ d) where
  mono i j n := distance_mono (D i n) (D j n)
  distinct := g.distinct
  last := g.last
  exposed i hi := (g.one i hi _).mpr ((g.scale i hi).above
    (LogWidth.round (c := d i + 1/2) (g.scale i hi).grows (by positivity)) (by linarith))
  hidden i j hij := by
    by_cases hj : j = b
    · simp [hj, gap, tvDist_self]
    apply (g.zero j hj _).mpr
    apply (g.scale j hj).below (LogWidth.round (c := d i + 1/2)
      (g.scale j hj).grows (by positivity))
    have : (d i : ℝ) + 1 ≤ d j := by exact_mod_cast Nat.succ_le_of_lt hij
    linarith

theorem pair (N : ℕ → ℕ) (i j : Θ) (hij : d i < d j) :
    let hi := fun x => (N x.1 : ℝ) * a i x
    (Separates (D i) (D j) N ↔ Tendsto hi (inProbability P) atTop) ∧
    (Tendsto (fun n => tvDist (observations (D i) N n) (observations (D j) N n))
      atTop (𝓝 0) ↔ Tendsto hi (inProbability P) (𝓝 0)) :=
  ⟨(g.hierarchy.pair_iff hij N 1).trans (g.one i (g.hierarchy.earlier_ne hij) N),
    (g.hierarchy.pair_iff hij N 0).trans (g.zero i (g.hierarchy.earlier_ne hij) N)⟩

/-- States that can be recognized with vanishing error. The null
is retained separately as the default answer. -/
def Revealed (P : Measure Ω) [IsProbabilityMeasure P] (b : Θ) (a : Θ → ℕ × Ω → ℝ)
    (N : ℕ → ℕ) (i : Θ) :=
  i ≠ b ∧ Tendsto (fun x => (N x.1 : ℝ) * a i x) (inProbability P) atTop

theorem revealed_iff (i : Θ) (N : ℕ → ℕ) :
    Hierarchy.disclosed (array D) b N i ↔ Revealed P b a N i := by
  by_cases hi : i = b
  · simp [hi, Hierarchy.disclosed, Revealed, gap, tvDist_self]
  exact (g.one i hi _).trans (and_iff_right hi).symm

variable [Fintype Θ] [Nonempty Θ] [DecidableEq Θ] [Nonempty Z]

/-- Exactly which schedules have a purely deterministic limit. The
two extreme cases may differ from state to state. -/
theorem deterministic_iff (N : ℕ → ℕ) :
    Channel.LimitExperiment (fun n => array D n (N n))
      (Channel.ofDet (Hierarchy.partition (array D) b N)) ↔
    ∀ i, i ≠ b → (Tendsto (fun x => (N x.1 : ℝ) * a i x) (inProbability P) atTop ∨
      Tendsto (fun x => (N x.1 : ℝ) * a i x) (inProbability P) (𝓝 0)) := by
  rw [g.hierarchy.limit_iff]
  refine forall_congr' fun i => ?_
  rcases eq_or_ne i b with rfl|hi
  · simp [gap, tvDist_self]
  rw [g.one i hi N, g.zero i hi N, imp_iff_right hi]

def stage (b : Θ) (d : Θ → ℕ) (c : ℝ) (i : Θ) : Option Θ :=
  if i ≠ b ∧ (d i : ℝ) < c then some i else none

/-- Between critical exponents the full experiment, in both
directions of simulation, converges to an explicit label. -/
theorem stage_limit (hw : LogWidth u t c) (hne : ∀ i, i ≠ b → c ≠ d i) :
    Channel.LimitExperiment (fun n => array D n (u n)) (Channel.ofDet (stage b d c)) := by
  have hd (i) (hi : i ≠ b) : Tendsto (fun x => (u x.1 : ℝ) * a i x) (inProbability P) atTop ∨
      Tendsto (fun x => (u x.1 : ℝ) * a i x) (inProbability P) (𝓝 0) :=
    (lt_or_gt_of_ne (hne i hi)).symm.imp ((g.scale i hi).above hw) ((g.scale i hi).below hw)
  have he : stage b d c = Hierarchy.partition (array D) b u := by
    ext1 i
    have hh : Hierarchy.disclosed (array D) b u i ↔ i ≠ b ∧ (d i : ℝ) < c := by
      rw [g.revealed_iff]
      refine and_congr_right fun hi => ?_
      refine ⟨fun ht => ?_, (g.scale i hi).above hw⟩
      exact lt_of_not_ge fun hge => (not_tendsto_atTop_of_tendsto_nhds
        ((g.scale i hi).below hw (hge.lt_of_ne (hne _ hi)))) ht
    simp only [stage, Hierarchy.partition, hh]
  rw [he]
  exact (g.deterministic_iff u).mpr hd

end Ordered

section Readers

variable {R Θ : Type} {Y : R → Type} [∀ i, Fintype (Y i)] {S : Finset R}
  {D : ∀ i, Θ → ℕ → Source P (Y i)} {p : ∀ i, ProbDist (Y i) ℝ}
  {a : R → Θ → ℕ × Ω → ℝ} {d : R → Θ → ℕ} {t : R → ℕ → ℝ} {b : Θ}

theorem Ordered.nested (N : R → ℕ → ℕ)
    (h : ∀ i ∈ S, Ordered (D i) b (p i) (a i) (t i) (d i)) :
    Hierarchy.Nested S (fun i n => array (D i) n (N i n)) b
      (fun i => Ordered.Revealed P b (a i) (N i)) where
  null := fun _ _ e => e.1 rfl
  separation i hi x y := by
    have he := (h i hi).hierarchy.separates_iff (N i) x y
    rw [(h i hi).revealed_iff, (h i hi).revealed_iff] at he
    exact he

end Readers
end Panels
end Rati.SLT.Phase.Panel
