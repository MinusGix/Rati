/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Disclosure
import RatiSLT.Phase.Decisions
import RatiSLT.Phase.Robustness

/-!
# A common label disclosed on selection of a posterior basin

When a sampled label is the designated one, the reader gets an exact
observation. Otherwise the output is an erasure. Reliability need not
be constant over time or agree across readers. It is independent of
the hidden state, so the erasure itself carries no information.

The least reliable reader controls the threshold partition, the
asymptotic learnable part, and the worst individual Bayes value. A
single scalar therefore determines both the operational and decision
consequences of a recurrent posterior switch.
-/

noncomputable section
namespace Rati.SLT.Phase.Erasure

open Filter Topology Set Function Rati.Math Rati.Learning Rati.Condensation Rati.Values
open Rati.Condensation.CommonRecovery

variable {Θ Y R : Type} [Fintype Y] [DecidableEq Y] (f : Θ → Y)
  {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)

/-- An instance of the state-dependent disclosure channel with the
same silence probability in every state. -/
def report (f : Θ → Y) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : Channel Θ (Option Y) ℝ :=
  ⟨fun x => Channel.disclosure (fun _ : Y => 1-p)
    (fun _ => ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩) (f x)⟩

@[simp] theorem report_none (x : Θ) : report f hp x .none = 1-p :=
  Channel.disclosure_none (fun _ : Y => 1-p)
    (fun _ => ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩) (f x)

@[simp] theorem report_some (x : Θ) (y : Y) :
    report f hp x (.some y) = if y = f x then p else 0 := by
  change Channel.disclosure (fun _ : Y => 1-p)
    (fun _ => ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩) (f x) (.some y) = _
  rw [Channel.disclosure_some, sub_sub_cancel]

theorem distance (x y : Θ) :
    tvDist (report f hp x) (report f hp y) = if f x = f y then 0 else p := by
  by_cases h : f x = f y
  · have he : report f hp x = report f hp y := by
      simp only [report, h]
    rw [he, tvDist_self, ite_eq_left h]
  have he (z : Y) : |report f hp x (.some z) - report f hp y (.some z)| =
      (if z = f x then p else 0) + (if z = f y then p else 0) := by
    by_cases hx : z = f x
    · simp [hx,h,abs_of_nonneg hp.1]
    by_cases hy : z = f y
    · simp [hy,Ne.symm h,abs_of_nonneg hp.1]
    simp [hx,hy]
  rw [tvDist, Fintype.sum_option, report_none, report_none, sub_self, abs_zero,
    zero_add, ite_eq_right h]
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

variable [Fintype R] [Nonempty R]

/-- Minimum probability of an informative observation. -/
def floorProb (q : R → ℝ) := Finset.univ.inf' Finset.univ_nonempty q

theorem floor_le (q : R → ℝ) (r : R) : floorProb q ≤ q r :=
  Finset.inf'_le _ (Finset.mem_univ r)

theorem attains (q : R → ℝ) : ∃ r, floorProb q = q r := by
  obtain ⟨r, _, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty q
  exact ⟨_,h⟩

theorem le_floor {q : R → ℝ} {t : ℝ} : t ≤ floorProb q ↔ ∀ r, t ≤ q r := by
  refine ⟨fun h r => h.trans (floor_le _ _), fun h => ?_⟩
  obtain ⟨r,hr⟩ := attains q
  exact (h r).trans_eq hr.symm

theorem floor_mem {q : R → ℝ} (h : ∀ r, q r ∈ Icc (0 : ℝ) 1) :
    floorProb q ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨r,hr⟩ := attains q
  rw [hr]
  exact h r

theorem floor_continuous : Continuous (floorProb (R := R)) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty (fun i _ => continuous_apply i)

omit [Fintype Y] [DecidableEq Y] in
private theorem fibers (H : R → Θ → Θ → Prop)
    (he : ∀ r x y, H r x y ↔ f x = f y) :
    components Finset.univ H = fun x => {y | f x = f y} := by
  rw [of_views _ _ (fun _ : R => f) (fun i _ => he i)]
  funext x
  ext y
  exact ⟨constant_on_paths _ _ (fun _ _ => fun _ _ h => h),
    fun h => Relation.ReflTransGen.single ⟨Classical.arbitrary R, Finset.mem_univ _, h⟩⟩

omit [Nonempty R] in
private theorem blind (H : R → Θ → Θ → Prop) {i : R}
    (he : ∀ x y, H i x y) :
    components Finset.univ H = fun _ => univ := by
  funext x
  exact Set.eq_univ_of_forall fun y => Relation.ReflTransGen.single
    ⟨i, Finset.mem_univ _, (view_eq _ _ _ _).mpr (.rel _ _ (he x y))⟩

open scoped Classical in
/-- At fixed tolerance, a single reader with too many erasures
connects every pair of states. Equality counts as recovery. -/
theorem part {q : R → ℝ} (h : ∀ r, q r ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t < 1) :
    partAt Finset.univ (fun r => report f (h r)) t =
      if 1 - t ≤ floorProb q then fun x => {y | f x = f y} else fun _ => univ := by
  split
  next hq =>
    apply fibers
    intro r x y
    rw [overlap, distance]
    by_cases he : f x = f y
    · simp [he, ht]
    rw [ite_eq_right he]
    exact iff_of_false (by linarith [le_floor.mp hq r]) he
  next hq =>
    obtain ⟨r, hr⟩ := attains q
    apply blind _ (i := r)
    intro x y
    rw [overlap, distance]
    split <;> linarith

theorem tendsto_floor {α : Type*} {l : Filter α} {q : α → R → ℝ}
    (h : ∀ r, Tendsto (fun a => q a r) l (𝓝 1)) :
    Tendsto (fun a => floorProb (q a)) l (𝓝 1) := by
  have hh := (floor_continuous.tendsto (fun _ : R => (1:ℝ))).comp
    (tendsto_pi_nhds.mpr h)
  obtain ⟨r,hr⟩ := attains (fun _ : R => (1:ℝ))
  rw [hr] at hh
  exact hh

variable {q : ℕ → R → ℝ} (h : ∀ n r, q n r ∈ Icc (0 : ℝ) 1)

open scoped Classical in
/-- The exact persistent-link partition. A report family can recover
the label at arbitrarily late dates and still have trivial learnable part. -/
theorem learnable :
    learnablePart Finset.univ (fun r n => report f (h n r)) =
      if Tendsto (fun n => floorProb (q n)) atTop (𝓝 1)
        then fun x => {y | f x = f y} else fun _ => univ := by
  split
  next he =>
    apply fibers
    intro r x y
    rw [persistent]
    simp_rw [distance]
    by_cases hf : f x = f y
    · simp only [hf, ite_true, iff_true]
      exact fun ht => zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)
    simp only [hf, ite_false, iff_false, not_not]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le he tendsto_const_nhds
      (fun n => floor_le (q n) r) fun n => (h n r).2
  next he =>
    obtain ⟨r,hr⟩ := not_forall.mp (mt (tendsto_floor (q := q)) he)
    apply blind _ (i := r)
    intro x y
    rw [persistent]
    simp_rw [distance]
    by_cases hf : f x = f y
    · simp only [hf, ite_true]
      exact fun ht => zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)
    simpa only [hf, ite_false] using hr

/-- With a persistent high disclosure rate, each fixed positive
overlap tolerance eventually resolves the full label. -/
theorem permanent {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hc : Tendsto (fun n => floorProb (q n)) atTop (𝓝 1)) :
    learnablePart Finset.univ (fun r n => report f (h n r)) = (fun x => {y | f x = f y}) ∧
    ∀ᶠ n in atTop, partAt Finset.univ (fun r => report f (h n r)) t =
      (fun x => {y | f x = f y}) := by
  classical
  refine ⟨by rw [learnable, ite_eq_left hc], ?_⟩
  filter_upwards [hc.eventually_const_le (show 1 - t < 1 by linarith [ht.1])] with n hn
  rw [part f (h n) ht.2, ite_eq_left hn]

/-- Both finite-resolution partitions recur at every interior
tolerance while the persistent partition has just one cell. -/
theorem switching (hc : CompactTrace (fun n => floorProb (q n)) (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    learnablePart Finset.univ (fun r n => report f (h n r)) = (fun _ => univ) ∧
    (∃ᶠ n in atTop, partAt Finset.univ (fun r => report f (h n r)) t = (fun _ => univ)) ∧
    (∃ᶠ n in atTop, partAt Finset.univ (fun r => report f (h n r)) t =
      (fun x => {y | f x = f y})) := by
  classical
  have he : ¬ Tendsto (fun n => floorProb (q n)) atTop (𝓝 1) :=
    fun ht => zero_ne_one (hc.limit_iff.mp ht 0 (left_mem_Icc.mpr zero_le_one))
  have h₀ := hc.cluster_iff.mpr (left_mem_Icc.mpr zero_le_one)
  have h₁ := hc.cluster_iff.mpr (right_mem_Icc.mpr zero_le_one)
  refine ⟨by rw [learnable, ite_eq_right he], ?_, ?_⟩
  · refine (h₀.frequently (gt_mem_nhds (sub_pos.mpr ht.2))).mono fun n hn => ?_
    rw [part f (h n) ht.2, ite_eq_right (not_le.mpr hn)]
  refine (h₁.frequently (lt_mem_nhds (show 1 - t < 1 by linarith [ht.1]))).mono fun n hn => ?_
  rw [part f (h n) ht.2, ite_eq_left hn.le]

section Values

variable [Fintype Θ] {A : Type} [Fintype A] [Nonempty A] (μ : Law Θ) (u : Θ → A → ℝ)

omit [Fintype A] [Nonempty A] in
private theorem split_payoff (d : Option Y → A) :
    (report f hp).payoff (Channel.weighted μ.p u) d =
      (1-p) * Decision.reward μ (fun _ => ()) u (fun _ => d .none) +
        p * Decision.reward μ f u (fun y => d (.some y)) := by
  simp only [Channel.payoff, Channel.score, Channel.weighted, Decision.reward, ProbDist.expect,
    Fintype.sum_option, report_none, report_some, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_add_distrib, Finset.mul_sum]

/-- The optimal action after silence and the action for each explicit
label can be optimized independently. No payoff bounds are needed. -/
theorem value :
    (report f hp).bayesValue μ.p u =
      (1-p) * Decision.value μ (fun _ => ()) u + p * Decision.value μ f u := by
  classical
  let _ : DecidableEq (Option Y) := fun _ _ => Classical.propDecidable _
  apply le_antisymm
  · apply finMax_le_iff.mpr
    intro d
    rw [split_payoff]
    exact add_le_add (mul_le_mul_of_nonneg_left (Decision.reward_le ..) (sub_nonneg.mpr hp.2))
      (mul_le_mul_of_nonneg_left (Decision.reward_le ..) hp.1)
  obtain ⟨d, hd⟩ := Decision.attained μ f u
  obtain ⟨a, ha⟩ := Decision.attained μ (fun _ => ()) u
  let g : Option Y → A := fun y => Option.elim y (a ()) d
  refine le_trans ?_ (le_finMax ((report f hp).payoff (Channel.weighted μ.p u)) g)
  rw [split_payoff, ← hd, ← ha]
  exact le_rfl

private theorem affine_mono {x y l r : ℝ} (h : x ≤ y) (he : l ≤ r) :
    (1-x) * l + x * r ≤ (1-y) * l + y * r := by
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr he)]

/-- The least reliable reader also has the lowest optimal Bayes value,
for every prior and payoff table simultaneously. -/
theorem worst {s : R → ℝ} (hs : ∀ r, s r ∈ Icc (0 : ℝ) 1) :
    LossFamily.worst Finset.univ Finset.univ_nonempty (fun r => report f (hs r)) μ u =
      (1 - floorProb s) * Decision.value μ (fun _ => ()) u +
        floorProb s * Decision.value μ f u := by
  have he : Decision.value μ (fun _ => ()) u ≤ Decision.value μ f u :=
    Decision.value_mono μ (fun _ _ _ => rfl) u
  have hval := fun r => value f (hs r) μ u
  unfold LossFamily.worst
  apply le_antisymm
  · obtain ⟨r, hr⟩ := attains s
    rw [hr, ← hval]
    exact Finset.inf'_le _ (Finset.mem_univ r)
  apply Finset.le_inf'
  intro i _
  rw [hval]
  exact affine_mono (floor_le _ i) he

/-- Under recurrent erasure the decision value traverses the entire
interval between blind choice and full access to the label. -/
theorem value_trace (hc : CompactTrace (fun n => floorProb (q n)) (Icc (0 : ℝ) 1)) :
    CompactTrace (fun n => LossFamily.worst Finset.univ Finset.univ_nonempty
        (fun r => report f (h n r)) μ u)
      (Icc (Decision.value μ (fun _ => ()) u) (Decision.value μ f u)) := by
  let l := Decision.value μ (fun _ => ()) u
  let r := Decision.value μ f u
  let g (x : ℝ) := (1-x)*l + x*r
  have hm : l ≤ r := Decision.value_mono μ (fun _ _ _ => rfl) u
  have he : Icc l r = g '' Icc 0 1 := by
    ext t
    constructor
    · rintro ⟨ht, ht'⟩
      by_cases he : l = r
      · exact ⟨0, left_mem_Icc.mpr zero_le_one, by
          unfold g
          rw [zero_mul, add_zero, sub_zero, one_mul]
          exact ht.antisymm (ht'.trans_eq he.symm)⟩
      have hpos := sub_pos.mpr (hm.lt_of_ne he)
      refine ⟨(t-l)/(r-l), ⟨div_nonneg (sub_nonneg.mpr ht) hpos.le,
        (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
      unfold g
      field_simp
      ring
    rintro ⟨x,hx,rfl⟩
    have h₀ := affine_mono hx.1 hm
    have h₁ := affine_mono hx.2 hm
    unfold g
    exact ⟨by simpa using h₀, by simpa using h₁⟩
  rw [he]
  refine hc.image fun z _ φ _ ht => ?_
  simp_rw [worst]
  exact (show Continuous g by unfold g; fun_prop).continuousAt.tendsto.comp ht

/-- A nontrivial interval of recurrent optimal payoffs is equivalent
to the absence of one decision that is optimal on every label. -/
theorem recurrent_gain (hc : CompactTrace (fun n => floorProb (q n)) (Icc (0 : ℝ) 1)) :
    let V := fun n => LossFamily.worst Finset.univ Finset.univ_nonempty
      (fun r => report f (h n r)) μ u
    (∃ x y, x < y ∧ MapClusterPt x atTop V ∧ MapClusterPt y atTop V) ↔
      ¬∃ a, ∀ e, Decision.Optimal μ f u e a := by
  intro V
  have ht := value_trace f h μ u hc
  rw [← gain_iff μ u f]
  constructor
  · rintro ⟨x, y, he, hx, hy⟩
    exact ((ht.cluster_iff.mp hx).1.trans_lt he).trans_le (ht.cluster_iff.mp hy).2
  intro he
  exact ⟨_, _, he, ht.cluster_iff.mpr (left_mem_Icc.mpr he.le),
    ht.cluster_iff.mpr (right_mem_Icc.mpr he.le)⟩

end Values

end Rati.SLT.Phase.Erasure
