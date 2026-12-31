/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RefiningExperiments
import Rati.Learning.Payoff

/-! # Limit experiments with finitely many states

Two-way simulation with vanishing error gives convergence against
every competing finite experiment. In a refining sequence the limit
dominates every finite observation exactly. It is a least such upper
bound in the Blackwell order.

When the limit has no finite representative, a pointwise limit of
decision values still determines all limiting deficiencies. The
action and observation alphabets need no uniform size bound.
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Filter
open scoped Topology

variable {Θ Y Z : Type*} [Fintype Θ] [Nonempty Θ] [Fintype Y] [Nonempty Y]
  [Fintype Z] [Nonempty Z] {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]

/-- Convergence in Le Cam distance to a finite experiment. -/
structure LimitExperiment (K : ∀ n, Channel Θ (I n) ℝ) (A : Channel Θ Y ℝ) : Prop where
  to_limit : Tendsto (fun n => (K n).deficiency A) atTop (𝓝 0)
  from_limit : Tendsto (fun n => A.deficiency (K n)) atTop (𝓝 0)

variable {K : ∀ n, Channel Θ (I n) ℝ} {L : ∀ n, Channel Θ (J n) ℝ}
  {A : Channel Θ Y ℝ} {B : Channel Θ Z ℝ}

theorem LimitExperiment.constant (A : Channel Θ Y ℝ) :
    LimitExperiment (I := fun _ => Y) (fun _ => A) A := by
  have he := deficiency_zero.mpr (BlackwellDominates.refl A)
  constructor <;> simpa only [he] using
    (tendsto_const_nhds (x := A.deficiency A) (f := atTop (α := ℕ)))

theorem LimitExperiment.compare (ha : LimitExperiment K A) (hb : LimitExperiment L B) :
    Tendsto (fun n => (K n).deficiency (L n)) atTop (𝓝 (A.deficiency B)) := by
  have hl := ((ha.from_limit.add hb.to_limit).const_sub (A.deficiency B))
  have hu := ((ha.to_limit.add hb.from_limit).const_add (A.deficiency B))
  rw [zero_add, sub_zero] at hl
  rw [zero_add, add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => ?_) (fun n => ?_)
  · dsimp
    linarith only [deficiency_triangle A (K n) B, deficiency_triangle (K n) (L n) B]
  dsimp
  linarith only [deficiency_triangle (K n) A (L n), deficiency_triangle A B (L n)]

theorem LimitExperiment.dominates (ha : LimitExperiment K A) (h : Refining K) (m : ℕ) :
    A.BlackwellDominates (K m) := by
  apply deficiency_zero.mp
  apply le_antisymm _ deficiency_nonneg
  refine ge_of_tendsto ha.from_limit ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  exact deficiency_mono (BlackwellDominates.refl A) (h hn)

omit [Nonempty Z] in
theorem LimitExperiment.dominates_iff (ha : LimitExperiment K A) (h : Refining K)
    (B : Channel Θ Z ℝ) :
    B.BlackwellDominates A ↔ ∀ n, B.BlackwellDominates (K n) := by
  refine ⟨fun hb n => hb.trans (ha.dominates h n), fun hb => deficiency_zero.mp ?_⟩
  apply le_antisymm _ deficiency_nonneg
  exact ge_of_tendsto ha.to_limit (Eventually.of_forall fun n =>
    deficiency_mono (hb n) (BlackwellDominates.refl A))

theorem LimitExperiment.unique (ha : LimitExperiment K A) (hb : LimitExperiment K B) :
    A.BlackwellDominates B ∧ B.BlackwellDominates A := by
  have he : Tendsto (fun n => (K n).deficiency (K n)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun _ => (deficiency_zero.mpr (BlackwellDominates.refl _)).symm
  exact ⟨deficiency_zero.mp (tendsto_nhds_unique (ha.compare hb) he),
    deficiency_zero.mp (tendsto_nhds_unique (hb.compare ha) he)⟩

namespace TwoState

theorem RiskLimit.limit_iff {F : ∀ n, Channel Bool (I n) ℝ} {f : ℝ → ℝ}
    (hf : RiskLimit F atTop f) (C : Channel Bool Y ℝ) :
    LimitExperiment F C ↔ EqOn f (risk C 1) (Icc 0 1) := by
  rw [← hf.equivalent_iff (constant_risk_limit C atTop)]
  exact ⟨fun h => ⟨h.to_limit, h.from_limit⟩, fun h => ⟨h.1, h.2⟩⟩

end TwoState

/-! ## A uniform family of finite decision problems -/

open Rati.Math

/-- A list of payoff columns with duplicates removed, with prior
weights already included. This keeps the type of the testing family
fixed while both the input and output experiments can vary. -/
@[ext]
structure Menu (Θ : Type*) [Fintype Θ] where
  choices : Finset (Θ → ℝ)
  nonempty : choices.Nonempty
  bounded : ∃ π : ProbDist Θ ℝ, ∀ a ∈ choices, ∀ x, a x ∈ Icc 0 (π x)

namespace Menu

instance (s : Menu Θ) : Nonempty s.choices := s.nonempty.to_subtype

def utility (s : Menu Θ) (x : Θ) (a : s.choices) := a.val x

def value (K : Channel Θ Y ℝ) (s : Menu Θ) : ℝ := K.optimum s.utility

variable {W : Type*} [Fintype W] [Nonempty W]

open Classical in
def ofBayes (π : ProbDist Θ ℝ) {u : Θ → W → ℝ} (h : UnitPayoff u) : Menu Θ where
  choices := Finset.univ.image fun a x => weighted π u x a
  nonempty := Finset.univ_nonempty.image _
  bounded := by
    refine ⟨π, fun v hv => ?_⟩
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact fun x => ⟨mul_nonneg (π.nonneg x) (h x a).1,
      mul_le_of_le_one_right (π.nonneg x) (h x a).2⟩

omit [Nonempty Θ] [Nonempty Y] in
theorem value_ofBayes (K : Channel Θ Y ℝ) (π : ProbDist Θ ℝ) {u : Θ → W → ℝ}
    (h : UnitPayoff u) : value K (ofBayes π h) = K.bayesValue π u := by
  classical
  let s := ofBayes π h
  let f (a : W) : s.choices := ⟨fun x => weighted π u x a, Finset.mem_image_of_mem _
    (Finset.mem_univ a)⟩
  have hf : Function.Surjective f := by
    rintro ⟨a, ha⟩
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp ha
    exact ⟨b, Subtype.ext hb⟩
  rw [value, bayesValue, optimum_sum, optimum_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact (finMax_comp_surj (fun a : s.choices => ∑ x, K x y * s.utility x a) hf).symm

instance : Nonempty (Menu Θ) :=
  ⟨ofBayes (W := Unit) (u := fun _ _ => 0) ProbDist.uniform (by simp [UnitPayoff])⟩

omit [Nonempty Θ] in
theorem spread_le (s : Menu Θ) : spread s.utility ≤ 1 := by
  obtain ⟨π, hπ⟩ := s.bounded
  refine le_trans (Finset.sum_le_sum (g := π.prob) fun x _ => ?_) π.sum_eq_one.le
  have h₀ : 0 ≤ finMin (s.utility x) :=
    (le_finMin_iff.mpr fun a => (hπ _ a.property x).1)
  exact (sub_le_self _ h₀).trans (finMax_le_iff.mpr fun a => (hπ _ a.property x).2)

omit [Nonempty Θ] [Nonempty Y] in
theorem unit (K : Channel Θ Y ℝ) (s : Menu Θ) : value K s ∈ Icc (0 : ℝ) 1 := by
  classical
  obtain ⟨π, hπ⟩ := s.bounded
  obtain ⟨d, hd⟩ := finMax_exists (K.payoff s.utility)
  rw [value, optimum, hd]
  unfold payoff score ProbDist.expect
  constructor
  · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg ((K x).nonneg y) (hπ _ (d y).property x).1
  refine le_trans (Finset.sum_le_sum (g := π.prob) fun x _ => ?_) π.sum_eq_one.le
  refine (Finset.sum_le_sum (g := fun y => K x y * π x) fun y _ =>
    mul_le_mul_of_nonneg_left (hπ _ (d y).property x).2 ((K x).nonneg y)).trans_eq ?_
  rw [← Finset.sum_mul, ProbDist.sum_eq_one, one_mul]

omit [Nonempty Y] in
theorem worst (K : Channel Θ Y ℝ) (L : Channel Θ Z ℝ) :
    IsGreatest (range fun s : Menu Θ => value L s - value K s) (K.deficiency L) := by
  constructor
  · obtain ⟨π, u, hu, he⟩ := (worst_problem K L).1
    exact ⟨ofBayes π hu, by dsimp only; rw [value_ofBayes, value_ofBayes, he]⟩
  rintro _ ⟨s, rfl⟩
  have h := (best_simulation K L).1.optimum_le s.utility
  exact sub_le_iff_le_add'.mpr (h.trans (add_le_add_right
    (mul_le_of_le_one_right deficiency_nonneg s.spread_le) _))

/-- Each action can be replaced by an action in the second
menu, with a uniform additive allowance per state. -/
def Covered (s t : Menu Θ) (δ : ℝ) :=
  ∀ a : s.choices, ∃ b : t.choices, ∀ x, a.val x ≤ b.val x + δ

omit [Nonempty Θ] [Nonempty Y] in
theorem Covered.value_le {s t : Menu Θ} {δ : ℝ} (h : s.Covered t δ) (K : Channel Θ Y ℝ) :
    value K s ≤ value K t + Fintype.card Θ * δ := by
  classical
  choose f hf using h
  obtain ⟨d, hd⟩ := finMax_exists (K.payoff s.utility)
  rw [value, optimum, hd]
  refine le_trans ?_ (add_le_add_left (le_finMax (K.payoff t.utility) (f ∘ d)) _)
  unfold payoff score ProbDist.expect
  calc
    _ ≤ ∑ x, ∑ y, K x y * (t.utility x (f (d y)) + δ) := by
      exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hf (d y) x) ((K x).nonneg _)
    _ = _ := by simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ProbDist.sum_eq_one]

omit [Nonempty Θ] in
theorem finite_net {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : Set (Menu Θ), E.Finite ∧
      ∀ s, ∃ t ∈ E, Covered s t δ ∧ Covered t s δ := by
  classical
  obtain ⟨B, _, hB, hc⟩ := (isCompact_Icc (a := (0 : Θ → ℝ)) (b := 1)).finite_cover_balls
    (half_pos hδ)
  let q (v : Θ → ℝ) (i : Θ) := max 0 (v i - δ / 2)
  let E := {s : Menu Θ | (s.choices : Set (Θ → ℝ)) ⊆ q '' B}
  have he : E.Finite := by
    apply Set.Finite.of_finite_image (f := fun s : Menu Θ => (s.choices : Set (Θ → ℝ))) _
      (Set.injOn_of_injective fun _ _ h => Menu.ext (Finset.coe_injective h))
    exact (hB.image q).powerset.subset (by rintro _ ⟨s, hs, rfl⟩; exact hs)
  refine ⟨E, he, fun s => ?_⟩
  obtain ⟨π, hπ⟩ := s.bounded
  have hr (a : s.choices) : ∃ v ∈ B, ∀ i,
      q v i ∈ Icc 0 (a.val i) ∧ a.val i ≤ q v i + δ := by
    have hu : a.val ∈ Icc (0 : Θ → ℝ) 1 := ⟨fun i => (hπ _ a.property i).1,
      fun i => (hπ _ a.property i).2.trans (π.le_one i)⟩
    obtain ⟨v, hv, ha⟩ := mem_iUnion₂.mp (hc hu)
    refine ⟨v, hv, fun i => ?_⟩
    have hi := (dist_le_pi_dist a.val v i).trans_lt (Metric.mem_ball.mp ha)
    rw [Real.dist_eq, abs_lt] at hi
    exact ⟨⟨le_max_left _ _, max_le (hu.1 i) (by linarith)⟩,
      by unfold q; linarith [le_max_right (0 : ℝ) (v i - δ / 2)]⟩
  choose f hf ha using hr
  let t : Menu Θ := {
    choices := Finset.univ.image (q ∘ f)
    nonempty := Finset.univ_nonempty.image _
    bounded := by
      refine ⟨π, fun v hv => ?_⟩
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
      exact fun i => ⟨(ha a i).1.1, (ha a i).1.2.trans (hπ _ a.property i).2⟩ }
  refine ⟨t, ?_, fun a => ⟨⟨_, Finset.mem_image_of_mem (q ∘ f) (Finset.mem_univ a)⟩,
    fun i => (ha a i).2⟩, ?_⟩
  · intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨f a, hf a, rfl⟩
  rintro ⟨v, hv⟩
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
  exact ⟨a, fun i => (ha a i).1.2.trans (le_add_of_nonneg_right hδ.le)⟩

end Menu

section Values

variable {ι : Type*} {p : Filter ι} {S T : ι → Type*}
  [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
  {C : ∀ i, Channel Θ (S i) ℝ} {D : ∀ i, Channel Θ (T i) ℝ} {f g : Menu Θ → ℝ}

/-- Pointwise convergence of all finite decision values, with no
finite output alphabet required for the limit. -/
def ValueLimit (C : ∀ i, Channel Θ (S i) ℝ) (p : Filter ι) (f : Menu Θ → ℝ) :=
  ∀ s, Tendsto (fun i => Menu.value (C i) s) p (𝓝 (f s))

variable [p.NeBot]

namespace ValueLimit

omit [Nonempty Θ] in
theorem unit (hf : ValueLimit C p f) (s : Menu Θ) : f s ∈ Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (hf s) (.of_forall fun i => Menu.unit (C i) s)

omit [Nonempty Θ] in
theorem covered {s t : Menu Θ} {δ : ℝ} (hf : ValueLimit C p f) (h : s.Covered t δ) :
    f s ≤ f t + Fintype.card Θ * δ :=
  le_of_tendsto_of_tendsto (hf s) ((hf t).add_const _) (.of_forall fun i => h.value_le (C i))

/-- Uniformity includes menus selected after seeing the index.
In particular the number of actions can grow arbitrarily fast. -/
theorem uniform (hf : ValueLimit C p f) :
    TendstoUniformly (fun i => Menu.value (C i)) f p := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let d := (Fintype.card Θ : ℝ)
  have hd : 0 < d := by unfold d; positivity
  let δ := ε / 4 / d
  have he : d * δ = ε / 4 := mul_div_cancel₀ _ hd.ne'
  obtain ⟨E, hE, hn⟩ := Menu.finite_net (Θ := Θ) (show 0 < δ by unfold δ; positivity)
  have hl : ∀ᶠ i in p, ∀ s ∈ E, dist (Menu.value (C i) s) (f s) < ε / 2 :=
    hE.eventually_all.mpr fun s _ => (hf s).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [hl] with i hi s
  obtain ⟨t, ht, hst, hts⟩ := hn s
  have hb := hi t ht
  rw [Real.dist_eq, abs_lt] at hb ⊢
  have h₁ := hf.covered hst
  have h₂ := hf.covered hts
  have h₃ := hst.value_le (C i)
  have h₄ := hts.value_le (C i)
  dsimp [d] at he
  constructor <;> linarith

omit [Nonempty Θ] in
theorem bounded (hf : ValueLimit C p f) (hg : ValueLimit D p g) :
    BddAbove (range fun s => g s - f s) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact (sub_le_self _ (hf.unit s).1).trans (hg.unit s).2

variable [∀ i, Nonempty (T i)]

/-- The limiting minimum worst-row total variation of a simulator
is exactly the supremum of limiting decision gains. -/
theorem deficiency (hf : ValueLimit C p f) (hg : ValueLimit D p g) :
    Tendsto (fun i => (C i).deficiency (D i)) p (𝓝 (⨆ s, g s - f s)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε / 4 := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp hf.uniform _ hp,
    Metric.tendstoUniformly_iff.mp hg.uniform _ hp] with i hi hj
  have hw := Menu.worst (C i) (D i)
  have he (s : Menu Θ) :
      |g s - f s - (Menu.value (D i) s - Menu.value (C i) s)| < ε / 2 := by
    have h₁ := hi s
    have h₂ := hj s
    rw [Real.dist_eq, abs_lt] at h₁ h₂
    rw [abs_lt]
    constructor <;> linarith
  have ha : (⨆ s, g s - f s) ≤ (C i).deficiency (D i) + ε / 2 := by
    refine ciSup_le fun s => ?_
    have hh : Menu.value (D i) s - Menu.value (C i) s ≤ (C i).deficiency (D i) :=
      hw.2 ⟨s, rfl⟩
    linarith [(abs_lt.mp (he s)).2]
  obtain ⟨s, hs⟩ := hw.1
  change Menu.value (D i) s - Menu.value (C i) s = _ at hs
  have hh := le_ciSup (hf.bounded hg) s
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(abs_lt.mp (he s)).1]

theorem deficiency_zero_iff (hf : ValueLimit C p f) (hg : ValueLimit D p g) :
    Tendsto (fun i => (C i).deficiency (D i)) p (𝓝 0) ↔ g ≤ f := by
  constructor
  · intro h s
    have he := le_ciSup (hf.bounded hg) s
    rw [tendsto_nhds_unique (hf.deficiency hg) h] at he
    exact sub_nonpos.mp he
  intro h
  have he := hf.deficiency hg
  have hh : (⨆ s, g s - f s) = 0 :=
    le_antisymm (ciSup_le fun s => sub_nonpos.mpr (h s))
      (ge_of_tendsto he (.of_forall fun _ => deficiency_nonneg))
  rwa [hh] at he

theorem equivalent_iff [∀ i, Nonempty (S i)] (hf : ValueLimit C p f) (hg : ValueLimit D p g) :
    Tendsto (fun i => (C i).deficiency (D i)) p (𝓝 0) ∧
      Tendsto (fun i => (D i).deficiency (C i)) p (𝓝 0) ↔ f = g := by
  rw [hf.deficiency_zero_iff hg, hg.deficiency_zero_iff hf, and_comm, le_antisymm_iff.symm]

end ValueLimit

end Values

/-- Two-way simulation with a finite target, characterized entirely
by pointwise convergence. -/
theorem LimitExperiment.iff_values :
    LimitExperiment K A ↔ ValueLimit K atTop (Menu.value A) := by
  constructor
  · intro h s
    have hl := h.to_limit.const_sub (Menu.value A s)
    have hu := h.from_limit.const_add (Menu.value A s)
    rw [sub_zero] at hl
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => ?_) (fun n => ?_)
    · have hw : Menu.value A s - Menu.value (K n) s ≤ (K n).deficiency A :=
        (Menu.worst (K n) A).2 ⟨s, rfl⟩
      exact sub_le_comm.mp hw
    exact sub_le_iff_le_add'.mp ((Menu.worst A (K n)).2 ⟨s, rfl⟩)
  intro h
  have hc : ValueLimit (S := fun _ : ℕ => Y) (fun _ => A) atTop (Menu.value A) :=
    fun _ => tendsto_const_nhds
  obtain ⟨ht, hf⟩ := (h.equivalent_iff hc).mpr rfl
  exact ⟨ht, hf⟩

/-! ## Simulating future observations -/

variable {f g : Menu Θ → ℝ}

/-- Cauchy sequences in the two-way simulation distance admit a
limit profile. Conversely, pointwise convergence suffices for the
Cauchy property, without first exhibiting a limiting channel. -/
theorem ValueLimit.cauchy_iff :
    (∃ f, ValueLimit K atTop f) ↔
      ∀ ε > (0 : ℝ), ∃ N, ∀ m ≥ N, ∀ n ≥ N, (K m).Simulates (K n) ε := by
  constructor
  · rintro ⟨f, hf⟩ ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.mp hf.uniform _
      (half_pos hε))
    refine ⟨N, fun m hm n hn => simulates_iff_deficiency.mpr ?_⟩
    obtain ⟨s, hs⟩ := (Menu.worst (K m) (K n)).1
    rw [← hs]
    have h₁ := hN m hm s
    have h₂ := hN n hn s
    rw [Real.dist_eq, abs_lt] at h₁ h₂
    dsimp only
    linarith
  intro h
  have hc (s : Menu Θ) : CauchySeq (fun n => Menu.value (K n) s) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := h _ (half_pos hε)
    have hu (m n) (hm : m ≥ N) (hn : n ≥ N) :
        Menu.value (K n) s - Menu.value (K m) s ≤ ε / 2 :=
      ((Menu.worst (K m) (K n)).2 ⟨s, rfl⟩).trans
        (simulates_iff_deficiency.mp (hN m hm n hn))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu m n hm hn, hu n m hn hm]
  choose f hf using fun s => cauchySeq_tendsto_of_complete (hc s)
  exact ⟨f, hf⟩

omit [Nonempty Θ] [Nonempty Y] [Nonempty Z] in
theorem Menu.value_mono (s : Menu Θ) (h : A.BlackwellDominates B) :
    Menu.value B s ≤ Menu.value A s := by
  have he := (simulates_zero.mpr h).optimum_le s.utility
  rwa [zero_mul, add_zero] at he

omit [Nonempty Θ] [∀ n, Nonempty (I n)] in
theorem Refining.values (h : Refining K) :
    ValueLimit K atTop (fun s => ⨆ n, Menu.value (K n) s) := by
  intro s
  refine tendsto_atTop_ciSup (fun i j hij =>
    Menu.value_mono s (h hij)) ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (Menu.unit _ _).2

omit [∀ n, Nonempty (I n)] in
/-- Exact simultaneous price of approximating *every* stage of a
refining target. No relation between the two horizons. -/
theorem ValueLimit.future (hf : ValueLimit K atTop f) (hg : ValueLimit L atTop g)
    (h : Refining L) :
    Tendsto (fun n => ⨆ m, (K n).deficiency (L m)) atTop (𝓝 (⨆ s, g s - f s)) := by
  have hle (m) (s) : Menu.value (L m) s ≤ g s :=
    ge_of_tendsto (hg s) ((eventually_ge_atTop m).mono fun _ hmn =>
      Menu.value_mono s (h hmn))
  have hb (n) : BddAbove (range fun m => (K n).deficiency (L m)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨m, rfl⟩
    obtain ⟨s, hs⟩ := (Menu.worst (K n) (L m)).1
    dsimp only
    rw [← hs]
    exact (sub_le_self _ (Menu.unit (K n) s).1).trans (Menu.unit (L m) s).2
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb' => ?_⟩
  · filter_upwards [(hf.deficiency hg).eventually_const_lt ha] with n hn
    exact hn.trans_le (le_ciSup (hb n) n)
  let δ := (b - (⨆ s, g s - f s)) / 2
  have hd : 0 < δ := half_pos (sub_pos.mpr hb')
  filter_upwards [Metric.tendstoUniformly_iff.mp hf.uniform δ hd] with n hn
  refine lt_of_le_of_lt (b := (⨆ s, g s - f s) + δ) (ciSup_le fun m => ?_) (by
    unfold δ; linarith)
  obtain ⟨s, hs⟩ := (Menu.worst (K n) (L m)).1
  rw [← hs]
  have he := hn s
  rw [Real.dist_eq, abs_lt] at he
  dsimp only
  linarith [hle m s, le_ciSup (hf.bounded hg) s]

end Rati.Learning.Channel
