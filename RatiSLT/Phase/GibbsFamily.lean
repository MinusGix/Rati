/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Competition
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Which mixtures can occur at the boundary of a finite Gibbs family?

A set of candidate phases A carries an arbitrary affine family of
log weights b + T x. Its closure consists exactly of the same family
restricted to maximizers of T y, with arbitrary finite parameter x
and one exposing direction y. In particular every limit can be
reached along a single ray. Linear dependencies, duplicate statistics,
and lower-dimensional data are allowed.

A separate comparison lemma handles moving, possibly unbounded,
log weights with vanishing errors in differences. This is the form
needed to pass from stochastic free energies to Gibbs families.
-/

noncomputable section
namespace Rati.SLT.Phase.Gibbs

open Set Filter Real Topology

variable {I α E : Type*} [Fintype I] {S A : Set I} {l : Filter α}
  {i j : I} {u v : α → I → ℝ}

open scoped Classical in
def weight (A : Set I) (f : I → ℝ) (i : I) := if i ∈ A then exp (f i) else 0

def law (A : Set I) (f : I → ℝ) (i : I) := weight A f i / ∑ j, weight A f j

omit [Fintype I] in
theorem weight_nonneg (A : Set I) (f : I → ℝ) (i : I) : 0 ≤ weight A f i := by
  simp only [weight]
  split <;> positivity

theorem total_pos (ha : A.Nonempty) (f : I → ℝ) : 0 < ∑ j, weight A f j := by
  obtain ⟨k,hk⟩ := ha
  exact Finset.sum_pos' (fun _ _ => weight_nonneg ..)
    ⟨k,Finset.mem_univ _,by simpa only [weight, ite_eq_left hk] using exp_pos (f k)⟩

theorem nonneg (A : Set I) (f : I → ℝ) (i : I) : 0 ≤ law A f i :=
  div_nonneg (weight_nonneg ..) (Finset.sum_nonneg fun _ _ => weight_nonneg ..)

theorem pos (hi : i ∈ A) (f : I → ℝ) : 0 < law A f i := by
  rw [law, weight, ite_eq_left hi]
  exact div_pos (exp_pos _) (total_pos ⟨i, hi⟩ _)

theorem zero (hi : i ∉ A) (f : I → ℝ) : law A f i = 0 := by
  simp only [law, weight, ite_eq_right hi, zero_div]

theorem pos_iff (A : Set I) (f : I → ℝ) (i : I) : 0 < law A f i ↔ i ∈ A :=
  ⟨fun h => by_contra fun hi => h.ne' (zero hi f), fun hi => pos hi f⟩

theorem total (ha : A.Nonempty) (f : I → ℝ) : ∑ i, law A f i = 1 := by
  unfold law
  rw [← Finset.sum_div, div_self (total_pos ha f).ne']

theorem le_one (ha : A.Nonempty) (f : I → ℝ) (i : I) : law A f i ≤ 1 :=
  (Finset.single_le_sum (f := law A f) (fun _ _ => nonneg ..) (Finset.mem_univ i)).trans_eq
    (total ha f)

theorem odds (hi : i ∈ A) (hj : j ∈ A) (f : I → ℝ) :
    law A f i / law A f j = exp (f i - f j) := by
  rw [law, law, div_div_div_cancel_right₀ (total_pos ⟨i, hi⟩ f).ne',
    weight, weight, ite_eq_left hi, ite_eq_left hj, exp_sub]

theorem odds_mul (hi : i ∈ A) (hj : j ∈ A) (f : I → ℝ) :
    exp (f i - f j) * law A f j = law A f i :=
  (div_eq_iff (pos hj _).ne').mp (odds hi hj f) |>.symm

theorem log_odds (hi : i ∈ A) (hj : j ∈ A) (f : I → ℝ) :
    log (law A f i / law A f j) = f i - f j := by rw [odds hi hj, log_exp]

theorem posterior_eq [Nonempty I] (f : I → ℝ) :
    (posterior f).prob = law univ (-f) := by
  ext
  simp only [posterior_apply, law, weight, mem_univ, ite_true, Pi.neg_apply]

theorem continuous (ha : A.Nonempty) : Continuous (law A) := by
  have h (i : I) : Continuous (fun f => weight A f i) := by
    by_cases hi : i ∈ A
    · simp only [weight, ite_eq_left hi]
      exact (continuous_apply i).rexp
    simp only [weight, ite_eq_right hi]
    exact continuous_const
  exact continuous_pi fun i => (h i).div
    (continuous_finsetSum Finset.univ fun j _ => h j) (fun f => (total_pos ha f).ne')

theorem vanishes (hi : i ∈ A) (hj : j ∈ A)
    (h : Tendsto (fun x => u x j - u x i) l atTop) :
    Tendsto (fun x => law A (u x) i) l (𝓝 0) := by
  have ht := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
  refine squeeze_zero (fun _ => nonneg ..) (fun x => ?_) ht
  simp only [Function.comp_def, neg_sub]
  rw [← odds hi hj]
  exact le_div_self (nonneg ..) (pos hj _) (le_one ⟨j,hj⟩ _ _)

private theorem cross (hi : i ∈ S) (hj : j ∈ S) (hs : S ⊆ A)
    (h : Tendsto (fun x => (u x i - u x j) - (v x i - v x j)) l (𝓝 0)) :
    Tendsto (fun x => law A (u x) i * law S (v x) j - law A (u x) j * law S (v x) i)
      l (𝓝 0) := by
  have ht := (h.rexp.sub_const 1).abs
  simp only [exp_zero, sub_self, abs_zero] at ht
  refine squeeze_zero_norm (fun x => ?_) ht
  have he : exp ((u x i - u x j) - (v x i - v x j)) *
      (law A (u x) j * law S (v x) i) = law A (u x) i * law S (v x) j := by
    rw [exp_sub, ← odds (hs hi) (hs hj), ← odds hi hj]
    have ha := pos (hs hj) (u x)
    have hb := pos hi (v x)
    have hc := pos hj (v x)
    field_simp
  rw [← he, ← sub_one_mul, norm_eq_abs, abs_mul, abs_of_nonneg
    (mul_nonneg (nonneg ..) (nonneg ..))]
  exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_right
    (nonneg ..) (le_one ⟨i,hi⟩ _ _)).trans (le_one ⟨i,hs hi⟩ _ _))

/-- On surviving alternatives, matching log odds to additive o(1)
suffices even when the limiting mixture itself moves toward the
boundary. No uniform positive lower bound on a survivor is assumed. -/
theorem tracks (hs : S.Nonempty) (hsa : S ⊆ A)
    (hout : ∀ i ∉ S, Tendsto (fun x => law A (u x) i) l (𝓝 0))
    (hin : ∀ i ∈ S, ∀ j ∈ S, Tendsto (fun x => (u x i - u x j) -
      (v x i - v x j)) l (𝓝 0)) :
    Tendsto (fun x => law A (u x) - law S (v x)) l (𝓝 0) := by
  have ha := hs.mono hsa
  refine tendsto_pi_nhds.mpr fun i => ?_
  by_cases hi : i ∈ S
  swap
  · simpa only [Pi.sub_apply, Pi.zero_apply, zero hi, sub_zero] using hout i hi
  have hc (j : I) : Tendsto (fun x => law A (u x) i * law S (v x) j -
      law A (u x) j * law S (v x) i) l (𝓝 0) := by
    by_cases hj : j ∈ S
    · exact cross hi hj hsa (hin i hi j hj)
    simp only [zero hj, mul_zero, zero_sub]
    refine squeeze_zero_norm (fun x => ?_) (hout j hj)
    rw [norm_neg, norm_eq_abs, abs_of_nonneg (mul_nonneg (nonneg ..) (nonneg ..))]
    exact mul_le_of_le_one_right (nonneg ..) (le_one hs _ _)
  simpa only [Finset.sum_const_zero, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, total ha, total hs, mul_one, one_mul, Pi.sub_apply, Pi.zero_apply]
    using tendsto_finsetSum Finset.univ (fun j _ => hc j)

/-- Large free energy gaps eliminate the complement of S. On S
only the score differences have to converge. The scores use the
positive sign convention for log weights. -/
theorem posterior_tracks [Nonempty I] (hs : S.Nonempty)
    (hout : ∀ i ∉ S, ∃ j, Tendsto (fun x => u x i - u x j) l atTop)
    (hin : ∀ i ∈ S, ∀ j ∈ S, Tendsto (fun x => (u x i + v x i) -
      (u x j + v x j)) l (𝓝 0)) :
    Tendsto (fun x => (posterior (u x)).prob - law S (v x)) l (𝓝 0) := by
  simp only [posterior_eq]
  refine tracks (u := fun x => -u x) hs (subset_univ S) ?_ ?_
  · intro i hi
    obtain ⟨j,hj⟩ := hout i hi
    refine vanishes (j := j) (mem_univ _) (mem_univ _) ?_
    simpa only [Pi.neg_apply, neg_sub_neg] using hj
  intro i hi j hj
  exact (hin j hj i hi).congr fun x => by simp only [Pi.neg_apply]; ring

/-- The labels on the face exposed by a linear score. This includes
all copies of a duplicated maximizing statistic. -/
def face (A : Set I) (f : I → ℝ) := {i ∈ A | ∀ j ∈ A, f j ≤ f i}

omit [Fintype I] in
theorem face_nonempty [Finite I] (ha : A.Nonempty) (f : I → ℝ) : (face A f).Nonempty := by
  obtain ⟨i,hi,h⟩ := (Set.toFinite A).toFinset.exists_max_image f
    ((Set.toFinite A).toFinset_nonempty.mpr ha)
  simp only [Set.Finite.mem_toFinset] at hi h
  exact ⟨i,hi,h⟩

omit [Fintype I] in
theorem face_eq {f : I → ℝ} (hi : i ∈ face A f) (hj : j ∈ face A f) : f i = f j :=
  (hj.2 i hi.1).antisymm (hi.2 j hj.1)

omit [Fintype I] in
theorem face_of_ties {f : I → ℝ} (hi : i ∈ S) (hs : S ⊆ A)
    (he : ∀ j ∈ S, f j = f i) (hl : ∀ j ∈ A, j ∉ S → f j < f i) :
    face A f = S := by
  ext j
  refine ⟨fun hj => by_contra fun hn => (hl j hj.1 hn).not_ge (hj.2 i (hs hi)),
    fun hj => ⟨hs hj, fun k hk => ?_⟩⟩
  rw [he j hj]
  by_cases hu : k ∈ S
  · exact (he k hu).le
  exact (hl k hk hu).le

/-- Increasing a score along a ray exposes a face. The remaining
relative weights are unchanged. -/
theorem expose (ha : A.Nonempty) (f g : I → ℝ) :
    Tendsto (fun n : ℕ => law A (f + (n:ℝ) • g)) atTop (𝓝 (law (face A g) f)) := by
  have ht : Tendsto (fun n : ℕ => law A (f + (n:ℝ) • g) - law (face A g) f)
      atTop (𝓝 0) := by
    refine tracks (u := fun n : ℕ => f + (n:ℝ) • g) (v := fun _ => f)
      (face_nonempty ha _) (fun _ hi => hi.1) ?_ ?_
    · intro i hi
      by_cases h : i ∈ A
      swap
      · simpa only [zero h] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
      obtain ⟨j,hj,he⟩ := not_forall₂.mp (fun he => hi ⟨h, he⟩)
      refine vanishes h hj ?_
      have hm := tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr (lt_of_not_ge he))
      have hh := hm.atTop_add (tendsto_const_nhds (x := f j - f i))
      exact hh.congr fun n => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    intro i hi j hj
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, face_eq hi hj,
      add_sub_add_right_eq_sub, sub_self] using
        (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
  simpa only [sub_add_cancel,zero_add] using ht.add_const (law (face A g) f)

variable [AddCommGroup E] [Module ℝ E] {J : Type*} [Finite J]

omit [Fintype I] in
/-- Lift converging contrasts on the support to a convergent score
vector on all labels. Only the image needs finite dimension. -/
private theorem lift (D : E →ₗ[ℝ] (J → ℝ)) (T : E →ₗ[ℝ] (I → ℝ))
    {x : ℕ → E} {y : J → ℝ} (h : Tendsto (fun n => D (x n)) atTop (𝓝 y)) :
    ∃ (z : E) (r : ℕ → E), D z = y ∧ (∀ n, D (r n) = D (x n)) ∧
      Tendsto (fun n => T (r n)) atTop (𝓝 (T z)) := by
  let := Fintype.ofFinite J
  have hy : y ∈ D.range := D.range.isClosed_of_finiteDimensional.mem_of_tendsto h
    (Eventually.of_forall fun n => ⟨x n,rfl⟩)
  obtain ⟨g,hg⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  have he (t : D.range) : D (g t) = t.val :=
    congrArg Subtype.val (LinearMap.congr_fun hg t)
  have ht : Tendsto (fun n => D.rangeRestrict (x n)) atTop (𝓝 (⟨y,hy⟩ : D.range)) :=
    tendsto_subtype_rng.mpr h
  exact ⟨g ⟨y,hy⟩,fun n => g (D.rangeRestrict (x n)),he _,fun n => he _,
    ((T.comp g).continuous_of_finiteDimensional.tendsto _).comp ht⟩

private theorem simplex_limit (ha : A.Nonempty) {x : ℕ → I → ℝ} {p : I → ℝ}
    (hp : Tendsto (fun n => law A (x n)) atTop (𝓝 p)) :
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ {i | 0 < p i} ⊆ A := by
  have ht := tendsto_pi_nhds.mp hp
  refine ⟨fun i => ge_of_tendsto (ht i) (Eventually.of_forall fun _ => nonneg ..), ?_, ?_⟩
  · apply tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun i _ => ht i)
    simp only [total ha]
    exact tendsto_const_nhds
  intro i hi
  obtain ⟨n,hn⟩ := ((ht i).eventually_const_lt (show 0 < p i from hi)).exists
  exact (pos_iff ..).mp hn

private theorem recover (ha : A.Nonempty) (b : I → ℝ) (T : E →ₗ[ℝ] (I → ℝ))
    {x : ℕ → E} {p : I → ℝ}
    (hp : Tendsto (fun n => law A (b + T (x n))) atTop (𝓝 p)) :
    ∃ y z : E, p = law (face A (T y)) (b + T z) := by
  classical
  let S := {j | 0 < p j}
  obtain ⟨h₀,h₁,hs⟩ := simplex_limit ha hp
  have hne : S.Nonempty := by
    by_contra hn
    have hz : ∑ j, p j = 0 := Finset.sum_eq_zero fun j _ =>
      le_antisymm (le_of_not_gt fun hj => hn ⟨j,hj⟩) (h₀ j)
    exact one_ne_zero (h₁.symm.trans hz)
  obtain ⟨i,hi⟩ := hne
  have hi' : 0 < p i := hi
  let D : E →ₗ[ℝ] (S → ℝ) :=
    LinearMap.pi fun j => (LinearMap.comp
      ((LinearMap.proj j.val : (I → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj i) T)
  let f n := b + T (x n)
  let d (j : S) := log (p j / p i) - (b j - b i)
  have hh := tendsto_pi_nhds.mp hp
  have hd : Tendsto (fun n => D (x n)) atTop (𝓝 d) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    have hj : 0 < p j := j.property
    have ht := (((hh j).div (hh i) hi'.ne').log (div_pos hj hi').ne').sub_const (b j - b i)
    refine ht.congr fun n => ?_
    rw [Pi.div_apply, log_odds (hs j.property) (hs hi)]
    change (b j + T (x n) j - (b i + T (x n) i)) - (b j - b i) =
      T (x n) j - T (x n) i
    ring
  obtain ⟨z,r,hz,hr,ht⟩ := lift D T hd
  have he (j : I) (hj : j ∈ S) : Tendsto (fun n => f n j - f n i) atTop
      (𝓝 ((b + T z) j - (b + T z) i)) := by
    rw [← hz] at hd
    have hu := (tendsto_pi_nhds.mp hd (⟨j,hj⟩ : S)).const_add (b j - b i)
    simpa only [f, D, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.proj_apply, Pi.add_apply, sub_add_sub_comm] using hu
  have htr : Tendsto (fun n => law A (f n) - law S (b + T z)) atTop (𝓝 0) := by
    refine tracks (v := fun _ => b + T z) ⟨i,hi⟩ hs ?_ ?_
    · intro j hj
      have hj' := (h₀ j).antisymm (le_of_not_gt hj)
      exact hj' ▸ hh j
    intro j hj k hk
    have hv := ((he j hj).sub (he k hk)).sub_const ((b + T z) j - (b + T z) k)
    simpa only [sub_sub_sub_cancel_right, sub_self] using hv
  have heq : p = law S (b + T z) :=
    sub_eq_zero.mp (tendsto_nhds_unique (hp.sub_const _) htr)
  have hv (j : I) : ∀ᶠ n in atTop, j ∈ A → j ∉ S →
      T (x n - r n) j < T (x n - r n) i := by
    by_cases h : j ∈ A ∧ j ∉ S
    swap
    · exact Eventually.of_forall fun _ hj h' => (h ⟨hj,h'⟩).elim
    have hj' : p j = 0 := le_antisymm (le_of_not_gt h.2) (h₀ j)
    have hl := (hh j).div (hh i) hi'.ne'
    rw [hj',zero_div] at hl
    have hu := (((tendsto_pi_nhds.mp ht j).sub (tendsto_pi_nhds.mp ht i)).const_add
      (b j - b i)).rexp
    filter_upwards [hl.eventually_lt hu (exp_pos _)] with n hn _ _
    simp only [Pi.div_apply] at hn
    rw [odds h.1 (hs hi), exp_lt_exp] at hn
    simp only [Pi.add_apply] at hn
    rw [map_sub, Pi.sub_apply, Pi.sub_apply]
    linarith
  obtain ⟨n,hn⟩ := (eventually_all.mpr hv).exists
  refine ⟨x n - r n,z,?_⟩
  have hface : face A (T (x n - r n)) = S := by
    refine face_of_ties hi hs (fun j hj => ?_) hn
    have hu : T (r n) j - T (r n) i = T (x n) j - T (x n) i :=
      congrFun (hr n) (⟨j,hj⟩ : S)
    rw [map_sub, Pi.sub_apply, Pi.sub_apply]
    linarith
  rwa [hface]

/-- Exact closure of an affine Gibbs family on finitely many labels.
The parameter space may have arbitrary dimension. One direction
specifies which labels survive. A second finite parameter gives all
their relative weights. -/
theorem closure_iff (ha : A.Nonempty) (b : I → ℝ) (T : E →ₗ[ℝ] (I → ℝ)) (p : I → ℝ) :
    p ∈ closure (range fun z => law A (b + T z)) ↔
      ∃ y z : E, p = law (face A (T y)) (b + T z) := by
  constructor
  · intro h
    obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp h
    choose x hx using hv
    exact recover ha b T (x := x) (ht.congr fun n => (hx n).symm)
  rintro ⟨y,z,rfl⟩
  refine mem_closure_iff_seq_limit.mpr ⟨_,fun n => ?_,expose ha (b + T z) (T y)⟩
  exact ⟨z + (n : ℝ) • y,by simp only [map_add,map_smul,add_assoc]⟩

/-! ## When all mixtures can occur -/

def simplex (A : Set I) :=
  {p : I → ℝ | (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ {i | 0 < p i} ⊆ A}

/-- Every list of log odds on A is attainable. -/
def Spans (A : Set I) (T : E →ₗ[ℝ] (I → ℝ)) :=
  ∀ v : I → ℝ, ∃ z : E, ∃ c : ℝ, ∀ i ∈ A, T z i = v i + c

theorem law_mem (ha : A.Nonempty) (v : I → ℝ) : law A v ∈ simplex A :=
  ⟨nonneg _ _, total ha _, fun _ hi => (pos_iff ..).mp hi⟩

/-- Arbitrary shifts of the base weights leave the criterion unchanged.
The two interpolations expose the support and fit the log probabilities. -/
theorem Spans.closure {T : E →ₗ[ℝ] (I → ℝ)} (h : Spans A T) (ha : A.Nonempty) (b : I → ℝ) :
    closure (range fun z => law A (b + T z)) = simplex A := by
  classical
  ext p
  rw [closure_iff ha]
  constructor
  · rintro ⟨y,z,rfl⟩
    obtain ⟨h₀,h₁,hh⟩ := law_mem (face_nonempty ha (T y)) (b + T z)
    exact ⟨h₀,h₁,fun j hj => (hh hj).1⟩
  rintro ⟨h₀,h₁,hs⟩
  let S := {i | 0 < p i}
  have hne : S.Nonempty := by
    by_contra hn
    have hz : (∑ j, p j) ≤ 0 := Finset.sum_nonpos fun j _ => le_of_not_gt fun hj => hn ⟨j,hj⟩
    rw [h₁] at hz
    exact one_pos.not_ge hz
  obtain ⟨i,hi⟩ := hne
  obtain ⟨y,d,hy⟩ := h (fun j => if j ∈ S then 1 else 0)
  obtain ⟨z,c,hz⟩ := h (fun j => log (p j) - b j)
  have hf : face A (T y) = S := by
    refine face_of_ties hi hs (fun j hj => ?_) (fun j hj hn => ?_)
    · rw [hy j (hs hj), hy i (hs hi), ite_eq_left hj, ite_eq_left hi]
    rw [hy j hj, hy i (hs hi), ite_eq_right hn, ite_eq_left hi]
    exact add_lt_add_left zero_lt_one _
  have hw (j) : weight S (b + T z) j = p j * exp c := by
    by_cases hj : j ∈ S
    · rw [weight, ite_eq_left hj, Pi.add_apply, hz j (hs hj),
        ← add_assoc, add_sub_cancel, exp_add, exp_log (show 0 < p j from hj)]
    have he := le_antisymm (le_of_not_gt (show ¬0 < p j from hj)) (h₀ j)
    rw [weight, ite_eq_right hj, he, zero_mul]
  refine ⟨y,z,?_⟩
  rw [hf]
  ext j
  simp only [law, hw, ← Finset.sum_mul, h₁, one_mul, mul_div_cancel_right₀ _ (exp_ne_zero _)]

/-- A Gibbs family fills the whole simplex exactly when the score map
can interpolate every list of log odds, even for abstract parameter spaces. -/
theorem closure_simplex_iff (ha : A.Nonempty) (b : I → ℝ) (T : E →ₗ[ℝ] (I → ℝ)) :
    closure (range fun z => law A (b + T z)) = simplex A ↔ Spans A T := by
  refine ⟨?_, fun h => h.closure ha b⟩
  intro hc v
  have hh := law_mem ha (b + v)
  rw [← hc, closure_iff ha] at hh
  obtain ⟨y,z,hz⟩ := hh
  have hf (k) (hk : k ∈ A) : k ∈ face A (T y) := by
    rw [← pos_iff _ (b + T z), ← hz]
    exact pos hk _
  obtain ⟨i,hi⟩ := ha
  refine ⟨z,T z i - v i,fun j hj => ?_⟩
  have he := log_odds hj hi (b + v)
  rw [hz,log_odds (hf j hj) (hf i hi)] at he
  simp only [Pi.add_apply] at he
  linarith

/-! ## Invariant observables -/

/-- A finite report or utility averaged over a mixture. -/
def mean (p g : I → ℝ) := ∑ i, p i * g i

theorem mean_continuous (g : I → ℝ) : Continuous fun p => mean p g := by
  unfold mean
  fun_prop

theorem mean_eq_iff (ha : A.Nonempty) (b g : I → ℝ) (L : ℝ) :
    mean (law A b) g = L ↔
      ∑ i ∈ (Set.toFinite A).toFinset, exp (b i) * (g i - L) = 0 := by
  classical
  have he : ∑ i, law A b i * (g i - L) =
      (∑ i ∈ (Set.toFinite A).toFinset, exp (b i) * (g i - L)) / ∑ i, weight A b i := by
    rw [show (Set.toFinite A).toFinset = Finset.univ.filter (· ∈ A) by ext; simp]
    simp only [law,weight,Finset.sum_filter,ite_mul,zero_mul,div_mul_eq_mul_div,Finset.sum_div]
  rw [show mean (law A b) g = L ↔ ∑ i, law A b i * (g i - L) = 0 by
    simp only [mean,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,total ha,
      one_mul,sub_eq_zero],he,div_eq_zero_iff,or_iff_left (total_pos ha _).ne']

omit [Fintype I] in
/-- One direction separates every pair of distinct score functionals. -/
theorem separating [Finite I] (T : E →ₗ[ℝ] (I → ℝ)) :
    ∃ y : E, ∀ i j, T y i = T y j ↔ ∀ z, T z i = T z j := by
  let R := {p : I × I | ∃ z, T z p.1 ≠ T z p.2}
  let d (p : R) : Module.Dual ℝ E :=
    LinearMap.comp ((LinearMap.proj p.val.1 : (I → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj p.val.2) T
  have h (p : R) : ∃ z, d p z ≠ 0 := by
    obtain ⟨z,hz⟩ := p.property
    exact ⟨z,sub_ne_zero.mpr hz⟩
  obtain ⟨y,hy⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists d h
  refine ⟨y, fun i j => ⟨fun he z => ?_,fun hf => hf y⟩⟩
  exact by_contra fun hn => hy ⟨(i,j),z,hn⟩ (sub_eq_zero.mpr he)

open scoped Classical in
omit [Fintype I] in
/-- A finite exponential polynomial vanishing on an unbounded
sequence has zero coefficient at every exponent. -/
theorem exp_coefficients (s : Finset I) (a u : I → ℝ) {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (he : ∀ n, ∑ i ∈ s, exp (t n * a i) * u i = 0) :
    ∀ j ∈ s, ∑ i ∈ s with a i = a j, u i = 0 := by
  classical
  let B (r : ℝ) := ∑ i ∈ s with a i = r, u i
  let F := (s.image a).filter (fun r => B r ≠ 0)
  intro j hj
  by_contra hn
  have hj' : a j ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hj,hn⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image F id ⟨a j,hj'⟩
  have hz (n : ℕ) : ∑ r ∈ F, exp (t n * (r - m)) * B r = 0 := by
    unfold F
    rw [Finset.sum_filter_of_ne]
    swap
    · exact fun r _ hu h => hu (mul_eq_zero_of_right _ h)
    have h : ∑ r ∈ s.image a, exp (t n * r) * B r = 0 := by
      rw [← he n, ← Finset.sum_fiberwise_of_maps_to
        (g := a) (t := s.image a) (fun _ h => Finset.mem_image_of_mem _ h)
        (fun i => exp (t n * a i) * u i)]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold B
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    simp_rw [mul_sub,exp_sub,div_mul_eq_mul_div]
    rw [← Finset.sum_div,h,zero_div]
  have hl (r : ℝ) (hr : r ∈ F) :
      Tendsto (fun n => exp (t n * (r-m)) * B r) atTop (𝓝 (if r = m then B m else 0)) := by
    by_cases h : r = m
    · simp [h]
    have hu := (tendsto_exp_atBot.comp (ht.atTop_mul_const_of_neg
      (sub_neg.mpr (lt_of_le_of_ne (hmax r hr) h)))).mul_const (B r)
    simpa only [Function.comp_def,id_eq,zero_mul,ite_eq_right h] using hu
  have hv := tendsto_finsetSum F hl
  simp only [hz,Finset.sum_ite_eq',ite_eq_left hm] at hv
  exact (Finset.mem_filter.mp hm).2 (tendsto_nhds_unique hv tendsto_const_nhds)

/-- The labels in A having the same score functional as i. -/
def fiber (A : Set I) (T : E →ₗ[ℝ] (I → ℝ)) (i : I) :=
  {j ∈ A | ∀ z, T z j = T z i}

omit [Fintype I] in
theorem mem_fiber (hi : i ∈ A) (T : E →ₗ[ℝ] (I → ℝ)) : i ∈ fiber A T i :=
  ⟨hi,fun _ => rfl⟩

open scoped Classical in
omit [Fintype I] in
private theorem fiber_eq [Finite I] (A : Set I) (T : E →ₗ[ℝ] (I → ℝ)) (i : I)
    {y : E} (hy : ∀ i j, T y i = T y j ↔ ∀ z, T z i = T z j) :
    (Set.toFinite (fiber A T i)).toFinset =
      (Set.toFinite A).toFinset.filter (fun j => T y j = T y i) := by
  ext
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, fiber, mem_ofPred_eq, hy]

/-- Constancy even on an unbounded sequence along each ray forces
identical conditional means on *all* fibers. An interior statistic
which is never a strict winner still matters. -/
theorem rigidity (b g : I → ℝ) (T : E →ₗ[ℝ] (I → ℝ)) (L : ℝ)
    (h : ∀ y : E, ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      ∀ n, mean (law A (b + T (t n • y))) g = L) :
    ∀ i ∈ A, mean (law (fiber A T i) b) g = L := by
  classical
  intro i hi
  obtain ⟨y,hy⟩ := separating T
  obtain ⟨t,ht,he⟩ := h y
  rw [mean_eq_iff ⟨i,mem_fiber hi T⟩,fiber_eq _ _ _ hy]
  refine exp_coefficients _ _ _ ht ?_ i (by simpa using hi)
  intro n
  have hh := (mean_eq_iff ⟨i,hi⟩ _ _ _).mp (he n)
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,Pi.add_apply,exp_add] at hh
  rw [← hh]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Matching conditional means are also sufficient for stability,
uniformly over the entire family. -/
theorem invariant (b g : I → ℝ) (T : E →ₗ[ℝ] (I → ℝ)) (L : ℝ) (ha : A.Nonempty)
    (h : ∀ i ∈ A, mean (law (fiber A T i) b) g = L) (z : E) :
    mean (law A (b + T z)) g = L := by
  classical
  obtain ⟨y,hy⟩ := separating T
  let s := (Set.toFinite A).toFinset
  rw [mean_eq_iff ha,← Finset.sum_fiberwise_of_maps_to (g := T y) (t := s.image (T y))
    (fun _ hi => Finset.mem_image_of_mem _ hi)]
  refine Finset.sum_eq_zero fun a hu => ?_
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  have hi' : i ∈ A := (Set.Finite.mem_toFinset _).mp hi
  have he := (mean_eq_iff ⟨i,mem_fiber hi' T⟩ _ _ _).mp (h i hi')
  rw [fiber_eq _ _ _ hy] at he
  have hd := congrArg (· * exp (T z i)) he
  rw [zero_mul,Finset.sum_mul] at hd
  refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) hd
  rw [Pi.add_apply,exp_add,(hy j i).mp (Finset.mem_filter.mp hj).2 z]
  ring

end Rati.SLT.Phase.Gibbs
