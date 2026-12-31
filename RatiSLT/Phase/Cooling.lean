/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.ClusterPaths
import RatiSLT.Phase.Selection

/-!
# Compactifying finite competition under arbitrary deterministic drift

Add noise s Z to arbitrary log weights v and allow an o(1) perturbation
of every resulting score. A probability vector and conditional weights suffice to
describe every subsequential limit, even with ties and singular noise.

* For finite limiting s the ordinary Gibbs weights are tilted by the noise.
* For diverging s the Gibbs weights at scale 1/s determine exposed labels.
  Every possible tie between exposed labels has to be exact in the noise.
  The additional vector consists of Gibbs weights at the original scale,
  conditional on the blocks of indistinguishable tied labels.

The conclusions include a converse construction. No separated-scale
expansion of the deterministic weights is needed.
-/

noncomputable section
namespace Rati.SLT.Phase.Cooling

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Gibbs

variable {I α : Type*} {R : Setoid I} {p q z : I → ℝ}

/-- An equivalence relation specifies which noise coordinates are identical. -/
def Respects (R : Setoid I) (z : I → ℝ) := ∀ i j, R i j → z i = z j

/-- Ties at the coarse scale that cannot be broken by the noise.
Zero-weight labels are singletons so that their unresolved relative
weights never enter the data. -/
def block (R : Setoid I) (p : I → ℝ) (i : I) := {j | R i j ∧ p j = p i ∧ (0 < p i ∨ j = i)}

theorem self_mem (R : Setoid I) (p : I → ℝ) (i : I) : i ∈ block R p i :=
  ⟨R.refl' _,rfl,Or.inr rfl⟩

theorem block_eq {i j : I} (h : j ∈ block R p i) : block R p j = block R p i := by
  rcases h.2.2 with hp | rfl
  · ext k
    simp only [block,mem_ofPred_eq,h.2.1,hp,true_or,and_true]
    exact and_congr ⟨R.trans' h.1,R.trans' (R.symm' h.1)⟩ Iff.rfl
  rfl

/-- Combine a base distribution and a random log likelihood. -/
def weighted (p z : I → ℝ) (i : I) := p i * exp (z i)

def leaders (p z : I → ℝ) := face univ (weighted p z)

/-- Weak nondegeneracy at p. Positive ties come only from identical
coordinates of the noise with identical base weights. -/
def Regular (R : Setoid I) (p z : I → ℝ) : Prop :=
  Respects R z ∧ ∀ i j, 0 < p i → 0 < p j →
    weighted p z j = weighted p z i → R i j ∧ p j = p i

variable [Fintype I]

def update (p z : I → ℝ) (i : I) := weighted p z i / ∑ j, weighted p z j

def conditional (R : Setoid I) (p v : I → ℝ) (i : I) :=
  Gibbs.law (block R p i) v i

/-- One probability vector on each block, concatenated. -/
def Conditional (R : Setoid I) (p q : I → ℝ) : Prop :=
  ∀ i, (block R p i).indicator q ∈ simplex (block R p i)

theorem conditional_eq (R : Setoid I) (p v : I → ℝ) (i : I) :
    (block R p i).indicator (conditional R p v) = Gibbs.law (block R p i) v := by
  ext j
  by_cases hj : j ∈ block R p i
  · rw [indicator_of_mem hj, conditional, block_eq hj]
  rw [indicator_of_notMem hj, Gibbs.zero hj]

theorem Conditional.nonneg (h : Conditional R p q) (i : I) : 0 ≤ q i := by
  simpa only [indicator_of_mem (self_mem ..)] using (h i).1 i

theorem Conditional.of_limit {l : Filter α} [l.NeBot] {v : α → I → ℝ}
    (h : Tendsto (fun x => conditional R p (v x)) l (𝓝 q)) : Conditional R p q := by
  intro i
  refine (compact_simplex _).isClosed.mem_of_tendsto
    (f := fun x => (block R p i).indicator (conditional R p (v x))) (b := l) ?_ ?_
  · refine tendsto_pi_nhds.mpr fun j => ?_
    by_cases hj : j ∈ block R p i
    · simpa only [indicator_of_mem hj] using tendsto_pi_nhds.mp h j
    simp only [indicator_of_notMem hj, tendsto_const_nhds]
  exact Eventually.of_forall fun x => by
    rw [conditional_eq]
    exact law_mem ⟨_,self_mem ..⟩ _

theorem some_pos (hp : p ∈ simplex univ) : ∃ i, 0 < p i := by
  by_contra! hn
  have ht := Finset.sum_nonpos (s := Finset.univ) fun i _ => hn i
  exact one_pos.not_ge (hp.2.1 ▸ ht)

theorem leader_pos (hp : p ∈ simplex univ) {i : I} (hi : i ∈ leaders p z) : 0 < p i := by
  obtain ⟨j,hj⟩ := some_pos hp
  exact pos_of_mul_pos_left ((mul_pos hj (exp_pos _)).trans_le
    (hi.2 j (mem_univ _))) (exp_pos _).le

theorem Regular.leaders_eq (hz : Regular R p z) (hp : p ∈ simplex univ)
    {i : I} (hi : i ∈ leaders p z) : leaders p z = block R p i := by
  ext j
  constructor
  · intro hj
    obtain ⟨hr,he⟩ := hz.2 i j (leader_pos hp hi) (leader_pos hp hj) (face_eq hj hi)
    exact ⟨hr,he,Or.inl (leader_pos hp hi)⟩
  intro hj
  refine ⟨mem_univ _,fun k hk => ?_⟩
  rw [weighted, weighted, hj.2.1, ← hz.1 _ _ hj.1]
  exact hi.2 k hk

theorem total_weight (hp : p ∈ simplex univ) (z : I → ℝ) :
    0 < ∑ j, weighted p z j := by
  obtain ⟨i,hi⟩ := some_pos hp
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp.1 j) (exp_pos _).le)
    ⟨i,Finset.mem_univ _,mul_pos hi (exp_pos _)⟩

theorem update_mem (hp : p ∈ simplex univ) (z : I → ℝ) : update p z ∈ simplex univ := by
  have h j : 0 ≤ weighted p z j := mul_nonneg (hp.1 j) (exp_pos _).le
  have ht := total_weight hp z
  refine ⟨fun j => div_nonneg (h j) ht.le, ?_,subset_univ _⟩
  simp only [update, ← Finset.sum_div, div_self ht.ne']

/-- Deterministic data specifying a limiting law. -/
inductive Pattern (I : Type*) where
  | bounded (c : ℝ) (p : I → ℝ)
  | diverging (p q : I → ℝ)

namespace Pattern

def Valid (R : Setoid I) : Pattern I → Prop
  | .bounded c p => 0 ≤ c ∧ p ∈ simplex univ
  | .diverging p q => p ∈ simplex univ ∧ Conditional R p q

def base : Pattern I → I → ℝ
  | .bounded _ p | .diverging p _ => p

def resolve : Pattern I → (I → ℝ) → I → ℝ
  | .bounded c p, z => update p (c • z)
  | .diverging p q, z => (leaders p z).indicator q

def Approaches (R : Setoid I) (s : ℕ → ℝ) (v : ℕ → I → ℝ) : Pattern I → Prop
  | .bounded c p => Tendsto s atTop (𝓝 c) ∧
      Tendsto (fun n => Gibbs.law univ (v n)) atTop (𝓝 p)
  | .diverging p q => Tendsto s atTop atTop ∧
      Tendsto (fun n => Gibbs.law univ (fun i => v n i / s n)) atTop (𝓝 p) ∧
      Tendsto (fun n => conditional R p (v n)) atTop (𝓝 q)

variable {s : ℕ → ℝ} {v : ℕ → I → ℝ} {u : Pattern I}

theorem resolve_mem [Nonempty I] (hu : u.Valid R) (hz : Regular R u.base z) :
    u.resolve z ∈ simplex univ := by
  cases u with
  | bounded c p => exact update_mem hu.2 _
  | diverging p q =>
    obtain ⟨i,hi⟩ := face_nonempty univ_nonempty (weighted p z)
    change Regular R p z at hz
    rw [resolve, hz.leaders_eq hu.1 hi]
    exact ⟨(hu.2 i).1,(hu.2 i).2.1,subset_univ _⟩

theorem valid [Nonempty I] (h : u.Approaches R s v) (hs : ∀ᶠ n in atTop, 0 ≤ s n) :
    u.Valid R := by
  have mem (a : ℕ → I → ℝ) {x : I → ℝ}
      (ha : Tendsto (fun n => Gibbs.law univ (a n)) atTop (𝓝 x)) : x ∈ simplex univ :=
    (compact_simplex _).isClosed.mem_of_tendsto ha
      (Eventually.of_forall fun n => law_mem univ_nonempty _)
  cases u with
  | bounded c p => exact ⟨ge_of_tendsto h.1 hs, mem _ h.2⟩
  | diverging p q => exact ⟨mem _ h.2.1, Conditional.of_limit h.2.2⟩

/-- Every deterministic drift admits one of these two descriptions
on a subsequence, with no growth bounds at all on v. -/
theorem extract [Nonempty I] (R : Setoid I) (v : ℕ → I → ℝ)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n) :
    ∃ (u : Pattern I) (φ : ℕ → ℕ), StrictMono φ ∧ u.Approaches R (s ∘ φ) (v ∘ φ) := by
  by_cases ht : Tendsto s atTop atTop
  · obtain ⟨p,_,φ,hφ,hp⟩ := (compact_simplex (univ : Set I)).tendsto_subseq
      (fun n => law_mem univ_nonempty (fun i => v n i / s n))
    have hb (n) : conditional R p (v (φ n)) ∈ Icc (0 : I → ℝ) 1 :=
      ⟨fun i => Gibbs.nonneg ..,fun i => Gibbs.le_one ⟨_,self_mem ..⟩ _ _⟩
    obtain ⟨q,_,ψ,hψ,hq⟩ := isCompact_Icc.tendsto_subseq hb
    exact ⟨.diverging p q,φ ∘ ψ,hφ.comp hψ, ht.comp (hφ.comp hψ).tendsto_atTop,
      hp.comp hψ.tendsto_atTop,hq⟩
  rw [tendsto_atTop, not_forall] at ht
  obtain ⟨b,hb⟩ := ht
  have hf : ∃ᶠ n in atTop, s n ∈ Icc 0 b :=
    ((not_eventually.mp hb).and_eventually hs).mono fun _ hn => ⟨hn.2,(not_le.mp hn.1).le⟩
  obtain ⟨c,_,φ,hφ,hc⟩ := isCompact_Icc.tendsto_subseq' hf
  obtain ⟨p,_,ψ,hψ,hp⟩ := (compact_simplex (univ : Set I)).tendsto_subseq
    (fun n => law_mem univ_nonempty (v (φ n)))
  exact ⟨.bounded c p,φ ∘ ψ,hφ.comp hψ,hc.comp hψ.tendsto_atTop,hp⟩

end Pattern

section Deterministic

variable {l : Filter α} {s : α → ℝ} {v y e : α → I → ℝ}

omit [Fintype I] in
theorem weighted_limit {f : α → I → ℝ} (hf : Tendsto f l (𝓝 p))
    (hy : Tendsto y l (𝓝 z)) (i : I) :
    Tendsto (fun x => weighted (f x) (y x) i) l (𝓝 (weighted p z i)) :=
  (tendsto_pi_nhds.mp hf i).mul (tendsto_pi_nhds.mp hy i).rexp

theorem update_limit {f : α → I → ℝ} (hf : Tendsto f l (𝓝 p))
    (hy : Tendsto y l (𝓝 z)) (hp : p ∈ simplex univ) :
    Tendsto (fun x => update (f x) (y x)) l (𝓝 (update p z)) := by
  have ht := total_weight hp z
  exact tendsto_pi_nhds.mpr fun j => (weighted_limit hf hy j).div
    (tendsto_finsetSum _ fun k _ => weighted_limit hf hy k) ht.ne'

theorem update_law [Nonempty I] (v z : I → ℝ) :
    update (Gibbs.law univ v) z = Gibbs.law univ (v + z) := by
  have ht := (total_pos (univ_nonempty (α := I)) v).ne'
  have he (i : I) : weighted (Gibbs.law univ v) z i =
      weight univ (v + z) i / ∑ j, weight univ v j := by
    rw [weighted, Gibbs.law, div_mul_eq_mul_div]
    simp only [weight, mem_univ, ite_true, Pi.add_apply, exp_add]
  ext i
  simp only [update, he, ← Finset.sum_div, div_div_div_cancel_right₀ ht, Gibbs.law]

/-- Exclusion uses only a gap in *probability* coordinates at
scale 1/s. In particular a zero limiting coordinate is harmless. -/
theorem gap (hs : Tendsto s l atTop)
    (hp : Tendsto (fun x => Gibbs.law univ (fun i => v x i / s x)) l (𝓝 p))
    (hy : Tendsto y l (𝓝 z)) {i j : I} (h : weighted p z i < weighted p z j) :
    Tendsto (fun x => (v x j + s x * y x j) - (v x i + s x * y x i)) l atTop := by
  have hd : ∀ᶠ d in 𝓝[>] (0 : ℝ), weighted p z i * exp d < weighted p z j :=
    ((continuous_const.mul continuous_exp).continuousWithinAt.tendsto).eventually
      (gt_mem_nhds (by simpa using h))
  obtain ⟨δ,hδ,hlt⟩ := (eventually_mem_nhdsWithin.and hd).exists
  refine tendsto_atTop_mono' l ?_ (hs.atTop_mul_const (show 0 < δ from hδ))
  filter_upwards [hs.eventually_gt_atTop 0, Tendsto.eventually_lt
    ((weighted_limit hp hy i).mul_const (exp δ)) (weighted_limit hp hy j) hlt] with x hx he
  let u := fun k => v x k / s x
  have ht := total_pos (show (univ : Set I).Nonempty from ⟨i,mem_univ _⟩) u
  change weighted (Gibbs.law univ u) (y x) i * exp δ < weighted (Gibbs.law univ u) (y x) j at he
  simp only [weighted, Gibbs.law, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right ht] at he
  simp only [weight, mem_univ, ite_true, ← exp_add, exp_lt_exp, u] at he
  have hk := mul_le_mul_of_nonneg_left he.le hx.le
  rw [mul_add,mul_add,mul_div_cancel₀ _ hx.ne',mul_add,mul_div_cancel₀ _ hx.ne'] at hk
  linarith

theorem concentrate (hs : Tendsto s l atTop)
    (hp : Tendsto (fun x => Gibbs.law univ (fun i => v x i / s x)) l (𝓝 p))
    (hy : Tendsto y l (𝓝 z)) (he : Tendsto e l (𝓝 0))
    (ht : ∀ᶠ x in l, Respects R (y x)) (hz : Regular R p z)
    (hm : p ∈ simplex univ) {i : I} (hi : i ∈ leaders p z) :
    Tendsto (fun x => Gibbs.law univ (v x + s x • y x + e x) -
      Gibbs.law (block R p i) (v x)) l (𝓝 0) := by
  refine Gibbs.tracks ⟨i,self_mem ..⟩ (subset_univ _) ?_ ?_
  · intro j hj
    have h : weighted p z j < weighted p z i := by
      refine lt_of_le_of_ne (hi.2 j (mem_univ _)) fun heq => hj ?_
      rw [← hz.leaders_eq hm hi]
      exact ⟨mem_univ _,fun k hk => heq.symm ▸ hi.2 k hk⟩
    refine Gibbs.vanishes (j := i) (mem_univ _) (mem_univ _) ?_
    refine ((gap hs hp hy h).atTop_add ((tendsto_pi_nhds.mp he i).sub
      (tendsto_pi_nhds.mp he j))).congr ?_
    intro x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  intro j hj k hk
  have hh := (tendsto_pi_nhds.mp he j).sub (tendsto_pi_nhds.mp he k)
  simp only [Pi.zero_apply,sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [ht] with x hx
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx _ _ (R.trans' (R.symm' hj.1) hk.1)]
  ring

end Deterministic

namespace Pattern

variable [Nonempty I] {s : ℕ → ℝ} {v : ℕ → I → ℝ} {u : Pattern I}

theorem limit {l : Filter α} {n : α → ℕ} {y e : α → I → ℝ}
    (hu : u.Valid R) (ha : u.Approaches R s v) (hz : Regular R u.base z)
    (hn : Tendsto n l atTop) (hy : Tendsto y l (𝓝 z)) (he : Tendsto e l (𝓝 0))
    (ht : ∀ᶠ x in l, Respects R (y x)) :
    Tendsto (fun x => Gibbs.law univ (v (n x) + s (n x) • y x + e x)) l
      (𝓝 (u.resolve z)) := by
  cases u with
  | bounded c p =>
    simp only [resolve, add_assoc, ← update_law]
    apply update_limit (ha.2.comp hn) _ hu.2
    simpa only [add_zero, comp_apply] using ((ha.1.comp hn).smul hy).add he
  | diverging p q =>
    change Regular R p z at hz
    obtain ⟨i,hi⟩ := face_nonempty univ_nonempty (weighted p z)
    have hd := concentrate (ha.1.comp hn) (v := v ∘ n) (ha.2.1.comp hn) hy he ht hz hu.1 hi
    have hc : Tendsto (fun x => Gibbs.law (block R p i) (v (n x))) l
        (𝓝 ((block R p i).indicator q)) := by
      refine tendsto_pi_nhds.mpr fun j => ?_
      by_cases hj : j ∈ block R p i
      · rw [indicator_of_mem hj]
        simpa only [comp_apply, conditional,block_eq hj] using
          tendsto_pi_nhds.mp (ha.2.2.comp hn) j
      simp only [indicator_of_notMem hj, Gibbs.zero hj, tendsto_const_nhds]
    rw [resolve, hz.leaders_eq hu.1 hi]
    simpa only [comp_apply, sub_add_cancel, zero_add] using hd.add hc

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {Y E : ℕ → Ω → I → ℝ} {Z : Ω' → I → ℝ}

/-- A distributional limit retaining the noise itself. The remainder
can be arbitrarily dependent on the noise and need only vanish in
probability. The noise may have arbitrary singular support. -/
theorem selection (hu : u.Valid R) (ha : u.Approaches R s v)
    (h : TendstoInDistribution (fun n ω => (Y n ω, E n ω)) atTop
      (fun ω => (Z ω, 0)) (fun _ => P) Q)
    (ht : ∀ n, ∀ᵐ ω ∂P, Respects R (Y n ω)) (hz : ∀ᵐ ω ∂Q, Regular R u.base (Z ω)) :
    TendstoInDistribution (fun n ω => (Y n ω,
      Gibbs.law univ (v n + s n • Y n ω + E n ω))) atTop
      (fun ω => (Z ω, u.resolve (Z ω))) (fun _ => P) Q := by
  let g (n : ℕ) (x : (I → ℝ) × (I → ℝ)) := (x.1, Gibbs.law univ (v n + s n • x.1 + x.2))
  have hm (n) : Measurable (g n) := by
    have hc : Continuous (fun x : (I → ℝ) × (I → ℝ) => v n + s n • x.1 + x.2) := by fun_prop
    exact (continuous_fst.prodMk ((Gibbs.continuous univ_nonempty).comp hc)).measurable
  refine moving_map (Y := fun n ω => (Y n ω, E n ω)) (Z := fun ω => (Z ω, (0 : I → ℝ)))
    (C := {x | Respects R x.1}) (g := g)
    (G := fun x => (x.1,u.resolve x.1)) h ht hm ?_ ?_
  · refine aemeasurable_of_tendsto_metrizable_ae atTop
      (fun n => (hm n).comp_aemeasurable h.aemeasurable_limit) ?_
    filter_upwards [hz] with ω hw
    exact (tendsto_const_nhds (x := Z ω)).prodMk_nhds
      (limit hu ha hw tendsto_id tendsto_const_nhds tendsto_const_nhds
        (Eventually.of_forall fun _ => hw.1))
  filter_upwards [hz] with ω hw
  have hy : Tendsto Prod.snd (atTop (α := ℕ) ×ˢ
      𝓝[{x : (I → ℝ) × (I → ℝ) | Respects R x.1}] (Z ω, 0)) (𝓝 (Z ω, 0)) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  refine hy.fst_nhds.prodMk_nhds (limit hu ha hw tendsto_fst hy.fst_nhds hy.snd_nhds ?_)
  exact tendsto_snd.eventually eventually_mem_nhdsWithin

end Pattern

section Construction

variable {s t : ℕ → ℝ} {v d : ℕ → I → ℝ} {u : Pattern I}

/-- A common centering can change arbitrarily quickly. -/
theorem law_limit {A : Set I} {a : ℕ → ℝ} (hp : p ∈ simplex A)
    (h : ∀ i ∈ A, Tendsto (fun n => exp (v n i - a n)) atTop (𝓝 (p i))) :
    Tendsto (fun n => Gibbs.law A (v n)) atTop (𝓝 p) := by
  have hw (i) : Tendsto (fun n => weight A (v n) i / exp (a n)) atTop (𝓝 (p i)) := by
    by_cases hi : i ∈ A
    · simpa only [weight,ite_eq_left hi,exp_sub] using h i hi
    have he := le_antisymm (le_of_not_gt fun h => hi (hp.2.2 h)) (hp.1 i)
    simp only [weight, ite_eq_right hi, zero_div, he, tendsto_const_nhds]
  have ht := tendsto_finsetSum Finset.univ fun i _ => hw i
  rw [hp.2.1] at ht
  refine tendsto_pi_nhds.mpr fun i => ?_
  simpa only [Pi.div_def, ← Finset.sum_div, div_div_div_cancel_right₀ (exp_pos _).ne', div_one,
    Gibbs.law] using (hw i).div ht one_ne_zero

omit [Fintype I] in
theorem smooth (ht : Tendsto t atTop atTop) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n => exp (log (a + (t n)⁻¹))) atTop (𝓝 a) := by
  have h := ht.inv_tendsto_atTop.const_add a
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  exact (exp_log (add_pos_of_nonneg_of_pos ha (inv_pos.mpr hn))).symm

omit [Fintype I] in
theorem smooth_log (ht : Tendsto t atTop atTop) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n => log (a + (t n)⁻¹) / t n) atTop (𝓝 0) := by
  rcases ha.eq_or_lt with h | h
  · simp only [← h,zero_add,log_inv,neg_div]
    simpa only [neg_zero,comp_apply] using (Profile.log_div.comp ht).neg
  have hh := ht.inv_tendsto_atTop.const_add a
  rw [add_zero] at hh
  exact (hh.log h.ne').div_atTop ht

omit [Fintype I] in
private theorem subtract {a : ℝ} {x y : ℕ → ℝ} (ha : 0 ≤ a)
    (hx : Tendsto (fun n => exp (x n)) atTop (𝓝 a))
    (hd : ∀ᶠ n in atTop, 0 ≤ y n ∧ (0 < a → y n = 0)) :
    Tendsto (fun n => exp (x n - y n)) atTop (𝓝 a) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
      (Eventually.of_forall fun n => (exp_pos _).le)
      (hd.mono fun n hn => exp_le_exp.mpr (sub_le_self _ hn.1))
  exact hx.congr' (hd.mono fun n hn => by simp only [hn.2 h,sub_zero])

/-- Explicit log weights. A second regularization term resolves
ties while making a vanishing contribution at scale s. -/
def Pattern.plan : Pattern I → ℝ → ℝ → I → ℝ
  | .bounded _ p, _, t, i => log (p i + t⁻¹)
  | .diverging p q, s, _, i => s * log (p i + s⁻¹) + log (q i + s⁻¹)

def Pattern.scale : Pattern I → (ℕ → ℝ) → Prop
  | .bounded c _, s => Tendsto s atTop (𝓝 c)
  | .diverging _ _, s => Tendsto s atTop atTop

/-- All admissible patterns are realizable. Extra costs on labels
outside the support of p need no upper growth bound. -/
theorem Pattern.realize (hu : u.Valid R) (hs : u.scale s) (ht : Tendsto t atTop atTop)
    (hd : ∀ i, ∀ᶠ n in atTop, 0 ≤ d n i ∧ (0 < u.base i → d n i = 0)) :
    u.Approaches R s (fun n => u.plan (s n) (t n) - d n) := by
  cases u with
  | bounded c p =>
    refine ⟨hs,law_limit (a := fun _ => 0) hu.2 ?_⟩
    intro i _
    simp only [Pi.sub_apply,plan,sub_zero]
    exact subtract (hu.2.1 i) (smooth ht (hu.2.1 i)) (hd i)
  | diverging p q =>
    change Tendsto s atTop atTop at hs
    change ∀ i, ∀ᶠ n in atTop, 0 ≤ d n i ∧ (0 < p i → d n i = 0) at hd
    refine ⟨hs,law_limit (a := fun _ => 0) hu.1 ?_,tendsto_pi_nhds.mpr fun i => ?_⟩
    · intro i _
      have hh := (smooth hs (hu.1.1 i)).mul (smooth_log hs (hu.2.nonneg i)).rexp
      simp only [exp_zero, mul_one, ← exp_add] at hh
      have hh' := subtract (y := fun n => d n i / s n) (hu.1.1 i) hh (by
        filter_upwards [hd i, hs.eventually_gt_atTop 0] with n hn hsn
        exact ⟨div_nonneg hn.1 hsn.le,fun h => by rw [hn.2 h, zero_div]⟩)
      refine hh'.congr' ?_
      filter_upwards [hs.eventually_gt_atTop 0] with n hn
      simp only [Pi.sub_apply,plan,sub_zero,sub_div,add_div,mul_div_cancel_left₀ _ hn.ne']
    · let a n := s n * log (p i + (s n)⁻¹) - d n i
      have hc : Tendsto (fun n => Gibbs.law (block R p i)
          (Pattern.plan (.diverging p q) (s n) (t n) - d n)) atTop
          (𝓝 ((block R p i).indicator q)) := by
        refine law_limit (a := a) (hu.2 i) ?_
        intro j hj
        rw [indicator_of_mem hj]
        refine (smooth hs (hu.2.nonneg j)).congr' ?_
        filter_upwards [hd i,hd j] with n hi hn
        have he : d n j = d n i := by
          rcases hj.2.2 with h | rfl
          · rw [hn.2 (hj.2.1.symm ▸ h), hi.2 h]
          rfl
        simp only [plan,Pi.sub_apply,a,hj.2.1,he]
        ring_nf
      simpa only [conditional,indicator_of_mem (self_mem R p i)] using
        tendsto_pi_nhds.mp hc i

end Construction

namespace Pattern

variable {s t : ℕ → ℝ} {v : ℕ → I → ℝ} {u : Pattern I} {g : I → ℝ}

theorem has_scale (h : u.Approaches R s v) : u.scale s := by
  cases u <;> exact h.1

/-- Finite normalized drift singles out an exposed face. -/
theorem exposed (h : u.Approaches R s v) (ht : Tendsto t atTop atTop)
    (hs : Tendsto (fun n => s n / t n) atTop (𝓝 0))
    (hg : ∀ i, Tendsto (fun n => v n i / t n) atTop (𝓝 (g i))) :
    {i | 0 < u.base i} ⊆ face univ g := by
  intro i hi
  refine ⟨mem_univ _,fun j _ => le_of_not_gt fun hj => ?_⟩
  have hd : Tendsto (fun n => (v n j - v n i) / t n) atTop (𝓝 (g j - g i)) := by
    simpa only [sub_div] using (hg j).sub (hg i)
  have hall {p : I → ℝ} {a : ℕ → I → ℝ}
      (hp : Tendsto (fun n => Gibbs.law univ (a n)) atTop (𝓝 p))
      (hpos : 0 < p i) (ha : Tendsto (fun n => a n j - a n i) atTop atTop) : False :=
    hpos.ne' (tendsto_nhds_unique (tendsto_pi_nhds.mp hp i)
      (Gibbs.vanishes (mem_univ i) (mem_univ j) ha))
  cases u with
  | bounded c p =>
    refine hall h.2 hi ((ht.atTop_mul_pos (sub_pos.mpr hj) hd).congr' ?_)
    filter_upwards [ht.eventually_gt_atTop 0] with n hn
    rw [mul_div_cancel₀ _ hn.ne']
  | diverging p q =>
    have hi' := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hs,by
        filter_upwards [ht.eventually_gt_atTop 0,h.1.eventually_gt_atTop 0] with n ht' hs'
        exact div_pos hs' ht'⟩)
    refine hall h.2.1 hi ((hi'.atTop_mul_pos (sub_pos.mpr hj) hd).congr' ?_)
    filter_upwards [ht.eventually_gt_atTop 0,h.1.eventually_gt_atTop 0] with n ht' hs'
    simp only [comp_apply,inv_div]
    field_simp

theorem plan_small (hu : u.Valid R) (hs : u.scale s) (ht : Tendsto t atTop atTop)
    (h₁ : Tendsto (fun n => s n / t n) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => s n * s n / t n) atTop (𝓝 0)) (i : I) :
    Tendsto (fun n => u.plan (s n) (t n) i / t n) atTop (𝓝 0) := by
  cases u with
  | bounded c p => exact smooth_log ht (hu.2.1 i)
  | diverging p q =>
    change Tendsto s atTop atTop at hs
    have he := (h₂.mul (smooth_log hs (hu.1.1 i))).add
      (h₁.mul (smooth_log hs (hu.2.nonneg i)))
    rw [zero_mul,add_zero] at he
    refine he.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with n hn
    simp only [plan,add_div,div_mul_div_comm]
    field_simp

theorem law_shift (A : Set I) (f : I → ℝ) (r : ℝ) :
    Gibbs.law A (fun i => f i + r) = Gibbs.law A f := by
  have he i : weight A (fun j => f j + r) i = weight A f i * exp r := by
    simp only [weight, exp_add]
    split <;> simp
  ext i
  simp only [Gibbs.law, he, ← Finset.sum_mul, mul_div_mul_right _ _ (exp_pos _).ne']

theorem Approaches.shift (h : u.Approaches R s v) (c : ℕ → ℝ) :
    u.Approaches R s (fun n i => v n i + c n) := by
  cases u with
  | bounded a p =>
    refine ⟨h.1,h.2.congr (fun n => (law_shift univ (v n) (c n)).symm)⟩
  | diverging p q =>
    refine ⟨h.1,h.2.1.congr ?_,h.2.2.congr ?_⟩
    · intro n
      simp only [add_div]
      exact (law_shift univ (fun i => v n i / s n) (c n / s n)).symm
    intro n
    ext i
    exact congrFun (law_shift (block R p i) (v n) (c n)).symm i

/-- Prescribing the leading log weights leaves complete freedom
within the maximizing face, including every singular tie split. -/
theorem attainable [Nonempty I] (hu : u.Valid R) (hs : u.scale s)
    (ht : Tendsto t atTop atTop) (h₁ : Tendsto (fun n => s n / t n) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => s n * s n / t n) atTop (𝓝 0)) (g : I → ℝ) :
    (∃ v : ℕ → I → ℝ, u.Approaches R s v ∧
      ∀ i, Tendsto (fun n => v n i / t n) atTop (𝓝 (g i))) ↔
      {i | 0 < u.base i} ⊆ face univ g := by
  refine ⟨fun ⟨_,h,hg⟩ => exposed h ht h₁ hg, fun h => ?_⟩
  obtain ⟨a,ha⟩ := face_nonempty univ_nonempty g
  let d n i := t n * (g a - g i)
  have hd (i) : ∀ᶠ n in atTop, 0 ≤ d n i ∧ (0 < u.base i → d n i = 0) := by
    filter_upwards [ht.eventually_gt_atTop 0] with n hn
    refine ⟨mul_nonneg hn.le (sub_nonneg.mpr (ha.2 i (mem_univ _))), fun hi => ?_⟩
    simp only [d,face_eq ha (h hi),sub_self,mul_zero]
  let w n := u.plan (s n) (t n) - d n
  let c n := t n * g a
  refine ⟨fun n i => w n i + c n,?_,fun i => ?_⟩
  · have H : u.Approaches R s w := realize hu hs ht hd
    exact H.shift c
  have hl := (plan_small hu hs ht h₁ h₂ i).add_const (g i)
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  simp only [w,Pi.sub_apply,d,c]
  field_simp
  ring

end Pattern

namespace Pattern

variable [Nonempty I] {s : ℕ → ℝ} {v : ℕ → I → ℝ} {u : Pattern I}
  {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {Y : ℕ → Ω → E} {F : Pattern I → Ω' → E}

/-- Cluster data for a fixed deterministic calendar and log weights. -/
def Recurrent (R : Setoid I) (s : ℕ → ℝ) (v : ℕ → I → ℝ) (u : Pattern I) :=
  ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ u.Approaches R (s ∘ φ) (v ∘ φ)

/-- F gives the law along every sequence of dates on which the
deterministic pattern converges. -/
def Describes (R : Setoid I) (s : ℕ → ℝ) (v : ℕ → I → ℝ) (Y : ℕ → Ω → E) (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Pattern I → Ω' → E) (Q : Measure Ω')
    [IsProbabilityMeasure Q] : Prop :=
  ∀ (u : Pattern I) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
    u.Approaches R (s ∘ φ) (v ∘ φ) →
      TendstoInDistribution (Y ∘ φ) atTop (F u) (fun _ => P) Q

omit [Fintype I] [Nonempty I] in
theorem transport {μ : Measure E} [IsProbabilityMeasure μ] {Z : Ω' → E}
    (h : TendstoInDistribution Y atTop Z (fun _ => P) Q) (he : Q.map Z = μ) :
    TendstoInDistribution Y atTop id (fun _ => P) μ := by
  refine ⟨h.forall_aemeasurable,aemeasurable_id,?_⟩
  simpa only [Measure.map_id,he] using h.tendsto

/-- No other weak cluster laws exist. -/
theorem Describes.cluster_iff (H : Describes R s v Y P F Q) (hs : ∀ᶠ n in atTop, 0 ≤ s n)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    (∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      TendstoInDistribution (Y ∘ φ) atTop id (fun _ => P) μ) ↔
      ∃ u, Recurrent R s v u ∧ Q.map (F u) = μ := by
  constructor
  · rintro ⟨φ,hφ,hl⟩
    obtain ⟨u,ψ,hψ,ha⟩ := extract R (s := s ∘ φ) (v ∘ φ) (hφ.eventually hs)
    have h := hφ.comp hψ.tendsto_atTop
    have ht : TendstoInDistribution (Y ∘ (φ ∘ ψ)) atTop id (fun _ => P) μ :=
      ⟨fun n => hl.forall_aemeasurable (ψ n), hl.aemeasurable_limit,
        hl.tendsto.comp hψ.tendsto_atTop⟩
    refine ⟨u,⟨φ ∘ ψ,h,ha⟩,?_⟩
    simpa only [Measure.map_id] using tendstoInDistribution_unique _ (H _ _ h ha) ht
  rintro ⟨u,⟨φ,hφ,ha⟩,he⟩
  exact ⟨φ,hφ,transport (H u φ hφ ha) he⟩

/-- Weak convergence needs only agreement of the induced laws.
The deterministic data themselves can have many cluster points. -/
theorem Describes.limit_iff (H : Describes R s v Y P F Q)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n) (hm : ∀ n, AEMeasurable (Y n) P)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    TendstoInDistribution Y atTop id (fun _ => P) μ ↔
      ∀ u, Recurrent R s v u → Q.map (F u) = μ := by
  constructor
  · rintro h u ⟨φ,hφ,ha⟩
    have ht : TendstoInDistribution (Y ∘ φ) atTop id (fun _ => P) μ :=
      ⟨fun n => h.forall_aemeasurable (φ n), h.aemeasurable_limit, h.tendsto.comp hφ⟩
    simpa only [Measure.map_id] using tendstoInDistribution_unique _ (H _ _ hφ ha) ht
  intro h
  refine ⟨hm,aemeasurable_id,tendsto_of_subseq_tendsto fun φ hφ => ?_⟩
  obtain ⟨u,ψ,hψ,ha⟩ := extract R (s := s ∘ φ) (v ∘ φ) (hφ.eventually hs)
  have ht := hφ.comp hψ.tendsto_atTop
  exact ⟨ψ,(transport (H _ (φ ∘ ψ) ht ha) (h u ⟨φ ∘ ψ,ht,ha⟩)).tendsto⟩

end Pattern

namespace Pattern

open Metric

/-- Select a point at each date. The ability to meet a target along
a further subsequence of every subsequence is enough. -/
private theorem diagonal {E A : Type*} [MetricSpace E] [Nonempty A] (f : ℕ → A → E)
    (x : E) (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∃ (ψ : ℕ → ℕ) (a : ℕ → A), Tendsto (fun k => f (φ (ψ k)) (a k)) atTop (𝓝 x)) :
    ∃ a : ℕ → A, Tendsto (fun n => f n (a n)) atTop (𝓝 x) := by
  let d n := infDist x (range (f n))
  have hd : Tendsto d atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun φ hφ => ?_
    obtain ⟨ψ,a,ha⟩ := h φ hφ
    refine ⟨ψ,squeeze_zero (fun n => infDist_nonneg) (fun n => ?_)
      (tendsto_iff_dist_tendsto_zero.mp ha)⟩
    rw [dist_comm]
    exact infDist_le_dist_of_mem (mem_range_self _)
  have he (n : ℕ) : ∃ y, dist x (f n y) < d n + 1 / (n + 1 : ℝ) := by
    obtain ⟨_,⟨y,rfl⟩,hy⟩ := (infDist_lt_iff (range_nonempty (f n))).mp
      (show d n < d n + 1 / (n + 1 : ℝ) by exact lt_add_of_pos_right _ (by positivity))
    exact ⟨y,hy⟩
  choose a ha using he
  have ht := hd.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at ht
  exact ⟨a,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun n => dist_nonneg)
    (fun n => by rw [dist_comm]; exact (ha n).le) ht)⟩

def regime : Pattern I → WithTop ℝ
  | .bounded c _ => c
  | .diverging _ _ => ⊤

/-- A cluster value of the noise scale on the extended half-line. -/
def Visits (s : ℕ → ℝ) (c : WithTop ℝ) : Prop :=
  ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
    WithTop.recTopCoe (C := fun _ => Prop) (Tendsto (s ∘ φ) atTop atTop)
      (fun r => Tendsto (s ∘ φ) atTop (𝓝 r)) c

variable {s t : ℕ → ℝ} {u : Pattern I}

omit [Fintype I] in
theorem visits {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (hs : u.scale (s ∘ φ)) :
    Visits s u.regime := by
  refine ⟨φ,hφ,?_⟩
  cases u <;> exact hs

omit [Fintype I] in
theorem scale_congr {w : Pattern I} (he : w.regime = u.regime) (hu : u.scale s) :
    w.scale s := by
  cases w <;> cases u <;> simp only [scale,regime,WithTop.coe_eq_coe,
    WithTop.coe_ne_top,WithTop.top_ne_coe] at *
  all_goals first | exact hu | exact he.symm ▸ hu

variable [Nonempty I]

theorem Visits.nonneg {c : WithTop ℝ} (h : Visits s c) (hs : ∀ᶠ n in atTop, 0 ≤ s n) :
    0 ≤ c := by
  obtain ⟨φ,hφ,hc⟩ := h
  cases c using WithTop.recTopCoe with
  | top => exact le_top
  | coe r =>
    change Tendsto (s ∘ φ) atTop (𝓝 r) at hc
    exact WithTop.coe_le_coe.mpr (ge_of_tendsto hc (hφ.eventually hs))

theorem Visits.pattern {c : WithTop ℝ} (h : Visits s c) (R : Setoid I) (v : ℕ → I → ℝ)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n) :
    ∃ u : Pattern I, u.regime = c ∧ Recurrent R s v u := by
  obtain ⟨φ,hφ,hc⟩ := h
  obtain ⟨u,ψ,hψ,ha⟩ := extract R (s := s ∘ φ) (v ∘ φ) (hφ.eventually hs)
  refine ⟨u,?_,φ ∘ ψ,hφ.comp hψ.tendsto_atTop,ha⟩
  have hh := has_scale ha
  cases c using WithTop.recTopCoe with
  | top =>
    change Tendsto (s ∘ φ) atTop atTop at hc
    cases u with
    | bounded _ _ => exact (not_tendsto_atTop_of_tendsto_nhds hh
        (hc.comp hψ.tendsto_atTop)).elim
    | diverging _ _ => rfl
  | coe r =>
    change Tendsto (s ∘ φ) atTop (𝓝 r) at hc
    cases u with
    | bounded k _ =>
      change Tendsto _ _ (𝓝 k) at hh
      exact congrArg (fun a : ℝ => (a : WithTop ℝ))
        (tendsto_nhds_unique hh (hc.comp hψ.tendsto_atTop))
    | diverging _ _ =>
      exact (not_tendsto_atTop_of_tendsto_nhds (hc.comp hψ.tendsto_atTop) hh).elim

/-- Exact design criterion for an arbitrary output in a metric space.
Each cluster scale, including infinity, must individually admit the
desired output. This is sufficient even with uncountably many scales. -/
theorem design {E : Type*} [MetricSpace E] (R : Setoid I) (g : I → ℝ)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n) (ht : Tendsto t atTop atTop)
    (h₁ : Tendsto (fun n => s n / t n) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => s n * s n / t n) atTop (𝓝 0))
    (f : ℕ → (I → ℝ) → E) (x : E) (target : Pattern I → Prop)
    (h : ∀ (φ : ℕ → ℕ) (v : ℕ → I → ℝ) (u : Pattern I), Tendsto φ atTop atTop →
      u.Approaches R (s ∘ φ) (v ∘ φ) →
        (Tendsto (fun n => f (φ n) (v (φ n))) atTop (𝓝 x) ↔ target u)) :
    (∃ v : ℕ → I → ℝ, (∀ i, Tendsto (fun n => v n i / t n) atTop (𝓝 (g i))) ∧
       Tendsto (fun n => f n (v n)) atTop (𝓝 x)) ↔
      ∀ c, Visits s c → ∃ u : Pattern I, u.regime = c ∧ u.Valid R ∧
        {i | 0 < u.base i} ⊆ face univ g ∧ target u := by
  constructor
  · rintro ⟨v,hv,hf⟩ c hc
    obtain ⟨u,he,φ,hφ,ha⟩ := hc.pattern R v hs
    exact ⟨u,he,valid ha (hφ.eventually hs),
      exposed (t := t ∘ φ) ha (ht.comp hφ) (h₁.comp hφ) (fun i => (hv i).comp hφ),
      (h φ v u hφ ha).mp (hf.comp hφ)⟩
  intro H
  let k (n : ℕ) (v : I → ℝ) := ((fun i => v i / t n), f n v)
  suffices ∃ v : ℕ → I → ℝ, Tendsto (fun n => k n (v n)) atTop (𝓝 (g,x)) by
    obtain ⟨v,hv⟩ := this
    exact ⟨v,tendsto_pi_nhds.mp hv.fst_nhds,hv.snd_nhds⟩
  apply diagonal
  intro φ hφ
  obtain ⟨ρ,_,hr⟩ := strictMono_subseq_of_tendsto_atTop hφ
  obtain ⟨u,ψ,hψ,ha⟩ := extract R (s := s ∘ φ ∘ ρ) 0 (hr.tendsto_atTop.eventually hs)
  have hk := (hr.comp hψ).tendsto_atTop
  obtain ⟨U,he,hU,hg,htg⟩ := H _ (visits hk (has_scale ha))
  obtain ⟨v,hv,hd⟩ := (attainable hU (scale_congr he (has_scale ha))
    (ht.comp hk) (h₁.comp hk) (h₂.comp hk) g).mpr hg
  let w := Function.extend (φ ∘ ρ ∘ ψ) v 0
  have heq : w ∘ φ ∘ ρ ∘ ψ = v := funext fun k => (hr.comp hψ).injective.extend_apply v 0 k
  have hw := (h (φ ∘ ρ ∘ ψ) w U hk (by rw [heq]; exact hv)).mpr htg
  refine ⟨ρ ∘ ψ,v,(tendsto_pi_nhds.mpr hd).prodMk_nhds (hw.congr ?_)⟩
  exact fun n => congrArg (f _) (congrFun heq n)

end Pattern

/-! ## Identifiability across scales -/

omit [Fintype I] in
/-- Every pair of labels with positive weight has the same noise. -/
def OneClass (R : Setoid I) (p : I → ℝ) :=
  ∀ i j, 0 < p i → 0 < p j → R i j

theorem update_pos_iff (hp : p ∈ simplex univ) (z : I → ℝ) (i : I) :
    0 < update p z i ↔ 0 < p i := by
  rw [update,div_pos_iff_of_pos_right (total_weight hp z),weighted,
    mul_pos_iff_of_pos_right (exp_pos _)]

theorem update_log_odds (hp : p ∈ simplex univ) (c : ℝ) (z : I → ℝ)
    {i j : I} (hi : 0 < p i) (hj : 0 < p j) :
    log (update p (c • z) i / update p (c • z) j) =
      log (p i / p j) + c * (z i - z j) := by
  rw [update, update, div_div_div_cancel_right₀ (total_weight hp _).ne',weighted,weighted,
    log_div (mul_pos hi (exp_pos _)).ne' (mul_pos hj (exp_pos _)).ne',
    log_mul hi.ne' (exp_pos _).ne',log_mul hj.ne' (exp_pos _).ne',
    log_exp,log_exp,log_div hi.ne' hj.ne']
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem OneClass.update_eq (h : OneClass R p) (hp : p ∈ simplex univ)
    (hz : Respects R z) (c : ℝ) : update p (c • z) = p := by
  obtain ⟨a,ha⟩ := some_pos hp
  have he (i) : weighted p (c • z) i = p i * exp (c * z a) := by
    rcases (hp.1 i).eq_or_lt with he | hi
    · simp only [weighted,← he,zero_mul]
    simp only [weighted,Pi.smul_apply,smul_eq_mul,hz _ _ (h i a hi ha)]
  ext i
  simp only [update,he,← Finset.sum_mul,hp.2.1,one_mul,mul_div_cancel_right₀ _ (exp_pos _).ne']

theorem Pattern.measurable (u : Pattern I) : Measurable u.resolve := by
  cases u with
  | bounded c p =>
    refine Measurable.of_eval fun i => ?_
    simp only [resolve,update,weighted,Pi.smul_apply,smul_eq_mul]
    fun_prop
  | diverging p q =>
    refine Measurable.of_eval fun i => ?_
    let S := {z : I → ℝ | i ∈ leaders p z}
    have hm : MeasurableSet S := by
      have he : S = ⋂ j, {z | weighted p z j ≤ weighted p z i} := by
        ext z
        simp only [S,leaders,face,mem_ofPred_eq,mem_univ,true_and,forall_const,mem_iInter]
      rw [he]
      apply MeasurableSet.iInter
      intro j
      unfold weighted
      exact measurableSet_le (by fun_prop) (by fun_prop)
    have he : (fun z => (leaders p z).indicator q i) = S.indicator (fun _ => q i) := by
      ext z
      by_cases hi : i ∈ leaders p z
      · rw [indicator_of_mem hi,indicator_of_mem (show z ∈ S from hi)]
      rw [indicator_of_notMem hi,indicator_of_notMem (show z ∉ S from hi)]
    change Measurable (fun z => (leaders p z).indicator q i)
    rw [he]
    exact measurable_const.indicator hm

theorem Regular.oneClass [Nonempty I] (hz : Regular R p z) (hp : p ∈ simplex univ)
    (q : I → ℝ) : OneClass R ((leaders p z).indicator q) := by
  obtain ⟨a,ha⟩ := face_nonempty univ_nonempty (weighted p z)
  rw [hz.leaders_eq hp ha]
  have he (i) (hi : 0 < (block R p a).indicator q i) : i ∈ block R p a := by
    by_contra hn
    rw [indicator_of_notMem hn] at hi
    exact lt_irrefl _ hi
  exact fun i j hi hj => R.trans' (R.symm' (he i hi).1) (he j hj).1

/-- Any prescribed distribution inside one class is available
at every scale, with exactly the same positive labels. -/
theorem OneClass.all_scales (h : OneClass R p) (hp : p ∈ simplex univ)
    (c : WithTop ℝ) (hc : 0 ≤ c) :
    ∃ u : Pattern I, u.regime = c ∧ u.Valid R ∧ {i | 0 < u.base i} = {i | 0 < p i} ∧
      ∀ z, Regular R u.base z → u.resolve z = p := by
  classical
  cases c using WithTop.recTopCoe with
  | coe r =>
    exact ⟨.bounded r p,rfl,⟨WithTop.coe_le_coe.mp hc,hp⟩,rfl,fun _ hz => h.update_eq hp hz.1 r⟩
  | top =>
    let T := {i | 0 < p i}
    have ht : T.Nonempty := some_pos hp
    let v := Gibbs.law T 0
    let q i := if i ∈ T then p i else 1
    have hv (i : I) : 0 < v i ↔ i ∈ T := Gibbs.pos_iff ..
    have he {i j : I} (hi : i ∈ T) (hj : j ∈ T) : v j = v i := by
      simp only [v,Gibbs.law,weight,ite_eq_left hi,ite_eq_left hj,Pi.zero_apply]
    have hb (i) (hi : i ∈ T) : block R v i = T := by
      ext j
      exact ⟨fun hj => (hv j).mp (hj.2.1.symm ▸ (hv i).mpr hi),
        fun hj => ⟨h i j hi hj,he hi hj,Or.inl ((hv i).mpr hi)⟩⟩
    have hq : T.indicator q = p := by
      ext i
      by_cases hi : i ∈ T
      · simp only [indicator_of_mem hi,q,ite_eq_left hi]
      rw [indicator_of_notMem hi]
      exact le_antisymm (hp.1 i) (le_of_not_gt hi)
    have hv' : v ∈ simplex univ := ⟨(law_mem ht _).1,(law_mem ht _).2.1,subset_univ _⟩
    refine ⟨.diverging v q,rfl,⟨hv',fun i => ?_⟩,Set.ext fun i => hv i, fun z hz => ?_⟩
    · by_cases hi : i ∈ T
      · rw [hb i hi,hq]
        exact ⟨hp.1,hp.2.1,subset_rfl⟩
      have h₀ : block R v i = {i} := by
        ext j
        exact ⟨fun hj => hj.2.2.resolve_left (mt (hv i).mp hi),by
          rintro rfl
          exact self_mem ..⟩
      rw [h₀]
      simp only [simplex,mem_ofPred_eq,indicator,mem_singleton_iff,q]
      refine ⟨fun j => ?_,?_,fun j hj => ?_⟩
      · split_ifs <;> first | exact hp.1 _ | norm_num
      · simp [hi]
      change j = i
      by_contra hn
      simp [hn] at hj
    have : Nonempty I := ⟨ht.choose⟩
    obtain ⟨i,hi⟩ := face_nonempty univ_nonempty (weighted v z)
    change Regular R v z at hz
    rw [Pattern.resolve,hz.leaders_eq hv' hi,hb i ((hv i).mp (leader_pos hv' hi)),hq]

end Rati.SLT.Phase.Cooling
