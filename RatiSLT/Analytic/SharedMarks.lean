/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Mask
import RatiSLT.Analytic.PanelRisk

/-!
# Product experiments beyond the first rare arrivals

A report outside the support of p is a mark. Its probability has to
vanish, but the number of marks can grow without bound. After replacing
the marked observations with independent baseline draws, assume the
ordinary shift at scale √N converges in probability to a fixed vector
in each state.

Then in both directions of simulation the full experiment is equivalent
to the product of the actual mark record and an independent ordinary
experiment. State dependence, heavy tails and arbitrary dependence on
the training sample are allowed for the mark mechanism.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel.Mask

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function
open Rati.Learning Local Marks

variable {Ω Ω' Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  [Fintype Y] {p : ProbDist Y ℝ} {v : Y → ℝ} {N : ℕ → ℕ}
  {D : ℕ → Source P Y}

/-- No hypothesis on N times the mark probability. -/
structure RegularPart (D : ℕ → Source P Y) (p : ProbDist Y ℝ) (N : ℕ → ℕ) (v : Y → ℝ) :
    Prop where
  grows : Tendsto N atTop atTop
  rare : Tendsto (fun x : ℕ × Ω => total (Marks.rare p ((D x.1).row x.2)))
    (inProbability P) (𝓝 0)
  limit : ∀ y, Tendsto (fun x : ℕ × Ω =>
    drift p (clear p ((D x.1).row x.2)) (N x.1) y) (inProbability P) (𝓝 (v y))

def localRow (p : ProbDist Y ℝ) (v : Y → ℝ) (m : ℕ) : ProbDist Y ℝ := by
  classical
  let f (y : Y) := p y + v y / √m
  exact if h : 0 ≤ f ∧ ∑ y, f y = 1 then ⟨f, fun y => h.1 y, h.2⟩ else p

variable (h : RegularPart D p N v)

namespace RegularPart

include h

theorem mark_zero (z : Y) :
    Tendsto (fun x : ℕ × Ω => Marks.rare p ((D x.1).row x.2) z) (inProbability P) (𝓝 0) :=
  squeeze_zero (fun _ => rare_nonneg _ _ _) (fun x => Finset.single_le_sum
    (fun i _ => rare_nonneg p ((D x.1).row x.2) i) (Finset.mem_univ z)) h.rare

theorem centered : ∑ y, v y = 0 := by
  refine tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun y _ => h.limit y)) ?_
  refine tendsto_const_nhds.congr fun x => ?_
  simp only [drift, ← Finset.mul_sum, Finset.sum_sub_distrib, ProbDist.sum_eq_one,
    sub_self, mul_zero]

theorem vanishes {y : Y} (hy : p y = 0) : v y = 0 := by
  refine tendsto_nhds_unique (h.limit y) (tendsto_const_nhds.congr fun x => ?_)
  simp [drift, hy]

theorem canonical :
    ∀ᶠ n in atTop, Same p (localRow p v (N n)) ∧ drift p (localRow p v (N n)) (N n) = v := by
  let f (n : ℕ) (y : Y) := p y + v y / √(N n)
  have hn := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_iff.mpr h.grows)
  have he : ∀ᶠ n in atTop, ∀ y, f n y = 0 ∧ p y = 0 ∨ 0 < f n y ∧ 0 < p y := by
    refine eventually_all.mpr fun y => ?_
    rcases (p.nonneg y).eq_or_lt with hy|hy
    · exact .of_forall fun n => .inl ⟨by simp [f, h.vanishes hy.symm, hy.symm], hy.symm⟩
    have ht := ((tendsto_const_nhds (x := v y)).div_atTop hn).const_add (p y)
    rw [add_zero] at ht
    exact (ht.eventually_const_lt hy).mono fun _ hu => .inr ⟨hu, hy⟩
  filter_upwards [he, hn.eventually_gt_atTop 0] with n hw hp
  have hf : 0 ≤ f n ∧ ∑ y, f n y = 1 := by
    refine ⟨fun y => (hw y).elim (fun hh => hh.1.ge) (fun hh => hh.1.le), ?_⟩
    simp only [f, Finset.sum_add_distrib, ProbDist.sum_eq_one, ← Finset.sum_div,
      h.centered, zero_div, add_zero]
  have eq : (localRow p v (N n)).prob = f n := by
    change (if h : 0 ≤ f n ∧ ∑ y, f n y = 1 then
      (⟨f n, fun y => h.1 y, h.2⟩ : ProbDist Y ℝ) else p).prob = f n
    rw [dite_eq_left hf]
  change 0 < √(N n) at hp
  constructor
  · intro y
    rw [eq]
    exact (hw y).elim (fun hh => iff_of_true hh.2 hh.1) (fun hh => iff_of_false hh.2.ne' hh.1.ne')
  ext y
  rw [drift, eq]
  exact (show √(N n) * (p y + v y / √(N n) - p y) = v y by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hp.ne'])

theorem ordinary_law :
    LocalLaw (fixed P (fun n => localRow p v (N n))) p N P (fun _ => v) := by
  let C := fixed P (fun n => localRow p v (N n))
  have hl : Tendsto (fun x : ℕ × Ω => shifts C p N x.1 x.2) (inProbability P) (𝓝 v) := by
    refine tendsto_const_nhds.congr' ?_
    exact (horizon.eventually h.canonical).mono fun _ hx => hx.2.symm
  refine ⟨h.grows, h.canonical.mono fun n hn => .of_forall fun _ => hn.1,
    (tendsto_inProbability_iff.mp hl).tendstoInDistribution_of_aemeasurable ?_
      aemeasurable_const⟩
  exact fun n => aemeasurable_const (b := drift p (localRow p v (N n)) (N n))

theorem row_limit (y : Y) : Tendsto (fun n => localRow p v (N n) y) atTop (𝓝 (p y)) := by
  have hn := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_iff.mpr h.grows)
  have ht := ((tendsto_const_nhds (x := v y)).div_atTop hn).const_add (p y)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.canonical, hn.eventually_gt_atTop 0] with n he hp
  change 0 < √(N n) at hp
  rw [← congrFun he.2 y]
  simp only [drift, comp_apply]
  field_simp
  ring

theorem clear_limit (y : Y) :
    Tendsto (fun x : ℕ × Ω => clear p ((D x.1).row x.2) y) (inProbability P) (𝓝 (p y)) := by
  have hn := (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_iff.mpr h.grows)).comp
    (horizon (P := P))
  have ht := ((h.limit y).div_atTop hn).const_add (p y)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with x hx
  simp only [comp_apply] at hx ⊢
  rw [drift]
  field_simp
  ring

omit h in
theorem sqrt_change {J : Type*} {l : Filter J} {a b t : J → ℝ} {r d : ℝ} (hp : 0 < r)
    (ha : Tendsto a l (𝓝 r)) (hb : Tendsto b l (𝓝 r))
    (hd : Tendsto (fun j => t j * (a j - b j)) l (𝓝 d)) :
    Tendsto (fun j => t j * (√(a j) - √(b j))) l (𝓝 (d / (√r + √r))) := by
  refine (hd.div (ha.sqrt.add hb.sqrt) (by positivity)).congr' ?_
  filter_upwards [ha.eventually_const_lt hp, hb.eventually_const_lt hp] with j h₁ h₂
  rw [Pi.div_apply, div_eq_iff (by positivity), mul_assoc, mul_comm (_ - √_) (_ + √_),
    ← sq_sub_sq, sq_sqrt h₁.le, sq_sqrt h₂.le]

variable [DecidableEq Y]

theorem ordinary_error (y : Y) :
    Tendsto (fun x : ℕ × Ω => √(N x.1) *
      (√((transform (D x.1) (encode p)).row x.2 (none, y)) -
      √((complete (D x.1) p (localRow p v (N x.1))).row x.2 (none, y))))
      (inProbability P) (𝓝 0) := by
  let R (x : ℕ × Ω) := Marks.total (Marks.rare p ((D x.1).row x.2))
  let C (x : ℕ × Ω) := localRow p v (N x.1)
  let E (x : ℕ × Ω) := (D x.1).row x.2
  have he (x) : ordinary p (E x) y = clear p (E x) y - R x * p y :=
    (add_sub_cancel_right _ _).symm
  simp only [transform, encode_none, complete, ProbDist.prod_apply, marks, record,
    Option.elim_none]
  change Tendsto (fun x => √(N x.1) *
    (√(ordinary p (E x) y) - √((1 - R x) * C x y))) (inProbability P) (𝓝 0)
  rcases (p.nonneg y).eq_or_lt with hy|hy
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [horizon.eventually h.canonical] with x hx
    have hc : C x y = 0 := (hx.1 y).mp hy.symm
    simp [ordinary, hy.symm, hc]
  have hr : Tendsto R (inProbability P) (𝓝 0) := h.rare
  have ha : Tendsto (fun x => ordinary p (E x) y) (inProbability P) (𝓝 (p y)) := by
    simp_rw [he]
    simpa only [zero_mul, sub_zero] using (h.clear_limit y).sub (hr.mul_const (p y))
  have hb := (hr.const_sub 1).mul ((h.row_limit y).comp (horizon (P := P)))
  rw [sub_zero, one_mul] at hb
  have hd := (h.limit y).sub ((hr.const_sub 1).mul_const (v y))
  rw [sub_zero, one_mul, sub_self] at hd
  have ht := sqrt_change (t := fun x => √(N x.1)) hy ha hb (d := 0)
  rw [zero_div] at ht
  apply ht
  refine hd.congr' ?_
  filter_upwards [horizon.eventually h.canonical] with x hx
  have hf : v y = √(N x.1) * (C x y - p y) := (congrFun hx.2 y).symm
  change √(N x.1) * (clear p (E x) y - p y) - (1 - R x) * v y =
    √(N x.1) * (ordinary p (E x) y - (1 - R x) * C x y)
  rw [he, hf]
  ring

theorem arrival_error (z y : Y) :
    Tendsto (fun x : ℕ × Ω => √(N x.1) *
      (√((transform (D x.1) (encode p)).row x.2 (some z, y)) -
      √((complete (D x.1) p (localRow p v (N x.1))).row x.2 (some z, y))))
      (inProbability P) (𝓝 0) := by
  let a (x : ℕ × Ω) := Marks.rare p ((D x.1).row x.2) z
  let C (x : ℕ × Ω) := localRow p v (N x.1)
  simp only [transform, encode_some, complete, ProbDist.prod_apply, marks, record, Option.elim_some]
  change Tendsto (fun x => √(N x.1) *
    (√(a x * p y) - √(a x * C x y))) (inProbability P) (𝓝 0)
  rcases (p.nonneg y).eq_or_lt with hy|hy
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [horizon.eventually h.canonical] with x hx
    have hc : C x y = 0 := (hx.1 y).mp hy.symm
    simp [hy.symm, hc]
  have hd : Tendsto (fun x : ℕ × Ω => √(N x.1) * (C x y - p y))
      (inProbability P) (𝓝 (v y)) := tendsto_const_nhds.congr'
        ((horizon.eventually h.canonical).mono fun x hx => (congrFun hx.2 y).symm)
  have ht := sqrt_change hy ((h.row_limit y).comp (horizon (P := P))) tendsto_const_nhds hd
  have hu := (h.mark_zero z).sqrt.mul ht.neg
  rw [sqrt_zero, zero_mul] at hu
  refine hu.congr fun x => ?_
  have ha : 0 ≤ a x := rare_nonneg _ _ _
  change √(a x) * -(√(N x.1) * (√(C x y) - √(p y))) = _
  rw [sqrt_mul ha, sqrt_mul ha]
  ring

theorem hellinger :
    Tendsto (fun x : ℕ × Ω => N x.1 * ProbDist.hellingerSq
      ((transform (D x.1) (encode p)).row x.2)
      ((complete (D x.1) p (localRow p v (N x.1))).row x.2)) (inProbability P) (𝓝 0) := by
  let A (x : ℕ × Ω) := (transform (D x.1) (encode p)).row x.2
  let B (x : ℕ × Ω) := (complete (D x.1) p (localRow p v (N x.1))).row x.2
  have ht (w : Option Y × Y) : Tendsto (fun x : ℕ × Ω =>
      √(N x.1) * (√(A x w) - √(B x w))) (inProbability P) (𝓝 0) := by
    obtain ⟨_|z, y⟩ := w
    · exact h.ordinary_error y
    exact h.arrival_error z y
  have hu := tendsto_finsetSum Finset.univ (fun w _ => (ht w).pow 2)
  simp only [mul_pow, sq_sqrt (Nat.cast_nonneg _), zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, ← Finset.mul_sum] at hu
  simp only [ProbDist.hellingerSq_eq]
  exact hu

/-- This TV approximation is on a common observation space. There
is no restriction on the distribution or number of marks. -/
theorem approximation :
    Tendsto (fun n => tvDist
      ((transform (D n) (encode p)).replicate (N n)).average
      ((complete (D n) p (localRow p v (N n))).replicate (N n)).average) atTop (𝓝 0) :=
  invisible (D := fun n => transform (D n) (encode p))
    (E := fun n => complete (D n) p (localRow p v (N n))) (N := N) h.hellinger

omit [DecidableEq Y] in
theorem distance_error {E : ℕ → Source Q Y} {w : Y → ℝ}
    (he : RegularPart E p N w)
    (hm : ∀ᶠ n in atTop, ((marks (D n) p).replicate (N n)).average =
      ((marks (E n) p).replicate (N n)).average) :
    Tendsto (fun n => tvDist (observations D N n) (observations E N n) -
      tvDist ((localRow p v (N n)).iid (N n)) ((localRow p w (N n)).iid (N n))) atTop (𝓝 0) := by
  classical
  have hu := h.approximation.add he.approximation
  rw [zero_add] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [hm] with n hn
  rw [Real.norm_eq_abs, ← ancillary (D n) (E n) p _ _ _ hn, observations, observations,
    ← tv_encode (D n) (E n) p]
  generalize ((transform (D n) (encode p)).replicate (N n)).average = a
  generalize ((transform (E n) (encode p)).replicate (N n)).average = b
  generalize ((complete (D n) p (localRow p v (N n))).replicate (N n)).average = c
  generalize ((complete (E n) p (localRow p w (N n))).replicate (N n)).average = d
  rw [abs_le]
  constructor
  · linarith only [tvDist_triangle c a d, tvDist_triangle a b d, tvDist_symm a c]
  linarith only [tvDist_triangle a c b, tvDist_triangle c d b, tvDist_symm b d]

end RegularPart

section Family

variable {I : Type*} [Fintype I] [Nonempty I] {S : I → Type*} [∀ i, MeasurableSpace (S i)]
  {M : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (M i)]
  {D : ∀ i, ℕ → Source (M i) Y} {v : I → Y → ℝ} [Nonempty Y]

def ordinaryPanel (p : ProbDist Y ℝ) (v : I → Y → ℝ) (N : ℕ → ℕ) (n : ℕ) :=
  (⟨fun i => localRow p (v i) (N n)⟩ : Channel I Y ℝ).iid (N n)

def independentPanel (D : ∀ i, ℕ → Source (M i) Y) (p : ProbDist Y ℝ) (v : I → Y → ℝ)
    (N : ℕ → ℕ) (n : ℕ) :=
  productPanel (fun i => D i n) p (fun i => localRow p (v i) (N n)) (N n)

theorem vanishing_deficiency {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)]
    {K L : ∀ n, Channel I (W n) ℝ}
    (h : ∀ i, Tendsto (fun n => tvDist (K n i) (L n i)) atTop (𝓝 0)) :
    Tendsto (fun n => (K n).deficiency (L n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => ∑ i, tvDist (K n i) (L n i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => h i)
  refine squeeze_zero (fun _ => Channel.deficiency_nonneg) (fun n =>
    Channel.simulates_iff_deficiency.mp ?_) he
  classical
  refine ⟨Channel.id, fun i => ?_⟩
  rw [Channel.id_comp, tvDist_symm]
  exact Finset.single_le_sum (fun j _ => tvDist_nonneg (K n j) (L n j)) (Finset.mem_univ i)

variable (hs : ∀ i, RegularPart (D i) p N (v i))

include hs

/-- The whole family can be simulated from the independent product,
and conversely, with uniform error tending to zero. -/
theorem factorization :
    let C := experiment D N
    let F := independentPanel D p v N
    Tendsto (fun n => (C n).deficiency (F n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (F n).deficiency (C n)) atTop (𝓝 0) := by
  classical
  let A (n) := splitPanel (fun i => D i n) p (N n)
  let B (n) := factor (fun i => D i n) p (fun i => localRow p (v i) (N n)) (N n)
  have ht (i) : Tendsto (fun n => tvDist (A n i) (B n i)) atTop (𝓝 0) :=
    (hs i).approximation
  have hu (i) : Tendsto (fun n => tvDist (B n i) (A n i)) atTop (𝓝 0) := by
    simpa only [tvDist_symm (B _ i)] using ht i
  refine ⟨(vanishing_deficiency (K := A) (L := B) ht).congr fun n => ?_,
    (vanishing_deficiency (K := B) (L := A) hu).congr fun n => ?_⟩
  · obtain ⟨ha, hb⟩ := split_equiv (fun i => D i n) p (N n)
    obtain ⟨hc, hd⟩ := factor_equiv (fun i => D i n) p (fun i => localRow p (v i) (N n)) (N n)
    exact le_antisymm (Channel.deficiency_mono hb hd) (Channel.deficiency_mono ha hc)
  obtain ⟨ha, hb⟩ := split_equiv (fun i => D i n) p (N n)
  obtain ⟨hc, hd⟩ := factor_equiv (fun i => D i n) p (fun i => localRow p (v i) (N n)) (N n)
  exact le_antisymm (Channel.deficiency_mono hc ha) (Channel.deficiency_mono hd hb)

/-- The full ordered mark records need only become indistinguishable.
Their sizes can go to infinity. -/
def Shared (D : ∀ i, ℕ → Source (M i) Y) (p : ProbDist Y ℝ) (N : ℕ → ℕ) : Prop :=
  ∀ i j, Tendsto (fun n => tvDist ((marks (D i n) p).replicate (N n)).average
    ((marks (D j n) p).replicate (N n)).average) atTop (𝓝 0)

omit hs [Fintype I] [Nonempty I] [Nonempty Y] in
theorem Shared.of_law (he : ∀ i j, ∀ᶠ n in atTop,
    (M i).map (fun ω => rare p ((D i n).row ω)) =
      (M j).map (fun ω => rare p ((D j n).row ω))) : Shared D p N := by
  intro i j
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he i j] with n hn
  rw [same_law _ _ _ hn, tvDist_self]

omit hs [Nonempty Y] in
theorem trans_limit {A B C : ℕ → Type*}
    [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (C n)]
    [∀ n, Nonempty (B n)] [∀ n, Nonempty (C n)]
    {K : ∀ n, Channel I (A n) ℝ} {L : ∀ n, Channel I (B n) ℝ} {G : ∀ n, Channel I (C n) ℝ}
    (ha : Tendsto (fun n => (K n).deficiency (L n)) atTop (𝓝 0))
    (hb : Tendsto (fun n => (L n).deficiency (G n)) atTop (𝓝 0)) :
    Tendsto (fun n => (K n).deficiency (G n)) atTop (𝓝 0) := by
  have he := ha.add hb
  rw [zero_add] at he
  exact squeeze_zero (fun _ => Channel.deficiency_nonneg)
    (fun n => Channel.deficiency_triangle _ (L n) _) he

omit hs [Fintype I] [Nonempty I] [Nonempty Y] in
theorem tv_prod_right {X : Type*} [Fintype X] (p q : ProbDist Y ℝ) (a : ProbDist X ℝ) :
    tvDist (p.prod a) (q.prod a) = tvDist p q := by
  have he (y : Y) (w : X) :
      |p.prod a (y, w) - q.prod a (y, w)| = |p y - q y| * a w := by
    rw [ProbDist.prod_apply, ProbDist.prod_apply, ← sub_mul, abs_mul, abs_of_nonneg (a.nonneg w)]
  rw [tvDist, tvDist, Fintype.sum_prod_type]
  simp only [he, ← Finset.mul_sum, a.sum_eq_one, mul_one]

omit hs [Nonempty Y] in
/-- A simulation remains valid with the same independent observation
on both sides, even if this second experiment varies with n. -/
theorem prod_cost {U V X : Type*} [Fintype U] [Fintype V] [Nonempty V]
    [Fintype X] [Nonempty X]
    (K : Channel I U ℝ) (L : Channel I V ℝ) (B : Channel I X ℝ) :
    (K.prod B).deficiency (L.prod B) ≤ K.deficiency L := by
  classical
  obtain ⟨T, ht⟩ := (Channel.best_simulation K L).1
  let F : Channel (U × X) (V × X) ℝ :=
    ⟨fun p => (T p.1).prod (ProbDist.dirac p.2)⟩
  have he : F.comp (K.prod B) = (T.comp K).prod B := by
    ext i ⟨v, x⟩
    simp only [Channel.comp_apply, Fintype.sum_prod_type, Channel.prod_apply, F,
      ProbDist.prod_apply, ProbDist.dirac_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  refine Channel.simulates_iff_deficiency.mp ⟨F, fun i => ?_⟩
  rw [he]
  exact (tv_prod_right (L i) (T.comp K i) (B i)).le.trans (ht i)

def recordChannel (D : ∀ i, ℕ → Source (M i) Y) (p : ProbDist Y ℝ)
    (N : ℕ → ℕ) (n : ℕ) :=
  family (fun i => marks (D i n) p) (N n)

variable {U : Type*} [Fintype U] [Nonempty U] {A : Channel I U ℝ}

/-- Replace the full mark record by any finite experiment equivalent
to it in the limit. The ordinary part continues to use all N slots. -/
theorem combine (hm : Channel.LimitExperiment (recordChannel D p N) A) :
    let C := experiment D N
    let F := fun n => A.prod (ordinaryPanel p v N n)
    Tendsto (fun n => (C n).deficiency (F n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (F n).deficiency (C n)) atTop (𝓝 0) := by
  obtain ⟨ha, hb⟩ := factorization hs
  let K := recordChannel D p N
  let B := ordinaryPanel p v N
  refine ⟨trans_limit (L := independentPanel D p v N) ha ?_,
    trans_limit (L := independentPanel D p v N) ?_ hb⟩
  · exact squeeze_zero (fun _ => Channel.deficiency_nonneg)
      (fun n => prod_cost (K n) A (B n)) hm.to_limit
  exact squeeze_zero (fun _ => Channel.deficiency_nonneg)
    (fun n => prod_cost A (K n) (B n)) hm.from_limit

/-- Equivalence of experiments, allowing any downstream decision or
simulator to ignore a common mark record. -/
theorem reduction (hm : Shared D p N) :
    let C := experiment D N
    let F := ordinaryPanel p v N
    Tendsto (fun n => (C n).deficiency (F n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (F n).deficiency (C n)) atTop (𝓝 0) := by
  let Z := independentPanel D p v N
  let E := ordinaryPanel p v N
  let j := Classical.arbitrary I
  let μ (n) := ((marks (D j n) p).replicate (N n)).average
  let K (n) := (⟨fun _ : I => μ n⟩ : Channel I _ ℝ).prod (E n)
  have ht (i) : Tendsto (fun n => tvDist (Z n i) (K n i)) atTop (𝓝 0) :=
    (hm i j).congr fun _ => (tv_prod_right _ _ _).symm
  have hu (i) : Tendsto (fun n => tvDist (K n i) (Z n i)) atTop (𝓝 0) :=
    (ht i).congr fun _ => tvDist_symm _ _
  have h₁ := vanishing_deficiency (K := Z) (L := K) ht
  have h₂ := vanishing_deficiency (K := K) (L := Z) hu
  have hg (n) : (K n).BlackwellDominates (E n) ∧ (E n).BlackwellDominates (K n) :=
    discard (μ n) (fun _ => rfl)
  obtain ⟨h₃, h₄⟩ := factorization hs
  refine ⟨trans_limit (L := Z) h₃ (h₁.congr fun n => ?_),
    trans_limit (L := Z) (h₂.congr fun n => ?_) h₄⟩
  · exact Channel.deficiency_congr (.refl _) (.refl _) (hg n).1 (hg n).2
  exact Channel.deficiency_congr (hg n).1 (hg n).2 (.refl _) (.refl _)

omit hs [Nonempty Y] in
theorem transfer_values {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    [∀ n, Nonempty (A n)] [∀ n, Nonempty (B n)]
    {K : ∀ n, Channel I (A n) ℝ} {L : ∀ n, Channel I (B n) ℝ}
    {f : Channel.Menu I → ℝ}
    (ha : Tendsto (fun n => (K n).deficiency (L n)) atTop (𝓝 0))
    (hb : Tendsto (fun n => (L n).deficiency (K n)) atTop (𝓝 0))
    (hf : Channel.ValueLimit L atTop f) : Channel.ValueLimit K atTop f := by
  intro s
  have hl := (hf s).sub ha
  have hu := hb.add (hf s)
  rw [sub_zero] at hl
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => ?_) (fun n => ?_)
  · exact sub_le_comm.mp ((Channel.Menu.worst (K n) (L n)).2 ⟨s, rfl⟩)
  exact sub_le_iff_le_add.mp ((Channel.Menu.worst (L n) (K n)).2 ⟨s, rfl⟩)

variable {α : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace α] {R : Measure α} [IsProbabilityMeasure R] {Z : α → Y → ℝ}

/-- Integrate a finite experiment and a Gaussian shift independently
conditional on the hidden state. Each output reweights the payoff. -/
def combinedProfile (A : Channel I U ℝ) (p : ProbDist Y ℝ) (M : ∀ i, Measure (S i))
    [∀ i, IsProbabilityMeasure (M i)] (v : I → Y → ℝ)
    (R : Measure α) (Z : α → Y → ℝ) (s : Channel.Menu I) :=
  ∑ a, Local.evaluate p M (fun i _ => v i) R Z
    (reward (fun i x => A i a * s.utility i x))

omit hs [Nonempty I] [Nonempty Y] [Nonempty U] in
theorem optimum_product {U W X : Type*} [Fintype U] [Fintype W] [Fintype X] [Nonempty X]
    (A : Channel I U ℝ) (B : Channel I W ℝ) (u : I → X → ℝ) :
    (A.prod B).optimum u = ∑ a, B.optimum (fun i x => A i a * u i x) := by
  simp only [Channel.optimum_sum, Fintype.sum_prod_type, Channel.prod_apply, mul_assoc,
    mul_left_comm (B _ _) (A _ _)]

omit hs [Fintype I] [Nonempty I] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem canonical_experiment (M : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (M i)]
    (p : ProbDist Y ℝ) (v : I → Y → ℝ) (N : ℕ → ℕ) :
    ordinaryPanel p v N =
      experiment (fun i => fixed (M i) (fun n => localRow p (v i) (N n))) N := by
  funext n
  ext i w
  change _ = (∫ _ : S i, (localRow p (v i) (N n)).iid (N n) w ∂M i)
  rw [integral_const, probReal_univ, one_smul]
  rfl

theorem combined_values (hm : Channel.LimitExperiment (recordChannel D p N) A) (g : Null p R Z) :
    Channel.ValueLimit (experiment D N) atTop (combinedProfile A p M v R Z) := by
  obtain ⟨ha, hb⟩ := combine hs hm
  refine transfer_values (L := fun n => A.prod (ordinaryPanel p v N n)) ha hb ?_
  rw [canonical_experiment M]
  intro s
  simp only [Channel.Menu.value, optimum_product]
  exact tendsto_finsetSum Finset.univ fun a _ => Local.optimum g
    (fun i => (hs i).ordinary_law) (fun i x => A i a * s.utility i x)

/-- Uniform finite decision values on the ordinary scale, even in
the presence of a common and possibly diverging mark count. -/
theorem decisions (hm : Shared D p N) (g : Null p R Z) :
    Channel.ValueLimit (experiment D N) atTop
      (Local.profile p M (fun i _ => v i) R Z) := by
  obtain ⟨ha, hb⟩ := reduction hs hm
  refine transfer_values (L := ordinaryPanel p v N) ha hb ?_
  rw [canonical_experiment M]
  exact Local.values g (fun i => (hs i).ordinary_law)

omit [Nonempty Y] [Fintype I] in
theorem overlap [Finite I] (g : Null p R Z) (i j : I)
    (hm : ∀ᶠ n in atTop, ((marks (D i n) p).replicate (N n)).average =
      ((marks (D j n) p).replicate (N n)).average) :
    Tendsto (fun n => 1 - tvDist (observations (D i) N n) (observations (D j) N n))
      atTop (𝓝 (∫ z, min (gaussian p (Z z) (v i)) (gaussian p (Z z) (v j)) ∂R)) := by
  have hl := Local.overlap_limit g (fun i => (hs i).ordinary_law) i j
  have he (i n) : observations (fixed (M i) (fun k => localRow p (v i) (N k))) N n =
      (localRow p (v i) (N n)).iid (N n) := by
    refine ProbDist.ext (funext fun w => ?_)
    change (∫ _ : S i, (localRow p (v i) (N n)).iid (N n) w ∂M i) = _
    rw [integral_const, probReal_univ, one_smul]
  simp only [he, Local.evaluate, densities, mixture, integral_const, probReal_univ, one_smul] at hl
  have ht := hl.sub ((hs i).distance_error (hs j) hm)
  rw [sub_zero] at ht
  exact ht.congr fun n => by rw [sub_sub_sub_cancel_right]

end Family
end Rati.SLT.Phase.Panel.Mask
