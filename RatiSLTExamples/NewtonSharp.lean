/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.EdgeCount
import RatiSLT.Phase.ScaleChain
import RatiSLTExamples.SignedDirections

/-!
# Sharp realization of logarithmic switching scales

One binary posterior decision, fixed equal priors, arbitrary increasing
positive rational exponents. Each scale has an independently specified
open interval of positive multipliers. The probability of the requested
simultaneous sign changes on one training sample converges to a strictly
positive number. Off these scales the decision is asymptotically stable.
The switch indicators converge jointly to independent Bernoulli draws
with explicit probabilities given by disjoint products of Gaussians.
The same product law holds for the presence of a tie *anywhere* in
each prescribed interval, including sample-dependent multipliers.
On one event of probability tending to one all these crossings are
unique and simple.

The models are normalized singular normal crossings. They share a
reference prediction, learning coefficient and underlying data. Their
multiplicities descend in integer steps. They may all be realizable
or all strictly misspecified.
-/

noncomputable section
namespace Rati.SLT.Signal.Cascade

open Phase Phase.Basin Phase.Basin.Mixed Phase.Basin.Mixed.Pricing
open Filter Topology Real Set MeasureTheory ProbabilityTheory Function SingularLearningTheory
open Directions

variable {n : ℕ} (C : ScaleChain n)

abbrev Group (n : ℕ) := Fin (n + 1)

abbrev Index := Directions.Index (Group n) C.size

def models (i : ℕ) (j : Group n) := Competition.crossing (C.height j) i true

abbrev experiment (i : ℕ) (c : ℝ) := family (models C i) c C.size

def leader : Index C := (0, fun _ => true)

def side := vote ScaleChain.label C.block

theorem binary (t : Index C) : side C t = 1 ∨ side C t = -1 :=
  Directions.binary ScaleChain.label_sq C.block t

variable (i : ℕ) (c : ℝ)

local notation "D" => experiment C i c

theorem geometry (t : Index C) :
    (D t).lam = Competition.pole i ∧ (D t).m = C.multiplicity t.1 ∧
      (D t).d = C.height t.1 + 2 :=
  ⟨Competition.crossing_lam _ _ _, (Competition.crossing_geometry _ _ _).1, rfl⟩

theorem statistical (hc : 0 ≤ c) (t : Index C) (w) (hw : w ∈ (D t).W) :
    (∀ x, 0 ≤ (D t).p w x) ∧ ∑ x, (D t).p w x = 1 :=
  Directions.statistical _ _ hc w hw

theorem realized (t : Index C) (x : Data C.size) :
    ENNReal.ofReal ((experiment C i 0 t).p (experiment C i 0 t).w₀ x) = source C.size {x} :=
  Directions.realized _ _ x

theorem misspecified (hc : 0 < c) (t : Index C) (w) (hw : w ∈ (D t).W) :
    ∃ x, source C.size {x} = 0 ∧ 0 < (D t).p w x :=
  Directions.misspecified _ _ hc w hw

theorem loss (t : Index C) : (D t).loss = log C.size + log 2 + c := by
  have hs : (D t).reference =ᵐ[source C.size] fun _ =>
      log ((C.size : ℝ)⁻¹ * (exp (-c) / 2)) := by
    filter_upwards [ae_support C.size] with x hx
    rw [show x = (x.1,true,x.2.2) from Prod.ext rfl (Prod.ext hx rfl)]
    exact Directions.reference _ _ _ _ _
  have hk : 0 < (C.size : ℝ) := Nat.cast_pos.mpr (NeZero.pos C.size)
  change -(∫ x, (D t).reference x ∂source C.size) = _
  rw [integral_congr_ae hs, integral_const, probReal_univ, one_smul, log_mul (by positivity)
    (by positivity), log_inv, log_div (exp_pos _).ne' (by norm_num), log_exp]
  ring

theorem ahead (t : Index C) : Ahead (D (leader C)) (D t) := by
  refine Or.inr ⟨Directions.common _ _ _ _ _, Or.inr ?_⟩
  rw [(geometry C i c t).1, (geometry C i c (leader C)).1, (geometry C i c t).2.1,
    (geometry C i c (leader C)).2.1]
  exact ⟨rfl, Nat.succ_le_succ (C.height_le _)⟩

/-- Equal fixed priors. No compensation for the different multiplicities. -/
theorem weights :
    Coexistence.contrast (active D (leader C) 0) (side C) 0 = side C := by
  funext t
  simp [Coexistence.contrast, active, loss, (geometry C i c t).1,
    (geometry C i c (leader C)).1]

theorem delays : delay D (leader C) = C.delay ∘ Prod.fst := by
  funext t
  rw [delay, (geometry C i c t).2.1, (geometry C i c (leader C)).2.1]
  exact C.delay_eq _

def point (j : Group n) := (C.degree j, C.delay j)

def order (k : Fin n) := C.line (C.scale k) k.castSucc

theorem order_pos (k : Fin n) : 0 < order C k := by
  have hd := C.degree_step k
  have hp : 0 < C.degree k.castSucc := by rw [hd]; exact Nat.add_pos_left (C.decrease _) _
  exact add_pos_of_pos_of_nonneg (mul_pos (C.scale_pos k) (Nat.cast_pos.mpr hp))
    (Nat.cast_nonneg _)

def amplitude (j : Group n) :=
  (Fintype.card (Orientation C.size) : ℝ) * atom (models C i j) c (C.degree j) 0

theorem amplitude_pos (j : Group n) : 0 < amplitude C i c j :=
  mul_pos (by positivity) (crossing_pos _ _ _ _)

variable (A : ∀ t, (experiment C i c t).Atlas)

local notation "G" => C.delay ∘ Prod.fst
local notation "P₀" => Newton.points A (side C) G
local notation "S₀" => Newton.corners A (side C) G

theorem face {a : ℝ} (ha : 0 < a) (p : ℕ × ℕ) :
    p ∈ Newton.face A (side C) G a ↔ ∃ j, p = point C j ∧ C.winner a j := by
  have hl (j : Group n) : ScaleChain.label j ≠ 0 :=
    left_ne_zero_of_mul (show ScaleChain.label j * ScaleChain.label j ≠ 0 by
      rw [ScaleChain.label_sq]; exact one_ne_zero)
  have he := Directions.face_iff C.independent A hl
    (fun _ => crossing_pos _ _ _ _) ha (p := p)
  simpa only [side, C.block_card, point, ScaleChain.winner, ScaleChain.line] using he

theorem pair_face (k : Fin n) :
    Newton.face A (side C) G (C.scale k) = {point C k.castSucc, point C k.succ} := by
  ext p
  rw [face C i c A (C.scale_pos k)]
  simp only [C.pair, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨j,rfl,(rfl | rfl)⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  rintro (rfl | rfl)
  · exact ⟨_, rfl, Or.inl rfl⟩
  exact ⟨_, rfl, Or.inr rfl⟩

theorem first (k : Fin n) : First A (side C) G (C.scale k) (order C k) := by
  apply Newton.face_first (p := point C k.castSucc)
  rw [pair_face]
  exact mem_insert _ _

theorem corners : S₀ = range C.scale := by
  ext a
  constructor
  · rintro ⟨ha,p,hp,s,hs,hlt⟩
    obtain ⟨j,rfl,hj⟩ := (face C i c A ha p).mp hp
    obtain ⟨t,rfl,ht⟩ := (face C i c A ha s).mp hs
    obtain ⟨k,rfl⟩ := C.necessary hj ht (C.delay_strict.lt_iff_lt.mp hlt)
    exact ⟨k,rfl⟩
  rintro ⟨k,rfl⟩
  refine ⟨C.scale_pos k, point C k.castSucc, ?_, point C k.succ, ?_,
    C.delay_strict Fin.castSucc_lt_succ⟩
  · rw [pair_face]; exact mem_insert _ _
  rw [pair_face]; exact Or.inr rfl

theorem corner_count : (S₀).ncard = n := by
  rw [corners, Set.ncard_range_of_injective C.increasing.injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem lowest : (C.degree 0, 0) ∈ Newton.points A (side C) G := by
  have hl : ScaleChain.label (0 : Group n) ≠ 0 := by simp [ScaleChain.label]
  have hh := present C.independent A 0 hl (crossing_pos _ _ _ _)
  simpa only [C.block_card, side, show C.delay 0 = 0 by simp [ScaleChain.delay]] using hh

theorem centered (hn : 0 < n) : Vanishes A (side C) G 0 0 := by
  let k : Fin n := ⟨0, hn⟩
  exact (first C i c A k).below 0 0 (by simpa using order_pos C k)

/-- Both lower bounds in the general transition theorem are attained
in the same experiment, for every rational scale list. -/
theorem efficient (α : Fin n → ℚ) (ha : ∀ k, 0 < α k) (hs : StrictMono α)
    (A : ∀ t, (experiment (ScaleChain.ofRat α ha hs) i c t).Atlas) :
    let C := ScaleChain.ofRat α ha hs
    let F := experiment C i c
    let g := delay F (leader C)
    let u := Coexistence.contrast (active F (leader C) 0) (side C) 0
    (F (leader C)).m = (∑ k, (α k).num.toNat) + 1 ∧
      (∑ k, (α k).den, 0) ∈ Newton.points A u g ∧
      Newton.corners A u g = range (fun k => (α k : ℝ)) := by
  let T := ScaleChain.ofRat α ha hs
  dsimp only
  rw [delays, weights, (geometry T i c (leader T)).2.1,
    show (leader T).1 = 0 from rfl, T.height_sum, corners]
  refine ⟨rfl, ?_, rfl⟩
  have ht := lowest T i c A
  rw [ScaleChain.degree, ScaleChain.tail_zero] at ht
  exact ht

theorem sharp (n i : ℕ) (c : ℝ)
    (A : ∀ t, (experiment (ScaleChain.unit n) i c t).Atlas) :
    let C := ScaleChain.unit n
    let m := (experiment C i c (leader C)).m
    m = n + 1 ∧
      (Newton.corners A (side C) (delay (experiment C i c) (leader C))).ncard = m - 1 := by
  let T := ScaleChain.unit n
  have he : (experiment T i c (leader T)).m = n + 1 :=
    (geometry T i c (leader T)).2.1.trans (ScaleChain.unit_height n)
  dsimp only
  rw [he, delays, corner_count, Nat.add_sub_cancel]
  exact ⟨rfl,rfl⟩

/-- The actual leading polynomial on the span used for the
positivity test, including both signed amplitudes. -/
theorem exposed (v : Fin C.size → ℝ) (k : Fin n) (w : ℝ) :
    band A (side C) G (C.scale k) w (order C k) (direction A v) =
      C.pairValue (amplitude C i c) v k w := by
  have hp (j : Group n) :
      entry A (side C) G (C.degree j) (C.delay j) (direction A v) =
        ScaleChain.label j * C.magnitude (amplitude C i c) v j := by
    simpa only [C.block_card, ScaleChain.magnitude, amplitude, side, mul_assoc] using
      direction_value C.independent A ScaleChain.label j v
  let S : Finset (ℕ × ℕ) := {point C k.castSucc, point C k.succ}
  have hs : (↑S : Set _) = Newton.face A (side C) G (C.scale k) := by
    rw [pair_face]; simp [S]
  have hd : point C k.castSucc ≠ point C k.succ := fun he =>
    (C.delay_strict (Fin.castSucc_lt_succ (i := k))).ne (congrArg Prod.snd he)
  rw [Newton.band_sum (C.scale_pos k) (first C i c A k) hs (direction_zero A v)]
  unfold S
  rw [Finset.sum_pair hd]
  simp only [point, hp, ScaleChain.pairValue, ScaleChain.term]

/-- The two endpoints of each requested interval are read on
one shared posterior path. -/
abbrev Tests (n : ℕ) := Fin n × Bool

def multiplier (l r : Fin n → ℝ) (t : Tests n) := if t.2 then r t.1 else l t.1

def signAt (t : Tests n) :=
  if t.2 then ScaleChain.label t.1.castSucc else ScaleChain.label t.1.succ

theorem signAt_ne (t : Tests n) : signAt t ≠ 0 := by
  unfold signAt ScaleChain.label
  split_ifs <;> exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

variable {l r : Fin n → ℝ}

theorem multiplier_pos (hl : ∀ k, 0 < l k) (hr : ∀ k, l k < r k) (t : Tests n) :
    0 < multiplier l r t := by
  unfold multiplier
  split_ifs
  · exact (hl _).trans (hr _)
  exact hl _

/-- A simultaneous witness on empirical directions. -/
theorem brackets (hl : ∀ k, 0 < l k) (hr : ∀ k, l k < r k) :
    ∃ v : Fin C.size → ℝ, ∀ t : Tests n,
      0 < Newton.scores A (side C) G (C.scale ∘ Prod.fst) (multiplier l r)
        (order C ∘ Prod.fst) signAt (direction A v) t := by
  obtain ⟨v,hv⟩ := C.brackets (amplitude_pos C i c) hl hr
  refine ⟨v, ?_⟩
  rintro ⟨k,b⟩
  simp only [Newton.scores, comp_apply, exposed]
  cases b
  · exact (hv k).1
  exact (hv k).2

variable {Ω : Type*}

/-- Posterior mass of a single fixed set of basins. -/
def positive (Xs : ℕ → Ω → Data C.size) (x : ℕ × Ω) (β : ℝ) :=
  ∑ t ∈ Finset.univ.filter (fun t => side C t = 1), posterior (Basin.energies D β Xs x) t

theorem reading_eq (Xs : ℕ → Ω → Data C.size) (a : ℝ) (x : ℕ × Ω) (w : ℝ) :
    Axis.reading D Xs 0 (side C) a x w =
      2 * positive C i c Xs x (Axis.power a w x.1) - 1 := by
  simp only [Axis.reading, Coexistence.read, Coexistence.empirical, Axis.schedule, add_zero,
    positive, Finset.sum_filter]
  let p := posterior (Basin.energies D (Axis.power a w x.1) Xs x)
  conv_rhs => rhs; rw [← p.sum_eq_one]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  change side C t * p t = 2 * (if side C t = 1 then p t else 0) - p t
  rcases binary C t with h | h <;> rw [h] <;> norm_num
  ring

/-- Strictly opposite majorities at the endpoints of every prescribed
interval, with the alternating order specified by the chain. -/
def trials (Xs : ℕ → Ω → Data C.size) (l r : Fin n → ℝ) (N : ℕ) :=
  {ω | ∀ t : Tests n, 0 < signAt t * (2 * positive C i c Xs (N, ω)
    (Axis.power (C.scale t.1) (multiplier l r t) N) - 1)}

/-- Centered posterior masses at the two endpoints of every interval. -/
def readings (Xs : ℕ → Ω → Data C.size) (l r : Fin n → ℝ)
    (N : ℕ) (ω : Ω) (t : Tests n) :=
  2 * positive C i c Xs (N, ω) (Axis.power (C.scale t.1) (multiplier l r t) N) - 1

/-- The corresponding leading monomials after cancellation. -/
def leading (l r : Fin n → ℝ) (z : Fin C.size → ℝ) (t : Tests n) :=
  C.pairValue (amplitude C i c) z t.1 (multiplier l r t)

variable [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {Xs : ℕ → Ω → Data C.size} (hiid : IsIIDSample (source C.size) Xs ν)
include hiid

theorem sign_law (hl : ∀ k, 0 < l k) (hr : ∀ k, l k < r k)
    {σ : Tests n → ℝ} (hs : ∀ t, σ t ≠ 0) {U : Set (Tests n → ℝ)} (hu : Newton.SignEvent U) :
    Tendsto (fun N => ν.real {ω | (fun t => σ t * readings C i c Xs l r N ω t) ∈ U}) atTop
      (𝓝 ((normals C.size).real {z | (fun t => σ t * leading C i c l r z t) ∈ U})) := by
  let A t := Classical.choice (D t).has_atlas
  obtain ⟨μ,_,h⟩ := chart_law A hiid
  have hf (t : Tests n) : First A (Coexistence.contrast (active D (leader C) 0) (side C) 0)
      (delay D (leader C)) ((C.scale ∘ Prod.fst) t) ((order C ∘ Prod.fst) t) := by
    rw [weights, delays]
    exact first C i c A t.1
  have ht := Newton.sign_law (α := C.scale ∘ Prod.fst) (ϱ := order C ∘ Prod.fst)
    (w := multiplier l r) h hiid (ahead C i c) (fun t => C.scale_pos t.1)
    (multiplier_pos hl hr) (fun t => order_pos C t.1) hf hs hu
  simp only [weights, delays, sub_zero, reading_eq, comp_apply] at ht
  have he := score_law h hiid ScaleChain.label C.block C.delay (C.scale ∘ Prod.fst)
    (multiplier l r) (order C ∘ Prod.fst) σ
  have hm := (represents A ScaleChain.label C.block C.delay).continuous_scores
    (C.scale ∘ Prod.fst) (multiplier l r) (order C ∘ Prod.fst) σ
  dsimp only at he
  unfold side at ht
  rw [he, measureReal_def, Measure.map_apply hm.measurable hu.measurable] at ht
  have eq : (Newton.scores A (side C) G (C.scale ∘ Prod.fst) (multiplier l r)
      (order C ∘ Prod.fst) σ ∘ direction A) =
      (fun z t => σ t * leading C i c l r z t) := by
    funext z t
    simp only [comp_apply, Newton.scores, exposed, leading]
  unfold side at eq
  rw [eq] at ht
  exact ht

omit hiid

open GaussianProducts (chance factor)

def spread (_ : Fin C.size) := ((C.size : ℝ)⁻¹).toNNReal

theorem spread_ne (k : Fin C.size) : spread C k ≠ 0 :=
  (toNNReal_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos C.size)))).ne'

/-- The window of values of the Gaussian product corresponding to
a bracket on multipliers. The endpoints reverse. -/
def window (l r : Fin n → ℝ) (k : Fin n) :=
  Ioo (C.threshold (amplitude C i c) k (r k)) (C.threshold (amplitude C i c) k (l k))

def switchChance (l r : Fin n → ℝ) (k : Fin n) :=
  chance (spread C) (C.layer k) (window C i c l r k)

theorem sign_half (k : Fin n) : chance (spread C) (C.layer k) (Ioi 0) = 1 / 2 := by
  let M := normals C.size
  let f := factor (C.layer k)
  have hm := (GaussianProducts.continuous (C.layer k)).measurable
  have : IsProbabilityMeasure (M.map f) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have he := symmetric_half (μ := M.map f)
    (GaussianProducts.symmetric (spread C) (C.layer_nonempty k))
    ((GaussianProducts.equivalent (spread_ne C) (C.layer_nonempty k)).1 (measure_singleton _))
  rw [measureReal_def, Measure.map_apply hm measurableSet_Ioi] at he
  exact he

theorem chance_bounds (hl : ∀ k, 0 < l k) (hr : ∀ k, l k < r k) (k : Fin n) :
    switchChance C i c l r k ∈ Ioo 0 (1/2) := by
  have he := C.threshold_strict (amplitude_pos C i c) k
    (show l k ∈ Ioi 0 from hl k) ((hl k).trans (hr k)) (hr k)
  refine ⟨GaussianProducts.positive (spread_ne C) (C.layer_nonempty k) he, ?_⟩
  rw [← sign_half C k]
  exact GaussianProducts.interval_lt (spread_ne C) (C.layer_nonempty k)
    (C.threshold_pos (amplitude_pos C i c) k ((hl k).trans (hr k)))

include hiid

/-- Exact limiting probability of the prescribed alternating pattern. -/
theorem product_limit (hl : ∀ k, 0 < l k) (hr : ∀ k, l k < r k) :
    Tendsto (fun N => ν.real (trials C i c Xs l r N)) atTop
      (𝓝 (∏ k, switchChance C i c l r k)) := by
  have ht := sign_law C i c hiid hl hr signAt_ne Newton.SignEvent.positive
  have he : {z | ∀ t : Tests n, 0 < signAt t * leading C i c l r z t} =
      {z | ∀ k, factor (C.layer k) z ∈ window C i c l r k} := by
    ext z
    simp only [mem_ofPred_eq, Prod.forall, Bool.forall_bool]
    exact C.all_oriented (amplitude_pos C i c) z hl (fun k => (hl k).trans (hr k))
  change Tendsto _ _ (𝓝 ((normals C.size).real
    {z | ∀ t : Tests n, 0 < signAt t * leading C i c l r z t})) at ht
  rw [he] at ht
  have hj := GaussianProducts.joint (spread C) C.layers (U := window C i c l r)
    (fun _ => measurableSet_Ioo)
  exact ht.mono_right (le_of_eq (congrArg (𝓝 ·) hj))

theorem joint_switch (hl : ∀ k, 0 < l k) (hr : ∀ k, l k < r k) :
    ∃ p : ℝ, 0 < p ∧ Tendsto (fun N => ν.real (trials C i c Xs l r N)) atTop (𝓝 p) :=
  ⟨_, Finset.prod_pos (fun k _ => (chance_bounds C i c hl hr k).1),
    product_limit C i c hiid hl hr⟩

omit [IsProbabilityMeasure ν] in
theorem measurable (l r : Fin n → ℝ) (N : ℕ) :
    NullMeasurableSet (trials C i c Xs l r N) ν := by
  let U := {f : Tests n → ℝ | ∀ t, 0 < f t}
  have ho : IsOpen U := by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun t => isOpen_lt continuous_const (continuous_apply t)
  have hm : AEMeasurable (fun ω (t : Tests n) => signAt t * Axis.reading D Xs 0 (side C)
      (C.scale t.1) (N, ω) (multiplier l r t)) ν := by
    refine AEMeasurable.of_eval fun t => ?_
    have hp := Coexistence.Window.measurable («D» := D)
      (b := Axis.schedule (C.scale t.1) (fun _ => multiplier l r t)) (d := fun _ => 0) hiid
      (fun s => aemeasurable_const (b := Axis.power (C.scale t.1) (multiplier l r t) s))
      (fun _ _ => aemeasurable_const) N
    exact ((Coexistence.continuous_read (side C)).measurable.comp_aemeasurable hp).const_mul _
  simp only [reading_eq] at hm
  exact hm.nullMeasurable ho.measurableSet

omit hiid [IsProbabilityMeasure ν] [MeasurableSpace Ω] in
theorem crossed {N : ℕ} {ω : Ω} (hx : ω ∈ trials C i c Xs l r N) (k : Fin n) :
    let f := Axis.reading D Xs 0 (side C) (C.scale k) (N, ω)
    (f (l k) < 0 ∧ 0 < f (r k)) ∨ (f (r k) < 0 ∧ 0 < f (l k)) := by
  let f := Axis.reading D Xs 0 (side C) (C.scale k) (N, ω)
  have hl : 0 < ScaleChain.label k.succ * f (l k) := by
    unfold f
    rw [reading_eq]
    exact hx (k, false)
  have hr : 0 < ScaleChain.label k.castSucc * f (r k) := by
    unfold f
    rw [reading_eq]
    exact hx (k, true)
  rw [ScaleChain.label_succ, neg_mul, neg_pos] at hl
  rcases mul_neg_iff.mp hl with h | h <;> rcases mul_pos_iff.mp hr with h' | h'
  · exact Or.inl ⟨h.2, h'.2⟩
  · exact (h.1.not_ge h'.1.le).elim
  · exact (h'.1.not_ge h.1.le).elim
  exact Or.inr ⟨h'.2, h.2⟩

omit hiid [IsProbabilityMeasure ν] [MeasurableSpace Ω] in
theorem root {N : ℕ} {ω : Ω} (hv : ∀ t, (D t).Valid Xs (N, ω))
    (hlr : ∀ k, l k < r k) (hx : ω ∈ trials C i c Xs l r N) (k : Fin n) :
    ∃ w ∈ Ioo (l k) (r k),
      positive C i c Xs (N, ω) (Axis.power (C.scale k) w N) = 1 / 2 := by
  let f := Axis.reading D Xs 0 (side C) (C.scale k) (N, ω)
  have hc : Continuous f := Axis.continuous hv 0 (side C) (C.scale k)
  have hz : 0 ∈ f '' Ioo (l k) (r k) := by
    rcases crossed C i c hx k with h | h
    · exact intermediate_value_Ioo (hlr k).le hc.continuousOn h
    exact intermediate_value_Ioo' (hlr k).le hc.continuousOn h
  obtain ⟨w,hw,he⟩ := hz
  unfold f at he
  rw [reading_eq] at he
  exact ⟨w, hw, by dsimp only at he; linarith⟩

/-- With asymptotically positive probability the posterior has at
least n distinct ties, in specified order at disjoint scales. -/
theorem simultaneous (hl : ∀ k, 0 < l k) (hr : ∀ k, l k < r k) :
    ∃ p : ℝ, 0 < p ∧ Tendsto (fun N => ν.real (trials C i c Xs l r N)) atTop (𝓝 p) ∧
      ∀ᶠ N in atTop, ∀ᵐ ω ∂ν, ω ∈ trials C i c Xs l r N →
        ∃ β : Fin n → ℝ, StrictAnti β ∧ ∀ k, β k ∈
          Ioo (Axis.power (C.scale k) (l k) N) (Axis.power (C.scale k) (r k) N) ∧
            positive C i c Xs (N, ω) (β k) = 1 / 2 := by
  obtain ⟨p,hp,ht⟩ := joint_switch C i c hiid hl hr
  refine ⟨p, hp, ht, ?_⟩
  filter_upwards [Profile.log_top.eventually (C.separate hl (fun k => (hr k).le)),
    eventually_gt_atTop 1] with N hs hn
  filter_upwards [ae_all_iff.mpr fun t => (D t).ae_valid hiid] with ω hv hx
  choose w hw he using root C i c (fun t => hv t N) hr hx
  let β := fun k => Axis.power (C.scale k) (w k) N
  have hb (k : Fin n) : β k ∈
      Ioo (Axis.power (C.scale k) (l k) N) (Axis.power (C.scale k) (r k) N) :=
    ⟨Axis.power_strict _ hn (hl k).le ((hl k).trans (hw k).1).le (hw k).1,
      Axis.power_strict _ hn ((hl k).trans (hw k).1).le ((hl k).trans (hr k)).le (hw k).2⟩
  exact ⟨β, fun a b hab => (hb b).2.trans ((hs a b hab).trans (hb a).1),
    fun k => ⟨hb k, he k⟩⟩


/-- Conversely no other fixed positive exponent can support switches
within a compact interval of positive multipliers. -/
theorem off_scale (hn : 0 < n) {a L R : ℝ} (ha : 0 < a) (hα : a ∉ range C.scale)
    (hL : 0 < L) (hR : L ≤ R) :
    ∀ᶠ x in inProbability ν,
      (∀ w ∈ Icc L R, positive C i c Xs x (Axis.power a w x.1) < 1 / 2) ∨
      (∀ w ∈ Icc L R, 1 / 2 < positive C i c Xs x (Axis.power a w x.1)) := by
  let A t := Classical.choice (D t).has_atlas
  obtain ⟨μ,_,h⟩ := chart_law A hiid
  let u := Coexistence.contrast (active D (leader C) 0) (side C) 0
  let g := delay D (leader C)
  have hc : a ∉ Newton.corners A u g := by
    rwa [show u = side C from weights C i c, show g = G from delays C i c, corners]
  have hp : (Newton.points A u g).Nonempty := by
    rw [show u = side C from weights C i c, show g = G from delays C i c]
    exact ⟨_, lowest C i c A⟩
  have hz : Vanishes A u g 0 0 := by
    rw [show u = side C from weights C i c, show g = G from delays C i c]
    exact centered C i c A hn
  have hf := Newton.first ha hp
  have he := Newton.stable (v := 0) (u := side C) (y := 0) h hiid (ahead C i c)
    ha hc (Newton.positive_order ha hz hf) hf hL hR
  simp only [reading_eq] at he
  filter_upwards [he] with x hx
  rcases hx with hlt | hgt
  · exact Or.inl fun w hw => by linarith [hlt w hw]
  exact Or.inr fun w hw => by linarith [hgt w hw]


/-- Every corner, and only a corner, is a transition of the actual
posterior. A scale may be detected even on a subsequence with both
endpoints chosen adaptively. -/
theorem transitions (hn : 0 < n) (a : ℝ) :
    Newton.Transition D Xs ν 0 (side C) 0 a ↔ a ∈ range C.scale := by
  constructor
  · intro ht
    let A t := Classical.choice (D t).has_atlas
    rw [← corners C i c A, ← delays C i c]
    have hz := centered C i c A hn
    have hp := lowest C i c A
    rw [← delays C i c, ← weights C i c] at hz hp
    have hc := Newton.transition_corner hiid (ahead C i c) hz ⟨_, hp⟩ ht
    rwa [weights] at hc
  rintro ⟨k,rfl⟩
  obtain ⟨p,hp,ht⟩ := joint_switch C i c hiid (l := fun _ => 1) (r := fun _ => 2)
    (fun _ => one_pos) (fun _ => one_lt_two)
  refine ⟨C.scale_pos k, 1, 2, p/2, one_pos, one_le_two, half_pos hp, ?_⟩
  refine ((ht.eventually (lt_mem_nhds (half_lt_self hp))).mono fun N hN => ?_).frequently
  refine lt_of_lt_of_le hN (measureReal_mono ?_)
  intro ω hω
  rcases crossed C i c hω k with h | h
  · exact ⟨1, left_mem_Icc.mpr one_le_two, 2, right_mem_Icc.mpr one_le_two, h⟩
  exact ⟨2, right_mem_Icc.mpr one_le_two, 1, left_mem_Icc.mpr one_le_two, h⟩

omit hiid

/-- On each sample, record the subset of scales showing opposite
majorities at the specified endpoints. Ignore the orientation. -/
def switches (y : Tests n → ℝ) (k : Fin n) : Bool :=
  if y (k,false) * y (k,true) < 0 then true else false

theorem switch_event (U : Set (Fin n → Bool)) : Newton.SignEvent (switches ⁻¹' U) := by
  have hm : Measurable (switches (n := n)) :=
    Measurable.of_eval fun k =>
      Measurable.ite (measurableSet_lt ((measurable_pi_apply (k,false)).mul
        (measurable_pi_apply (k,true))) measurable_const) measurable_const measurable_const
  refine ⟨hm (Set.toFinite U).measurableSet, fun x d hd => ?_⟩
  have he : switches (fun j => d j * x j) = switches x := by
    funext k
    have h := mul_pos (hd (k,false)) (hd (k,true))
    have hr {s : ℝ} : d (k,false) * d (k,true) * s < 0 ↔ s < 0 := by
      simpa using (mul_lt_mul_iff_right₀ h (b := s) (c := 0))
    rw [switches, switches, mul_mul_mul_comm]
    simp only [hr]
  simp only [mem_preimage, he]

open scoped Classical in
def inWindow (l r : Fin n → ℝ) (k : Fin n) (x : ℝ) : Bool :=
  if x ∈ window C i c l r k then true else false

theorem window_measurable (l r : Fin n → ℝ) (k : Fin n) :
    Measurable (inWindow C i c l r k) :=
  Measurable.ite measurableSet_Ioo measurable_const measurable_const

def hits (l r : Fin n → ℝ) (k : Fin n) (z : Fin C.size → ℝ) :=
  inWindow C i c l r k (factor (C.layer k) z)

theorem hits_measurable (l r : Fin n → ℝ) (k : Fin n) : Measurable (hits C i c l r k) :=
  (window_measurable C i c l r k).comp (GaussianProducts.continuous _).measurable

theorem independent (l r : Fin n → ℝ) :
    iIndepFun (hits C i c l r) (normals C.size) :=
  (GaussianProducts.independent (spread C) C.layers).comp (inWindow C i c l r)
    (window_measurable C i c l r)

abbrev bitLaw (l r : Fin n → ℝ) (k : Fin n) := (normals C.size).map (hits C i c l r k)

instance (l r : Fin n → ℝ) (k : Fin n) : IsProbabilityMeasure (bitLaw C i c l r k) :=
  (Measure.isProbabilityMeasure_map_iff
    (hits_measurable C i c l r k).aemeasurable).mpr inferInstance

theorem bit_probability (l r : Fin n → ℝ) (k : Fin n) :
    (bitLaw C i c l r k).real {true} = switchChance C i c l r k := by
  rw [measureReal_def, bitLaw, Measure.map_apply (hits_measurable C i c l r k)
    (measurableSet_singleton _)]
  have he : hits C i c l r k ⁻¹' {true} = factor (C.layer k) ⁻¹' window C i c l r k := by
    ext z
    simp [hits, inWindow]
  rw [he]
  rfl

theorem switch_ae (hl : ∀ k, 0 < l k) (hr : ∀ k, l k < r k) :
    ∀ᵐ z ∂normals C.size, switches (leading C i c l r z) =
      fun k => hits C i c l r k z := by
  filter_upwards [GaussianProducts.all_nonzero (spread_ne C)] with z hz
  funext k
  change (if C.pairValue (amplitude C i c) z k (l k) *
      C.pairValue (amplitude C i c) z k (r k) < 0 then true else false) = _
  apply Bool.eq_iff_iff.mpr
  simp only [hits, inWindow, Bool.ite_false_right, Bool.and_true, decide_eq_true_eq]
  exact C.opposite_iff (amplitude_pos C i c) k (hl k) (hr k)
    (Finset.prod_ne_zero_iff.mpr fun s _ => hz s)

include hiid in
/-- The empirical switch indicators are asymptotically independent.
This identifies the limit for *every* event on the vector of indicators,
including the event of switching at precisely a specified subset. -/
theorem subset_law (hl : ∀ k, 0 < l k) (hr : ∀ k, l k < r k) (U : Set (Fin n → Bool)) :
    Tendsto (fun N => ν.real {ω | switches (readings C i c Xs l r N ω) ∈ U}) atTop
      (𝓝 ((Measure.pi (bitLaw C i c l r)).real U)) := by
  have ht := sign_law C i c hiid hl hr (σ := fun _ => 1) (fun _ => one_ne_zero) (switch_event U)
  simp only [one_mul, mem_preimage] at ht
  have hm : Measurable (fun z k => hits C i c l r k z) :=
    Measurable.of_eval (hits_measurable C i c l r)
  have he := (independent C i c l r).map_fun_eq_pi_map
    (fun k => (hits_measurable C i c l r k).aemeasurable)
  unfold bitLaw
  rw [← he, measureReal_def, Measure.map_apply hm (Set.toFinite U).measurableSet]
  refine ht.mono_right (le_of_eq (congrArg (𝓝 ·) (measureReal_congr ?_)))
  filter_upwards [switch_ae C i c hl hr] with z hz
  simp [hz]

theorem joint_bounds (hn : 0 < n) (hl : ∀ k, 0 < l k) (hr : ∀ k, l k < r k) :
    (∏ k, switchChance C i c l r k) ∈ Ioo 0 ((1/2 : ℝ)^n) := by
  have hp := chance_bounds C i c hl hr
  refine ⟨Finset.prod_pos fun k _ => (hp k).1, ?_⟩
  have he : ∏ _k : Fin n, (1/2 : ℝ) = (1/2 : ℝ)^n := by simp
  rw [← he]
  exact Finset.prod_lt_prod_of_nonempty₀ (fun k _ => (hp k).1) (fun k _ => (hp k).2)
    ⟨⟨0,hn⟩, Finset.mem_univ _⟩

/-- Positive multiplier ranges may grow at different rates. The limit
here is taken *after* the large-sample limit for each fixed range. -/
theorem widen {t : ℕ → Fin n → ℝ} (hp : ∀ N k, 0 < t N k)
    (hm : ∀ k, Monotone fun N => t N k) (ht : ∀ k, Tendsto (fun N => t N k) atTop atTop) :
    Tendsto (fun N => ∏ k, switchChance C i c (fun j => (t N j)⁻¹) (t N) k)
      atTop (𝓝 ((1/2 : ℝ)^n)) := by
  have he : ∏ _k : Fin n, (1/2 : ℝ) = (1/2 : ℝ)^n := by simp
  rw [← he]
  refine tendsto_finsetProd _ fun k _ => ?_
  rw [← sign_half C k]
  let B := amplitude C i c
  have hb : ∀ j, 0 < B j := amplitude_pos C i c
  have hd := (tendsto_pow_atTop (C.decrease k).ne').comp (ht k)
  have hs := (C.threshold_strict hb k).antitoneOn
  refine GaussianProducts.exhaust (v := spread C)
    (l := fun N => C.threshold B k (t N k)) (r := fun N => C.threshold B k (t N k)⁻¹)
    (fun a b h => hs (hp a k) (hp b k) (hm k h))
    (fun a b h => hs (inv_pos.mpr (hp b k)) (inv_pos.mpr (hp a k))
      ((inv_le_inv₀ (hp b k) (hp a k)).mpr (hm k h)))
    (fun N => C.threshold_pos hb k (hp N k)) ?_ ?_ (C.layer k)
  · exact (hd.atTop_mul_const (hb k.castSucc)).const_div_atTop (B k.succ)
  refine (hd.const_mul_atTop (div_pos (hb k.succ) (hb k.castSucc))).congr fun N => ?_
  simp only [comp_apply, ScaleChain.threshold, inv_pow, div_eq_mul_inv, mul_inv, inv_inv]
  ring

include hiid in
/-- Exact supremum of limiting probabilities of simultaneous switches
in fixed positive brackets. Every finite bracket lies strictly below
this value when the chain is nonempty. -/
theorem supremum (hn : 0 < n) :
    IsLUB {p : ℝ | ∃ l r : Fin n → ℝ, (∀ k, 0 < l k) ∧ (∀ k, l k < r k) ∧
      Tendsto (fun N => ν.real (trials C i c Xs l r N)) atTop (𝓝 p)} ((1/2 : ℝ)^n) := by
  constructor
  · rintro p ⟨l,r,hl,hr,ht⟩
    rw [tendsto_nhds_unique ht (product_limit C i c hiid hl hr)]
    exact (joint_bounds C i c hn hl hr).2.le
  intro b hb
  let t := fun (N : ℕ) (_ : Fin n) => (N:ℝ) + 2
  have hp (N k) : 1 < t N k := by unfold t; linarith [Nat.cast_nonneg (α := ℝ) N]
  have ht (k) : Tendsto (fun N => t N k) atTop atTop :=
    tendsto_atTop_mono (fun N => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hm (k) : Monotone fun N => t N k :=
    fun _ _ h => add_le_add_left (Nat.cast_le.mpr h) _
  refine le_of_tendsto (widen C i c (t := t) (fun N k => zero_lt_one.trans (hp N k)) hm ht)
    (Eventually.of_forall fun N => ?_)
  have hl (k) := inv_pos.mpr (zero_lt_one.trans (hp N k))
  have hr (k) := (inv_lt_one_of_one_lt₀ (hp N k)).trans (hp N k)
  exact hb ⟨_, _, hl, hr, product_limit C i c hiid hl hr⟩

theorem edge (k : Fin n) :
    Newton.Edge A (Coexistence.contrast (active D (leader C) 0) (side C) 0)
      (delay D (leader C)) (C.scale k) (C.degree k.succ) (C.fall k) := by
  rw [weights, delays]
  refine ⟨C.scale_pos k, C.decrease k, C.delay k.castSucc, C.delay k.succ, ?_⟩
  rw [pair_face]
  simp only [point, C.degree_step, Nat.add_comm (C.fall k)]

open scoped Classical in
/-- Record a tie if the actual posterior is exactly balanced at
*some* power in the interval. -/
def ties (Xs : ℕ → Ω → Data C.size) (l r : Fin n → ℝ) (N : ℕ) (ω : Ω) (k : Fin n) : Bool :=
  if ∃ w ∈ Icc (l k) (r k),
    positive C i c Xs (N, ω) (Axis.power (C.scale k) w N) = 1/2 then true else false

include hiid

/-- One high-probability event recovers the entire tie set from two
evaluations per scale. No interior search is required. -/
theorem detect_all (hl : ∀ k, 0 < l k) (hr : ∀ k, l k ≤ r k) :
    ∀ᶠ x in inProbability ν, switches (readings C i c Xs l r x.1 x.2) =
      ties C i c Xs l r x.1 x.2 := by
  let A t := Classical.choice (D t).has_atlas
  have he (x : ℝ) : 2 * x - 1 = 0 ↔ x = 1/2 := by constructor <;> intro he <;> linarith
  filter_upwards [eventually_all.mpr fun k =>
    (edge C i c A k).endpoints hiid (ahead C i c) (hl k) (hr k)] with x hx
  funext k
  apply Bool.eq_iff_iff.mpr
  simp only [switches, ties, Bool.ite_false_right, Bool.and_true, decide_eq_true_eq]
  simpa [readings, multiplier, reading_eq, he] using (hx k).symm

/-- Any Boolean event about the intervals containing ties has the
same product limit as its two-endpoint test. -/
theorem tie_subset_law (hl : ∀ k, 0 < l k) (hr : ∀ k, l k < r k) (U : Set (Fin n → Bool)) :
    Tendsto (fun N => ν.real {ω | ties C i c Xs l r N ω ∈ U}) atTop
      (𝓝 ((Measure.pi (bitLaw C i c l r)).real U)) := by
  refine Contact.probability_transfer ?_ (subset_law C i c hiid hl hr U)
  filter_upwards [detect_all C i c hiid hl fun k => (hr k).le] with x hx
  simp only [hx]


/-- The posterior mass curve on one scale. -/
def curve (Xs : ℕ → Ω → Data C.size) (x : ℕ × Ω) (k : Fin n) (w : ℝ) :=
  positive C i c Xs x (Axis.power (C.scale k) w x.1)

/-- A full count specification. A set bit means exactly one simple
half-mass crossing in the interior. A clear bit excludes every tie. -/
def counts (Xs : ℕ → Ω → Data C.size) (l r : Fin n → ℝ)
    (x : ℕ × Ω) (bits : Fin n → Bool) : Prop :=
  ∀ k, if bits k then Newton.Edge.Simple (curve C i c Xs x k) (l k) (r k) (1/2)
    else ∀ w ∈ Icc (l k) (r k), curve C i c Xs x k w ≠ 1/2

omit hiid [MeasurableSpace Ω] [IsProbabilityMeasure ν] in
private theorem simple {f : ℝ → ℝ} {l r : ℝ} :
    Newton.Edge.Simple (fun w => 2 * f w - 1) l r 0 ↔ Newton.Edge.Simple f l r (1/2) := by
  have he (x : ℝ) : 2 * x - 1 = 0 ↔ x = 1/2 := by constructor <;> intro he <;> linarith
  simp only [Newton.Edge.Simple, he, deriv_sub_const, deriv_const_mul_field,
    mul_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, true_and]

theorem count_spec (hl : ∀ k, 0 < l k) (hr : ∀ k, l k ≤ r k) :
    ∀ᶠ x in inProbability ν, ∀ bits, counts C i c Xs l r x bits ↔
      bits = switches (readings C i c Xs l r x.1 x.2) := by
  let A t := Classical.choice (D t).has_atlas
  filter_upwards [eventually_all.mpr fun k => (edge C i c A k).simple_iff hiid
    (ahead C i c) (hl k) (hr k), detect_all C i c hiid hl hr] with x hx hd bits
  rw [hd, funext_iff, counts]
  refine forall_congr' fun k => ?_
  have h := hx k
  have he (z : ℝ) : 2 * z - 1 = 0 ↔ z = 1/2 := by constructor <;> intro he <;> linarith
  have ht : Axis.reading D Xs 0 (side C) (C.scale k) x =
      fun w => 2 * curve C i c Xs x k w - 1 := funext (reading_eq C i c Xs _ x)
  rw [ht, simple] at h
  simp only [he] at h
  cases bits k
  · simp [ties, curve]
  rw [ite_eq_left rfl, h]
  simp [ties, curve]

/-- The joint law for *exact* empirical crossing counts at prescribed
scales. The event excludes every extra tie, even arbitrarily close to
the unique simple crossing counted on a selected scale. -/
theorem count_law (hl : ∀ k, 0 < l k) (hr : ∀ k, l k < r k) (U : Set (Fin n → Bool)) :
    Tendsto (fun N => ν.real {ω | ∃ b ∈ U, counts C i c Xs l r (N, ω) b}) atTop
      (𝓝 ((Measure.pi (bitLaw C i c l r)).real U)) := by
  refine Contact.probability_transfer ?_ (subset_law C i c hiid hl hr U)
  filter_upwards [count_spec C i c hiid hl fun k => (hr k).le] with x hx
  simp [hx]

end Rati.SLT.Signal.Cascade
