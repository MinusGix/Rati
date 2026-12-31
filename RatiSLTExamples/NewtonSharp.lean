/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.ScaleChain
import RatiSLTExamples.SignedDirections

/-!
# Sharp realization of logarithmic switching scales

One binary posterior decision, fixed equal priors, arbitrary increasing
positive rational exponents. Each scale has an independently specified
open interval of positive multipliers. The probability of the requested
simultaneous sign changes on one training sample converges to a strictly
positive number. Off these scales the decision is asymptotically stable.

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

variable [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {Xs : ℕ → Ω → Data C.size} (hiid : IsIIDSample (source C.size) Xs ν)
include hiid

theorem joint_switch (hl : ∀ k, 0 < l k) (hr : ∀ k, l k < r k) :
    ∃ p : ℝ, 0 < p ∧ Tendsto (fun N => ν.real (trials C i c Xs l r N)) atTop (𝓝 p) := by
  let A t := Classical.choice (D t).has_atlas
  obtain ⟨μ,_,h⟩ := chart_law A hiid
  have hf (t : Tests n) : First A (Coexistence.contrast (active D (leader C) 0) (side C) 0)
      (delay D (leader C)) ((C.scale ∘ Prod.fst) t) ((order C ∘ Prod.fst) t) := by
    rw [weights, delays]
    exact first C i c A t.1
  have ht := Newton.pattern (α := C.scale ∘ Prod.fst) (ϱ := order C ∘ Prod.fst)
    (w := multiplier l r) (σ := signAt) h hiid (ahead C i c) (fun t => C.scale_pos t.1)
    (multiplier_pos hl hr) (fun t => order_pos C t.1) hf signAt_ne
  simp only [weights, delays, sub_zero, reading_eq, comp_apply] at ht
  refine ⟨_, ?_, ht⟩
  apply (Newton.feasible h hiid _ _ _ _ _ _).mpr
  intro V hV
  obtain ⟨v,hv⟩ := brackets C i c A hl hr
  exact ⟨C.size, basis, basis_mem hV, v, hv⟩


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

end Rati.SLT.Signal.Cascade
