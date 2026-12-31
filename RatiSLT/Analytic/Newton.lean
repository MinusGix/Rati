/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.LogCurve

/-!
# How many logarithmic phase transitions are possible?

For a fixed signed empirical readout, put a point (j,r) at each
nonzero coefficient on the joint innovation span. There are infinitely
many possible Taylor degrees j but only finitely many log powers r.
In each row only its first point can minimize a j + r at a > 0.
Consequently the first surviving order is the lower envelope of a
finite family of affine functions. Each corner consumes at least one
additional log power. With fixed prior weights the number of corners
is bounded by the winning multiplicity minus one. More precisely, the
sum of reduced numerators obeys the same bound, and the sum of
reduced denominators bounds the required Taylor degree from below.

Off this finite set, a fixed-prior decision has asymptotically no
ties or sign changes on any compact positive multiplier interval.
This claim requires at least one surviving coefficient. If all vanish,
the leading poles alone cannot resolve the decision.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Mixed.Newton

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open Pricing

variable {X I : Type*} [MeasurableSpace X] [Fintype I] {q : Measure X}
  {D : I → Basin q} {A : ∀ i, (D i).Atlas} {c : I → ℝ} {g : I → ℕ}
  {a b ρ : ℝ} {p s : ℕ × ℕ} {H : ℕ}

def weight (a : ℝ) (p : ℕ × ℕ) := a * p.1 + p.2

def points (A : ∀ i, (D i).Atlas) (c : I → ℝ) (g : I → ℕ) : Set (ℕ × ℕ) :=
  {p | ¬ Vanishes A c g p.1 p.2}

def rows (A : ∀ i, (D i).Atlas) (c : I → ℝ) (g : I → ℕ) : Set (ℕ × ℕ) :=
  {p | p ∈ points A c g ∧ ∀ j < p.1, Vanishes A c g j p.2}

/-- The Newton polygon is read from below, with positive normal (a,1). -/
def face (A : ∀ i, (D i).Atlas) (c : I → ℝ) (g : I → ℕ) (a : ℝ) :=
  {p ∈ points A c g | ∀ u ∈ points A c g, weight a p ≤ weight a u}

def corners (A : ∀ i, (D i).Atlas) (c : I → ℝ) (g : I → ℕ) :=
  {a : ℝ | 0 < a ∧ ∃ p ∈ face A c g a, ∃ s ∈ face A c g a, p.2 < s.2}

def order (A : ∀ i, (D i).Atlas) (c : I → ℝ) (g : I → ℕ) (a : ℝ) :=
  sInf (weight a '' rows A c g)

/-- A bound on the number of available log powers. -/
def Height (D : I → Basin q) (c : I → ℝ) (g : I → ℕ) (H : ℕ) : Prop :=
  ∀ i, c i ≠ 0 → g i + (D i).m ≤ H

theorem height (D : I → Basin q) (c : I → ℝ) (g : I → ℕ) :
    Height D c g (width D g) := fun i _ => within g D i

theorem column (hp : p ∈ points A c g) :
    ∃ s ∈ rows A c g, s.2 = p.2 ∧ s.1 ≤ p.1 := by
  classical
  have he : ∃ j, ¬ Vanishes A c g j p.2 := ⟨p.1, hp⟩
  exact ⟨(Nat.find he, p.2), ⟨Nat.find_spec he,
    fun _ hj => not_not.mp (Nat.find_min he hj)⟩, rfl, Nat.find_min' he hp⟩

theorem row_injective : InjOn Prod.snd (rows A c g) := by
  rintro ⟨j,r⟩ hp ⟨k,d⟩ hs h
  change r = d at h
  subst d
  rcases lt_trichotomy j k with he | he | he
  · exact (hp.1 (hs.2 j he)).elim
  · exact Prod.ext he rfl
  · exact (hs.1 (hp.2 k he)).elim

theorem below_iff : Below A c g a ρ ↔ ∀ p ∈ points A c g, ρ ≤ weight a p := by
  constructor
  · intro h p hp
    exact le_of_not_gt fun hh => hp (h _ _ hh)
  intro h j r hj
  exact of_not_not fun hv => hj.not_ge (h (j,r) hv)

theorem lower (ha : 0 < a) (hp : p ∈ points A c g) :
    ∃ s ∈ rows A c g, weight a s ≤ weight a p := by
  obtain ⟨s,hs,hr,hj⟩ := column hp
  refine ⟨s, hs, ?_⟩
  unfold weight
  rw [hr]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) ha.le) _

theorem rows_iff (ha : 0 < a) :
    Below A c g a ρ ↔ ∀ p ∈ rows A c g, ρ ≤ weight a p := by
  rw [below_iff]
  refine ⟨fun h p hp => h p hp.1, fun h p hp => ?_⟩
  obtain ⟨s,hs,he⟩ := lower ha hp
  exact (h s hs).trans he

theorem face_iff :
    p ∈ face A c g a ↔ p ∈ points A c g ∧ Below A c g a (weight a p) := by
  simp only [face, mem_ofPred_eq, below_iff]

theorem face_first (hp : p ∈ face A c g a) : First A c g a (weight a p) :=
  ⟨(face_iff.mp hp).2, p.1, p.2, rfl, hp.1⟩

theorem at_weight (hf : First A c g a ρ) (hp : p ∈ points A c g) (he : weight a p = ρ) :
    p ∈ face A c g a :=
  face_iff.mpr ⟨hp, he.symm ▸ hf.below⟩

theorem face_rows (ha : 0 < a) : face A c g a ⊆ rows A c g := by
  intro p hp
  refine ⟨hp.1, fun j hj => ?_⟩
  apply (face_iff.mp hp).2
  exact add_lt_add_left (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hj) ha) _

theorem same_weight (hp : p ∈ face A c g a) (hs : s ∈ face A c g a) :
    weight a p = weight a s := (face_first hp).unique (face_first hs)

theorem ordered (hp : p ∈ face A c g a) (hs : s ∈ face A c g b)
    (ha : 0 < a) (hab : a < b) : s.1 ≤ p.1 ∧ p.2 ≤ s.2 := by
  have hl := hp.2 s hs.1
  have hr := hs.2 p hp.1
  unfold weight at hl hr
  have he : (s.1 : ℝ) ≤ p.1 := by
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hn)]
  exact ⟨Nat.cast_le.mp he, Nat.cast_le (α := ℝ) |>.mp
    (by linarith [mul_le_mul_of_nonneg_left he ha.le])⟩

theorem unique (ha : 0 < a) (hc : a ∉ corners A c g) : (face A c g a).Subsingleton := by
  intro p hp s hs
  apply row_injective (face_rows ha hp) (face_rows ha hs)
  exact le_antisymm (le_of_not_gt fun he => hc ⟨ha, s, hs, p, hp, he⟩)
    (le_of_not_gt fun he => hc ⟨ha, p, hp, s, hs, he⟩)

variable [IsProbabilityMeasure q]

theorem row_bound (h : Height D c g H) (hp : p ∈ points A c g) : p.2 < H := by
  by_contra! he
  refine hp ⟨univ, univ_mem, fun n x _ v => Finset.sum_eq_zero fun i _ => ?_⟩
  by_cases hi : c i = 0
  · rw [hi, zero_div, zero_mul]
  rw [(A i).shifted_zero ((h i hi).trans he), mul_zero]

theorem rows_finite (A : ∀ i, (D i).Atlas) (c : I → ℝ) (g : I → ℕ) : (rows A c g).Finite :=
  Set.Finite.of_injOn (fun _ hp => row_bound (height D c g) hp.1) row_injective
    (Set.finite_Iio (width D g))

theorem rows_card (A : ∀ i, (D i).Atlas) (h : Height D c g H) : (rows A c g).ncard ≤ H := by
  have he : Iio H = (↑(Finset.range H) : Set ℕ) := by ext; simp
  simpa only [he, ncard_coe_finset, Finset.card_range] using
    ncard_le_ncard_of_injOn (s := rows A c g) (t := Iio H) Prod.snd
      (fun _ hp => row_bound h hp.1) row_injective

theorem face_nonempty (ha : 0 < a) (h : (points A c g).Nonempty) :
    (face A c g a).Nonempty := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨p, hp, _⟩ := column hx
  obtain ⟨s, hs, he⟩ := (rows_finite A c g).toFinset.exists_min_image (weight a)
    ⟨p, (rows_finite A c g).mem_toFinset.mpr hp⟩
  refine ⟨s, face_iff.mpr ⟨((rows_finite A c g).mem_toFinset.mp hs).1, (rows_iff ha).mpr ?_⟩⟩
  exact fun t ht => he _ ((rows_finite A c g).mem_toFinset.mpr ht)

omit [IsProbabilityMeasure q] in
theorem order_eq (ha : 0 < a) (hp : p ∈ face A c g a) :
    order A c g a = weight a p :=
  IsLeast.csInf_eq ⟨⟨p, face_rows ha hp, rfl⟩, by
    rintro _ ⟨s, hs, rfl⟩
    exact hp.2 s hs.1⟩

theorem first (ha : 0 < a) (h : (points A c g).Nonempty) :
    First A c g a (order A c g a) := by
  obtain ⟨p,hp⟩ := face_nonempty ha h
  rw [order_eq ha hp]
  exact face_first hp

theorem order_mono (h : (points A c g).Nonempty) : MonotoneOn (order A c g) (Ioi 0) := by
  intro a ha b hb hab
  obtain ⟨p,hp⟩ := face_nonempty hb h
  rw [order_eq hb hp]
  exact ((below_iff.mp (first ha h).below) _ hp.1).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _)) _)

theorem order_concave (h : (points A c g).Nonempty) : ConcaveOn ℝ (Ioi 0) (order A c g) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro a ha b hb u v hu hv he
  have hx : 0 < u • a + v • b := (convex_Ioi (0 : ℝ)) ha hb hu hv he
  obtain ⟨p,hp⟩ := face_nonempty hx h
  rw [order_eq hx hp]
  have hl := below_iff.mp (first ha h).below _ hp.1
  have hr := below_iff.mp (first hb h).below _ hp.1
  simp only [smul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hl hu)
    (mul_le_mul_of_nonneg_left hr hv)).trans_eq ?_
  unfold weight
  linarith only [congrArg (fun t : ℝ => t * p.2) he]

theorem order_continuous (h : (points A c g).Nonempty) : ContinuousOn (order A c g) (Ioi 0) :=
  (order_concave h).continuousOn isOpen_Ioi

/-- Away from a corner the same row wins on a neighborhood. -/
theorem affine (ha : 0 < a) (hc : a ∉ corners A c g) (hp : p ∈ face A c g a) :
    ∀ᶠ b in 𝓝 a, p ∈ face A c g b ∧ order A c g b = weight b p := by
  have he : ∀ᶠ b in 𝓝 a, ∀ s ∈ rows A c g, weight b p ≤ weight b s := by
    refine (rows_finite A c g).eventually_all.mpr fun s hs => ?_
    rcases (hp.2 s hs.1).eq_or_lt with hx | hx
    · have hf := at_weight (face_first hp) hs.1 hx.symm
      rw [unique ha hc hp hf]
      exact .of_forall fun _ => le_rfl
    have hw (v : ℕ × ℕ) : Continuous (fun z => weight z v) := by unfold weight; fun_prop
    exact ((hw p).continuousAt.eventually_lt (hw s).continuousAt hx).mono fun _ h => h.le
  filter_upwards [he, lt_mem_nhds ha] with b hu hb
  have h := face_iff.mpr ⟨hp.1, (rows_iff hb).mpr hu⟩
  exact ⟨h, order_eq hb h⟩

omit [IsProbabilityMeasure q] in
theorem rational (ha : a ∈ corners A c g) :
    ∃ j r : ℕ, 0 < j ∧ 0 < r ∧ a * j = r := by
  obtain ⟨ha, p, hp, s, hs, hr⟩ := ha
  have he := same_weight hp hs
  unfold weight at he
  have hj : s.1 < p.1 := by
    by_contra! hn
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn : (p.1 : ℝ) ≤ s.1) ha.le,
      (Nat.cast_lt.mpr hr : (p.2 : ℝ) < s.2)]
  refine ⟨p.1 - s.1, s.2 - p.2, Nat.sub_pos_of_lt hj, Nat.sub_pos_of_lt hr, ?_⟩
  rw [Nat.cast_sub hj.le, Nat.cast_sub hr.le, mul_sub]
  linarith

/-- Count geometric scales, not roots of a polynomial at one scale.
Distinct corners have disjoint half-open intervals of log powers. -/
theorem bound (A : ∀ i, (D i).Atlas) (h : Height D c g H) :
    (corners A c g).Finite ∧ (corners A c g).ncard ≤ H - 1 := by
  classical
  choose! p hp s hs hlt using
    (show ∀ a ∈ corners A c g, ∃ p ∈ face A c g a, ∃ s ∈ face A c g a, p.2 < s.2 from
      fun _ ha => ha.2)
  have hm : MapsTo (fun a => (s a).2) (corners A c g) (↑(Finset.Ico 1 H) : Set ℕ) :=
    fun a ha => Finset.mem_Ico.mpr
      ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (hlt a ha), row_bound h (hs a ha).1⟩
  have hmono : StrictMonoOn (fun a => (s a).2) (corners A c g) :=
    fun a ha b hb hab => lt_of_le_of_lt ((ordered (hs a ha) (hp b hb) ha.1 hab).2) (hlt b hb)
  exact ⟨Set.Finite.of_injOn hm hmono.injOn (Finset.finite_toSet _),
    (ncard_le_ncard_of_injOn _ hm hmono.injOn).trans_eq (by rw [ncard_coe_finset, Nat.card_Ico])⟩

section Rational

variable {ι : Type*} [Fintype ι] {α : ι → ℚ}

omit [IsProbabilityMeasure q] in
/-- The rise and fall at a rational corner are a positive integer
multiple of the reduced numerator and denominator. This includes
non-adjacent points on a face containing three or more points. -/
theorem step {b : ℚ} (hb : 0 < (b : ℝ)) (hp : p ∈ face A c g (b : ℝ))
    (hs : s ∈ face A c g (b : ℝ)) (hr : p.2 < s.2) :
    ∃ k : ℕ, 0 < k ∧ s.2 - p.2 = k * b.num.toNat ∧ p.1 - s.1 = k * b.den := by
  have he := same_weight hp hs
  unfold weight at he
  have hj : s.1 < p.1 := by
    by_contra! hn
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn : (p.1 : ℝ) ≤ s.1) hb.le,
      (Nat.cast_lt.mpr hr : (p.2 : ℝ) < s.2)]
  let d := p.1 - s.1
  let r := s.2 - p.2
  have hd : 0 < d := Nat.sub_pos_of_lt hj
  have hq : (((r : ℤ) : ℚ) / ((d : ℤ) : ℚ)) = b := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    apply (div_eq_iff (by positivity : (d : ℝ) ≠ 0)).mpr
    unfold d r
    rw [Nat.cast_sub hj.le, Nat.cast_sub hr.le, mul_sub]
    linarith
  obtain ⟨k, hk, hk'⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den (r : ℤ)
    (by positivity : (d : ℤ) ≠ 0)
  rw [hq] at hk hk'
  have hpos : 0 < k :=
    pos_of_mul_pos_left (hk' ▸ (show (0:ℤ) < d by positivity)) (by positivity)
  refine ⟨k.toNat, by omega, ?_, ?_⟩
  · simpa only [Int.toNat_natCast, Int.toNat_mul hpos.le
      (Rat.num_nonneg.mpr (Rat.cast_pos.mp hb).le)] using congrArg Int.toNat hk
  simpa only [Int.toNat_natCast, Int.toNat_mul hpos.le (Int.natCast_nonneg b.den)]
    using congrArg Int.toNat hk'

private theorem lengths {l r cost : ι → ℕ} {L U : ℕ}
    (hl : ∀ i, L ≤ l i) (hr : ∀ i, r i ≤ U)
    (hd : ∀ i j, i ≠ j → r i ≤ l j ∨ r j ≤ l i)
    (he : ∀ i, cost i ≤ r i - l i) : ∑ i, cost i ≤ U - L := by
  let S (i : ι) := Finset.Ico (l i) (r i)
  have hp : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint S := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun t ht ht' => ?_
    have hi := Finset.mem_Ico.mp ht
    have hj := Finset.mem_Ico.mp ht'
    rcases hd i j hij with h | h <;> omega
  have hs : Finset.univ.biUnion S ⊆ Finset.Ico L U := by
    intro t ht
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
    exact Finset.mem_Ico.mpr ⟨(hl i).trans h₁, h₂.trans_le (hr i)⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_biUnion hp, Nat.card_Ico] at hc
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hc
  simpa only [S, Nat.card_Ico] using he i

/-- Each specified rational scale spends its numerator in multiplicity.
Every surviving point on the lowest row has Taylor degree at least the
sum of the denominators. The bounds apply even to a subset of corners. -/
theorem budget (hi : Injective α) (hc : ∀ i, (α i : ℝ) ∈ corners A c g)
    (h : Height D c g H) :
    ∑ i, (α i).num.toNat ≤ H - 1 ∧
      ∀ t ∈ points A c g, (∀ s ∈ points A c g, t.2 ≤ s.2) → ∑ i, (α i).den ≤ t.1 := by
  choose p hp s hs hlt using
    (show ∀ i, ∃ p ∈ face A c g (α i : ℝ), ∃ s ∈ face A c g (α i : ℝ), p.2 < s.2 from
      fun i => (hc i).2)
  choose k hk hr hj using fun i => step (hc i).1 (hp i) (hs i) (hlt i)
  have order (i j : ι) (e : i ≠ j) :
      ((p j).1 ≤ (s i).1 ∧ (s i).2 ≤ (p j).2) ∨
        ((p i).1 ≤ (s j).1 ∧ (s j).2 ≤ (p i).2) := by
    rcases lt_or_gt_of_ne (hi.ne e) with hij | hji
    · exact Or.inl (ordered (hs i) (hp j) (hc i).1 (Rat.cast_lt.mpr hij))
    exact Or.inr (ordered (hs j) (hp i) (hc j).1 (Rat.cast_lt.mpr hji))
  constructor
  · refine lengths (l := fun i => (p i).2) (r := fun i => (s i).2) (L := 0) (U := H - 1)
      (fun i => Nat.zero_le _) (fun i => Nat.le_sub_one_of_lt (row_bound h (hs i).1))
      (fun i j e => (order i j e).imp And.right And.right) ?_
    intro i
    rw [hr]
    exact Nat.le_mul_of_pos_left _ (hk i)
  intro t ht ht'
  have he (i : ι) : (p i).1 ≤ t.1 := by
    have hw := (hp i).2 t ht
    unfold weight at hw
    exact Nat.cast_le (α := ℝ) |>.mp ((mul_le_mul_iff_right₀ (hc i).1).mp
      (by linarith [Nat.cast_le (α := ℝ) |>.mpr (ht' _ (hp i).1)]))
  refine lengths (l := fun i => (s i).1) (r := fun i => (p i).1) (L := 0) (U := t.1)
    (fun i => Nat.zero_le _) he (fun i j e => (order i j e).symm.imp And.left And.left) ?_
  intro i
  rw [hj]
  exact Nat.le_mul_of_pos_left _ (hk i)

end Rational

variable {i : I} {v u : I → ℝ} {y : ℝ}

local notation "W" => active D i v
local notation "G" => delay D i
local notation "C₀" => Coexistence.contrast W u y

omit [IsProbabilityMeasure q] [Fintype I] in
theorem fixed_height (hi : ∀ j, Ahead (D i) (D j)) : Height D C₀ G (D i).m := by
  intro j hj
  have hl : (D i).loss = (D j).loss ∧ (D i).lam = (D j).lam := by
    by_contra hn
    exact hj (by simp [Coexistence.contrast, active, hn])
  have hm : (D j).m ≤ (D i).m := by
    rcases hi j with h | ⟨_, h | h⟩
    · exact (h.1.ne hl.1).elim
    · exact (h.ne hl.2).elim
    exact h.2
  exact (Nat.sub_add_cancel hm).le

/-- Only the winning multiplicity matters, even if other basins
have much larger multiplicities or arbitrarily many parameters. -/
theorem fixed_bound (A : ∀ i, (D i).Atlas) (hi : ∀ j, Ahead (D i) (D j))
    (v u : I → ℝ) (y : ℝ) :
    (corners A (Coexistence.contrast (active D i v) u y) G).Finite ∧
      (corners A (Coexistence.contrast (active D i v) u y) G).ncard ≤ (D i).m - 1 :=
  bound A (fixed_height (v := v) (u := u) (y := y) hi)

theorem band_sum (ha : 0 < a) (hf : First A c g a ρ) {S : Finset (ℕ × ℕ)}
    (hs : (↑S : Set (ℕ × ℕ)) = face A c g a)
    {z : ChartSpace A} (hz : ∀ j r, Vanishes A c g j r → entry A c g j r z = 0) (w : ℝ) :
    band A c g a w ρ z = ∑ p ∈ S, w^p.1 * entry A c g p.1 p.2 z := by
  let T := Finset.range (depth a ρ + 1) ×ˢ Finset.range (width D g)
  have hm (p : ℕ × ℕ) (hp : p ∈ S) : p ∈ face A c g a := hs ▸ (show p ∈ (↑S : Set _) from hp)
  have hv (p : ℕ × ℕ) (hp : p ∈ S) : weight a p = ρ := (face_first (hm p hp)).unique hf
  have hsub : S ⊆ T := by
    intro p hp
    exact Finset.mem_product.mpr ⟨contains _ _ ha (hv p hp).le,
      Finset.mem_range.mpr (row_bound (height D c g) (hm p hp).1)⟩
  let f (p : ℕ × ℕ) := (if weight a p = ρ then w^p.1 else 0) * entry A c g p.1 p.2 z
  have he : band A c g a w ρ z = ∑ p ∈ T, f p := by
    unfold T
    rw [Finset.sum_product]
    rfl
  rw [he, ← Finset.sum_subset hsub (f := f) ?_]
  · exact Finset.sum_congr rfl fun p hp => by simp only [f, ite_eq_left (hv p hp)]
  intro p _ hp
  unfold f
  split_ifs with hh
  · have hv : Vanishes A c g p.1 p.2 := by
      by_contra hn
      exact hp (show p ∈ (↑S : Set _) from hs.symm ▸ at_weight hf (p := p) hn hh)
    rw [hz _ _ hv, mul_zero]
  exact zero_mul _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]
  (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)

include h hiid

theorem support_zeros {z : ChartSpace A} (hz : z ∈ (chartCover A).support μ)
    (j r : ℕ) (hv : Vanishes A c g j r) : entry A c g j r z = 0 :=
  hz (entry A c g j r ⁻¹' {0}) ((chartCover A).closed_preimage
    (regular_entry A c g j r) isClosed_singleton) ((vanishes_iff h hiid j r).mp hv)

/-- Rescaling the temperature multiplier cannot change the sign when
the leading order comes from a single term. -/
theorem single (ha : 0 < a) (hc : a ∉ corners A c g) (hp : p ∈ face A c g a)
    {z : ChartSpace A} (hz : z ∈ (chartCover A).support μ) (w : ℝ) :
    band A c g a w (weight a p) z = w^p.1 * entry A c g p.1 p.2 z := by
  have he : (↑({p} : Finset (ℕ × ℕ)) : Set _) = face A c g a := by
    ext s
    simp only [Finset.mem_coe, Finset.mem_singleton]
    exact ⟨fun hs => hs.symm ▸ hp, fun hs => unique ha hc hs hp⟩
  rw [band_sum ha (face_first hp) he (support_zeros h hiid hz), Finset.sum_singleton]

variable [Nonempty I] {l r : ℝ}

open Axis (hits)

omit [Nonempty I] in
theorem no_roots (ha : 0 < a) (hc : a ∉ corners A C₀ G) (hf : First A C₀ G a ρ)
    (hl : 0 < l) (hm : 0 < ∑ j, anchor D W G j) (r : ℝ) :
    μ (Axis.curve A W G u a y ρ l r ⁻¹' hits l r) = 0 := by
  obtain ⟨j,d,he,hv⟩ := hf.visible
  have hp := at_weight (p := (j,d)) hf hv he
  suffices hh : ∀ᵐ z ∂μ, Axis.curve A W G u a y ρ l r z ∉ hits l r by
    refine measure_mono_null ?_ (ae_iff.mp hh)
    exact fun _ hx h' => h' hx
  filter_upwards [(chartCover A).support_ae (h.regular hiid),
    nonzero h hiid ha one_pos hf] with z hz hn
  rintro ⟨w, hw⟩
  change response A W G 0 u y a w ρ z = 0 at hw
  have hb (t : ℝ) : band A C₀ G a t ρ z = t^j * entry A C₀ G j d z := by
    rw [← he]
    exact single h hiid ha hc hp hz t
  rw [response, hb, div_eq_zero_iff, or_iff_left hm.ne'] at hw
  have ht := pow_pos (hl.trans_le w.property.1) j
  simp only [drift, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero] at hw
  exact hn (by rw [hb, (mul_eq_zero.mp hw).resolve_left ht.ne', mul_zero])

omit h hiid [Nonempty I] [IsProbabilityMeasure q] in
theorem positive_order (ha : 0 < a) (h₀ : Vanishes A c g 0 0) (hf : First A c g a ρ) :
    0 < ρ := by
  obtain ⟨j,d,rfl,hv⟩ := hf.visible
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact (hv h₀).elim
    positivity
  positivity

/-- Away from the finite set of corners, there is with high probability
a single strict decision throughout every compact multiplier interval.
Its sign may still depend on the training sample. -/
theorem stable (hi : ∀ j, Ahead (D i) (D j))
    (ha : 0 < a) (hc : a ∉ corners A C₀ G) (hr : 0 < ρ) (hf : First A C₀ G a ρ)
    (hl : 0 < l) (hlr : l ≤ r) :
    ∀ᶠ x in inProbability P, (∀ w ∈ Icc l r, Axis.reading D Xs v u a x w < y) ∨
      (∀ w ∈ Icc l r, y < Axis.reading D Xs v u a x w) := by
  let F := Axis.path D Xs v u a y ρ l r
  let H := Axis.curve A W G u a y ρ l r
  have ht := Axis.functional_limit h hiid hi ha hr hf.below hl hlr
  have hm := (Pricing.fixed hiid (LogWindow.wbic horizon).basic i v hi ρ).mass
  have hh : μ (H ⁻¹' hits l r) = 0 := no_roots h hiid ha hc hf hl hm r
  have hc' := Axis.closed_hits l r
  have hg : μ.map H (frontier (hits l r)) = 0 :=
    measure_mono_null hc'.frontier_subset (by
      rwa [Measure.map_apply_of_aemeasurable ht.aemeasurable_limit hc'.measurableSet])
  have hp : ∀ᶠ x in inProbability P, F x.1 x.2 ∉ hits l r := by
    have he : Tendsto (fun n => P.real (F n ⁻¹' hits l r)) atTop (𝓝 (μ.real (H ⁻¹' hits l r))) :=
      Axis.event_limit ht hc'.measurableSet hg
    rw [measureReal_def, hh, ENNReal.toReal_zero] at he
    refine eventually_inProbability.mpr fun ε hε => ?_
    filter_upwards [he.eventually_le_const hε] with n hn
    exact (measureReal_mono fun ω hw => not_not.mp hw).trans hn
  filter_upwards [hp, Coexistence.Balance.valid hiid D] with x hx hv
  have hs (w : ℝ) (hw : w ∈ Icc l r) : Axis.reading D Xs v u a x w ≠ y := by
    intro he
    apply hx
    refine ⟨⟨w, hw⟩, ?_⟩
    unfold F
    rw [Axis.path_apply hv]
    simp only [Prod.mk.eta, he, sub_self, mul_zero]
  by_contra! he
  obtain ⟨⟨w, hw, hw'⟩, z, hz, hz'⟩ := he
  obtain ⟨t, ht, ht'⟩ := isPreconnected_Icc.intermediate_value hz hw
    (Axis.continuous hv v u a).continuousOn (show y ∈ Icc _ _ from ⟨hz', hw'⟩)
  exact hs t ht ht'

omit h in
/-- A fixed-prior decision centered at its limit either cancels to
every log order or has at most m-1 possible transition scales. -/
theorem diagram (hi : ∀ j, Ahead (D i) (D j))
    (h₀ : Vanishes A C₀ G 0 0) (he : (points A C₀ G).Nonempty) :
    ∃ S : Set ℝ, S.Finite ∧ S.ncard ≤ (D i).m - 1 ∧
      (∀ a ∈ S, ∃ j r : ℕ, 0 < j ∧ 0 < r ∧ a * j = r) ∧
      ∀ a : ℝ, 0 < a → a ∉ S → ∀ l r : ℝ, 0 < l → l ≤ r →
        ∀ᶠ x in inProbability P, (∀ w ∈ Icc l r, Axis.reading D Xs v u a x w < y) ∨
          (∀ w ∈ Icc l r, y < Axis.reading D Xs v u a x w) := by
  obtain ⟨μ, _, h⟩ := chart_law A hiid
  obtain ⟨h₁, h₂⟩ := fixed_bound A hi v u y
  refine ⟨corners A C₀ G, h₁, h₂, fun _ ha => rational ha, fun _ ha hc _ _ hl hr => ?_⟩
  exact stable h hiid hi ha hc (positive_order ha h₀ (first ha he)) (first ha he) hl hr

/-- A scale is observed if a positive fraction of samples have strict
opposite decisions somewhere in a fixed compact positive interval,
at least along a subsequence. Both multipliers may depend on the data. -/
def Transition (D : I → Basin q) (Xs : ℕ → Ω → X) (P : Measure Ω)
    (v u : I → ℝ) (y a : ℝ) : Prop :=
  0 < a ∧ ∃ l r ε : ℝ, 0 < l ∧ l ≤ r ∧ 0 < ε ∧ ∃ᶠ n in atTop,
    ε < P.real {ω | ∃ s ∈ Icc l r, ∃ t ∈ Icc l r,
      Axis.reading D Xs v u a (n, ω) s < y ∧ y < Axis.reading D Xs v u a (n, ω) t}

omit h in
theorem transition_corner (hi : ∀ j, Ahead (D i) (D j))
    (h₀ : Vanishes A C₀ G 0 0) (he : (points A C₀ G).Nonempty)
    (ht : Transition D Xs P v u y a) : a ∈ corners A C₀ G := by
  obtain ⟨ha, l, r, ε, hl, hr, hε, ht⟩ := ht
  by_contra hc
  obtain ⟨μ, _, h⟩ := chart_law A hiid
  have hf := first ha he
  have hs := stable h hiid hi ha hc (positive_order ha h₀ hf) hf hl hr
  obtain ⟨n, hn, hne⟩ := (ht.and_eventually ((eventually_inProbability.mp hs) ε hε)).exists
  refine (not_lt.mpr ((measureReal_mono ?_).trans hne)) hn
  rintro ω ⟨s, hs, t, ht, hlt, hgt⟩ (h₁ | h₂)
  · exact hgt.not_ge (h₁ t ht).le
  exact hlt.not_ge (h₂ s hs).le

omit h in
/-- A lower bound from observed switches alone. No independence,
joint occurrence or a priori assignment of exposed pairs is needed. -/
theorem transition_budget (hi : ∀ j, Ahead (D i) (D j))
    (h₀ : Vanishes A C₀ G 0 0) (he : (points A C₀ G).Nonempty)
    {ι : Type*} [Fintype ι] {α : ι → ℚ} (hin : Injective α)
    (ht : ∀ k, Transition D Xs P v u y (α k : ℝ)) :
    ∑ k, (α k).num.toNat ≤ (D i).m - 1 ∧
      ∀ t ∈ points A C₀ G, (∀ s ∈ points A C₀ G, t.2 ≤ s.2) → ∑ k, (α k).den ≤ t.1 :=
  budget hin (fun k => transition_corner hiid hi h₀ he (ht k)) (fixed_height hi)

section Joint

variable {J : Type*} {α w ϱ σ : J → ℝ}

/-- All tests are made on the same chart field, potentially at
different scales, powers and signs. -/
def scores (A : ∀ i, (D i).Atlas) (c : I → ℝ) (g : I → ℕ)
    (α w ϱ σ : J → ℝ) (z : ChartSpace A) (j : J) :=
  σ j * band A c g (α j) (w j) (ϱ j) z

omit h hiid [Nonempty I] [IsProbabilityMeasure q] in
theorem regular_scores [Fintype J] (A : ∀ i, (D i).Atlas) (c : I → ℝ) (g : I → ℕ)
    (α w ϱ σ : J → ℝ) : (chartCover A).Regular (scores A c g α w ϱ σ) :=
  fun n => continuousOn_pi.mpr fun j =>
    continuousOn_const.mul (regular_band A c g (α j) (w j) (ϱ j) n)

variable [Finite J]

omit [Nonempty I] in
theorem feasible (c : I → ℝ) (g : I → ℕ) (α w ϱ σ : J → ℝ) :
    0 < μ.real {z | ∀ j, 0 < scores A c g α w ϱ σ z j} ↔
      ∀ V ∈ ae q, ∃ (n : ℕ) (x : Fin n → X), (∀ i, x i ∈ V) ∧
        ∃ v : Fin n → ℝ, ∀ j, 0 < scores A c g α w ϱ σ (∑ i, v i • innovations A (x i)) j := by
  let := Fintype.ofFinite J
  let U := {y : J → ℝ | ∀ j, 0 < y j}
  have ho : IsOpen U := by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have he := h.closed_regular_iff hiid ((chartCover A).closed_preimage
    (regular_scores A c g α w ϱ σ) ho.isClosed_compl)
  rw [lt_iff_le_and_ne, and_iff_right measureReal_nonneg, ne_comm, Ne,
    measureReal_eq_zero_iff]
  simpa only [ae_iff, mem_preimage, mem_compl_iff, mem_ofPred_eq, not_not, U,
    not_forall, not_exists, not_and, not_imp, exists_prop] using not_congr he

/-- An event that reads only the signs of the coordinates, including
any convention for an exact zero. -/
structure SignEvent (U : Set (J → ℝ)) : Prop where
  measurable : MeasurableSet U
  scale : ∀ x d : J → ℝ, (∀ j, 0 < d j) → ((fun j => d j * x j) ∈ U ↔ x ∈ U)

omit h hiid in
theorem SignEvent.positive : SignEvent {x : J → ℝ | ∀ j, 0 < x j} := by
  constructor
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)
  intro x d hd
  exact forall_congr' fun j => mul_pos_iff_of_pos_left (hd j)

omit h hiid in
theorem SignEvent.off_frontier {U : Set (J → ℝ)} (hu : SignEvent U)
    {z : J → ℝ} (hz : ∀ j, z j ≠ 0) : z ∉ frontier U := by
  have he : ∀ᶠ x in 𝓝 z, ∀ j, 0 < x j / z j := by
    refine eventually_all.mpr fun j => ?_
    have ht : Continuous (fun x : J → ℝ => x j / z j) := by fun_prop
    exact (isOpen_lt continuous_const ht).mem_nhds (show 0 < z j / z j by
      rw [div_self (hz j)]
      exact one_pos)
  have hi : ∀ᶠ x in 𝓝 z, x ∈ U ↔ z ∈ U := by
    filter_upwards [he] with x hx
    simpa only [div_mul_cancel₀ _ (hz _)] using hu.scale z (fun j => x j / z j) hx
  rintro ⟨hc,hn⟩
  obtain ⟨_,hx,he⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually hi).exists
  exact hn (mem_interior_iff_mem_nhds.mpr (hi.mono fun _ ha => ha.mpr (he.mp hx)))

variable (hi : ∀ j, Ahead (D i) (D j)) (ha : ∀ j, 0 < α j) (hw : ∀ j, 0 < w j)
  (hr : ∀ j, 0 < ϱ j)

include hi ha hw hr

/-- A joint weak limit, including the dependence between different
logarithmic scales. The common factor rescales back to the units
of signed evidence. -/
theorem joint (hf : ∀ j, Below A C₀ G (α j) (ϱ j)) (σ : J → ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω j => σ j * ((∑ t, anchor D W G t) *
      ((log n)^(ϱ j) * (Axis.reading D Xs v u (α j) (n, ω) (w j) - y)))) atTop
      (scores A C₀ G α w ϱ σ) (fun _ => P) μ := by
  let := Fintype.ofFinite J
  let Y (n : ℕ) (ω : Ω) (j : J) := σ j * ((∑ t, anchor D W G t) *
    ((log n)^(ϱ j) * (Axis.reading D Xs v u (α j) (n, ω) (w j) - y)))
  let f := scores A C₀ G α w ϱ σ
  have hm := (Pricing.fixed hiid (LogWindow.wbic horizon).basic i v hi 1).mass
  refine tendstoInDistribution_of_tendstoInMeasure_sub Y f
    (h.map_regular hiid (regular_scores A C₀ G α w ϱ σ))
    ((tendsto_inProbability_iff (f := fun x => Y x.1 x.2 - f (fields A Xs x.1 x.2))
      (a := 0)).mp (tendsto_pi_nhds.mpr fun j => ?_)) ?_
  · have ht := ((Axis.adaptive (U := fun _ => w j) (r := w j) h hiid hi (ha j) (hr j)
      (hf j) (hw j) (fun _ => ⟨le_rfl, le_rfl⟩)).const_mul
        (∑ t, anchor D W G t)).const_mul (σ j)
    rw [mul_zero, mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [] with x
    simp only [Y, f, scores, Pi.sub_apply, Pi.zero_apply, response, drift, zero_mul,
      mul_zero, Finset.sum_const_zero, add_zero, Prod.mk.eta, mul_sub, mul_div_cancel₀ _ hm.ne']
  intro n
  refine AEMeasurable.of_eval fun j => ?_
  have hp := Coexistence.Window.measurable (D := D) (b := Axis.schedule (α j) (fun _ => w j))
    (d := fun _ => v) hiid (fun t => aemeasurable_const (b := Axis.power (α j) (w j) t))
    (fun _ _ => aemeasurable_const) n
  exact (((((Coexistence.continuous_read u).measurable.comp_aemeasurable hp).sub_const y).const_mul
    ((log n)^(ϱ j))).const_mul _).const_mul _

/-- Any Boolean sign test or choice of tie convention on finitely
many scales and multipliers has the probability prescribed by the
joint field. Common fixed priors throughout. -/
theorem sign_law (hf : ∀ j, First A C₀ G (α j) (ϱ j)) (hs : ∀ j, σ j ≠ 0)
    {U : Set (J → ℝ)} (hu : SignEvent U) :
    Tendsto (fun n => P.real {ω | (fun j =>
      σ j * (Axis.reading D Xs v u (α j) (n, ω) (w j) - y)) ∈ U}) atTop
      (𝓝 ((μ.map (scores A C₀ G α w ϱ σ)).real U)) := by
  let := Fintype.ofFinite J
  let f := scores A C₀ G α w ϱ σ
  have ht := joint h hiid hi ha hw hr (fun j => (hf j).below) σ
  have hz : μ.map f (frontier U) = 0 := by
    rw [Measure.map_apply_of_aemeasurable ht.aemeasurable_limit isClosed_frontier.measurableSet]
    suffices ∀ᵐ z ∂μ, f z ∉ frontier U by simpa [ae_iff, Set.preimage] using this
    filter_upwards [ae_all_iff.mpr fun j => nonzero h hiid (ha j) (hw j) (hf j)] with z hz
    exact hu.off_frontier (fun j => mul_ne_zero (hs j) (hz j))
  have hm := (Pricing.fixed hiid (LogWindow.wbic horizon).basic i v hi 1).mass
  have he := Axis.event_limit ht hu.measurable hz
  rw [measureReal_def, Measure.map_apply_of_aemeasurable ht.aemeasurable_limit hu.measurable]
  refine he.congr' ?_
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
  congr 1
  ext ω
  rw [mem_preimage, mem_ofPred_eq]
  convert! hu.scale (fun j => σ j * (Axis.reading D Xs v u (α j) (n, ω) (w j) - y))
    (fun j => (∑ t, anchor D W G t) * (log n)^(ϱ j))
    (fun j => mul_pos hm (rpow_pos_of_pos hn (ϱ j))) using 2
  funext j
  ring

/-- A finite pattern of strict decisions across different scales has
a limiting probability. The signs in the limit are computed jointly. -/
theorem pattern (hf : ∀ j, First A C₀ G (α j) (ϱ j)) (hs : ∀ j, σ j ≠ 0) :
    Tendsto (fun n => P.real {ω | ∀ j,
      0 < σ j * (Axis.reading D Xs v u (α j) (n, ω) (w j) - y)}) atTop
      (𝓝 (μ.real {z | ∀ j, 0 < scores A C₀ G α w ϱ σ z j})) := by
  let := Fintype.ofFinite J
  have ht := sign_law h hiid hi ha hw hr hf hs SignEvent.positive
  have hm := (h.map_regular hiid (regular_scores A C₀ G α w ϱ σ)).aemeasurable_limit
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hm SignEvent.positive.measurable] at ht
  exact ht

end Joint

end Rati.SLT.Phase.Basin.Mixed.Newton
