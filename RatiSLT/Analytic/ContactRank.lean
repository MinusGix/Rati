/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.NearestFace
import RatiSLT.Analytic.JointExclusion

/-!
# The rank test for simultaneous displacement of a finite group

At positive hull distance d, write tₐ for log log n times the
difference between the normalized reference excursion and d.
If the nearest face spans at most four directions, all tₐ exceed
any constant infinitely often. Otherwise their minimum tends to
minus infinity.

For exclusion we test only the frame of a nearest mixture. For
recurrence we extend that frame by the residual scores. The strict
direction from the nearest-face theorem makes the loose coordinates
work for all unsupported ties at once.
-/

noncomputable section
namespace Rati.SLT.Phase.Stream.LIL

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

namespace Hull

open Rati.Math

variable {A I J X Ω : Type*} [Fintype A] [MeasurableSpace X] {q : Measure X}
  [IsProbabilityMeasure q] {G : A → X → ℝ} {u : Simplex A} {F : I → X → ℝ}
  {Y : J → X → ℝ} {i : I} {K : ℝ} {n : ℕ} {z : ℕ → X}

/-- The walk can simultaneously overshoot the common threshold by
arbitrarily large multiples of the short scale. -/
def Displaces (d : ℝ) (y : ℕ → A → ℝ) :=
  ∀ K : ℝ, ∃ᶠ n in atTop, ∀ a, K < time n * (y n a - d)

/-- At least one member retains a diverging safety margin at every
late date. Its identity can change. -/
def Resists (d : ℝ) (y : ℕ → A → ℝ) :=
  ∀ K : ℝ, ∀ᶠ n in atTop, ∃ a, time n * (y n a - d) < -K

structure ContactLaw (q : Measure X) (G : A → X → ℝ) (y : ℕ → A → ℝ) : Prop where
  displaces : 0 < width q G → contactRank q G ≤ 4 → Displaces (width q G) y
  resists : 0 < width q G → 5 ≤ contactRank q G → Resists (width q G) y

omit [Fintype A] in
theorem Resists.not_displaces {d : ℝ} {y : ℕ → A → ℝ} (H : Resists d y) :
    ¬ Displaces d y := by
  intro h
  obtain ⟨n,hn,a,ha⟩ := ((h 0).and_eventually (H 0)).exists
  linarith only [hn a,ha]

omit [IsProbabilityMeasure q] in
theorem ContactLaw.iff {y : ℕ → A → ℝ} (H : ContactLaw q G y) (hd : 0 < width q G) :
    Displaces (width q G) y ↔ contactRank q G ≤ 4 :=
  ⟨fun h => le_of_not_gt fun hr => (H.resists hd hr).not_displaces h,H.displaces hd⟩

/-! ## From individual inequalities to an orthogonal corridor -/

omit [IsProbabilityMeasure q] in
private theorem radial_average (hd : 0 < width q G) (u : Simplex A) (z : ℕ → X) (n : ℕ) :
    ∑ a, u.1 a * (time n * (reading (G a) n z - width q G)) =
      width q G * (time n * (reading (normalScore q G u) n z - 1)) := by
  unfold normalScore
  rw [reading_scale,reading_combination]
  simp only [vector,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    mul_left_comm (u.1 _) (time n), ← Finset.mul_sum, u.2.2]
  field_simp

private theorem weighted_bound {t : A → ℝ} {d x : ℝ} (hd : 0 < d) (hK : 0 ≤ K)
    (hm : ∑ a, u.1 a * t a = d * x) (ht : ∀ a, -K ≤ t a) :
    -K / d ≤ x ∧ ∀ a, |u.1 a * t a| ≤ d * |x| + K := by
  have hu (a) : 0 ≤ u.1 a * (t a + K) :=
    mul_nonneg (u.2.1 a) (by linarith only [ht a])
  have hs : ∑ a, u.1 a * (t a + K) = d * x + K := by
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,u.2.2,one_mul, hm]
  constructor
  · rw [div_le_iff₀ hd]
    linarith only [hs,Finset.sum_nonneg (s := Finset.univ) fun a _ => hu a]
  intro a
  have he := (Finset.single_le_sum (fun b _ => hu b) (Finset.mem_univ a)).trans_eq hs
  have hw : u.1 a ≤ 1 := (Finset.single_le_sum (fun b _ => u.2.1 b)
    (Finset.mem_univ a)).trans_eq u.2.2
  exact abs_le.mpr (by
    constructor <;> linarith only [he,hu a,mul_le_mul_of_nonneg_right hw hK,
      mul_nonneg (u.2.1 a) hK, mul_le_mul_of_nonneg_left (le_abs_self x) hd.le,
      mul_nonneg hd.le (abs_nonneg x)])

theorem Nearest.radial_eq (hG : ∀ a, Score q (G a)) (H : Nearest q G u)
    (hd : 0 < width q G) (a : A) :
    cross q (weighted G u a) (normalScore q G u) = u.1 a * width q G := by
  have he := H.weighted_gap hG hd a
  unfold gap at he
  unfold weighted
  rw [cross_left_scale]
  linarith only [he]

private theorem tangent {w : A → ℝ} (hG : ∀ a, Score q (G a)) (H : Nearest q G u)
    (hd : 0 < width q G)
    (hp : cross q (combination (weighted G u) w) (normalScore q G u) = 0) :
    time n * reading (combination (weighted G u) w) n z =
      ∑ a, w a * (u.1 a * (time n * (reading (G a) n z - width q G))) := by
  rw [cross_combination (weighted_score hG u) (score_normal hG u)] at hp
  simp_rw [H.radial_eq hG hd] at hp
  rw [weighted_combination,reading_combination]
  calc
    _ = time n * (∑ a, w a * u.1 a * reading (G a) n z -
          ∑ a, w a * (u.1 a * width q G)) := by rw [hp,sub_zero]; rfl
    _ = _ := by
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring

variable [Fintype I] (hG : ∀ a, Score q (G a)) (H : Full q G u)
  (B : ScoreFrame q (weighted G u) F) (hi : F i = normalScore q G u)
  (hd : 0 < width q G)

include hG H B hi hd in
omit [Fintype I] in
private theorem corridor [Finite I] (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ (z : ℕ → X) (n : ℕ),
      (∀ a, -K ≤ time n * (reading (G a) n z - width q G)) →
      Joint.Corridor i C n (vector F z n) := by
  let _ := Fintype.ofFinite I
  choose w hw using fun j => show ∃ v, combination (weighted G u) v = F j from
    B.generated j
  let L := ∑ j, ∑ a, |w j a|
  let d := width q G
  let C := K / d + L * (d + K)
  have hd' : 0 < d := hd
  have hL : 0 ≤ L := by unfold L; positivity
  have hC₁ : K / d ≤ C := le_add_of_nonneg_right (by positivity)
  have hC₂ : L * (d + K) ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C,fun z n ht => ?_⟩
  let x := time n * (reading (normalScore q G u) n z - 1)
  obtain ⟨hx,hs⟩ := weighted_bound hd hK (radial_average hd u z n) ht
  constructor
  · rw [vector,hi]
    exact (neg_le_neg hC₁).trans (by rw [← neg_div]; exact hx)
  intro j hj
  have hp : cross q (combination (weighted G u) (w j)) (normalScore q G u) = 0 := by
    rw [hw,← hi,B.perp _ _ hj]
  rw [vector,vector,hi,← hw j,tangent hG H.nearest hd hp]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_mul (w j _)]
  refine (Finset.sum_le_sum (fun a _ =>
    mul_le_mul_of_nonneg_left (hs a) (abs_nonneg (w j a)))).trans ?_
  rw [← Finset.sum_mul]
  have hl : ∑ a, |w j a| ≤ L :=
    Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun a _ => abs_nonneg (w k a))
      (Finset.mem_univ j)
  change _ * (d * |x| + K) ≤ C * (1 + |x|)
  refine (mul_le_mul hl (show d * |x| + K ≤ (d + K) * (1 + |x|) from
    by linarith only [hd',mul_nonneg hK (abs_nonneg x)]) (by positivity) hL).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hC₂ (by positivity)

variable [MeasurableSpace Ω] {P : Measure Ω} {Xs : ℕ → Ω → X}

include hG H B hi hd in
theorem Full.resists (hiid : IsIIDSample q Xs P) (hr : 5 ≤ Fintype.card I) :
    ∀ᵐ ω ∂P, Resists (width q G) (vector G (fun t => Xs t ω)) := by
  filter_upwards [Joint.exclusion hiid B.toOrthonormalScores hr i] with ω he K
  obtain ⟨C,hC⟩ := corridor hG H B hi hd (abs_nonneg K)
  filter_upwards [he C] with n hn
  by_contra! hh
  exact hn (hC _ _ fun a => (neg_le_neg (le_abs_self K)).trans (hh a))

/-! ## Choosing targets for the residual directions -/

def residual (q : Measure X) (F : I → X → ℝ) (G : A → X → ℝ) (a : A) :=
  remainder q F (G a)

variable [Fintype J] (E : ScoreFrame q (residual q F G) Y)

include B hG in
theorem residual_score (a : A) : Score q (residual q F G a) := B.rem_score (hG a)

include B hG E in
omit [Fintype J] in
private theorem orthogonal : OrthonormalScores q (Sum.elim F Y) := by
  apply B.join E.toOrthonormalScores
  intro k j
  obtain ⟨v,hv⟩ := E.generated j
  change combination (residual q F G) v = _ at hv
  rw [← hv,cross_comm,cross_combination (residual_score hG B) (B.score _)]
  exact Finset.sum_eq_zero fun a _ => by
    rw [residual,B.rem_perp (hG a),mul_zero]

include B hG in
private theorem inactive {a : A} (ha : 0 < u.1 a) (f : X → ℝ) :
    cross q (residual q F G a) f = 0 := by
  have hc : Covered q F (G a) := by
    intro h hh he
    have hp := B.covers a h hh he
    unfold weighted at hp
    rw [cross_left_scale] at hp
    exact (mul_eq_zero.mp hp).resolve_left ha.ne'
  have hz : residual q F G a =ᵐ[q] 0 := by
    filter_upwards [B.expand (hG _) hc] with x hx
    exact sub_eq_zero.mpr hx
  rw [cross_congr hz]
  simp [cross]

include hG H B hi hd E in
private theorem centers [Nonempty A] : ∃ b : J → ℝ, ∀ a, gap q G u a = 0 →
    30 * (∑ j, |cross q (residual q F G a) (Y j)|) ≤
      ∑ j, cross q (residual q F G a) (Y j) * b j := by
  obtain ⟨h,hh,_,hp⟩ := H.push hG B hi hd
  have hs (a) : ∀ᶠ c : ℝ in atTop, gap q G u a = 0 →
      30 * (∑ j, |cross q (residual q F G a) (Y j)|) ≤
        c * cross q (residual q F G a) h := by
    by_cases he : gap q G u a = 0
    · rcases (u.2.1 a).eq_or_lt with hu|hu
      · have hx : 0 < cross q (residual q F G a) h := hp a he hu.symm
        exact ((tendsto_id.atTop_mul_const hx).eventually_ge_atTop _).mono fun _ hv _ => hv
      exact Eventually.of_forall fun c _ => by simp [inactive hG B hu]
    exact Eventually.of_forall fun _ hg => (he hg).elim
  obtain ⟨c,hc⟩ := (eventually_all.mpr hs).exists
  refine ⟨fun j => cross q (Y j) h * c,fun a ha => (hc a ha).trans_eq ?_⟩
  rw [cross_congr (E.expansion (residual_score hG B) a),projection,
    cross_combination E.score hh,mul_comm,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => mul_assoc ..

include hG H B hi hd E in
private theorem targets [Nonempty A] :
    ∃ b : J → ℝ, ∀ᶠ n in atTop, ∀ a,
      30 * (∑ j, |cross q (residual q F G a) (Y j)|) ≤ height n * gap q G u a +
        ∑ j, cross q (residual q F G a) (Y j) * b j := by
  obtain ⟨b,hb⟩ := centers hG H B hi hd E
  refine ⟨b,eventually_all.mpr fun a => ?_⟩
  rcases (H.nearest.gap_nonneg hG hd a).eq_or_lt with ha|ha
  · exact Eventually.of_forall fun _ => by rw [← ha,mul_zero,zero_add]; exact hb a ha.symm
  exact (tendsto_atTop_add_const_right _ _ (height_top.atTop_mul_const ha)).eventually_ge_atTop _

private theorem control_loose {e b y : J → ℝ} {δ h : ℝ} (hh : 0 < h)
    (he : 30 * (∑ j, |e j|) ≤ h * δ + ∑ j, e j * b j)
    (hy : ∀ j, |h * y j - b j| ≤ 30) : 0 ≤ δ + ∑ j, e j * y j := by
  have hp (j) : e j * b j - h * (e j * y j) ≤ 30 * |e j| := by
    have hr := mul_le_mul_of_nonneg_left (hy j) (abs_nonneg (e j))
    rw [← abs_mul] at hr
    linarith only [(abs_le.mp hr).1]
  have hu := Finset.sum_le_sum (s := Finset.univ) fun j _ => hp j
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at hu
  apply nonneg_of_mul_nonneg_right _ hh
  linarith only [hu,he]

private theorem control_tight {e y : I → ℝ} {d t k : ℝ} (hd : 0 < d)
    (he : d ≤ e i) (hk : 0 ≤ k) (h : k < t * (y i - 1))
    (hy : ∀ j, j ≠ i → |t * y j| ≤ 14) :
    d * k - 14 * (∑ j, |e j|) ≤ t * ((∑ j, e j * y j) - e i) := by
  classical
  have hp (j) : (if j = i then d * k + t * e i else 0) - 14 * |e j| ≤
      t * (e j * y j) := by
    split
    · subst j
      linarith only [abs_nonneg (e i),
        mul_le_mul he h.le hk (hd.le.trans he)]
    rename_i hj
    have ht := mul_le_mul_of_nonneg_left (hy _ hj) (abs_nonneg (e j))
    rw [← abs_mul] at ht
    linarith only [(abs_le.mp ht).1]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => hp j
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ i)] at hs
  linarith only [hs]

/-- Coordinates in the support frame are tight. All other
coordinates in the joint frame use the standard-deviation scale. -/
def constrained (I J : Type*) [Fintype I] :=
  Finset.univ.map (Function.Embedding.inl : I ↪ I ⊕ J)

@[simp] theorem constrained_card (I J : Type*) [Fintype I] :
    (constrained I J).card = Fintype.card I := by simp [constrained]

omit [Fintype J] in
@[simp] theorem constrained_left (i : I) : Sum.inl i ∈ constrained I J :=
  Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

omit [Fintype J] in
@[simp] theorem constrained_right (j : J) : Sum.inr j ∉ constrained I J := by
  intro h
  obtain ⟨_,_,h⟩ := Finset.mem_map.mp h
  cases h

omit [IsProbabilityMeasure q] in
private theorem coefficients {a : A} (ht : 0 < time n) (hh : 0 < height n)
    (hd : 0 < width q G) (h₁ : width q G ≤ cross q (G a) (F i)) {k : ℕ} {b : J → ℝ}
    (hi : F i = normalScore q G u)
    (hk : K + 14 * (∑ j, |cross q (G a) (F j)|) < width q G * k)
    (hb : 30 * (∑ j, |cross q (residual q F G a) (Y j)|) ≤ height n * gap q G u a +
      ∑ j, cross q (residual q F G a) (Y j) * b j)
    (he : reading (residual q F G a) n z =
      ∑ j, cross q (residual q F G a) (Y j) * reading (Y j) n z)
    (hv : Joint.VisitAt (Sum.inl i) (constrained I J) (Sum.elim 0 b) k n
      (vector (Sum.elim F Y) z n)) :
    K < time n * (reading (G a) n z - width q G) := by
  have hll (j) : |height n * reading (Y j) n z - b j| ≤ 30 := by
    simpa only [vector,Sum.elim_inr] using hv.loose (Sum.inr j) (constrained_right j)
  have hl := control_loose (b := b) (e := fun j => cross q (residual q F G a) (Y j))
    (y := fun j => reading (Y j) n z) hh hb hll
  have hr := control_tight (t := time n) (i := i) (e := fun j => cross q (G a) (F j))
    (y := fun j => reading (F j) n z) hd h₁ (Nat.cast_nonneg k)
    (by simpa only [vector,Sum.elim_inl] using hv.radial) (fun j hj => by
      simpa only [vector,Sum.elim_inl] using hv.tight (Sum.inl j) (constrained_left j)
        (fun h => hj (Sum.inl.inj h)))
  rw [← he, gap, ← hi, residual, remainder, reading_sub, projection,reading_combination] at hl
  simp only [vector] at hl
  linarith only [hk,hr,mul_nonneg ht.le hl]

include hG H B hi hd E in
omit [Fintype J] in
theorem Full.displaces [Finite J] [Nonempty A] (hiid : IsIIDSample q Xs P)
    (hr : Fintype.card I ≤ 4) :
    ∀ᵐ ω ∂P, Displaces (width q G) (vector G (fun t => Xs t ω)) := by
  let _ := Fintype.ofFinite J
  obtain ⟨b,hb⟩ := targets hG H B hi hd E
  have hh := Joint.recurrence hiid (orthogonal hG B E)
    (constrained_left (J := J) i) (Sum.elim 0 b) (by simpa)
  filter_upwards [hh,E.readings (residual_score hG B) hiid] with ω hw he K
  have hT := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hd
  have hk : ∀ᶠ k : ℕ in atTop, ∀ a,
      K + 14 * (∑ j, |cross q (G a) (F j)|) < width q G * k :=
    eventually_all.mpr fun a => hT.eventually_gt_atTop _
  obtain ⟨k,hk⟩ := hk.exists
  refine ((hw k).and_eventually (hb.and ((time_top.eventually_gt_atTop 0).and
    (height_top.eventually_gt_atTop 0)))).mono ?_
  rintro n ⟨hv,hb,ht,hh⟩ a
  have h₁ : width q G ≤ cross q (G a) (F i) := by
    rw [hi]
    exact sub_nonneg.mp (H.nearest.gap_nonneg hG hd a)
  exact coefficients ht hh hd h₁ hi (hk a) (hb a) (he a n) hv

include hG in
/-- Critical contact theorem. The dimension is computed from a single
one-observation Gram matrix and a simplex optimization, even if the
closest mixture is nonunique. -/
theorem contact_law [Nonempty A] (h₃ : ∀ a, MemLp (G a) 3 q)
    (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ContactLaw q G (vector G (fun t => Xs t ω)) := by
  by_cases hp : 0 < width q G
  · obtain ⟨u,hu⟩ := exists_full hG
    obtain ⟨I,fi,F,B,i,hi⟩ := ScoreFrame.anchored (weighted_score hG u)
      (weighted_third h₃ u) (normal_mem q G u) (hu.nearest.unit hp)
    have hr : contactRank q G = Fintype.card I :=
      (hu.rank_eq hG hp h₃).trans (B.card_eq (weighted_score hG u)).symm
    rcases le_or_gt (Fintype.card I) 4 with h|h
    · have h₃' (a) : MemLp (residual q F G a) 3 q := B.rem_third (h₃ a)
      obtain ⟨J,fj,Y,E⟩ := ScoreFrame.exists_frame (residual_score hG B) h₃'
      filter_upwards [hu.displaces hG B hi hp E hiid h] with ω hw
      exact ⟨fun _ _ => hw,fun _ e => by omega⟩
    filter_upwards [hu.resists hG B hi hp hiid h] with ω hw
    exact ⟨fun _ e => by omega,fun _ _ => hw⟩
  exact ae_of_all _ fun _ => ⟨fun h => (hp h).elim,fun h => (hp h).elim⟩

end Hull

end Rati.SLT.Phase.Stream.LIL
