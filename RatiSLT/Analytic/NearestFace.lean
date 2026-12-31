/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.ScoreFrame

/-!
# Which directions constrain a group at a critical threshold?

Let u minimize the variance of a convex mixture of reference contrasts
G. Choose it with as many positive coefficients as possible. It then
uses every index that occurs in any minimizer. Its nonzero weighted
contrasts span the minimal face through the closest point, including
the normal direction when the distance is positive.

Some contrasts outside this support can touch the supporting plane as
well. After removing the span of the supported contrasts they have
a common strict direction. This lets them pass on the ordinary
standard-deviation scale, without charging another thin coordinate.
-/

noncomputable section
namespace Rati.SLT.Phase.Stream.LIL

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

namespace Hull

open Rati.Math

variable {A I X : Type*} [Fintype A] [MeasurableSpace X] {q : Measure X}
  [IsProbabilityMeasure q] {G : A → X → ℝ} {u v : Simplex A} {a : A}

/-- The support of a finite mixture. -/
def used (u : Simplex A) := Finset.univ.filter fun a => 0 < u.1 a

@[simp] theorem mem_used : a ∈ used u ↔ 0 < u.1 a := by simp [used]

/-- Multiplication by the mixture weights retains precisely the
directions with nonzero weight. We keep the original index type. -/
def weighted (G : A → X → ℝ) (u : Simplex A) (a : A) (x : X) := u.1 a * G a x

def normalScore (q : Measure X) (G : A → X → ℝ) (u : Simplex A) (x : X) :=
  (width q G)⁻¹ * combination G u.1 x

def gap (q : Measure X) (G : A → X → ℝ) (u : Simplex A) (a : A) :=
  cross q (G a) (normalScore q G u) - width q G

def Nearest (q : Measure X) (G : A → X → ℝ) (u : Simplex A) : Prop :=
  square q G u.1 = width q G ^ 2

structure Full (q : Measure X) (G : A → X → ℝ) (u : Simplex A) : Prop where
  nearest : Nearest q G u
  largest : ∀ v, Nearest q G v → (used v).card ≤ (used u).card

def supportRank (q : Measure X) (G : A → X → ℝ) (u : Simplex A) :=
  Module.finrank ℝ (gram q (weighted G u)).range

/-- Rank of the linear span of the nearest face, including the radial
coordinate. The formula uses only the covariance and the simplex. -/
def contactRank (q : Measure X) (G : A → X → ℝ) :=
  sSup {r : ℕ | ∃ u, Nearest q G u ∧ supportRank q G u = r}

omit [MeasurableSpace X] in
theorem weighted_combination (G : A → X → ℝ) (u : Simplex A) (x : A → ℝ) :
    combination (weighted G u) x = combination G (x * u.1) := by
  ext
  simp [weighted, combination,mul_assoc]

omit [IsProbabilityMeasure q] in
theorem weighted_score (hG : ∀ a, Score q (G a)) (u : Simplex A) (a : A) :
    Score q (weighted G u a) := (hG a).scale _

omit [IsProbabilityMeasure q] in
theorem weighted_third (h₃ : ∀ a, MemLp (G a) 3 q) (u : Simplex A) (a : A) :
    MemLp (weighted G u a) 3 q := (h₃ a).const_mul _

omit [IsProbabilityMeasure q] in
theorem normal_mem (q : Measure X) (G : A → X → ℝ) (u : Simplex A) :
    normalScore q G u ∈ (synthesis (weighted G u)).range := by
  refine (synthesis _).range.smul_mem (width q G)⁻¹ ?_
  exact ⟨1,by change combination (weighted G u) 1 = combination G u.1
              rw [weighted_combination, one_mul]⟩

variable (hG : ∀ a, Score q (G a))
include hG

theorem exists_full [Nonempty A] : ∃ u : Simplex A, Full q G u := by
  classical
  let S := Finset.univ.filter fun s : Finset A => ∃ u, Nearest q G u ∧ used u = s
  have he (s) : s ∈ S ↔ ∃ u, Nearest q G u ∧ used u = s := by simp [S]
  obtain ⟨v,hv,_⟩ := nearest hG
  obtain ⟨s,hs,hm⟩ := S.exists_max_image Finset.card
    ⟨used v,(he _).mpr ⟨v,hv,rfl⟩⟩
  obtain ⟨u,hu,rfl⟩ := (he s).mp hs
  exact ⟨u,hu,fun w hw => hm _ ((he _).mpr ⟨w,hw,rfl⟩)⟩

theorem score_normal (u : Simplex A) : Score q (normalScore q G u) :=
  (combination_score hG u.1).scale _

namespace Nearest

variable (H : Nearest q G u)
include H

omit hG [IsProbabilityMeasure q] in
theorem unit (hd : 0 < width q G) :
    cross q (normalScore q G u) (normalScore q G u) = 1 := by
  unfold normalScore
  rw [cross_scale, show cross q (combination G u.1) (combination G u.1) = _ from H,
    ← mul_pow,inv_mul_cancel₀ hd.ne',one_pow]

theorem minimal (v : Simplex A) : square q G u.1 ≤ square q G v.1 := by
  let _ : Nonempty A := by
    obtain ⟨a,_,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (u.2.2.trans_ne one_ne_zero)
    exact ⟨a⟩
  obtain ⟨w,hw,hm⟩ := nearest hG
  exact le_trans (le_of_eq (Eq.trans H hw.symm)) (hm _)

theorem gap_nonneg (hd : 0 < width q G) (a : A) : 0 ≤ gap q G u a := by
  have he := normal hG (H.minimal hG) a
  rw [show square q G u.1 = _ from H] at he
  unfold gap normalScore
  rw [sub_nonneg,cross_mul,← div_eq_inv_mul,le_div_iff₀ hd,← sq]
  exact he

theorem same_point (hd : 0 < width q G) (hv : Nearest q G v) :
    combination G v.1 =ᵐ[q] combination G u.1 := by
  have ht : width q G ≤ cross q (combination G v.1) (normalScore q G u) := by
    rw [cross_combination hG (score_normal hG _)]
    calc
      _ = ∑ a, v.1 a * width q G := by rw [← Finset.sum_mul,v.2.2,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (sub_nonneg.mp (H.gap_nonneg hG hd _)) (v.2.1 a)
  have he := contact (combination_score hG _) (score_normal hG _) (H.unit hd).le hd
    (Eq.symm hv) ht
  simpa [normalScore, ← mul_assoc, hd.ne'] using he

theorem weighted_gap (hd : 0 < width q G) (a : A) : u.1 a * gap q G u a = 0 := by
  have he : ∑ a, u.1 a * gap q G u a = 0 := by
    simp only [gap,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul, u.2.2,one_mul]
    rw [← cross_combination hG (score_normal hG u)]
    unfold normalScore
    rw [cross_mul,
      show cross q (combination G u.1) (combination G u.1) = _ from H]
    field_simp
    ring
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (u.2.1 i) (H.gap_nonneg hG hd i))).mp he a (Finset.mem_univ _)

end Nearest

namespace Full

variable (H : Full q G u)
include H

omit hG [IsProbabilityMeasure q] in
/-- If a mixture is representable in the supported span with affine
coefficients, every index it uses was already used. Move a short
distance along the difference of the two representations. -/
theorem contains {x : A → ℝ} (hx : ∑ a, x a * u.1 a = 1)
    (he : combination G v.1 =ᵐ[q] combination (weighted G u) x) :
    used v ⊆ used u := by
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a, 0 < 1 - t * x a := by
    apply eventually_all.mpr
    intro a
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hu := (ht.mul_const (x a)).const_sub 1
    exact hu.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1 - 0 * x a))
  have ht' : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hs⟩ := (ht'.and hp).exists
  let w := u.1 + t • (v.1 - x * u.1)
  have hw (a) : w a = (1 - t * x a) * u.1 a + t * v.1 a := by
    simp [w]
    ring
  have h₀ (a) : 0 ≤ w a := by
    rw [hw]
    exact add_nonneg (mul_nonneg (hs _).le (u.2.1 a)) (mul_nonneg ht.le (v.2.1 a))
  have h₁ : ∑ a, w a = 1 := by
    simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.mul_apply,
      Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_sub_distrib,hx,u.2.2,v.2.2]
    ring
  let r : Simplex A := ⟨w,h₀,h₁⟩
  have h₂ : combination G r.1 =ᵐ[q] combination G u.1 := by
    rw [weighted_combination] at he
    change synthesis G (u.1 + t • (v.1 - x * u.1)) =ᵐ[q] synthesis G u.1
    rw [map_add,map_smul,map_sub]
    filter_upwards [he] with z hz
    change combination G u.1 z + t * (combination G v.1 z - combination G (x * u.1) z) = _
    rw [hz,sub_self,mul_zero,add_zero]
    rfl
  have hr : Nearest q G r := by
    apply Eq.trans _ H.nearest
    exact integral_congr_ae (h₂.mul h₂)
  have hsub : used u ⊆ used r := by
    intro a ha
    rw [mem_used]
    change 0 < w a
    rw [hw]
    exact add_pos_of_pos_of_nonneg (mul_pos (hs _) (mem_used.mp ha))
      (mul_nonneg ht.le (v.2.1 a))
  rw [Finset.eq_of_subset_of_card_le hsub (H.largest _ hr)]
  intro a ha
  rw [mem_used]
  change 0 < w a
  rw [hw]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (hs _).le (u.2.1 a))
    (mul_pos ht (mem_used.mp ha))

theorem includes (hd : 0 < width q G) (hv : Nearest q G v) :
    used v ⊆ used u :=
  H.contains (x := 1) (by simp [u.2.2]) (by
    rw [weighted_combination,one_mul]
    exact H.nearest.same_point hG hd hv)

/-- Any maximum-support representation realizes the intrinsic rank. -/
theorem rank_eq (hd : 0 < width q G) (h₃ : ∀ a, MemLp (G a) 3 q) :
    contactRank q G = supportRank q G u := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨u,H.nearest,rfl⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  refine ScoreFrame.rank_mono (weighted_score hG v) (weighted_third h₃ v)
    (weighted_score hG u) fun a => ?_
  by_cases hp : 0 < v.1 a
  · have hn := (mem_used.mp (H.includes hG hd hv (mem_used.mpr hp))).ne'
    have he : weighted G v a = (v.1 a / u.1 a) • weighted G u a := by
      ext z
      simp only [weighted,Pi.smul_apply,smul_eq_mul]
      field_simp
    rw [he]
    exact (synthesis _).range.smul_mem _ (synthesis_mem _ a)
  have he : weighted G v a = 0 := by
    ext z
    simp [weighted,le_antisymm (not_lt.mp hp) (v.2.1 a)]
  rw [he]
  exact Submodule.zero_mem _

end Full

/-- The inner product in the radial direction fixes the sum of the
affine coefficients of any representation on the supporting plane. -/
theorem Nearest.affine (H : Nearest q G u) (hd : 0 < width q G)
    (hv : ∀ a, v.1 a * gap q G u a = 0) {x : A → ℝ}
    (he : combination G v.1 =ᵐ[q] combination (weighted G u) x) :
    ∑ a, x a * u.1 a = 1 := by
  have h (p : A → ℝ) (hp : ∀ a, p a * gap q G u a = 0) :
      cross q (combination G p) (normalScore q G u) = (∑ a, p a) * width q G := by
    rw [cross_combination hG (score_normal hG _),Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact sub_eq_zero.mp (by rw [← mul_sub]; exact hp a)
  rw [weighted_combination] at he
  have h' := cross_congr he (normalScore q G u)
  have hv' (a) : (x * u.1) a * gap q G u a = 0 := by
    rw [Pi.mul_apply,mul_assoc,H.weighted_gap hG hd,mul_zero]
  rw [h _ hv,h _ hv',v.2.2] at h'
  exact mul_right_cancel₀ hd.ne' h'.symm

omit hG [IsProbabilityMeasure q] in
theorem cross_plus {f g h : X → ℝ} (hf : Score q f) (hg : Score q g) (hh : Score q h)
    (c : ℝ) :
    cross q (fun x => f x + c * g x) h = cross q f h + c * cross q g h := by
  simp only [cross,add_mul,mul_assoc]
  have hi : Integrable (fun x => f x * h x) q := hf.second.integrable_mul hh.second
  have hj : Integrable (fun x => c * (g x * h x)) q :=
    (hg.second.integrable_mul hh.second).const_mul c
  rw [integral_add hi hj,integral_const_mul]

/-- The support and gap components make only the unsupported, tied
contacts capable of averaging to zero. -/
def lifted (q : Measure X) (G : A → X → ℝ) (u : Simplex A) [Fintype I]
    (F : I → X → ℝ) (a : A) (x : X) :=
  remainder q F (G a) x + (gap q G u a + u.1 a) * normalScore q G u x

variable [Fintype I] {F : I → X → ℝ} (B : ScoreFrame q (weighted G u) F)
  {i : I} (hi : F i = normalScore q G u)

include B in
theorem lifted_score (a : A) : Score q (lifted q G u F a) :=
  (B.rem_score (hG _)).combine (score_normal hG _) _

namespace Full

variable (H : Full q G u) (hd : 0 < width q G)
include B H hi hd

private theorem lifted_zero (he : combination (lifted q G u F) v.1 =ᵐ[q] 0) :
    ∀ a, v.1 a * gap q G u a = 0 ∧ v.1 a * u.1 a = 0 := by
  have ha := score_normal hG u
  have hw (a) : cross q (lifted q G u F a) (normalScore q G u) = gap q G u a + u.1 a := by
    have ht := B.rem_perp (hG a) i
    rw [hi] at ht
    unfold lifted
    rw [cross_plus (B.rem_score (hG a)) ha ha,ht,H.nearest.unit hd, mul_one,zero_add]
  have hv := cross_congr he (normalScore q G u)
  rw [cross_combination (lifted_score hG B) ha] at hv
  simp only [hw] at hv
  rw [show cross q (0 : X → ℝ) (normalScore q G u) = 0 by simp [cross]] at hv
  have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
    mul_nonneg (v.2.1 a) (add_nonneg (H.nearest.gap_nonneg hG hd a) (u.2.1 a)))).mp hv
  intro a
  have he := hs a (Finset.mem_univ _)
  rw [mul_add] at he
  exact (add_eq_zero_iff_of_nonneg (mul_nonneg (v.2.1 a) (H.nearest.gap_nonneg hG hd a))
    (mul_nonneg (v.2.1 a) (u.2.1 a))).mp he

private theorem obstruction (he : combination (lifted q G u F) v.1 =ᵐ[q] 0) : False := by
  have ht := H.lifted_zero hG B hi hd he
  let P (a) := projection q F (G a)
  have hp (a) : P a ∈ (synthesis (weighted G u)).range := combination_mem B.generated _
  obtain ⟨x,hx⟩ := combination_mem hp v.1
  change combination (weighted G u) x = combination P v.1 at hx
  have he' : combination G v.1 =ᵐ[q] combination (weighted G u) x := by
    rw [hx]
    filter_upwards [he] with y hy
    have hh (a) : v.1 a * lifted q G u F a y = v.1 a * G a y - v.1 a * P a y := by
      unfold lifted remainder P
      rw [Pi.sub_apply, mul_add, ← mul_assoc, mul_add (v.1 a) (gap _ _ _ _),
        (ht a).1,(ht a).2,zero_add,zero_mul,add_zero,mul_sub]
    simp only [combination,hh,Finset.sum_sub_distrib, Pi.zero_apply] at hy
    exact sub_eq_zero.mp hy
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero (v.2.2.trans_ne one_ne_zero)
  have hu := (mul_eq_zero.mp (ht a).2).resolve_left ha
  have hsub := H.contains (H.nearest.affine hG hd (fun a => (ht a).1) he') he'
  exact (mem_used.mp (hsub (mem_used.mpr (lt_of_le_of_ne (v.2.1 a) (Ne.symm ha))))).ne'
    hu

/-- A common strict direction in the residual scores at every tied
index outside the minimal face. No such index needs to be singled out. -/
theorem push [Nonempty A] : ∃ h, Score q h ∧ cross q h h ≤ 1 ∧
    ∀ a, gap q G u a = 0 → u.1 a = 0 → 0 < cross q (remainder q F (G a)) h := by
  have hl := lifted_score hG B
  have hp : 0 < width q (lifted q G u F) := by
    refine lt_of_le_of_ne (nonneg ..) fun he => ?_
    obtain ⟨v,hv⟩ := (zero_iff hl).mp he.symm
    exact H.obstruction hG B hi hd hv
  obtain ⟨h,hh,hv,hb⟩ := attain hl
  refine ⟨h,hh,hv,fun a ha hu => ?_⟩
  have he := hp.trans_le (hb a)
  unfold lifted at he
  simpa [ha,hu] using he

end Full

/-! ## Certificates from the covariance matrix -/

omit hG [IsProbabilityMeasure q] [MeasurableSpace X] in
private theorem weighted_mem (G : A → X → ℝ) (u : Simplex A) (a : A) :
    weighted G u a ∈ (synthesis G).range :=
  (synthesis G).range.smul_mem (u.1 a) (synthesis_mem G a)

theorem rank_positive_weights (h₃ : ∀ a, MemLp (G a) 3 q) (hu : ∀ a, 0 < u.1 a) :
    supportRank q G u = Module.finrank ℝ (gram q G).range := by
  refine le_antisymm (ScoreFrame.rank_mono (weighted_score hG u) (weighted_third h₃ u)
    hG (weighted_mem G u)) (ScoreFrame.rank_mono hG h₃ (weighted_score hG u) ?_)
  intro a
  have he : G a = (u.1 a)⁻¹ • weighted G u a := by
    ext x
    simp [weighted, (hu a).ne']
  rw [he]
  exact (synthesis _).range.smul_mem _ (synthesis_mem _ a)

/-- A positive solution of the normal equations certifies the hull
distance and that the whole covariance span is constrained. -/
theorem certificate [Nonempty A] (h₃ : ∀ a, MemLp (G a) 3 q)
    (hu : ∀ a, 0 < u.1 a) {s : ℝ} (hs : 0 < s)
    (he : ∀ a, gram q G u.1 a = s) :
    width q G ^ 2 = s ∧ contactRank q G = Module.finrank ℝ (gram q G).range := by
  have hn : square q G u.1 = s := by
    rw [square,norm_gram hG]
    simp only [he,← Finset.sum_mul,u.2.2,one_mul]
  obtain ⟨v,hv,hm⟩ := nearest hG
  have hp : width q G ^ 2 = s := by
    have ht : cross q (combination G v.1) (combination G u.1) = s := by
      rw [cross_combination hG (combination_score hG _)]
      simp only [← gram_eq hG,he,← Finset.sum_mul,v.2.2,one_mul]
    have hz := cross_nonneg q (combination G v.1 - combination G u.1)
    have h₁ := combination_score hG v.1
    have h₂ := combination_score hG u.1
    rw [cross_sub h₁ h₂ (h₁.sub h₂),cross_comm q _ (_-_),
      cross_sub h₁ h₂ h₁,cross_comm q _ (_-_),cross_sub h₁ h₂ h₂,
      cross_comm q (combination G u.1) (combination G v.1), ht] at hz
    unfold square at hn hv
    exact le_antisymm (hv.ge.trans ((hm u).trans_eq hn)) (by linarith only [hz,hv,hn])
  have hf : Full q G u := by
    refine ⟨hn.trans hp.symm,fun w _ => Finset.card_le_card ?_⟩
    exact fun a _ => mem_used.mpr (hu a)
  have hd : 0 < width q G := lt_of_le_of_ne (nonneg ..) fun e => by
    rw [← e] at hp
    linarith
  exact ⟨hp,(hf.rank_eq hG hd h₃).trans (rank_positive_weights hG h₃ hu)⟩

namespace Blocks

variable {J : Type*} [Fintype J] [Nonempty J] {p : A → J} {τ r : ℝ}

omit hG in
/-- Pull back arbitrary label readings, allowing repeated references. -/
def copy (p : A → J) : (J → ℝ) →ₗ[ℝ] A → ℝ where
  toFun v a := v (p a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit hG in
private theorem distribute [DecidableEq J] (hp : Surjective p) :
    ∃ u : Simplex A, (∀ a, 0 < u.1 a) ∧
      ∀ j, ∑ a ∈ Finset.univ.filter (fun a => p a = j), u.1 a = 1 / Fintype.card J := by
  let S (j) := Finset.univ.filter (fun a => p a = j)
  have hs (j) : 0 < (S j).card := by
    obtain ⟨a,ha⟩ := hp j
    exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  let v a := 1 / Fintype.card J / ((S (p a)).card : ℝ)
  have hv a : 0 < v a := by unfold v; have := hs (p a); positivity
  have he j : ∑ a ∈ S j, v a = 1 / Fintype.card J := by
    have hh (a) (ha : a ∈ S j) : v a = 1 / Fintype.card J / ((S j).card : ℝ) := by
      unfold v
      rw [(Finset.mem_filter.mp ha).2]
    rw [Finset.sum_congr rfl hh, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (by have := hs j; positivity)]
  have ht : ∑ a, v a = 1 := by
    rw [← Finset.sum_fiberwise Finset.univ p]
    change ∑ j, ∑ a ∈ S j, v a = 1
    simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
  exact ⟨⟨v,fun a => (hv a).le,ht⟩,hv,he⟩

variable [DecidableEq J] (hp : Surjective p) (hr : 0 < r)
  (hg : ∀ a b, cross q (G a) (G b) = τ + if p a = p b then r else 0)

omit hG [IsProbabilityMeasure q] [Nonempty J] [Fintype J] in
include hp hr hg in
private theorem gram_range [Finite J] {s : ℝ} (hs : 0 < s) (he : ∀ a, gram q G u.1 a = s) :
    (gram q G).range = (copy p).range := by
  classical
  let _ := Fintype.ofFinite J
  let L := (gram q G).range
  have h₀ : (fun _ : A => (1:ℝ)) ∈ L := by
    refine ⟨s⁻¹ • u.1,?_⟩
    rw [map_smul]
    ext a
    simp [he,hs.ne']
  let e (j : J) (a : A) := if j = p a then (1:ℝ) else 0
  have h₁ (j) : e j ∈ L := by
    obtain ⟨a,ha⟩ := hp j
    have hh : e j = r⁻¹ • (gram q G (Pi.single a 1) - τ • (fun _ : A => (1:ℝ))) := by
      ext b
      have ht : gram q G (Pi.single a 1) b = cross q (G a) (G b) := by
        simp [gram, Pi.single_apply]
      simp only [Pi.smul_apply, Pi.sub_apply,smul_eq_mul,mul_one,ht,hg,ha,add_sub_cancel_left]
      unfold e
      split <;> simp [hr.ne']
    rw [hh]
    exact L.smul_mem _ (L.sub_mem (LinearMap.mem_range_self _ _) (L.smul_mem _ h₀))
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨fun j => ∑ a, w a * (τ + if p a = j then r else 0),?_⟩
    ext b
    simp only [copy,gram,LinearMap.coe_mk,AddHom.coe_mk,hg]
  rintro ⟨w,rfl⟩
  have he' : copy p w = ∑ j, w j • e j := by
    ext a
    simp [copy,Finset.sum_apply,e]
  rw [he']
  exact L.sum_mem fun j _ => L.smul_mem _ (h₁ j)

include hp hr hg in
/-- Equal variance within classes and a common between-class covariance.
At positive width, duplicating a reference any number of times changes
neither the group distance nor the rank. -/
theorem distance_rank (h₃ : ∀ a, MemLp (G a) 3 q)
    (hs : 0 < τ + r / Fintype.card J) :
    width q G ^ 2 = τ + r / Fintype.card J ∧ contactRank q G = Fintype.card J := by
  have hn : Nonempty A := by
    obtain ⟨j⟩ := ‹Nonempty J›
    exact (hp j).elim fun a _ => ⟨a⟩
  obtain ⟨u,hu,he⟩ := distribute hp
  have h (a) : gram q G u.1 a = τ + r / Fintype.card J := by
    change ∑ b, u.1 b * cross q (G b) (G a) = _
    simp only [hg,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,u.2.2,one_mul,
      mul_ite,mul_zero]
    rw [← Finset.sum_filter,← Finset.sum_mul,he]
    ring
  obtain ⟨hw,hc⟩ := certificate hG h₃ hu hs h
  have hi : Injective (copy p) := by
    intro x y hxy
    ext j
    obtain ⟨a,rfl⟩ := hp j
    exact congrFun hxy a
  rw [gram_range hp hr hg hs h, LinearMap.finrank_range_of_inj hi, Module.finrank_pi] at hc
  exact ⟨hw,hc⟩

end Blocks

end Hull

end Rati.SLT.Phase.Stream.LIL
