/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.GaussianComparison
import RatiSLT.Phase.GaussianProducts

/-!
# Comparing joint reference excursions with independent normals

Replace a whole observation at each step. The scores within an
observation need only be uncorrelated for the comparison with a product
of normal integrals. For two arbitrary experiments the argument works
with any common covariance, including singular ones.

The bound is uniform over translations and over the coordinate scales
of product probes. It therefore controls shrinking boxes at moving
iterated-logarithm thresholds.
-/

noncomputable section
namespace Rati.SLT.Phase.Stream.LIL

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

/-! ## Product probes and matching covariances -/

namespace Spline

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K M : ℝ} {f g : E → ℝ} {x : E} {L : E →ₗ[ℝ] ℝ} {Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}

/-- A uniform quadratic Taylor bound. The coefficients need only exist. -/
structure Approx (f : E → ℝ) (K : ℝ) (x : E)
    (L : E →ₗ[ℝ] ℝ) (Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Prop where
  linear : ∀ y, |L y| ≤ K * ‖y‖
  quadratic : ∀ y, |Q y y| ≤ K * ‖y‖^2
  error : ∀ y, |f (x+y) - (f x + L y + Q y y)| ≤ K * ‖y‖^3

structure Test (f : E → ℝ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  cont : Continuous f
  bounded : ∀ x, |f x| ≤ K
  approx : ∀ x, ∃ L Q, Approx f K x L Q

namespace Approx

variable (h : Approx f K x L Q) (hf : Test f K)
include h hf

theorem first (y : E) : |f (x+y) - (f x + L y)| ≤ 3*K * ‖y‖^2 := by
  have hk := hf.nonneg
  rcases le_total ‖y‖ 1 with hy|hy
  · have ht := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg y) hy (show 2 ≤ 3 by decide)) hk
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (h.error y),abs_le.mp (h.quadratic y),
      ht,mul_nonneg hk (sq_nonneg ‖y‖)]
  have ht := mul_le_mul_of_nonneg_left (one_le_pow₀ hy (n := 2)) hk
  have hu := mul_le_mul_of_nonneg_left (show ‖y‖ ≤ ‖y‖^2 by nlinarith) hk
  rw [abs_le]
  constructor <;> linarith only [ht,hu,abs_le.mp (hf.bounded (x+y)),
    abs_le.mp (hf.bounded x),abs_le.mp (h.linear y)]

theorem variation (y : E) : |f (x+y) - f x| ≤ 3*K * ‖y‖ := by
  have hk := hf.nonneg
  rcases le_total ‖y‖ 1 with hy|hy
  · have ht (k : ℕ) (hp : 1 ≤ k) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg y) hy hp) hk
    rw [abs_le]
    constructor <;> linarith only [ht 2 (by decide),ht 3 (by decide),abs_le.mp (h.error y),
      abs_le.mp (h.linear y),abs_le.mp (h.quadratic y)]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (hf.bounded (x+y)),abs_le.mp (hf.bounded x),
    mul_le_mul_of_nonneg_left hy hk,hk]

end Approx

namespace Test

theorem one : Test (fun _ : E => (1 : ℝ)) 1 := by
  refine ⟨zero_le_one, continuous_const, fun _ => (abs_one.le), fun x => ⟨0,0,?_⟩⟩
  constructor <;> intro y <;> simp [norm_nonneg]

private theorem bound_mul {a b c d : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ d) :
    |a*b| ≤ c*d := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

variable (hf : Test f K) (hg : Test g M)

include hf hg in
theorem mul : Test (fun x => f x * g x) (8*K*M) := by
  have hk := hf.nonneg
  have hm := hg.nonneg
  have hp := mul_nonneg hk hm
  refine ⟨by positivity,hf.cont.mul hg.cont,fun x =>
    (bound_mul (hf.bounded x) (hg.bounded x)).trans (by linarith),?_⟩
  intro x
  obtain ⟨l,q,hs⟩ := hf.approx x
  obtain ⟨r,p,ht⟩ := hg.approx x
  refine ⟨f x • r + g x • l, f x • p + g x • q + l.smulRight r, ?_⟩
  constructor <;> intro y <;> simp only [LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.smulRight_apply, smul_eq_mul]
  · have ha := bound_mul (hf.bounded x) (ht.linear y)
    have hb := bound_mul (hg.bounded x) (hs.linear y)
    exact (abs_add_le _ _).trans ((add_le_add ha hb).trans
      (by linarith only [mul_nonneg hp (norm_nonneg y)]))
  · have ha := bound_mul (hf.bounded x) (ht.quadratic y)
    have hb := bound_mul (hg.bounded x) (hs.quadratic y)
    have hc := bound_mul (hs.linear y) (ht.linear y)
    exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc).trans
      (by linarith only [mul_nonneg hp (sq_nonneg ‖y‖)]))
  have ha := bound_mul (hf.bounded (x+y)) (ht.error y)
  have hb := bound_mul (hs.first hf y) (ht.linear y)
  have hc := bound_mul (hs.variation hf y) (ht.quadratic y)
  have hd := bound_mul (hs.error y) (hg.bounded x)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp hc,abs_le.mp hd]

theorem probe (a : ℝ) (L : E →ₗ[ℝ] ℝ) (hl : ∀ y, |L y| ≤ ‖y‖) :
    Test (fun x => bump (a + L x)) 32 := by
  have hc : Continuous L := by
    refine continuous_of_continuousAt_zero L ?_
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun x => (Real.norm_eq_abs _).trans_le (hl x)) ?_
    simpa using (continuous_norm.tendsto (0 : E))
  refine ⟨by norm_num, continuous.comp (continuous_const.add hc), fun x => ?_, fun x => ?_⟩
  · rw [abs_of_nonneg (bounds _).1]
    exact (bounds _).2.trans (by norm_num)
  obtain ⟨l,r,h⟩ := Spline.quadratic (a + L x)
  have h₁ := abs_le.mp (h 1)
  have h₂ := abs_le.mp (h (-1))
  norm_num at h₁ h₂
  have hb := bounds (a + L x)
  have hp := bounds (a + L x + 1)
  have hn := bounds (a + L x + -1)
  have hh : |l| ≤ 32 ∧ |r| ≤ 32 := by
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith only [h₁,h₂,hb,hp,hn]
  refine ⟨l • L, r • L.smulRight L, ?_⟩
  constructor <;> intro y <;> simp only [LinearMap.smul_apply,LinearMap.smulRight_apply,
    map_add, ← add_assoc, smul_eq_mul]
  · exact bound_mul hh.1 (hl y)
  · rw [← sq]
    exact bound_mul hh.2 (by rw [abs_pow]; gcongr; exact hl y)
  rw [← sq]
  exact (h (L y)).trans (by gcongr <;> solve | norm_num | exact hl y)

include hf in
theorem integrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {g : X → E} [MeasurableSpace E] [BorelSpace E]
    (hm : Measurable g) : Integrable (fun x => f (g x)) μ :=
  Integrable.of_bound (hf.cont.measurable.comp hm).aestronglyMeasurable K
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hf.bounded (g x)))

end Test

variable {I : Type*} [Fintype I]

def mask (s : Finset I) (a d x : I → ℝ) := ∏ i ∈ s, bump (a i + d i * x i)

theorem mask_test (s : Finset I) (a d : I → ℝ) (hd : ∀ i, |d i| ≤ 1) :
    Test (mask s a d) (256 ^ s.card) := by
  classical
  unfold mask
  induction s using Finset.induction_on with
  | empty => simpa using (Test.one (E := I → ℝ))
  | @insert i s hi ih =>
    let l : (I → ℝ) →ₗ[ℝ] ℝ := d i • LinearMap.proj i
    have hv (x : I → ℝ) : |l x| ≤ ‖x‖ := by
      change |d i * x i| ≤ _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hd i)).trans
        ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm x i))
    have h := (Test.probe (a i) l hv).mul ih
    rw [Finset.card_insert_of_notMem hi, pow_succ', show (256:ℝ) = 8 * 32 by norm_num]
    simpa only [Finset.prod_insert hi, show (256:ℝ) = 8*32 by norm_num] using! h


/-! ## Averaging the expansion under arbitrary centered vector scores -/

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {q : Measure X} {p : Measure Y} [IsProbabilityMeasure q] [IsProbabilityMeasure p]
  {F : I → X → ℝ} {G : I → Y → ℝ} {B : (I → ℝ) → ℝ}

/-- A dimension-dependent constant can be absorbed in this moment.
The supremum norm permits boxes with unrelated side lengths. -/
def thirdNorm (q : Measure X) (F : I → X → ℝ) := ∫ x, ‖swap F x‖^3 ∂q

theorem thirdNorm_nonneg (q : Measure X) (F : I → X → ℝ) : 0 ≤ thirdNorm q F :=
  integral_nonneg fun _ => by positivity

omit [IsProbabilityMeasure q] in
theorem thirdNorm_integrable (h₃ : ∀ i, MemLp (F i) 3 q) :
    Integrable (fun x => ‖swap F x‖^3) q := by
  have he : MemLp (swap F) ((3:ℕ) : ENNReal) q :=
    memLp_pi_iff.mpr fun i => by simpa using! h₃ i
  exact he.integrable_norm_pow (by decide)

section Coordinates

variable [DecidableEq I]

private theorem coord_sum (v : I → ℝ) : ∑ i, v i • Pi.single i (1:ℝ) = v := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

omit [Fintype I] [DecidableEq I] in
private theorem linear_mean [Finite I] (hF : ∀ i, Score q (F i))
    (L : (I → ℝ) →ₗ[ℝ] ℝ) :
    Integrable (fun x => L (swap F x)) q ∧ (∫ x, L (swap F x) ∂q) = 0 := by
  classical
  let _ := Fintype.ofFinite I
  let v := fun i => L (Pi.single i 1)
  have he (x) : L (swap F x) = ∑ i, v i * F i x := by
    conv_lhs => rw [← coord_sum (swap F x)]
    simp [v,map_sum,smul_eq_mul,swap,mul_comm]
  have hi i (_ : i ∈ Finset.univ) : Integrable (fun x => v i * F i x) q :=
    (hF i).integrable.const_mul _
  simp_rw [he]
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul, fun i => (hF i).zero, mul_zero, Finset.sum_const_zero, and_true]
  exact integrable_finsetSum _ hi

omit [IsProbabilityMeasure q] in
private theorem bilinear_mean (hF : ∀ i, Score q (F i))
    (Q : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ) :
    Integrable (fun x => Q (swap F x) (swap F x)) q ∧
      (∫ x, Q (swap F x) (swap F x) ∂q) =
        ∑ i, ∑ j, Q (Pi.single i 1) (Pi.single j 1) * cross q (F i) (F j) := by
  let v i j := Q (Pi.single i 1) (Pi.single j 1)
  have he (x) : Q (swap F x) (swap F x) = ∑ i, ∑ j, v i j * (F i x * F j x) := by
    rw [← coord_sum (swap F x)]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      Finset.mul_sum,swap,v]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hi i j (_ : j ∈ Finset.univ) :
      Integrable (fun x => v i j * (F i x * F j x)) q :=
    ((hF i).second.integrable_mul (hF j).second).const_mul _
  have hi' i (_ : i ∈ Finset.univ) := integrable_finsetSum _ (hi i)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hi',?_⟩
  rw [integral_finsetSum _ hi']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (hi i)]
  simp only [v, integral_const_mul, cross]

end Coordinates

private theorem estimate_vector (hB : Test B K) (hF : ∀ i, Score q (F i))
    (h₃ : ∀ i, MemLp (F i) 3 q) {x : I → ℝ} {L Q} (h : Approx B K x L Q) (t : ℝ) :
    |(∫ u, B (x + t • swap F u) ∂q) -
      (B x + t^2 * ∫ u, Q (swap F u) (swap F u) ∂q)| ≤ K * |t|^3 * thirdNorm q F := by
  classical
  have hm : Measurable (swap F) := Measurable.of_eval fun i => (hF i).measurable
  have hi₀ := hB.integrable q (measurable_const (a := x) |>.add (hm.const_smul t))
    (g := fun u => x + t • swap F u)
  obtain ⟨hL,hL'⟩ := linear_mean hF L
  have hQ := (bilinear_mean hF Q).1
  have hi₁ : Integrable (fun u => B x + t * L (swap F u)) q :=
    (integrable_const (μ := q) (B x)).add (hL.const_mul t)
  have hi₂ := hQ.const_mul (t^2)
  have hi₃ := (thirdNorm_integrable h₃).const_mul (K * |t|^3)
  have hv (u : X) :
      |B (x + t • swap F u) - (B x + t * L (swap F u) + t^2 * Q (swap F u) (swap F u))| ≤
        K * |t|^3 * ‖swap F u‖^3 := by
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq, mul_assoc] using h.error (t • swap F u)
  have he := abs_integral_le_integral_abs.trans (integral_mono (hi₀.sub (hi₁.add hi₂)).abs hi₃ hv)
  simp only [Pi.sub_apply] at he
  rw [integral_sub hi₀ (hi₁.add hi₂)] at he
  simp only [Pi.add_apply] at he
  rw [integral_add hi₁ hi₂,
    integral_add (integrable_const _) (hL.const_mul t), integral_const, probReal_univ,
    one_smul, integral_const_mul, hL', mul_zero, add_zero, integral_const_mul,
    integral_const_mul] at he
  exact he

/-- Lindeberg replacement of one entire vector with matching first and
second moments. The coordinates within either vector can be dependent. -/
theorem Test.replace (hB : Test B K) (hF : ∀ i, Score q (F i)) (hG : ∀ i, Score p (G i))
    (hf₃ : ∀ i, MemLp (F i) 3 q) (hg₃ : ∀ i, MemLp (G i) 3 p)
    (hv : ∀ i j, cross q (F i) (F j) = cross p (G i) (G j)) (x : I → ℝ) (t : ℝ) :
    |(∫ u, B (x + t • swap F u) ∂q) - ∫ u, B (x + t • swap G u) ∂p| ≤
      K * |t|^3 * (thirdNorm q F + thirdNorm p G) := by
  classical
  obtain ⟨L,Q,h⟩ := hB.approx x
  have he := estimate_vector hB hF hf₃ h t
  have hi := estimate_vector hB hG hg₃ h t
  rw [(bilinear_mean hF Q).2] at he
  simp_rw [hv] at he
  rw [← (bilinear_mean hG Q).2] at he
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add he (by rwa [abs_sub_comm]))

end Spline

/-! ## Replacing one observation at a time -/

variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {q : Measure X} {p : Measure Y} [IsProbabilityMeasure q] [IsProbabilityMeasure p]
  {F : I → X → ℝ} {G : I → Y → ℝ}

/-- Simultaneous raw totals in a finite family. -/
def sums (F : I → X → ℝ) (n : ℕ) (z : ℕ → X) (i : I) := total (F i) n z

omit [MeasurableSpace X] in
theorem sums_zero (F : I → X → ℝ) (z) : sums F 0 z = 0 := by ext; simp [sums,total]

omit [MeasurableSpace X] in
theorem sums_succ (F : I → X → ℝ) (n : ℕ) :
    sums F (n+1) = sums F n + swap F ∘ obs n := by
  ext z i
  exact congrFun (total_succ (F i) n) z

theorem sums_measurable (hF : ∀ i, Measurable (F i)) (n : ℕ) : Measurable (sums F n) :=
  Measurable.of_eval fun i => measurable_total (hF i) n

theorem sums_indep (q : Measure X) [IsProbabilityMeasure q]
    (hF : ∀ i, Measurable (F i)) (n : ℕ) :
    IndepFun (sums F n) (swap F ∘ obs n) (law q) := by
  have hm : Measurable (swap F) := Measurable.of_eval hF
  have he : sums F n = ∑ i ∈ Finset.range n, swap F ∘ obs i := by
    ext z i
    simp only [sums, total, Finset.sum_apply, comp_apply,swap]
    rfl
  rw [he]
  exact ((iid q).indep.comp (fun _ => swap F) (fun _ => hm)).indepFun_sum_range_succ
    (fun i => hm.comp ((iid q).measurePreserving i).measurable) n

namespace Spline

variable [Fintype I] {B : (I → ℝ) → ℝ} {K : ℝ}

private theorem uniform_integral {u v : X → ℝ} (hu : Integrable u q) (hv : Integrable v q)
    (h : ∀ x, |u x - v x| ≤ K) :
    |(∫ x, u x ∂q) - ∫ x, v x ∂q| ≤ K := by
  rw [← integral_sub hu hv]
  have hh := integral_mono (hu.sub hv).abs (integrable_const K) h
  simpa only [integral_const, probReal_univ, one_smul, Pi.sub_apply] using
    abs_integral_le_integral_abs.trans hh

namespace Test

variable (hB : Test B K)
include hB

theorem pair (q : Measure X) (p : Measure Y) [IsProbabilityMeasure q] [IsProbabilityMeasure p]
    (hF : ∀ i, Measurable (F i)) (hG : ∀ i, Measurable (G i)) (n : ℕ) (x : I → ℝ) (t : ℝ) :
    Integrable (fun z : (ℕ → X) × Y => B (x + t • sums F n z.1 + t • swap G z.2))
      ((law q).prod p) := by
  have hm : Measurable (swap G) := Measurable.of_eval hG
  apply hB.integrable
  exact (measurable_const.add (((sums_measurable hF n).comp measurable_fst).const_smul t)).add
    ((hm.comp measurable_snd).const_smul t)

theorem step (q : Measure X) [IsProbabilityMeasure q] (hF : ∀ i, Measurable (F i))
    (n : ℕ) (x : I → ℝ) (t : ℝ) :
    (∫ z, B (x + t • sums F (n+1) z) ∂law q) =
      ∫ z, ∫ u, B (x + t • sums F n z + t • swap F u) ∂q ∂law q := by
  let U := sums F n
  let V := swap F ∘ obs n
  have hm : Measurable (swap F) := Measurable.of_eval hF
  have hU : Measurable U := sums_measurable hF n
  have hV : Measurable V := hm.comp ((iid q).measurePreserving n).measurable
  have hi : IdentDistrib (fun z => (U z, V z)) (Prod.map U (swap F)) (law q) ((law q).prod q) := by
    refine ⟨(hU.prodMk hV).aemeasurable, (hU.prodMap hm).aemeasurable, ?_⟩
    rw [IndepFun.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable (sums_indep q hF n),
      ← Measure.map_prod_map _ _ hU hm]
    exact congrArg _ (((coord q n).comp hm).map_eq)
  have hu : Measurable (fun z : (I → ℝ) × (I → ℝ) => x + t • z.1 + t • z.2) :=
    (measurable_const.add (measurable_fst.const_smul t)).add (measurable_snd.const_smul t)
  have he := (hi.comp (u := fun z : (I → ℝ) × (I → ℝ) => B (x + t • z.1 + t • z.2))
    (hB.cont.measurable.comp hu)).integral_eq
  rw [← integral_prod _ (hB.pair q q hF hF n x t)]
  simp only [sums_succ, Pi.add_apply, smul_add, ← add_assoc]
  exact he

/-- Quantitative vector comparison for any covariance. -/
theorem compare (hF : ∀ i, Score q (F i)) (hG : ∀ i, Score p (G i))
    (hf₃ : ∀ i, MemLp (F i) 3 q) (hg₃ : ∀ i, MemLp (G i) 3 p)
    (hv : ∀ i j, cross q (F i) (F j) = cross p (G i) (G j))
    (n : ℕ) (x : I → ℝ) (t : ℝ) :
    |(∫ z, B (x + t • sums F n z) ∂law q) -
      ∫ z, B (x + t • sums G n z) ∂law p| ≤
      n * (K * |t|^3 * (thirdNorm q F + thirdNorm p G)) := by
  induction n generalizing x with
  | zero => simp [sums_zero]
  | succ n ih =>
    let C := K * |t|^3 * (thirdNorm q F + thirdNorm p G)
    have hm i := (hF i).measurable
    have hl i := (hG i).measurable
    have h₁ := hB.pair q q hm hm n x t
    have h₂ := hB.pair q p hm hl n x t
    have h₃ := hB.pair p p hl hl n x t
    rw [hB.step q hm, hB.step p hl, Nat.cast_succ, add_mul, one_mul, add_comm (_ * C) C]
    refine (abs_sub_le _ (∫ z, ∫ u, B (x + t • sums F n z + t • swap G u) ∂p ∂law q) _).trans
      (add_le_add ?_ ?_)
    · exact uniform_integral h₁.integral_prod_left h₂.integral_prod_left
        (fun z => hB.replace hF hG hf₃ hg₃ hv _ t)
    rw [integral_integral_swap h₂,integral_integral_swap
      (f := fun z u => B (x + t • sums G n z + t • swap G u)) h₃]
    refine uniform_integral h₂.integral_prod_right h₃.integral_prod_right fun u => ?_
    simpa only [add_right_comm x (t • swap G u)] using ih (x + t • swap G u)

end Test

end Spline

/-- Coordinates of an orthonormal list of centered scores in L².
Only the covariance for one observation is constrained. -/
structure OrthonormalScores (q : Measure X) (F : I → X → ℝ) : Prop where
  score : ∀ i, Score q (F i)
  third : ∀ i, MemLp (F i) 3 q
  unit : ∀ i, cross q (F i) (F i) = 1
  perp : ∀ i j, i ≠ j → cross q (F i) (F j) = 0

namespace Spline

variable [Fintype I]

abbrev normals (I : Type*) [Fintype I] := GaussianProducts.law (fun _ : I => 1)

def axis (i : I) (v : I → ℝ) := v i

theorem normal_scores (I : Type*) [Fintype I] :
    OrthonormalScores (normals I) axis := by
  have hp (i : I) : MeasurePreserving (axis i) (normals I) (gaussianReal 0 1) :=
    GaussianProducts.evaluation _ i
  have hh (i : I) : Score (normals I) (axis i) :=
    ⟨(hp i).measurable,(memLp_id_gaussianReal' _ (by norm_num)).comp_measurePreserving (hp i),
      (hp i).hasLaw.integral_eq.trans integral_id_gaussianReal⟩
  refine ⟨hh,fun i => (memLp_id_gaussianReal' _ (by norm_num)).comp_measurePreserving (hp i),
    fun i => ?_,fun i j hij => ?_⟩
  · have he := (hp i).hasLaw.integral_comp (f := fun z => z^2)
      (by fun_prop : Measurable _).aestronglyMeasurable
    have hg : Score (gaussianReal 0 1) id :=
      ⟨measurable_id,memLp_id_gaussianReal' _ (by norm_num),integral_id_gaussianReal⟩
    rw [cross_self, show (∫ x, (axis i x)^2 ∂normals I) =
      ∫ z, id z ^ 2 ∂gaussianReal 0 1 from he, ← cross_self, ← hg.variance,
      variance_id_gaussianReal]
    simp
  have hn : IndepFun (axis i) (axis j) (normals I) :=
    (GaussianProducts.coordinates (fun _ : I => 1)).indepFun hij
  exact (hn.integral_mul_eq_mul_integral (hp i).measurable.aestronglyMeasurable
    (hp j).measurable.aestronglyMeasurable).trans (by rw [(hh i).zero, zero_mul])

/-- The normal integral for a single coordinate after n steps. -/
def normalTest (a d x t : ℝ) (n : ℕ) :=
  ∫ u, bump (a + d * (x + t*u)) ∂gaussianReal 0 n

private theorem normal_step (a d x t : ℝ) (n : ℕ) :
    (∫ v, normalTest a d (x+t*v) t n ∂gaussianReal 0 1) = normalTest a d x t (n+1) := by
  let μ := gaussianReal 0 1
  let ν := gaussianReal 0 n
  have hi : IndepFun Prod.fst Prod.snd (μ.prod ν) := indepFun_prod measurable_id measurable_id
  have h₁ : HasLaw Prod.fst μ (μ.prod ν) := measurePreserving_fst.hasLaw
  have h₂ : HasLaw Prod.snd ν (μ.prod ν) := measurePreserving_snd.hasLaw
  have ha : HasLaw (Prod.fst + Prod.snd) (gaussianReal 0 (n+1)) (μ.prod ν) := by
    refine ⟨(measurable_fst.add measurable_snd).aemeasurable, ?_⟩
    rw [gaussianReal_add_gaussianReal_of_indepFun hi h₁ h₂, zero_add,add_comm 1]
  let g := fun u : ℝ => bump (a + d*(x+t*u))
  have hg : Measurable g := continuous.measurable.comp (by fun_prop)
  have hin : Integrable (g ∘ (Prod.fst + Prod.snd)) (μ.prod ν) :=
    integrable _ (g := fun z : ℝ × ℝ => a+d*(x+t*(z.1+z.2))) (by fun_prop)
  have he := ha.integral_comp hg.aestronglyMeasurable
  rw [integral_prod _ hin] at he
  simpa only [g, normalTest, comp_apply, Pi.add_apply, mul_add t, ← add_assoc, Nat.cast_succ]
    using he

/-- For independent normal coordinates the answer is a product of
one-dimensional integrals. The argument uses convolution one step at
a time, without requiring a density for the empirical observations. -/
theorem masks_normal (a d x : I → ℝ) (hd : ∀ i, |d i| ≤ 1) (n : ℕ) (t : ℝ) :
    (∫ z, mask Finset.univ a d (x + t • sums axis n z) ∂law (normals I)) =
      ∏ i, normalTest (a i) (d i) (x i) t n := by
  have hm (i : I) := ((normal_scores I).score i).measurable
  have hB := mask_test Finset.univ a d hd
  induction n generalizing x with
  | zero =>
    simp [sums_zero, normalTest, gaussianReal_zero_var, mask]
  | succ n ih =>
    rw [hB.step _ hm, integral_integral_swap (hB.pair (normals I) (normals I) hm hm n x t)]
    simp_rw [add_right_comm x (t • sums axis n _),ih]
    let φ (i : I) (y : ℝ) := normalTest (a i) (d i) (x i + t*y) t n
    exact (integral_fintype_prod_eq_prod (μ := fun _ : I => gaussianReal 0 1) φ).trans
      (Finset.prod_congr rfl fun _ _ => normal_step ..)

end Spline

/-- Scores in units of the standard deviation divided by h.
At a critical excursion h will be the iterated-logarithm height. -/
def scaled (F : I → X → ℝ) (h : ℝ) (n : ℕ) (z : ℕ → X) (i : I) :=
  h / √n * total (F i) n z

namespace Spline

def probeMean (a d : ℝ) := ∫ x, bump (a + d*x) ∂gaussianReal 0 1

theorem rescale_normal (a d h : ℝ) {n : ℕ} (hn : 0 < n) :
    normalTest a d 0 (h / √n) n = probeMean a (d * h) := by
  have he := (normal_change hn a (d*h)).symm
  simp only [normalTest, probeMean, zero_add, ← mul_assoc, ← mul_div_assoc]
  simpa only [← mul_assoc] using he

variable [Fintype I]

def cost (q : Measure X) (F : I → X → ℝ) :=
  256 ^ Fintype.card I * (thirdNorm q F + thirdNorm (normals I) axis)

theorem cost_nonneg (q : Measure X) (F : I → X → ℝ) : 0 ≤ cost q F :=
  mul_nonneg (by positivity) (add_nonneg (thirdNorm_nonneg _ _) (thirdNorm_nonneg _ _))

theorem cost_scale (q : Measure X) (F : I → X → ℝ) {h : ℝ} (hh : 0 ≤ h)
    {n : ℕ} (hn : 0 < n) :
    n * (256 ^ Fintype.card I * |h / √n|^3 * (thirdNorm q F + thirdNorm (normals I) axis)) =
      cost q F * h^3 / √n := by
  rw [abs_of_nonneg (by positivity), cost]
  have he : (√(n:ℝ))^2 = n := sq_sqrt (Nat.cast_nonneg n)
  field_simp
  rw [he]
  ring

end Spline

open Spline

/-- Comparison error of order h³/√n for arbitrary translated product
tests, with factors varying independently from coordinate to coordinate. -/
theorem OrthonormalScores.compare [Fintype I] (H : OrthonormalScores q F) (a d : I → ℝ)
    (hd : ∀ i, |d i| ≤ 1) {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 ≤ h) :
    |(∫ z, mask Finset.univ a d (scaled F h n z) ∂law q) -
      ∏ i, probeMean (a i) (d i * h)| ≤ cost q F * h^3 / √n := by
  have hG := normal_scores I
  have he (i j : I) : cross q (F i) (F j) = cross (normals I) (axis i) (axis j) := by
    by_cases h : i = j
    · subst j
      rw [H.unit, hG.unit]
    rw [H.perp _ _ h, hG.perp _ _ h]
  have hv := (mask_test Finset.univ a d hd).compare H.score hG.score H.third hG.third he
    n 0 (h / √n)
  rw [masks_normal a d 0 hd, Finset.card_univ, cost_scale q F hh hn] at hv
  simpa only [zero_add,Pi.zero_apply,fun i => rescale_normal (a i) (d i) h hn] using! hv

end Rati.SLT.Phase.Stream.LIL
