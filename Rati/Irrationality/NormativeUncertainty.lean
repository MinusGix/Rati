/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.Compartmentalization

/-!
# Normative Uncertainty, Scale-Hacking, Scale-Invariant Meta-Aggregation, and Reversibility

Formalizes decision-making under normative (moral / value) uncertainty across competing theories
`i : ι` with credences `w : ProbDist ι R`:

## Main definitions & results

1. **Intertheoretic Scale-Hacking / Normative Fanaticism (§1, `ℝ`-free)**:
   * `linearMetaAgg` and `rescaleTheory`: linear credence-weighted aggregation and single-theory
     positive utility rescaling.
   * `rescaleTheory_preserves_order` and `rescaleTheory_preserves_lt`: positive rescaling leaves
     every theory's own preference ranking identically invariant.
   * **`scale_hacking_hijacks_linear_agg`**: any theory `i₀` with positive credence `0 < w i₀`
     and a uniquely preferred action `a_star` can choose a positive scale factor `0 < lam` so that
     `a_star` strictly beats every other action under `linearMetaAgg`.
2. **Scale-Invariant Meta-Aggregation (§2)**:
   * **Range Normalization (`ℝ`-free)**: `rangeNorm`, `rangeNorm_nonneg`, `rangeNorm_le_one`,
     `rangeNorm_mono`, `rangeNorm_strictMono`, `rangeNorm_pos_affine_inv`, `normLinearMetaAgg`,
     **`normLinearMetaAgg_scale_inv`**, and **`normLinearMetaAgg_pareto`**.
   * **Normalized Minimax-Regret (`ℝ`-free)**: `normMaxRegret`, **`normMaxRegret_scale_inv`**,
     **`normMaxRegret_bounds`**, **`normMaxRegret_anti_pareto`**, and
     `normMaxRegret_strict_anti_pareto`.
   * **Nash Bargaining / Log-Welfare (`ℝ`)**: `nashMetaObj`, `nashMetaObj_pos_affine`,
     **`nashMetaObj_scale_shift_inv`**, `nashMetaObj_scale_shift_inv_le_iff`, and
     **`nashMetaObj_strict_pareto`**.
3. **Value of Philosophical Progress & The Reversibility Principle (§3, `ℝ`-free)**:
   * `lockInWelfare`, `philVoI`, and `reversibleWelfare`.
   * **`philVoI_nonneg`** (direct consequence of `rational_blackwell_voi`) and
     **`philVoI_mono_blackwell`**.
   * **`reversible_dominates_lockin_iff`** and `reversible_strictly_dominates_lockin_iff`:
     staying reversible beats irreversible lock-in iff flexibility cost is within `philVoI`.
   * **`philosophical_reversibility_witness`**: concrete `50/50` witness on `Bool` where
     `lockInWelfare = 5`, `bayesSignalWelfare = 10`, `philVoI = 5`, and
     `reversibleWelfare = 8 > 5` at flexibility cost `2`.
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

/-! ### §1 Intertheoretic Scale-Hacking / Normative Fanaticism (`ℝ`-Free) -/

section ScaleHacking

section RescaleTheory

variable {ι A R : Type*} [DecidableEq ι] [Field R]

/-- Rescale a single normative theory `i₀`'s utility function by factor `lam`, leaving all other
theories unchanged. -/
def rescaleTheory (i₀ : ι) (lam : R) (u : ι → A → R) : ι → A → R :=
  fun i a => if i = i₀ then lam * u i a else u i a

@[simp]
lemma rescaleTheory_self (i₀ : ι) (lam : R) (u : ι → A → R) (a : A) :
    rescaleTheory i₀ lam u i₀ a = lam * u i₀ a := by
  simp [rescaleTheory]

@[simp]
lemma rescaleTheory_ne {i₀ i : ι} (h : i ≠ i₀) (lam : R) (u : ι → A → R) (a : A) :
    rescaleTheory i₀ lam u i a = u i a := by
  simp [rescaleTheory, h]

/-- Positive rescaling of theory `i₀` leaves every theory's own weak preference order completely
invariant. -/
theorem rescaleTheory_preserves_order [LinearOrder R] [IsStrictOrderedRing R]
    (i₀ : ι) {lam : R} (hlam : 0 < lam) (u : ι → A → R) (i : ι) (a b : A) :
    u i a ≤ u i b ↔ rescaleTheory i₀ lam u i a ≤ rescaleTheory i₀ lam u i b := by
  unfold rescaleTheory
  split_ifs
  · exact (mul_le_mul_iff_right₀ hlam).symm
  · exact Iff.rfl

/-- Positive rescaling of theory `i₀` leaves every theory's own strict preference order completely
invariant. -/
theorem rescaleTheory_preserves_lt [LinearOrder R] [IsStrictOrderedRing R]
    (i₀ : ι) {lam : R} (hlam : 0 < lam) (u : ι → A → R) (i : ι) (a b : A) :
    u i a < u i b ↔ rescaleTheory i₀ lam u i a < rescaleTheory i₀ lam u i b := by
  unfold rescaleTheory
  split_ifs
  · exact (mul_lt_mul_iff_right₀ hlam).symm
  · exact Iff.rfl

end RescaleTheory

section LinearMetaAgg

variable {ι A R : Type*} [Fintype ι] [Field R] [LinearOrder R]

/-- Credence-weighted linear meta-aggregation `∑ i, w i * u i a` across competing normative
theories `i : ι`. -/
def linearMetaAgg (w : ProbDist ι R) (u : ι → A → R) (a : A) : R :=
  w.expect (fun i => u i a)

/-- **Intertheoretic Scale-Hacking / Normative Fanaticism (`scale_hacking_hijacks_linear_agg`)**:
For any finite theory set `ι`, finite action set `A`, credence `w`, theory `i₀` with positive
credence `0 < w i₀`, and action `a_star` strictly preferred by `i₀` over every other action, there
exists a positive rescaling `0 < lam` of theory `i₀` (preserving every theory's internal ranking)
under which `a_star` strictly dominates every other action in `linearMetaAgg`. -/
theorem scale_hacking_hijacks_linear_agg [DecidableEq ι] [Finite A] [IsStrictOrderedRing R]
    (w : ProbDist ι R) (u : ι → A → R) (i₀ : ι) (hw : 0 < w i₀) (a_star : A)
    (hpref : ∀ a : A, a ≠ a_star → u i₀ a < u i₀ a_star) :
    ∃ lam : R, 0 < lam ∧
      ∀ a : A, a ≠ a_star →
        linearMetaAgg w (rescaleTheory i₀ lam u) a <
          linearMetaAgg w (rescaleTheory i₀ lam u) a_star := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let S : Finset A := Finset.univ.erase a_star
  by_cases hS : S.Nonempty
  · let δ : R := S.inf' hS (fun a => u i₀ a_star - u i₀ a)
    have hδ_pos : 0 < δ := by
      rcases Finset.exists_mem_eq_inf' hS (fun a => u i₀ a_star - u i₀ a) with ⟨a₁, ha₁, hEq⟩
      dsimp only [δ]
      rw [hEq]
      exact sub_pos.mpr (hpref a₁ (Finset.mem_erase.mp ha₁).1)
    let otherDiff : A → R := fun a =>
      ∑ i ∈ Finset.univ.erase i₀, w i * (u i a - u i a_star)
    let M : R := S.sup' hS (fun a => |otherDiff a|)
    have hM_nonneg : 0 ≤ M := by
      rcases hS with ⟨a₁, ha₁⟩
      exact le_trans (abs_nonneg (otherDiff a₁)) (Finset.le_sup' (fun a => |otherDiff a|) ha₁)
    let lam : R := (M + 1) / (w i₀ * δ)
    have hdenom_pos : 0 < w i₀ * δ := mul_pos hw hδ_pos
    have hlam_pos : 0 < lam := div_pos (by linarith) hdenom_pos
    refine ⟨lam, hlam_pos, fun a ha => ?_⟩
    have haS : a ∈ S := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
    have hδ_le : δ ≤ u i₀ a_star - u i₀ a :=
      Finset.inf'_le (fun x => u i₀ a_star - u i₀ x) haS
    have hother_le : otherDiff a ≤ M :=
      le_trans (le_abs_self (otherDiff a)) (Finset.le_sup' (fun x => |otherDiff x|) haS)
    have hdecomp :
        linearMetaAgg w (rescaleTheory i₀ lam u) a_star -
          linearMetaAgg w (rescaleTheory i₀ lam u) a =
        w i₀ * lam * (u i₀ a_star - u i₀ a) - otherDiff a := by
      unfold linearMetaAgg
      rw [← ProbDist.expect_sub]
      simp only [ProbDist.expect]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest :
          ∑ i ∈ Finset.univ.erase i₀,
              w i * (rescaleTheory i₀ lam u i a_star - rescaleTheory i₀ lam u i a) =
            -otherDiff a := by
        simp only [otherDiff, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        rw [rescaleTheory_ne hne, rescaleTheory_ne hne]
        ring
      rw [rescaleTheory_self, rescaleTheory_self, hrest]
      ring
    have hscale_ge : M + 1 ≤ w i₀ * lam * (u i₀ a_star - u i₀ a) := by
      have hmul_eq : w i₀ * lam * δ = M + 1 := by
        have hw_ne : w i₀ ≠ 0 := ne_of_gt hw
        have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
        dsimp only [lam]
        field_simp [hw_ne, hδ_ne]
      calc M + 1 = w i₀ * lam * δ := hmul_eq.symm
        _ ≤ w i₀ * lam * (u i₀ a_star - u i₀ a) :=
            mul_le_mul_of_nonneg_left hδ_le (le_of_lt (mul_pos hw hlam_pos))
    linarith
  · refine ⟨1, zero_lt_one, fun a ha => ?_⟩
    exact absurd ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩⟩ hS

end LinearMetaAgg

end ScaleHacking

/-! ### §2 Scale-Invariant Meta-Aggregation -/

section RangeNormalization

variable {ι A R : Type*} [Fintype A] [Nonempty A] [Field R] [LinearOrder R]

/-- Range-normalized utility mapping `f : A → R` onto `[0, 1]` (or `0` when `f` is constant). -/
def rangeNorm (f : A → R) (a : A) : R :=
  if finMax f = finMin f then 0 else (f a - finMin f) / (finMax f - finMin f)

section OrderedRangeNorm

variable [IsStrictOrderedRing R]

lemma rangeNorm_nonneg (f : A → R) (a : A) : 0 ≤ rangeNorm f a := by
  unfold rangeNorm
  split_ifs with h
  · exact le_rfl
  · have hpos : 0 < finMax f - finMin f :=
      sub_pos.mpr (lt_of_le_of_ne (finMin_le_finMax f) (Ne.symm h))
    exact div_nonneg (sub_nonneg.mpr (finMin_le f a)) (le_of_lt hpos)

lemma rangeNorm_le_one (f : A → R) (a : A) : rangeNorm f a ≤ 1 := by
  unfold rangeNorm
  split_ifs with h
  · exact zero_le_one
  · have hpos : 0 < finMax f - finMin f :=
      sub_pos.mpr (lt_of_le_of_ne (finMin_le_finMax f) (Ne.symm h))
    exact (div_le_one hpos).mpr (sub_le_sub_right (le_finMax f a) (finMin f))

lemma rangeNorm_mono {f : A → R} {a b : A} (h : f a ≤ f b) :
    rangeNorm f a ≤ rangeNorm f b := by
  unfold rangeNorm
  split_ifs with hconst
  · exact le_rfl
  · have hpos : 0 < finMax f - finMin f :=
      sub_pos.mpr (lt_of_le_of_ne (finMin_le_finMax f) (Ne.symm hconst))
    exact div_le_div_of_nonneg_right (sub_le_sub_right h (finMin f)) (le_of_lt hpos)

lemma rangeNorm_strictMono {f : A → R} {a b : A} (h : f a < f b) :
    rangeNorm f a < rangeNorm f b := by
  have hlt : finMin f < finMax f :=
    lt_of_le_of_lt (finMin_le f a) (lt_of_lt_of_le h (le_finMax f b))
  have hne : finMax f ≠ finMin f := ne_of_gt hlt
  have hpos : 0 < finMax f - finMin f := sub_pos.mpr hlt
  unfold rangeNorm
  simp only [hne, ↓reduceIte]
  exact div_lt_div_of_pos_right (sub_lt_sub_right h (finMin f)) hpos

/-- **Exact Positive Affine Invariance of Range Normalization (`ℝ`-free)**: for every `lam > 0`
and every constant shift `c`, `rangeNorm (fun a => lam * f a + c) = rangeNorm f`. -/
theorem rangeNorm_pos_affine_inv (f : A → R) {lam : R} (hlam : 0 < lam) (c : R) :
    rangeNorm (fun a => lam * f a + c) = rangeNorm f := by
  have hmax : finMax (fun a => lam * f a + c) = lam * finMax f + c := by
    rw [finMax_add_const, finMax_mul_nonneg (le_of_lt hlam)]
  have hmin : finMin (fun a => lam * f a + c) = lam * finMin f + c := by
    rw [finMin_add_const, finMin_mul_nonneg (le_of_lt hlam)]
  have hiff : lam * finMax f + c = lam * finMin f + c ↔ finMax f = finMin f := by
    rw [add_left_inj, mul_right_inj' (ne_of_gt hlam)]
  funext a
  unfold rangeNorm
  rw [hmax, hmin]
  by_cases hconst : finMax f = finMin f
  · simp [hconst]
  · have hconst' : lam * finMax f + c ≠ lam * finMin f + c := mt hiff.mp hconst
    simp only [hconst, hconst', ↓reduceIte]
    have hnum : lam * f a + c - (lam * finMin f + c) = lam * (f a - finMin f) := by ring
    have hden : lam * finMax f + c - (lam * finMin f + c) = lam * (finMax f - finMin f) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (ne_of_gt hlam)]

/-- Range-normalized credence-weighted linear meta-aggregation: each theory `u i` is normalized to
`[0, 1]` before taking the `w`-expectation. -/
def normLinearMetaAgg [Fintype ι] (w : ProbDist ι R) (u : ι → A → R) (a : A) : R :=
  w.expect (fun i => rangeNorm (u i) a)

lemma normLinearMetaAgg_nonneg [Fintype ι] (w : ProbDist ι R) (u : ι → A → R) (a : A) :
    0 ≤ normLinearMetaAgg w u a :=
  Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (rangeNorm_nonneg (u i) a)

lemma normLinearMetaAgg_le_one [Fintype ι] (w : ProbDist ι R) (u : ι → A → R) (a : A) :
    normLinearMetaAgg w u a ≤ 1 := by
  calc normLinearMetaAgg w u a
      ≤ w.expect (fun _ => (1 : R)) := w.expect_mono fun i => rangeNorm_le_one (u i) a
    _ = 1 := w.expect_const 1

/-- **Scale & Shift Invariance of `normLinearMetaAgg` (`ℝ`-free)**: independently rescaling every
theory `i` by any positive affine transform `lam i * u i a + c i` (`0 < lam i`) leaves
`normLinearMetaAgg` identically unchanged. -/
theorem normLinearMetaAgg_scale_inv [Fintype ι] (w : ProbDist ι R) (u : ι → A → R)
    (lam c : ι → R) (hlam : ∀ i, 0 < lam i) :
    normLinearMetaAgg w (fun i a => lam i * u i a + c i) = normLinearMetaAgg w u := by
  funext a
  unfold normLinearMetaAgg
  refine w.expect_congr fun i => ?_
  exact congrFun (rangeNorm_pos_affine_inv (u i) (hlam i) (c i)) a

/-- Weak Pareto efficiency of `normLinearMetaAgg` (`ℝ`-free). -/
theorem normLinearMetaAgg_weak_pareto [Fintype ι] (w : ProbDist ι R) (u : ι → A → R)
    {a b : A} (hle : ∀ i, u i a ≤ u i b) :
    normLinearMetaAgg w u a ≤ normLinearMetaAgg w u b :=
  w.expect_mono fun i => rangeNorm_mono (hle i)

/-- **Strict Pareto Efficiency of `normLinearMetaAgg` (`ℝ`-free)**: if every theory weakly prefers
`b` to `a` and at least one positively weighted theory strictly prefers `b` to `a`, then
`normLinearMetaAgg w u a < normLinearMetaAgg w u b`. -/
theorem normLinearMetaAgg_pareto [Fintype ι] (w : ProbDist ι R) (u : ι → A → R)
    {a b : A} (hle : ∀ i, u i a ≤ u i b) (hstrict : ∃ i, 0 < w i ∧ u i a < u i b) :
    normLinearMetaAgg w u a < normLinearMetaAgg w u b := by
  rcases hstrict with ⟨i₀, hw₀, hlt₀⟩
  unfold normLinearMetaAgg ProbDist.expect
  refine Finset.sum_lt_sum
    (fun i _ => mul_le_mul_of_nonneg_left (rangeNorm_mono (hle i)) (w.nonneg i))
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (rangeNorm_strictMono hlt₀) hw₀⟩

/-- Normalized worst-case (minimax) regret across theories `i : ι`:
`max_i (1 - rangeNorm (u i) a)`. -/
def normMaxRegret [Fintype ι] [Nonempty ι] (u : ι → A → R) (a : A) : R :=
  finMax (fun i => 1 - rangeNorm (u i) a)

/-- **Scale & Shift Invariance of `normMaxRegret` (`ℝ`-free)**: arbitrary per-theory positive
affine rescalings `lam i * u i a + c i` (`0 < lam i`) leave `normMaxRegret` identically
unchanged. -/
theorem normMaxRegret_scale_inv [Fintype ι] [Nonempty ι] (u : ι → A → R)
    (lam c : ι → R) (hlam : ∀ i, 0 < lam i) :
    normMaxRegret (fun i a => lam i * u i a + c i) = normMaxRegret u := by
  funext a
  unfold normMaxRegret
  congr 1
  funext i
  rw [rangeNorm_pos_affine_inv (u i) (hlam i) (c i)]

/-- **Unit-Interval Bounds for `normMaxRegret` (`ℝ`-free)**: `0 ≤ normMaxRegret u a ≤ 1`. -/
theorem normMaxRegret_bounds [Fintype ι] [Nonempty ι] (u : ι → A → R) (a : A) :
    0 ≤ normMaxRegret u a ∧ normMaxRegret u a ≤ 1 := by
  constructor
  · have hi := Classical.arbitrary ι
    exact le_trans (sub_nonneg.mpr (rangeNorm_le_one (u hi) a))
      (le_finMax (fun i => 1 - rangeNorm (u i) a) hi)
  · refine finMax_le_iff.mpr fun i => ?_
    linarith [rangeNorm_nonneg (u i) a]

/-- **Pareto Monotonicity of `normMaxRegret` (`ℝ`-free)**: weakly improving every theory's payoff
weakly reduces normalized worst-case regret. -/
theorem normMaxRegret_anti_pareto [Fintype ι] [Nonempty ι] (u : ι → A → R)
    {a b : A} (hle : ∀ i, u i a ≤ u i b) :
    normMaxRegret u b ≤ normMaxRegret u a :=
  finMax_mono fun i => sub_le_sub_left (rangeNorm_mono (hle i)) 1

/-- **Strict Pareto Monotonicity of `normMaxRegret` (`ℝ`-free)**: strictly improving every theory's
payoff strictly reduces normalized worst-case regret. -/
theorem normMaxRegret_strict_anti_pareto [Fintype ι] [Nonempty ι] (u : ι → A → R)
    {a b : A} (hlt : ∀ i, u i a < u i b) :
    normMaxRegret u b < normMaxRegret u a := by
  rcases finMax_exists (fun i => 1 - rangeNorm (u i) b) with ⟨i₀, hi₀⟩
  calc normMaxRegret u b
      = 1 - rangeNorm (u i₀) b := hi₀
    _ < 1 - rangeNorm (u i₀) a := sub_lt_sub_left (rangeNorm_strictMono (hlt i₀)) 1
    _ ≤ normMaxRegret u a := le_finMax (fun i => 1 - rangeNorm (u i) a) i₀

end OrderedRangeNorm

end RangeNormalization

section NashBargaining

variable {ι A : Type*} [Fintype ι]

/-- Credence-weighted Nash bargaining (log-welfare) meta-objective relative to a disagreement /
status-quo action `a₀`: `∑ i, w i * log (u i a - u i a₀)`. -/
noncomputable def nashMetaObj (w : ProbDist ι ℝ) (u : ι → A → ℝ) (a₀ a : A) : ℝ :=
  w.expect (fun i => Real.log (u i a - u i a₀))

/-- Positive affine rescaling shifts `nashMetaObj` by an action-independent constant
`w.expect (fun i => Real.log (lam i))` on the positive-gain region. -/
lemma nashMetaObj_pos_affine (w : ProbDist ι ℝ) (u : ι → A → ℝ)
    (lam c : ι → ℝ) (hlam : ∀ i, 0 < lam i) (a₀ a : A)
    (hpos : ∀ i, 0 < w i → u i a₀ < u i a) :
    nashMetaObj w (fun i x => lam i * u i x + c i) a₀ a =
      nashMetaObj w u a₀ a + w.expect (fun i => Real.log (lam i)) := by
  unfold nashMetaObj
  rw [← ProbDist.expect_add]
  simp only [ProbDist.expect]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hw0 : w i = 0
  · simp [hw0]
  · have hwi : 0 < w i := lt_of_le_of_ne (w.nonneg i) (Ne.symm hw0)
    have hdiff_pos : 0 < u i a - u i a₀ := sub_pos.mpr (hpos i hwi)
    have hrew : (lam i * u i a + c i) - (lam i * u i a₀ + c i) = lam i * (u i a - u i a₀) := by
      ring
    rw [hrew, Real.log_mul (ne_of_gt (hlam i)) (ne_of_gt hdiff_pos), add_comm]

/-- **Exact Scale & Shift Invariance of Nash Bargaining Differences
(`nashMetaObj_scale_shift_inv`)**: on the positive-gain region above status quo `a₀`, arbitrary
per-theory positive affine rescalings `u' i x = lam i * u i x + c i` (`0 < lam i`) leave pairwise
`nashMetaObj` differences identically unchanged. -/
theorem nashMetaObj_scale_shift_inv (w : ProbDist ι ℝ) (u : ι → A → ℝ)
    (lam c : ι → ℝ) (hlam : ∀ i, 0 < lam i) (a₀ a b : A)
    (hpos : ∀ i, 0 < w i → u i a₀ < u i a ∧ u i a₀ < u i b) :
    nashMetaObj w (fun i x => lam i * u i x + c i) a₀ a -
        nashMetaObj w (fun i x => lam i * u i x + c i) a₀ b =
      nashMetaObj w u a₀ a - nashMetaObj w u a₀ b := by
  rw [nashMetaObj_pos_affine w u lam c hlam a₀ a (fun i hw => (hpos i hw).1),
      nashMetaObj_pos_affine w u lam c hlam a₀ b (fun i hw => (hpos i hw).2)]
  ring

/-- **Ordinal Scale & Shift Invariance of Nash Bargaining**: pairwise action rankings under
`nashMetaObj` are completely invariant to arbitrary per-theory positive affine rescalings. -/
theorem nashMetaObj_scale_shift_inv_le_iff (w : ProbDist ι ℝ) (u : ι → A → ℝ)
    (lam c : ι → ℝ) (hlam : ∀ i, 0 < lam i) (a₀ a b : A)
    (hpos : ∀ i, 0 < w i → u i a₀ < u i a ∧ u i a₀ < u i b) :
    nashMetaObj w (fun i x => lam i * u i x + c i) a₀ a ≤
        nashMetaObj w (fun i x => lam i * u i x + c i) a₀ b ↔
      nashMetaObj w u a₀ a ≤ nashMetaObj w u a₀ b := by
  have hEq := nashMetaObj_scale_shift_inv w u lam c hlam a₀ a b hpos
  constructor <;> intro h <;> linarith

/-- Weak Pareto efficiency of `nashMetaObj` on the positive-gain region. -/
theorem nashMetaObj_pareto (w : ProbDist ι ℝ) (u : ι → A → ℝ) (a₀ : A)
    {a b : A} (hpos : ∀ i, 0 < w i → u i a₀ < u i a) (hle : ∀ i, u i a ≤ u i b) :
    nashMetaObj w u a₀ a ≤ nashMetaObj w u a₀ b := by
  unfold nashMetaObj ProbDist.expect
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hw0 : w i = 0
  · simp [hw0]
  · have hwi : 0 < w i := lt_of_le_of_ne (w.nonneg i) (Ne.symm hw0)
    have hdiff_pos : 0 < u i a - u i a₀ := sub_pos.mpr (hpos i hwi)
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log hdiff_pos (sub_le_sub_right (hle i) (u i a₀))) (w.nonneg i)

/-- **Strict Pareto Efficiency of `nashMetaObj` (`nashMetaObj_strict_pareto`)**: on the
positive-gain region above `a₀`, if every theory weakly prefers `b` to `a` and at least one
positively weighted theory strictly prefers `b` to `a`, then
`nashMetaObj w u a₀ a < nashMetaObj w u a₀ b`. -/
theorem nashMetaObj_strict_pareto (w : ProbDist ι ℝ) (u : ι → A → ℝ) (a₀ : A)
    {a b : A} (hpos : ∀ i, 0 < w i → u i a₀ < u i a)
    (hle : ∀ i, u i a ≤ u i b) (hstrict : ∃ i, 0 < w i ∧ u i a < u i b) :
    nashMetaObj w u a₀ a < nashMetaObj w u a₀ b := by
  rcases hstrict with ⟨i₀, hw₀, hlt₀⟩
  unfold nashMetaObj ProbDist.expect
  refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · intro i _
    by_cases hw0 : w i = 0
    · simp [hw0]
    · have hwi : 0 < w i := lt_of_le_of_ne (w.nonneg i) (Ne.symm hw0)
      have hdiff_pos : 0 < u i a - u i a₀ := sub_pos.mpr (hpos i hwi)
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log hdiff_pos (sub_le_sub_right (hle i) (u i a₀))) (w.nonneg i)
  · have hdiff_pos : 0 < u i₀ a - u i₀ a₀ := sub_pos.mpr (hpos i₀ hw₀)
    exact mul_lt_mul_of_pos_left
      (Real.log_lt_log hdiff_pos (sub_lt_sub_right hlt₀ (u i₀ a₀))) hw₀

end NashBargaining

/-! ### §3 Value of Philosophical Progress & The Reversibility Principle (`ℝ`-Free) -/

section ReversibilityPrinciple

private lemma blackwellDominates_noInfo {Θ M R : Type*} [Fintype M]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (G : Channel Θ M R) :
    G.BlackwellDominates (Channel.ofDet (R := R) (fun _ : Θ => ())) := by
  refine ⟨Channel.ofDet (R := R) (fun _ : M => ()), ?_⟩
  ext θ u
  cases u
  simp [Channel.comp_apply, (G θ).sum_eq_one]

section GeneralReversibility

variable {Θ A M R : Type*} [Fintype Θ] [Fintype A] [Fintype M] [Nonempty A]
variable [Field R] [LinearOrder R]

/-- Best expected welfare achievable by irreversible lock-in before philosophical inquiry:
`max_a 𝔼_{θ ∼ w}[u θ a]`. -/
def lockInWelfare (w : ProbDist Θ R) (u : Θ → A → R) : R :=
  finMax (fun a => w.expect (fun θ => u θ a))

/-- Value of Philosophical Progress (Value of Information of moral inquiry channel `G`):
excess expected welfare from acting after observing `G` compared to immediate lock-in. -/
def philVoI (w : ProbDist Θ R) (u : Θ → A → R) (G : Channel Θ M R) : R :=
  bayesSignalWelfare w u G - lockInWelfare w u

/-- Net expected welfare of maintaining reversibility at flexibility cost `cost` and acting after
philosophical inquiry `G`. -/
def reversibleWelfare (w : ProbDist Θ R) (u : Θ → A → R) (G : Channel Θ M R) (cost : R) : R :=
  bayesSignalWelfare w u G - cost

section OrderedReversibility

variable [IsStrictOrderedRing R]

/-- Immediate lock-in welfare coincides with rational Bayesian welfare under the uninformative
constant channel. -/
lemma lockInWelfare_eq_bayesSignalWelfare_noInfo (w : ProbDist Θ R) (u : Θ → A → R) :
    lockInWelfare w u =
      bayesSignalWelfare w u (Channel.ofDet (R := R) (fun _ : Θ => ())) :=
  (bayesSignalWelfare_noInfo w u).symm

/-- **Nonnegativity of Philosophical Value of Information (`philVoI_nonneg`, `ℝ`-free)**:
philosophical inquiry never reduces rational expected welfare (`0 ≤ philVoI w u G`), as a direct
consequence of `rational_blackwell_voi`. -/
theorem philVoI_nonneg (w : ProbDist Θ R) (u : Θ → A → R) (G : Channel Θ M R) :
    0 ≤ philVoI w u G := by
  unfold philVoI
  rw [sub_nonneg, lockInWelfare_eq_bayesSignalWelfare_noInfo]
  exact rational_blackwell_voi w u (blackwellDominates_noInfo G)

/-- **Blackwell Monotonicity of Philosophical VoI (`philVoI_mono_blackwell`, `ℝ`-free)**:
more informative philosophical inquiry (`G₁ ⪰ G₂`) weakly increases `philVoI`. -/
theorem philVoI_mono_blackwell {M₁ M₂ : Type*} [Fintype M₁] [Fintype M₂]
    (w : ProbDist Θ R) (u : Θ → A → R)
    {G₁ : Channel Θ M₁ R} {G₂ : Channel Θ M₂ R}
    (hdom : G₁.BlackwellDominates G₂) :
    philVoI w u G₂ ≤ philVoI w u G₁ := by
  unfold philVoI
  exact sub_le_sub_right (rational_blackwell_voi w u hdom) _

/-- Zero philosophical inquiry yields exact zero `philVoI`. -/
lemma philVoI_noInfo (w : ProbDist Θ R) (u : Θ → A → R) :
    philVoI w u (Channel.ofDet (R := R) (fun _ : Θ => ())) = 0 := by
  unfold philVoI
  rw [lockInWelfare_eq_bayesSignalWelfare_noInfo, sub_self]

/-- **The Reversibility Principle (`reversible_dominates_lockin_iff`, `ℝ`-free)**:
staying reversible at flexibility cost `cost` weakly beats irreversible lock-in if and only if
`cost` does not exceed the philosophical Value of Information `philVoI w u G`. -/
theorem reversible_dominates_lockin_iff (w : ProbDist Θ R) (u : Θ → A → R)
    (G : Channel Θ M R) (cost : R) :
    lockInWelfare w u ≤ reversibleWelfare w u G cost ↔ cost ≤ philVoI w u G := by
  unfold reversibleWelfare philVoI
  constructor <;> intro h <;> linarith

/-- **Strict Reversibility Principle (`reversible_strictly_dominates_lockin_iff`, `ℝ`-free)**:
staying reversible strictly beats irreversible lock-in if and only if `cost < philVoI w u G`. -/
theorem reversible_strictly_dominates_lockin_iff (w : ProbDist Θ R) (u : Θ → A → R)
    (G : Channel Θ M R) (cost : R) :
    lockInWelfare w u < reversibleWelfare w u G cost ↔ cost < philVoI w u G := by
  unfold reversibleWelfare philVoI
  constructor <;> intro h <;> linarith

end OrderedReversibility

end GeneralReversibility

section ConcreteWitness

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Symmetric two-theory utility witness on `Θ = Bool`, `A = Bool`:
theory `false` scores `(10, 0)` and theory `true` scores `(0, 10)`. -/
def philWitnessUtil (θ a : Bool) : R :=
  if θ = a then 10 else 0

/-- **Concrete Reversibility Witness (`philosophical_reversibility_witness`, `ℝ`-free)**:
under uniform `50/50` credence on `Θ = Bool`, actions `A = Bool`, utilities `u false = (10, 0)`
and `u true = (0, 10)`, full philosophical inquiry `G = Channel.ofDet id`, and flexibility cost
`cost = 2`:
* `lockInWelfare = 5` (every irreversible action yields expected welfare `5`),
* `bayesSignalWelfare = 10`,
* `philVoI = 5`,
* `reversibleWelfare = 8 > 5` (staying reversible strictly beats EVERY irreversible commitment). -/
theorem philosophical_reversibility_witness :
    let w : ProbDist Bool R := ProbDist.uniform
    let G : Channel Bool Bool R := Channel.ofDet (R := R) id
    lockInWelfare w philWitnessUtil = 5 ∧
    bayesSignalWelfare w philWitnessUtil G = 10 ∧
    philVoI w philWitnessUtil G = 5 ∧
    reversibleWelfare w philWitnessUtil G 2 = 8 ∧
    lockInWelfare w philWitnessUtil < reversibleWelfare w philWitnessUtil G 2 ∧
    ∀ a : Bool,
      w.expect (fun θ => philWitnessUtil θ a) < reversibleWelfare w philWitnessUtil G 2 := by
  intro w G
  have hexp : ∀ a : Bool, w.expect (fun θ => philWitnessUtil θ a) = 5 := by
    intro a
    cases a <;> simp [w, ProbDist.expect, philWitnessUtil] <;> norm_num
  have hlock : lockInWelfare w philWitnessUtil = 5 := by
    unfold lockInWelfare
    simp_rw [hexp]
    exact finMax_const (5 : R)
  have hbayes : bayesSignalWelfare w philWitnessUtil G = 10 := by
    rw [bayesSignalWelfare_ofDet_id, Fintype.sum_bool]
    simp only [w, ProbDist.uniform_apply, Fintype.card_bool, finMax_bool, philWitnessUtil]
    norm_num
  have hvoi : philVoI w philWitnessUtil G = 5 := by
    unfold philVoI
    rw [hbayes, hlock]
    norm_num
  have hrev : reversibleWelfare w philWitnessUtil G 2 = 8 := by
    unfold reversibleWelfare
    rw [hbayes]
    norm_num
  refine ⟨hlock, hbayes, hvoi, hrev, ?_, fun a => ?_⟩
  · rw [hlock, hrev]
    norm_num
  · rw [hexp a, hrev]
    norm_num

end ConcreteWitness

end ReversibilityPrinciple

end Rati.Irrationality
