/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeExpectation
import RatiSLT.IndependentSeries

/-!
# Evidence on an infinite binary history

Any coherent nonnegative family of weights on finite records has
a finite limiting likelihood ratio against fair data, almost surely.
This includes mixtures with uncountably many parameters and unnormalized
weights for posterior numerators. No assumptions on the alternatives'
independence or proximity to the reference law are needed.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning MeasureTheory ProbabilityTheory SingularLearningTheory Filter DiscountProbe
open scoped ENNReal Topology

abbrev Row (n : ℕ) := Fin n → Bool
abbrev Weight := (n : ℕ) → Row n → ℝ

def follow {n : ℕ} (a : Row n) (b : Bool) : Row (n + 1) :=
  Fin.snoc (α := fun _ => Bool) a b

structure Coherent (p : Weight) : Prop where
  nonneg : ∀ n a, 0 ≤ p n a
  split : ∀ n a, p (n + 1) (follow a true) + p (n + 1) (follow a false) = p n a

/-- Likelihood ratio against the fair product law. -/
def relative (p : Weight) (n : ℕ) (a : Row n) := 2 ^ n * p n a

def stake (p : Weight) (n : ℕ) (a : Row n) :=
  2 ^ n * (p (n + 1) (follow a true) - p (n + 1) (follow a false))

variable {p : Weight} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool}

theorem Coherent.step (hp : Coherent p) (n : ℕ) (a : Row n) (b : Bool) :
    relative p (n + 1) (follow a b) - relative p n a = stake p n a * sign b := by
  rw [relative, relative, stake, pow_succ, ← hp.split n a]
  cases b <;> simp [sign] <;> ring

def history (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) : Row n := fun i => X i ω

omit [MeasurableSpace Ω] in
theorem history_succ (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    history X (n + 1) ω = follow (history X n ω) (X n ω) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [follow, Fin.snoc_last]
    rfl
  · rw [follow, Fin.snoc_castSucc]
    rfl

def signed (X : ℕ → Ω → Bool) (i : ℕ) := sign ∘ X i

theorem adapted {hm : ∀ i, StronglyMeasurable (signed X i)} (n : ℕ) (f : Row (n + 1) → ℝ) :
    StronglyMeasurable[(Filtration.natural (signed X) hm) n] (f ∘ history X (n + 1)) := by
  have hi (i : Fin (n + 1)) := ((Filtration.stronglyAdapted_natural hm).stronglyMeasurable_le
    (Nat.le_of_lt_succ i.isLt)).measurable
  let : MeasurableSpace Ω := (Filtration.natural (signed X) hm) n
  refine ((measurable_of_finite f).comp (Measurable.of_eval fun i => ?_)).stronglyMeasurable
  have he : (fun ω => history X (n + 1) ω i) =
      fun ω => if 0 < signed X i ω then true else false := by
    ext ω
    cases hx : X i ω <;> norm_num [history, signed, sign, hx]
  rw [he]
  exact Measurable.ite (measurableSet_lt measurable_const (hi i))
    measurable_const measurable_const

variable (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P)
include hiid

omit [IsProbabilityMeasure P] in
theorem signed_measurable (i : ℕ) : StronglyMeasurable (signed X i) :=
  ((measurable_of_finite sign).comp (hiid.measurePreserving i).measurable).stronglyMeasurable

omit [IsProbabilityMeasure P] in
theorem fair_prefix (n : ℕ) : IsProbeSample P (fun _ : Fin n => 0) 0 (fun i => X i) := by
  refine ⟨fun i => ?_, hiid.indep.precomp Fin.val_injective⟩
  rw [mul_zero]
  exact hiid.measurePreserving i

omit [IsProbabilityMeasure P] in
theorem history_integrable (n : ℕ) (f : Row n → ℝ) : Integrable (f ∘ history X n) P :=
  (fair_prefix hiid n).joint_law.integrable_comp_of_integrable (g := f) Integrable.of_finite

omit [IsProbabilityMeasure P] in
theorem centered (n : ℕ) : (∫ ω, signed X n ω ∂P) = 0 := by
  have hm := hiid.measurePreserving n
  rw [signed, Function.comp_def, ← integral_map hm.measurable.aemeasurable
    (measurable_of_finite sign).aestronglyMeasurable, hm.map_eq,
    ProbDist.integral_toPMF, expect_sign, Real.tanh_zero]

def process (p : Weight) (X : ℕ → Ω → Bool) (n : ℕ) :=
  relative p (n + 1) ∘ history X (n + 1)

theorem Coherent.martingale (hp : Coherent p) :
    Martingale (process p X) (Filtration.natural (signed X) (signed_measurable hiid)) P := by
  have hm := signed_measurable hiid
  have hi : iIndepFun (signed X) P :=
    hiid.indep.comp (fun _ => sign) (fun _ => measurable_of_finite _)
  have ht (n : ℕ) : Integrable (process p X n) P := history_integrable hiid _ _
  refine martingale_of_condExp_sub_eq_zero_nat (fun n => adapted _ _) ht (fun n => ?_)
  let G := stake p (n + 1) ∘ history X (n + 1)
  have he : process p X (n + 1) - process p X n = G * signed X (n + 1) := by
    ext ω
    simp only [process, Pi.sub_apply, Function.comp_apply, history_succ X (n + 1), hp.step]
    rfl
  have hG : StronglyMeasurable[(Filtration.natural (signed X) hm) n] G := adapted _ _
  have hI : Integrable (G * signed X (n + 1)) P := he ▸ (ht _).sub (ht _)
  have hY : Integrable (signed X (n + 1)) P :=
    (hiid.measurePreserving _).integrable_comp_of_integrable (g := sign) Integrable.of_finite
  rw [he]
  refine (condExp_mul_of_stronglyMeasurable_left hG hI hY).trans ?_
  filter_upwards [hi.condExp_natural_ae_eq_of_lt hm (Nat.lt_succ_self n)] with ω hω
  rw [Pi.mul_apply, hω, centered hiid, mul_zero]
  rfl

theorem Coherent.ae_limit (hp : Coherent p) :
    ∀ᵐ ω ∂P, ∃ c ≥ (0 : ℝ), Tendsto (fun n => relative p n (history X n ω)) atTop (𝓝 c) := by
  have h := hp.martingale hiid
  have hb (n : ℕ) : eLpNorm (process p X n) 1 P ≤
      ENNReal.ofReal (∫ ω, process p X 0 ω ∂P) := by
    have he : (∫ ω, process p X 0 ω ∂P) = ∫ ω, process p X n ω ∂P := by
      simpa only [setIntegral_univ] using
        h.setIntegral_eq (Nat.zero_le n) (MeasurableSet.univ)
    have hn (ω : Ω) : 0 ≤ process p X n ω :=
      mul_nonneg (by positivity) (hp.nonneg _ _)
    rw [eLpNorm_one_eq_lintegral_eNorm (h.integrable n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (h.integrable n), he]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _), le_refl]
  filter_upwards [h.submartingale.exists_ae_tendsto_of_bdd
    ((iSup_le hb).trans_lt ENNReal.ofReal_lt_top)] with ω hω
  obtain ⟨c, hc⟩ := hω
  refine ⟨c, ge_of_tendsto hc (Eventually.of_forall fun n => ?_),
    (tendsto_add_atTop_iff_nat 1).mp hc⟩
  exact mul_nonneg (by positivity) (hp.nonneg _ _)

end Rati.SLT.BinaryEvidence
