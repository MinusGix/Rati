/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Measure
import RatiSLT.Phase.Sequential
import Mathlib.Probability.ConditionalExpectation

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

open Rati.Learning MeasureTheory ProbabilityTheory SingularLearningTheory Filter
open Phase.Sequential
open scoped Topology

/-- The fair law used as the numéraire for binary histories. -/
abbrev fair := (ProbDist.uniform : ProbDist Bool ℝ).toPMF.toMeasure

def sign (b : Bool) : ℝ := if b then 1 else -1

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

variable (hiid : IsIIDSample fair X P)
include hiid

omit [IsProbabilityMeasure P] in
theorem signed_measurable (i : ℕ) : StronglyMeasurable (signed X i) :=
  ((measurable_of_finite sign).comp (hiid.measurePreserving i).measurable).stronglyMeasurable

omit [IsProbabilityMeasure P] in
theorem fair_prefix (n : ℕ) :
    MeasurePreserving (history X n) P (Measure.pi fun _ : Fin n => fair) := by
  refine ⟨Measurable.of_eval fun i => (hiid.measurePreserving i).measurable, ?_⟩
  have hi : iIndepFun (fun i : Fin n => X i) P := hiid.indep.precomp Fin.val_injective
  unfold history
  rw [hi.map_fun_eq_pi_map (f := fun i : Fin n => X i)
    (fun i => (hiid.measurePreserving i).measurable.aemeasurable)]
  simp_rw [fun i => (hiid.measurePreserving i).map_eq]

omit [IsProbabilityMeasure P] in
theorem history_integrable (n : ℕ) (f : Row n → ℝ) : Integrable (f ∘ history X n) P :=
  (fair_prefix hiid n).integrable_comp_of_integrable (g := f) Integrable.of_finite

omit [IsProbabilityMeasure P] in
theorem centered (n : ℕ) : (∫ ω, signed X n ω ∂P) = 0 := by
  have hm := hiid.measurePreserving n
  rw [signed, Function.comp_def, ← integral_map hm.measurable.aemeasurable
    (measurable_of_finite sign).aestronglyMeasurable, hm.map_eq,
    fair, ProbDist.integral_toPMF]
  norm_num [ProbDist.expect, ProbDist.uniform, sign]

def process (p : Weight) (X : ℕ → Ω → Bool) (n : ℕ) :=
  relative p (n + 1) ∘ history X (n + 1)

/-- The same likelihood process, with the empty history at date zero.
It shares the filtration of every continuous iid likelihood mixture. -/
def balance (p : Weight) (X : ℕ → Ω → Bool) (n : ℕ) := relative p n ∘ history X n

omit [IsProbabilityMeasure P] in
theorem observed_history (n : ℕ) (f : Row n → ℝ) :
    StronglyMeasurable[past hiid n] (f ∘ history X n) := by
  let : MeasurableSpace Ω := past hiid n
  exact ((measurable_of_finite _).comp
    (Measurable.of_eval fun i => observed hiid i.isLt)).stronglyMeasurable

theorem Coherent.fair_game (hp : Coherent p) : Martingale (balance p X) (past hiid) P := by
  have ht (n : ℕ) : Integrable (balance p X n) P := history_integrable hiid _ _
  refine martingale_of_condExp_sub_eq_zero_nat (fun n => observed_history hiid _ _) ht ?_
  intro n
  let G := stake p n ∘ history X n
  have he : balance p X (n + 1) - balance p X n = G * signed X n := by
    ext ω
    simp only [balance, Pi.sub_apply, Function.comp_apply, history_succ X n, hp.step]
    rfl
  have hY : Integrable (signed X n) P :=
    (hiid.measurePreserving _).integrable_comp_of_integrable (g := sign) Integrable.of_finite
  have hm : StronglyMeasurable[MeasurableSpace.comap (X n) inferInstance] (signed X n) :=
    ((measurable_of_finite sign).comp (comap_measurable _)).stronglyMeasurable
  rw [he]
  refine (condExp_mul_of_stronglyMeasurable_left (observed_history hiid n (stake p n))
    (he ▸ (ht _).sub (ht _)) hY).trans ?_
  filter_upwards [condExp_indep_eq (hiid.measurePreserving n).measurable.comap_le
    ((past hiid).le n) hm (fresh hiid n)] with ω hω
  rw [Pi.mul_apply, hω, centered hiid, mul_zero]
  rfl

/-- The original convention indexes the book by the last observation seen. -/
theorem Coherent.martingale (hp : Coherent p) :
    Martingale (process p X) (Filtration.natural (signed X) (signed_measurable hiid)) P := by
  refine martingale_of_setIntegral_eq_succ (fun n => adapted _ _)
    (fun _ => history_integrable hiid _ _) ?_
  intro n s hs
  have hle : Filtration.natural (signed X) (signed_measurable hiid) n ≤ past hiid (n + 1) :=
    iSup₂_le fun i hl => ((measurable_of_finite sign).comp
      (observed hiid (Nat.lt_succ_of_le hl))).comap_le
  exact (hp.fair_game hiid).setIntegral_eq (Nat.le_succ (n + 1)) (hle _ hs)

theorem Coherent.test (hp : Coherent p) : Capital (past hiid) P (balance p X) :=
  ⟨fun _ _ => mul_nonneg (by positivity) (hp.nonneg _ _), (hp.fair_game hiid).supermartingale⟩

theorem Coherent.ae_limit (hp : Coherent p) :
    ∀ᵐ ω ∂P, ∃ c ≥ (0 : ℝ), Tendsto (fun n => relative p n (history X n ω)) atTop (𝓝 c) :=
  (hp.test hiid).converges

/-- Choose each stake in advance. The set of traders included in
the reported wealth and the reporting date can both depend on the data. -/
theorem portfolio {I : Type*} {p : I → Weight} {a : I → ℝ} (hp : ∀ i, Coherent (p i))
    (ha : ∀ i, 0 ≤ a i) (hs : Summable (fun i => a i * p i 0 Fin.elim0)) :
    Portfolio (past hiid) P (fun i n ω => a i * balance (p i) X n ω) where
  entry i := ((hp i).test hiid).weight (ha i)
  budget := by
    have he (ω : Ω) : history X 0 ω = Fin.elim0 := Subsingleton.elim _ _
    simpa only [balance, Function.comp_apply, he, relative, pow_zero, one_mul, integral_const,
      probReal_univ, smul_eq_mul] using hs

end Rati.SLT.BinaryEvidence
