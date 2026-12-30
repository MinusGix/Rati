/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.QuantitativeSplitting
import Rati.Learning.BayesComparison
import Rati.Learning.ProductError

/-!
# Which concept splits change decisions?

For a general acceptable-action relation a reading suffices iff the
acceptable sets in each of its fibers have a common member. This
applies to an arbitrary family of unresolved preference completions.

For a given scalar decision problem the same intersection test, applied
to *conditional* maximizers, characterizes strict gain from refinement.
The gain is the expected conditional regret of the old rule. We bound
it sharply using the change in resampling energy of the payoff columns
and recover a scalar energy drop exactly with one finite decision problem.
-/

noncomputable section

namespace Rati.Values.Decision

open Rati.Condensation Rati.Learning Rati.Math

section Acceptable

variable {E X Y A R : Type*} {z : E → X} {y : E → Y} {ok : E → A → Prop}

/-- A reading supports a common choice in each nonempty fiber. -/
def Supports (z : E → X) (ok : E → A → Prop) : Prop :=
  ∀ e, ∃ a, ∀ f, z f = z e → ok f a

theorem Supports.refine (h : Supports z ok) (he : Function.FactorsThrough z y) :
    Supports y ok := by
  intro e
  obtain ⟨a, ha⟩ := h e
  exact ⟨a, fun f hf => ha f (he hf)⟩

theorem supports_iff_rule [Nonempty A] :
    Supports z ok ↔ ∃ d : X → A, ∀ e, ok e (d (z e)) := by
  constructor
  · intro h
    have aux (x : X) : ∃ a, ∀ f, z f = x → ok f a := by
      by_cases he : ∃ e, z e = x
      · obtain ⟨e, rfl⟩ := he
        exact h e
      · exact ⟨Classical.arbitrary A, fun f hf => (he ⟨f, hf⟩).elim⟩
    choose d hd using aux
    exact ⟨d, fun e => hd _ _ rfl⟩
  · rintro ⟨d, hd⟩ e
    exact ⟨d (z e), fun f hf => by rw [← hf]; exact hd f⟩

/-- A single state-dependent choice with no more information than `z`. -/
theorem supports_iff_choice [Nonempty A] :
    Supports z ok ↔ ∃ f : E → A, Function.FactorsThrough f z ∧ ∀ e, ok e (f e) := by
  rw [supports_iff_rule]
  exact ⟨fun ⟨d, h⟩ => ⟨d ∘ z, fun _ _ he => congrArg d he, h⟩, fun ⟨f, hf, h⟩ =>
    let ⟨d, hd⟩ := (Function.factorsThrough_iff f).mp hf
    ⟨d, fun e => by simpa [hd] using h e⟩⟩

/-- A robust optimum must be best under every completion. There is no
prior over completions, and the admissible set can be empty. -/
def Best [LinearOrder R] (U : E → Set (A → R)) (e : E) (a : A) : Prop :=
  ∀ b, valConeLe (U e) b a

/-- Pool each fiber's unresolved comparisons. The pooled family may
have no maximum even when every individual family has one. -/
theorem supports_best_iff [LinearOrder R] (z : E → X) (U : E → Set (A → R)) :
    Supports z (Best U) ↔
      ∀ e, ∃ a, ∀ b, valConeLe (⋃ f, ⋃ (_ : z f = z e), U f) b a := by
  constructor
  · intro h e
    obtain ⟨a, ha⟩ := h e
    refine ⟨a, fun b u hu => ?_⟩
    obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hu
    obtain ⟨hfe, hfu⟩ := Set.mem_iUnion.mp hf
    exact ha f hfe b u hfu
  · intro h e
    obtain ⟨a, ha⟩ := h e
    exact ⟨a, fun f hf b u hu => ha b u
      (Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion.mpr ⟨hf, hu⟩⟩)⟩

end Acceptable

variable {E X Y : Type} {A : Type*} [Fintype E] (μ : Law E) {z : E → X} {y : E → Y}

/-- Expected payoff of a policy using the given observation. -/
def reward (z : E → X) (u : E → A → ℝ) (d : X → A) :=
  μ.p.expect fun e => u e (d (z e))

/-- Payoff given a cell. Evaluated only at observed cells. -/
def conditional (z : E → X) (u : E → A → ℝ) (x : X) (a : A) :=
  μ.predict z (fun e => u e a) x

/-- Replace a payoff by its conditional mean even when the action is
selected using the observation. -/
theorem reward_eq (z : E → X) (u : E → A → ℝ) (d : X → A) :
    reward μ z u d = μ.p.expect (fun e => conditional μ z u (z e) (d (z e))) := by
  let f (e : E) := u e (d (z e))
  have he := μ.predict_mul z f (fun _ => 1)
  simp only [mul_one] at he
  refine he.symm.trans (μ.p.expect_congr fun e => ?_)
  unfold conditional Law.predict
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : z g = z e <;> simp [hg, f]

variable [Fintype A] [Nonempty A]

/-- Decision value, allowing even an infinite observation alphabet. -/
def value (z : E → X) (u : E → A → ℝ) : ℝ :=
  μ.p.expect fun e => finMax (conditional μ z u (z e))

def Optimal (z : E → X) (u : E → A → ℝ) (e : E) (a : A) : Prop :=
  ∀ b, conditional μ z u (z e) b ≤ conditional μ z u (z e) a

theorem reward_le (z : E → X) (u : E → A → ℝ) (d : X → A) :
    reward μ z u d ≤ value μ z u := by
  rw [reward_eq]
  exact μ.p.expect_mono fun _ => le_finMax _ _

/-- Equality is checked separately in every positive-mass cell.
The law has full support, so every realized cell has positive mass. -/
theorem reward_eq_value_iff (z : E → X) (u : E → A → ℝ) (d : X → A) :
    reward μ z u d = value μ z u ↔ ∀ e, Optimal μ z u e (d (z e)) := by
  rw [reward_eq]
  constructor
  · intro he e
    let g (f : E) := finMax (conditional μ z u (z f)) - conditional μ z u (z f) (d (z f))
    have hg (f) : 0 ≤ g f := sub_nonneg.mpr (le_finMax _ _)
    have hz : μ.p.expect g = 0 := by
      unfold g
      rw [μ.p.expect_sub, he]
      exact sub_self _
    have ht := (Finset.sum_eq_zero_iff_of_nonneg
      (fun f _ => mul_nonneg (μ.p.nonneg f) (hg f))).mp hz e (Finset.mem_univ e)
    exact finMax_le_iff.mp (sub_nonpos.mp
      ((mul_eq_zero.mp ht).resolve_left (μ.pos e).ne').le)
  · intro h
    exact μ.p.expect_congr fun e => (le_finMax _ _).antisymm (finMax_le_iff.mpr (h e))

theorem attained (z : E → X) (u : E → A → ℝ) :
    ∃ d : X → A, reward μ z u d = value μ z u := by
  choose d hd using fun x => finMax_exists (conditional μ z u x)
  exact ⟨d, (reward_eq μ z u d).trans (μ.p.expect_congr fun _ => (hd _).symm)⟩

private theorem bayes_of_payoffs [Fintype X] (K : Channel E X ℝ) (z : E → X) (u : E → A → ℝ)
    (he : ∀ d : X → A, K.payoff (Channel.weighted μ.p u) d = reward μ z u d) :
    value μ z u = K.bayesValue μ.p u := by
  classical
  obtain ⟨d, hd⟩ := attained μ z u
  exact le_antisymm (((he d).trans hd).symm.trans_le (le_finMax _ _))
    (finMax_le_iff.mpr fun f => (he f).trans_le (reward_le μ z u f))

/-- With a finite alphabet this is the existing Blackwell decision
value of the deterministic observation channel. -/
theorem value_eq_bayes [Fintype X] [DecidableEq X] (z : E → X) (u : E → A → ℝ) :
    value μ z u = (Channel.ofDet z).bayesValue μ.p u := by
  apply bayes_of_payoffs
  intro d
  simp [Channel.payoff, Channel.score, Channel.weighted, reward, ProbDist.expect,
    Channel.ofDet_apply]

variable (href : Function.FactorsThrough z y)
include href

omit [Fintype A] in
private theorem transfer (u : E → A → ℝ) (d : X → A) :
    ∃ g : Y → A, (∀ e, g (y e) = d (z e)) ∧ reward μ y u g = reward μ z u d := by
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff (f := y) (d ∘ z)).mp
    (fun _ _ h => congrArg d (href h))
  exact ⟨g, fun e => (congrFun hg e).symm,
    μ.p.expect_congr fun e => congrArg (u e) (congrFun hg e).symm⟩

theorem value_mono (u : E → A → ℝ) : value μ z u ≤ value μ y u := by
  obtain ⟨d, hd⟩ := attained μ z u
  obtain ⟨g, _, hg⟩ := transfer μ href u d
  exact hd.symm.trans_le (hg.symm.trans_le (reward_le μ y u g))

/-- A refinement is worthless for this payoff table exactly when each
old cell admits at least one action optimal in all its new subcells. -/
theorem value_eq_iff (u : E → A → ℝ) :
    value μ z u = value μ y u ↔ Supports z (Optimal μ y u) := by
  rw [supports_iff_rule]
  constructor
  · intro he
    obtain ⟨d, hd⟩ := attained μ z u
    obtain ⟨g, hg, hu⟩ := transfer μ href u d
    have h := (reward_eq_value_iff μ y u g).mp (hu.trans (hd.trans he))
    exact ⟨d, fun e => hg e ▸ h e⟩
  · rintro ⟨d, hd⟩
    obtain ⟨g, hg, hu⟩ := transfer μ href u d
    have h := (reward_eq_value_iff μ y u g).mpr fun e => by rw [hg]; exact hd e
    exact (value_mono μ href u).antisymm (h.symm.trans_le (hu.trans_le (reward_le μ z u d)))

/-- A strict gain is witnessed by one old cell, possibly requiring
more than two subcells to rule out all actions. -/
theorem value_lt_iff (u : E → A → ℝ) :
    value μ z u < value μ y u ↔
      ∃ e, ∀ a, ∃ f, z f = z e ∧ ¬ Optimal μ y u f a := by
  rw [(value_mono μ href u).lt_iff_ne, Ne, value_eq_iff μ href]
  unfold Supports
  push Not
  rfl

/-- An exact account of the gain using any old optimal policy. -/
theorem gain_eq (u : E → A → ℝ) {d : X → A} (hd : reward μ z u d = value μ z u) :
    value μ y u - value μ z u = μ.p.expect fun e =>
      finMax (conditional μ y u (y e)) - conditional μ y u (y e) (d (z e)) := by
  obtain ⟨g, hg, hu⟩ := transfer μ href u d
  rw [μ.p.expect_sub, ← hd, ← hu, reward_eq]
  exact congrArg (value μ y u - ·) (μ.p.expect_congr fun e => by rw [hg])

omit href

/-! ## A sharp energy bound for the value of information -/

/-- The squared length of a centered action indicator. -/
private theorem length [DecidableEq A] (a : A) :
    ∑ b : A, ((if b = a then 1 else 0 : ℝ) - (Fintype.card A : ℝ)⁻¹) ^ 2 =
      1 - (Fintype.card A : ℝ)⁻¹ := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

private theorem centered_bound (f : A → ℝ) (a : A) :
    (f a - (Fintype.card A : ℝ)⁻¹ * ∑ b, f b) ^ 2 ≤
      (1 - (Fintype.card A : ℝ)⁻¹) * ∑ b, f b ^ 2 := by
  classical
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun b => (if b = a then 1 else 0 : ℝ) - (Fintype.card A : ℝ)⁻¹) f
  rw [length] at h
  simpa [sub_mul, ite_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] using h

/-- Total conditional variance removed by a split, in the resampling
energy normalization of `QuantitativeSplitting`. -/
def drop (z : E → X) (y : E → Y) (u : E → A → ℝ) :=
  ∑ a, (energy (μ.flow z) (fun e => u e a) - energy (μ.flow y) (fun e => u e a))

def shift (z : E → X) (y : E → Y) (u : E → A → ℝ) (e : E) (a : A) :=
  conditional μ y u (y e) a - conditional μ z u (z e) a

omit [Fintype A] [Nonempty A] in
theorem shift_mean (z : E → X) (y : E → Y) (u : E → A → ℝ) (a : A) :
    μ.p.expect (fun e => shift μ z y u e a) = 0 := by
  have h (B : Type) (q : E → B) :
      μ.p.expect (fun e => conditional μ q u (q e) a) = μ.p.expect (fun e => u e a) := by
    simpa [conditional] using μ.predict_mul q (fun e => u e a) (fun _ => 1)
  unfold shift
  rw [μ.p.expect_sub, h, h, sub_self]

include href

omit [Nonempty A] in
theorem drop_eq (u : E → A → ℝ) :
    drop μ z y u = 2 * μ.p.expect (fun e => ∑ a, shift μ z y u e a ^ 2) := by
  rw [μ.p.expect_sum (fun a e => shift μ z y u e a ^ 2), Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => energy_sub_energy_of_refines μ href (fun e => u e a)

/-- For any finite action menu, twice the squared gain is at most
`1 - 1 / card A` times the sum of the payoff energy drops.
Subtracting the mean score shift across actions preserves its expectation
and removes the action-independent component before Cauchy–Schwarz. -/
theorem gain_sq_le (u : E → A → ℝ) :
    2 * (value μ y u - value μ z u) ^ 2 ≤
      (1 - (Fintype.card A : ℝ)⁻¹) * drop μ z y u := by
  choose d hd using fun x => finMax_exists (conditional μ y u x)
  let k := (Fintype.card A : ℝ)⁻¹
  let f e := shift μ z y u e (d (y e)) - k * ∑ a, shift μ z y u e a
  have hm : μ.p.expect (fun e => k * ∑ a, shift μ z y u e a) = 0 := by
    rw [μ.p.expect_const_mul, μ.p.expect_sum (fun a e => shift μ z y u e a)]
    simp [shift_mean]
  have hg : value μ y u - value μ z u ≤ μ.p.expect f := by
    unfold f value
    rw [μ.p.expect_sub, hm, sub_zero, ← μ.p.expect_sub]
    refine μ.p.expect_mono fun e => ?_
    rw [hd]
    exact sub_le_sub_left (le_finMax _ _) _
  have hs : μ.p.expect f ^ 2 ≤ μ.p.expect (fun e => f e ^ 2) := by
    have h : 0 ≤ μ.p.expect (fun e => (f e - μ.p.expect f) ^ 2) :=
      Finset.sum_nonneg fun e _ => mul_nonneg (μ.p.nonneg e) (sq_nonneg _)
    rw [μ.p.centered_second] at h
    simpa using h
  have hc := μ.p.expect_mono (fun e => centered_bound (shift μ z y u e) (d (y e)))
  rw [μ.p.expect_const_mul] at hc
  rw [drop_eq μ href, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (sub_nonneg.mpr (value_mono μ href u)) hg 2).trans (hs.trans hc))
    (by norm_num)

omit href

/-- Adding or subtracting a common state payoff never changes the
value of a refinement. -/
theorem value_sub (z : E → X) (u : E → A → ℝ) (v : E → ℝ) :
    value μ z (fun e a => u e a - v e) = value μ z u - μ.p.expect v := by
  let f e a := u e a - v e
  have h (d : X → A) : reward μ z f d = reward μ z u d - μ.p.expect v :=
    μ.p.expect_sub _ _
  obtain ⟨d, hd⟩ := attained μ z f
  obtain ⟨g, hg⟩ := attained μ z u
  exact le_antisymm (hd.symm.trans_le ((h d).trans_le (sub_le_sub (reward_le μ z u d) le_rfl)))
    ((hg ▸ (h g).symm : value μ z u - μ.p.expect v = reward μ z f g).trans_le (reward_le μ z f g))

include href in
/-- The bound can use any common baseline, for instance the pointwise
mean payoff across actions. -/
theorem gain_sq_le_centered (u : E → A → ℝ) (v : E → ℝ) :
    2 * (value μ y u - value μ z u) ^ 2 ≤ (1 - (Fintype.card A : ℝ)⁻¹) *
      drop μ z y (fun e a => u e a - v e) := by
  simpa only [value_sub, sub_sub_sub_cancel_right] using
    gain_sq_le μ href (fun e a => u e a - v e)

/-- The uninformative reading gives the prior mean. -/
theorem predict_blind (u : E → ℝ) :
    μ.predict (fun _ => ()) u () = μ.p.expect u := by
  simpa using μ.predict_mul (fun _ => ()) u (fun _ => 1)

/-- A readable payoff is its own conditional expectation. -/
theorem predict_of_factors {u : E → ℝ} (hu : Function.FactorsThrough u z) (e : E) :
    μ.predict z u (z e) = u e := by
  obtain ⟨l, r, hl, hr, hlo, hhi⟩ := predict_mem_fiberBox μ z u e
  exact le_antisymm (hhi.trans_eq (hu hr)) ((hu hl).symm.trans_le hlo)

/-- Sharpness for **every** finite nonempty action space. A uniform
label is completely hidden before the split and revealed by the split.
Correct guesses receive one, other guesses zero. -/
theorem gain_sq_sharp (A : Type) [Fintype A] [Nonempty A] :
    ∃ ν : Law A, ∃ u : A → A → ℝ,
      Channel.UnitPayoff u ∧
      value ν id u - value ν (fun _ => ()) u = 1 - (Fintype.card A : ℝ)⁻¹ ∧
      drop ν (fun _ => ()) id u = 2 * (1 - (Fintype.card A : ℝ)⁻¹) ∧
      2 * (value ν id u - value ν (fun _ => ()) u) ^ 2 =
        (1 - (Fintype.card A : ℝ)⁻¹) * drop ν (fun _ => ()) id u := by
  classical
  let ν : Law A := ⟨ProbDist.uniform, fun a => by rw [ProbDist.uniform_apply]; positivity⟩
  let u (e a : A) : ℝ := if a = e then 1 else 0
  let z (_ : A) := ()
  let k := (Fintype.card A : ℝ)⁻¹
  have hu (e a : A) : conditional ν id u e a = u e a :=
    predict_of_factors ν (z := id) (u := fun f => u f a)
      (fun _ _ h => congrArg (fun f => u f a) h) e
  have hz (e a : A) : conditional ν z u (z e) a = k := by
    unfold conditional z
    rw [predict_blind ν _]
    simp [ν, u, ProbDist.expect, mul_ite, k]
  have h₀ : value ν z u = k := by
    have he (e) : conditional ν z u (z e) = fun _ => k := funext (hz e)
    simp [value, he, finMax_const]
  have h₁ : value ν id u = 1 := by
    have he (e) : finMax (conditional ν id u (id e)) = 1 := by
      simp only [id_eq]
      refine le_antisymm (finMax_le_iff.mpr fun a => ?_) ?_
      · rw [hu]; unfold u; split <;> simp
      · exact (show 1 = conditional ν id u e e by simp [hu, u]).trans_le (le_finMax _ _)
    exact (ν.p.expect_congr he).trans (ν.p.expect_const 1)
  have hd : drop ν z id u = 2 * (1 - k) := by
    have hf : Function.FactorsThrough z id := fun _ _ _ => rfl
    rw [drop_eq ν hf]
    refine congrArg (2 * ·) ((ν.p.expect_congr ?_).trans (ν.p.expect_const _))
    intro e
    simp only [shift, hz, id_eq, hu]
    exact length e
  refine ⟨ν, u, ?_, congrArg₂ (· - ·) h₁ h₀, hd, ?_⟩
  · intro e a
    unfold u
    split <;> simp
  · change 2 * (value ν id u - value ν z u) ^ 2 = (1 - k) * drop ν z id u
    rw [h₁, h₀, hd]
    ring

/-! ## One finite decision problem recovers a whole scalar energy drop -/

/-- On a finite world, a finite menu containing each conditional
mean realizes exactly the energy formula for squared prediction. -/
theorem value_square (z : E → X) (u : E → ℝ) (r : A → ℝ)
    (h : ∀ e, ∃ a, r a = μ.predict z u (z e)) :
    value μ z (fun e a => -((u e - r a) ^ 2)) = -(energy (μ.flow z) u / 2) := by
  let U (e : E) (a : A) := -((u e - r a) ^ 2)
  have he (d : X → A) : reward μ z U d =
      -(energy (μ.flow z) u / 2) -
        μ.p.expect (fun e => (μ.predict z u (z e) - r (d (z e))) ^ 2) := by
    have hm := μ.least_squares z u (r ∘ d)
    change μ.p.expect (fun e => -((u e - r (d (z e))) ^ 2)) = _
    simp only [Function.comp_apply] at hm
    rw [show μ.p.expect (fun e => -((u e - r (d (z e))) ^ 2)) =
      -μ.p.expect (fun e => (u e - r (d (z e))) ^ 2) by
        simp [ProbDist.expect, Finset.sum_neg_distrib], hm]
    ring
  obtain ⟨d, hd⟩ := attained μ z U
  refine le_antisymm (hd.symm.trans_le ((he d).trans_le (sub_le_self _
    (Finset.sum_nonneg fun _ _ => mul_nonneg (μ.p.nonneg _) (sq_nonneg _))))) ?_
  have hs : Supports z (fun e a => r a = μ.predict z u (z e)) := by
    intro e
    obtain ⟨a, ha⟩ := h e
    exact ⟨a, fun f hf => ha.trans (congrArg (μ.predict z u) hf.symm)⟩
  obtain ⟨g, hg⟩ := supports_iff_rule.mp hs
  refine le_trans (le_of_eq ?_) (reward_le μ z U g)
  simp [he, hg]

omit [Fintype A] [Nonempty A] in
/-- A single menu of at most twice the number of worlds realizes the
exact gain at both resolutions. Both observations use the same payoff. -/
theorem energy_as_gain [Nonempty E] (z : E → X) (y : E → Y) (u : E → ℝ) :
    ∃ r : Bool × E → ℝ, let U := fun e a => -((u e - r a) ^ 2)
      energy (μ.flow z) u - energy (μ.flow y) u =
        2 * (value μ y U - value μ z U) := by
  let r (a : Bool × E) := if a.1 then μ.predict y u (y a.2) else μ.predict z u (z a.2)
  refine ⟨r, ?_⟩
  dsimp only
  rw [value_square μ y u r (fun e => ⟨(true, e), rfl⟩),
    value_square μ z u r (fun e => ⟨(false, e), rfl⟩)]
  ring


/-! ## No distribution over unresolved values -/

/-- All conditional utility vectors arising from the allowed completions
of a state-dependent payoff table. -/
def conditionalFamily (y : E → Y) (U : Set (E → A → ℝ)) (e : E) :=
  (fun u => conditional μ y u (y e)) '' U

include href in
/-- Can one coarse policy match the refined optimum simultaneously
under *every* completion? The quantifiers differ from asking separately
whether each scalar gain is zero. -/
theorem common_policy_iff (U : Set (E → A → ℝ)) :
    (∃ d : X → A, ∀ u ∈ U, reward μ z u d = value μ y u) ↔
      Supports z (Best (conditionalFamily μ y U)) := by
  rw [supports_iff_rule]
  refine exists_congr fun d => ?_
  constructor
  · intro h e b v hv
    obtain ⟨u, hu, rfl⟩ := hv
    obtain ⟨g, hg, ht⟩ := transfer μ href u d
    have hop := (reward_eq_value_iff μ y u g).mp (ht.trans (h u hu)) e b
    rw [hg] at hop
    exact hop
  · intro h u hu
    obtain ⟨g, hg, ht⟩ := transfer μ href u d
    refine ht.symm.trans ((reward_eq_value_iff μ y u g).mpr fun e b => ?_)
    rw [hg]
    exact h e b _ ⟨u, hu, rfl⟩

section Obstruction

variable {Θ : Type*}

/-- Regret measured against the best action for this utility. -/
def regret (v : A → ℝ) (a : A) := finMax v - v a

theorem regret_nonneg (v : A → ℝ) (a : A) : 0 ≤ regret v a :=
  sub_nonneg.mpr (le_finMax _ _)

theorem best_iff {U : Θ → Set (A → ℝ)} {e : Θ} {a : A} :
    Best U e a ↔ ∀ v ∈ U e, regret v a = 0 := by
  constructor
  · intro h v hv
    exact sub_eq_zero.mpr ((finMax_le_iff.mpr fun b => h b v hv).antisymm (le_finMax _ _))
  · intro h b v hv
    exact (le_finMax v b).trans_eq (sub_eq_zero.mp (h v hv))

/-- If no action is robustly optimal, a witness of size at most the
number of actions defeats *every randomization* by a fixed positive
margin. No finiteness or compactness of states or values is required. -/
theorem obstruction_iff (H : Θ → Prop) (U : Θ → Set (A → ℝ)) :
    (¬∃ a, ∀ e, H e → Best U e a) ↔
      ∃ (s : A → Θ) (v : A → A → ℝ), (∀ a, H (s a) ∧ v a ∈ U (s a)) ∧
        ∃ δ > (0 : ℝ), ∀ p : ProbDist A ℝ, ∃ a, δ ≤ p.expect (regret (v a)) := by
  classical
  constructor
  · intro h
    have hb (a : A) : ∃ e, ∃ v ∈ U e, H e ∧ 0 < regret v a := by
      by_contra! hf
      exact h ⟨a, fun e he => best_iff.mpr fun v hv =>
        (hf e v hv he).antisymm (regret_nonneg v a)⟩
    choose s v hv hs hp using hb
    obtain ⟨b, _, hl⟩ := Finset.exists_min_image Finset.univ
      (fun a => regret (v a) a) Finset.univ_nonempty
    have hc : 0 < (Fintype.card A : ℝ) := by positivity
    refine ⟨s, v, fun a => ⟨hs a, hv a⟩, regret (v b) b / Fintype.card A,
      div_pos (hp b) hc, fun p => ?_⟩
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ p.prob Finset.univ_nonempty
    have hu : 1 ≤ (Fintype.card A : ℝ) * p a :=
      p.sum_eq_one.symm.trans_le ((Finset.sum_le_sum (g := fun _ => p a)
        ha).trans_eq (by simp))
    refine ⟨a, le_trans ?_ (Finset.single_le_sum (f := fun c => p c * regret (v a) c)
      (fun c _ => mul_nonneg (p.nonneg c) (regret_nonneg _ _)) (Finset.mem_univ a))⟩
    rw [div_le_iff₀ hc, mul_comm _ (Fintype.card A : ℝ), ← mul_assoc]
    exact (hl a (Finset.mem_univ _)).trans (le_mul_of_one_le_left (hp a).le hu)
  · rintro ⟨s, v, hs, δ, hd, hb⟩ ⟨a, ha⟩
    obtain ⟨b, hh⟩ := hb (ProbDist.dirac a)
    rw [ProbDist.expect_dirac, best_iff.mp (ha (s b) (hs b).1) (v b) (hs b).2] at hh
    exact hd.not_ge hh

end Obstruction

end Rati.Values.Decision
