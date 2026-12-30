/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Logic.Function.Basic
public import Rati.Condensation.CommonPart
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Which new expressions can a learner evaluate from relations alone?

A word acts on one bit. Its known feature vector is additive under concatenation.
A hidden linear rule over the two-element field selects the words which toggle
the bit. Comparing two outputs reveals the rule on the difference of their
vectors and is insensitive to the starting bit.

The span of observed differences is exactly the set of recoverable queries.
Its rank is the least number of bits that can preserve all these answers.
Under a uniform law on consistent rules we compute the Brier loss on all
feature vectors, including those never observed. Uniformity here concerns
vectors, so unequal numbers of synonymous words do not change the calculation.
-/

@[expose] public section

namespace Rati.Condensation.ConceptTransfer

abbrev Bit := ZMod 2

variable {V : Type*} [AddCommGroup V] [Module Bit V]

abbrev Rule (V : Type*) [AddCommGroup V] [Module Bit V] := Module.Dual Bit V

/-- Read a bit as a unit payoff. -/
def bit (b : Bit) : ℚ := if b = 0 then 0 else 1

theorem binary (b : Bit) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem bit_add_one (b : Bit) : bit (b + 1) = 1 - bit b := by
  rcases binary b with rfl | rfl <;> simp [bit, show (1 : Bit) + 1 = 0 by rfl]

theorem bit_sq (b : Bit) : (1/2 - bit b)^2 = 1/4 := by
  unfold bit
  split <;> norm_num

/-- Concatenation adds features. An alphabet may contain synonyms. -/
def mask {A : Type*} (feature : A → V) (word : List A) : V := (word.map feature).sum

omit [Module Bit V] in
theorem mask_append {A : Type*} (feature : A → V) (x y : List A) :
    mask feature (x ++ y) = mask feature x + mask feature y := by
  simp [mask]

/-- The observed difference is independent of the initial bit and any common prefix. -/
theorem contrast {A : Type*} (feature : A → V) (θ : Rule V) (b : Bit)
    (prefixWord x y : List A) :
    (b + θ (mask feature (prefixWord ++ x))) - (b + θ (mask feature (prefixWord ++ y))) =
      θ (mask feature x - mask feature y) := by
  simp [mask_append]

/-- The observed vector of differences under the rule. -/
def report (rows : Set V) (θ : Rule V) : rows → Bit := fun v => θ v

theorem report_eq_iff (rows : Set V) (θ ψ : Rule V) :
    report rows θ = report rows ψ ↔ ∀ v ∈ Submodule.span Bit rows, θ v = ψ v := by
  constructor
  · intro he
    have h : Submodule.span Bit rows ≤ LinearMap.ker (θ - ψ) := by
      refine Submodule.span_le.mpr fun x hx => ?_
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      exact congrFun he ⟨x, hx⟩
    intro v hv
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (h hv))
  · exact fun h => funext fun x => h x (Submodule.subset_span x.property)

/-- A change of rule which preserves the evidence but reverses a new prediction. -/
theorem flip_of_outside {S : Submodule Bit V} {x : V} (h : x ∉ S) :
    ∃ δ : S.dualAnnihilator, δ.val x = 1 := by
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem h
  refine ⟨⟨f, (Submodule.mem_dualAnnihilator _).mpr fun y hy =>
    LinearMap.mem_ker.mp (hker hy)⟩, ?_⟩
  change f x = 1
  exact (binary _).resolve_left hf

/-- The answer to a fresh query factors through the transcript precisely on the
span. This equivalence needs no finiteness, no sampling law and no prior. -/
theorem recoverable_iff (rows : Set V) (x : V) :
    Function.FactorsThrough (fun θ : Rule V => θ x) (report rows) ↔
      x ∈ Submodule.span Bit rows := by
  constructor
  · intro h
    by_contra hx
    obtain ⟨δ, hd⟩ := flip_of_outside hx
    have he : report rows δ.val = report rows 0 := by
      apply (report_eq_iff ..).mpr
      exact (Submodule.mem_dualAnnihilator _).mp δ.property
    have hz : δ.val x = 0 := h he
    exact one_ne_zero (hd.symm.trans hz)
  · exact fun hx θ ψ he => (report_eq_iff ..).mp he x hx

/-- A query is recoverable from the common record of several observers
exactly when each observer's own training span contains its direction.
They can learn it through completely different sets of examples. -/
theorem common_recoverable_iff {W I : Type} [AddCommGroup W] [Module Bit W]
    (rows : I → Set W) (readers : Finset I) (x : W) :
    Function.FactorsThrough (fun θ : Rule W => θ x)
      (part (fun i => report (rows i)) readers) ↔
      ∀ i ∈ readers, x ∈ Submodule.span Bit (rows i) := by
  rw [universal]
  exact forall_congr' fun i => forall_congr' fun _ => recoverable_iff (rows i) x

/-- Every rule consistent with the observed rows is uniquely a perturbation of
any one representative by a functional vanishing on their span. -/
def versions (rows : Set V) (θ : Rule V) :
    (Submodule.span Bit rows).dualAnnihilator ≃ {ψ // report rows ψ = report rows θ} where
  toFun δ := ⟨θ + δ.val, (report_eq_iff ..).mpr fun x hx => by
    rw [LinearMap.add_apply, (Submodule.mem_dualAnnihilator _).mp δ.property x hx, add_zero]⟩
  invFun ψ := ⟨ψ.val - θ, (Submodule.mem_dualAnnihilator _).mpr fun x hx => by
    rw [LinearMap.sub_apply, (report_eq_iff ..).mp ψ.property x hx, sub_self]⟩
  left_inv δ := Subtype.ext (add_sub_cancel_left θ δ.val)
  right_inv ψ := Subtype.ext (add_sub_cancel θ ψ.val)

noncomputable section

local instance finiteRule [Finite V] : Finite (Rule V) :=
  Finite.of_injective (fun f : Rule V => (f : V → Bit)) (fun _ _ he => LinearMap.ext (congrFun he))

/-- Sharp size of a lossless concept for fixed training rows. A learner stores
only information present in the reports, then answers every recoverable query.
The lower bound allows arbitrary (even nonlinear) representations. -/
theorem memory_iff [Finite V] (rows : Set V) (M : Type*) [Fintype M] :
    (∃ store : Rule V → M,
      Function.FactorsThrough store (report rows) ∧
      ∀ x ∈ Submodule.span Bit rows, Function.FactorsThrough (fun θ : Rule V => θ x) store) ↔
    2 ^ Module.finrank Bit (Submodule.span Bit rows) ≤ Fintype.card M := by
  let S := Submodule.span Bit rows
  let : Fintype (Rule S) := Fintype.ofFinite _
  have card : Fintype.card (Rule S) = 2 ^ Module.finrank Bit S := by
    let e : (Fin (Module.finrank Bit S) → Bit) ≃ₗ[Bit] Rule S := (Module.finBasis Bit S).constr Bit
    rw [← Fintype.card_congr e.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [← card]
  constructor
  · rintro ⟨store, _, recover⟩
    have extend (ψ : Rule S) : ∃ θ : Rule V, ∀ x : S, θ x.val = ψ x := by
      obtain ⟨θ, h⟩ := ψ.exists_extend
      exact ⟨θ, fun x => DFunLike.congr_fun h x⟩
    choose lift lifted using extend
    apply Fintype.card_le_of_injective (fun ψ => store (lift ψ))
    intro ψ χ h
    apply LinearMap.ext
    intro x
    rw [← lifted ψ x, ← lifted χ x]
    exact recover x x.property h
  · intro h
    obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le h
    refine ⟨fun θ => enc (S.dualRestrict θ), ?_, ?_⟩
    · intro θ ψ h
      exact congrArg enc (LinearMap.ext fun x => (report_eq_iff ..).mp h x x.property)
    · intro x hx θ ψ h
      exact DFunLike.congr_fun (enc.injective h) (⟨x, hx⟩ : S)

variable [Fintype V]

local instance finiteChanges (S : Submodule Bit V) : Fintype S.dualAnnihilator :=
  Fintype.ofFinite _

/-- Under a uniform law on the consistent rules, forecast the payoff from a
known initial bit b. The representative θ can be any consistent rule. -/
def forecast (S : Submodule Bit V) (θ : Rule V) (b : Bit) (x : V) : ℚ :=
  (∑ δ : S.dualAnnihilator, bit (b + θ x + δ.val x)) / Fintype.card S.dualAnnihilator

theorem forecast_known {S : Submodule Bit V} {x : V} (hx : x ∈ S) (θ : Rule V) (b : Bit) :
    forecast S θ b x = bit (b + θ x) := by
  have hzero (δ : S.dualAnnihilator) : δ.val x = 0 :=
    (Submodule.mem_dualAnnihilator _).mp δ.property x hx
  have hpos : (Fintype.card S.dualAnnihilator : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold forecast
  simp only [hzero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hpos

/-- Outside the span the rules come in opposite-answer pairs. -/
theorem forecast_unresolved {S : Submodule Bit V} {x : V} (hx : x ∉ S) (θ : Rule V) (b : Bit) :
    forecast S θ b x = 1/2 := by
  obtain ⟨g, hg⟩ := flip_of_outside hx
  let f (δ : S.dualAnnihilator) : ℚ := bit (b + θ x + δ.val x)
  have shift (δ : S.dualAnnihilator) : 1 - f δ = f (δ + g) := by
    unfold f
    rw [Submodule.coe_add, LinearMap.add_apply, hg, ← add_assoc, bit_add_one]
  have pair := Fintype.sum_equiv (Equiv.addRight g) (fun δ => 1 - f δ) f shift
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at pair
  change (∑ δ, f δ) / (Fintype.card S.dualAnnihilator : ℚ) = _
  apply (div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mpr
  linarith

/-- The forecast uses only the observed transcript. -/
theorem forecast_factors (rows : Set V) (b : Bit) (x : V) :
    Function.FactorsThrough (fun θ => forecast (Submodule.span Bit rows) θ b x) (report rows) := by
  intro θ ψ he
  dsimp only
  by_cases hx : x ∈ Submodule.span Bit rows
  · rw [forecast_known hx, forecast_known hx, (report_eq_iff ..).mp he x hx]
  · rw [forecast_unresolved hx, forecast_unresolved hx]

/-- Averaging over an additional fair starting bit leaves every absolute
forecast at one half, even after the transition rule is identified. -/
theorem hidden_start (S : Submodule Bit V) (θ : Rule V) (x : V) :
    (forecast S θ 0 x + forecast S θ 1 x) / 2 = 1/2 := by
  by_cases hx : x ∈ S
  · rw [forecast_known hx, forecast_known hx, zero_add, add_comm (1 : Bit), bit_add_one]
    ring
  · rw [forecast_unresolved hx, forecast_unresolved hx]
    norm_num

/-- Mean loss over feature vectors, with the true rule and starting bit held fixed. -/
def brier (p : V → ℚ) (θ : Rule V) (b : Bit) : ℚ :=
  (∑ x, (p x - bit (b + θ x))^2) / Fintype.card V

theorem hidden_brier (S : Submodule Bit V) (θ : Rule V) (b : Bit) :
    brier (fun x => (forecast S θ 0 x + forecast S θ 1 x) / 2) θ b = 1/4 := by
  unfold brier
  simp only [hidden_start, bit_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- For any generating rows, set S to their span. Each additional independent
row doubles the number of directions on which the learner is exactly right. -/
theorem brier_by_rank (S : Submodule Bit V) (θ : Rule V) (b : Bit) :
    brier (forecast S θ b) θ b =
      (1 - (2 : ℚ)^Module.finrank Bit S / 2^Module.finrank Bit V) / 4 := by
  classical
  have loss (x : V) : (forecast S θ b x - bit (b + θ x))^2 =
      1/4 - (if x ∈ S then 1/4 else 0) := by
    by_cases hx : x ∈ S
    · rw [forecast_known hx]
      simp [hx]
    · rw [forecast_unresolved hx, bit_sq]
      simp [hx]
  have card : (Finset.univ.filter (fun x => x ∈ S)).card =
      2 ^ Module.finrank Bit S := by
    rw [← Fintype.card_subtype (fun x => x ∈ S)]
    rw [Module.card_eq_pow_finrank (K := Bit), ZMod.card]
  have size : Fintype.card V = 2^Module.finrank Bit V := by
    rw [Module.card_eq_pow_finrank (K := Bit), ZMod.card]
  unfold brier
  simp_rw [loss]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, size, card, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp

/-- The posterior forecast has the same Brier loss for every consistent rule.
A competing price `p` incurs an additional squared deviation on average. -/
private theorem deviation_sum (S : Submodule Bit V) (θ : Rule V) (b : Bit) (x : V) (p : ℚ) :
    (∑ δ : S.dualAnnihilator, (p - bit (b + (θ + δ.val) x))^2) =
      ∑ _ : S.dualAnnihilator, ((forecast S θ b x - bit (b + θ x))^2 +
        (p - forecast S θ b x)^2) := by
  let m := forecast S θ b x
  let y (δ : S.dualAnnihilator) := bit (b + (θ + δ.val) x)
  have centered : ∑ δ, (m - y δ) = 0 := by
    have hpos : (Fintype.card S.dualAnnihilator : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [m, forecast, mul_div_cancel₀ _ hpos, y, LinearMap.add_apply, add_assoc, sub_self]
  have same (δ : S.dualAnnihilator) :
      (m - y δ)^2 = (m - bit (b + θ x))^2 := by
    by_cases hx : x ∈ S
    · simp [y, (Submodule.mem_dualAnnihilator _).mp δ.property x hx]
    · unfold m y
      rw [forecast_unresolved hx, bit_sq, bit_sq]
  have expand (δ : S.dualAnnihilator) :
      (p - y δ)^2 = ((m - bit (b + θ x))^2 + (p - m)^2) + 2 * (p - m) * (m - y δ) := by
    rw [← same δ]
    ring
  change (∑ δ, (p - y δ)^2) = _
  simp_rw [expand]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, centered, mul_zero, add_zero]

/-- Sharp worst-case bound after a fixed transcript. Every prediction vector
has at least the rank loss on some consistent rule. A deviation from the
uniform posterior costs at least its mean squared magnitude in the worst case. -/
theorem minimax_gap (rows : Set V) (θ : Rule V) (b : Bit) (p : V → ℚ) :
    ∃ ψ, report rows ψ = report rows θ ∧
      (1 - (2 : ℚ)^Module.finrank Bit (Submodule.span Bit rows) / 2^Module.finrank Bit V) / 4 +
        (∑ x, (p x - forecast (Submodule.span Bit rows) θ b x)^2) / Fintype.card V ≤
        brier p ψ b := by
  let S := Submodule.span Bit rows
  rw [← brier_by_rank S θ b]
  unfold brier
  rw [← add_div, ← Finset.sum_add_distrib]
  have pos : 0 < (Fintype.card V : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have eqsum :
      (∑ δ : S.dualAnnihilator, ∑ x, (p x - bit (b + (θ + δ.val) x))^2) =
        ∑ _ : S.dualAnnihilator, ∑ x, ((forecast S θ b x - bit (b + θ x))^2 +
          (p x - forecast S θ b x)^2) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := S.dualAnnihilator))]
    exact Finset.sum_congr rfl fun x _ => deviation_sum S θ b x (p x)
  by_contra! h
  apply eqsum.not_lt
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun δ _ => ?_
  have hδ := h _ ((versions rows θ) δ).property
  exact (div_lt_div_iff_of_pos_right pos).mp hδ

end

end Rati.Condensation.ConceptTransfer
