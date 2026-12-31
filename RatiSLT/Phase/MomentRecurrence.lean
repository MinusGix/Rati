/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
# Finite identification for moment recurrences

For a scalar signal of constant absolute size on the essential faces,
each parity of the radial moments follows a rising factorial law in
the learning coefficient. Here we treat the underlying finite linear
algebra over any field, with arbitrary shifts between orders.

The number of distinct coefficients bounds the number of tests per
parity. Repetitions give an exact test on the total within each class.
For distinct coefficients and nonzero initial terms one may prescribe
the entire initial segment. At the last possible order the required
contrast is explicit and every component participates.
-/

noncomputable section
namespace Rati.SLT.Phase

open Function Finset

variable {I 𝕜 : Type*} [Field 𝕜]

/-- The next moment is obtained by multiplying by a parameter of
the basin plus a common shift depending on the order. -/
def MomentRecurrence (a : I → 𝕜) (d : ℕ → 𝕜) (F : I → ℕ → 𝕜) : Prop :=
  ∀ i k, F i (k+1) = (a i + d k) * F i k

namespace MomentRecurrence

variable [Fintype I] {a : I → 𝕜} {d : ℕ → 𝕜} {F : I → ℕ → 𝕜}
  (h : MomentRecurrence a d F) {c : I → 𝕜} {n : ℕ}

/-- Sum of the moments with signed coefficients. -/
def response (F : I → ℕ → 𝕜) (c : I → 𝕜) (k : ℕ) := ∑ i, c i * F i k

/-- The linear map recording all tests below order n. -/
def tests (F : I → ℕ → 𝕜) (n : ℕ) : (I → 𝕜) →ₗ[𝕜] (Fin n → 𝕜) where
  toFun c k := response F c k
  map_add' c e := by
    ext j
    simp only [response, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext j
    simp only [response, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

include h

/-- When the lower orders vanish, multiplication by any monic product
of linear factors raises the test order by its degree. -/
theorem raise (hz : ∀ k < n, response F c k = 0) (s : Finset 𝕜)
    (k : ℕ) (hk : k + s.card ≤ n) :
    (∑ i, c i * F i k * ∏ x ∈ s, (a i - x)) = response F c (k + s.card) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp [response]
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx] at hk ⊢
    have hl := ih k (by omega)
    rw [hz _ (by omega)] at hl
    have hm := ih (k+1) (by omega)
    rw [show k+1+s.card = k+(s.card+1) by omega] at hm
    rw [← hm, ← sub_zero (∑ i, c i * F i (k+1) * ∏ y ∈ s, (a i - y)),
      ← mul_zero (x + d k), ← hl, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [prod_insert hx, h i k]
    ring

variable [DecidableEq 𝕜]

/-- The missing last test measures every individual class, through
the nonzero product of the distances to the other coefficients. -/
theorem isolate {b : 𝕜} (hb : b ∈ univ.image a)
    (hz : ∀ k < (univ.image a).card - 1, response F c k = 0) :
    (∑ i with a i = b, c i * F i 0) * (∏ x ∈ (univ.image a).erase b, (b - x)) =
      response F c ((univ.image a).card - 1) := by
  have ht := h.raise hz ((univ.image a).erase b) 0 (by rw [zero_add, card_erase_of_mem hb])
  rw [zero_add, card_erase_of_mem hb] at ht
  rw [← ht, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · next he => rw [he]
  · next he =>
    rw [Finset.prod_eq_zero (mem_erase.mpr ⟨he, mem_image_of_mem _ (mem_univ i)⟩)
      (sub_self _), mul_zero]

omit h in
theorem denominator_ne (a : I → 𝕜) (b : 𝕜) :
    ∏ x ∈ (univ.image a).erase b, (b - x) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hx => sub_ne_zero.mpr (mem_erase.mp hx).1.symm

/-- A vanishing test for each distinct parameter identifies exactly
the total initial weight of every parameter class. -/
theorem classes (hz : ∀ k < (univ.image a).card, response F c k = 0) (b : 𝕜) :
    ∑ i with a i = b, c i * F i 0 = 0 := by
  by_cases hb : b ∈ univ.image a
  · have hp := card_pos.mpr (show (univ.image a).Nonempty from ⟨b, hb⟩)
    have he := h.isolate hb (fun k hk => hz k (by omega))
    rw [hz _ (by omega)] at he
    exact (mul_eq_zero.mp he).resolve_right (denominator_ne _ _)
  refine Finset.sum_eq_zero fun i hi => False.elim ?_
  exact hb (mem_image.mpr ⟨i, mem_univ _, (mem_filter.mp hi).2⟩)

/-- Each class evolves independently by the same recurrence. -/
theorem within (b : 𝕜) (k : ℕ) :
    (∑ i with a i = b, c i * F i (k+1)) =
      (b + d k) * (∑ i with a i = b, c i * F i k) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [h i k, (mem_filter.mp hi).2]; ring

theorem of_classes (hz : ∀ b, ∑ i with a i = b, c i * F i 0 = 0) :
    ∀ k, response F c k = 0 := by
  intro k
  rw [response, ← Finset.sum_fiberwise_of_maps_to (g := a) (t := univ.image a)
    (fun _ hi => mem_image_of_mem _ hi)]
  refine Finset.sum_eq_zero fun b _ => ?_
  induction k with
  | zero => exact hz b
  | succ k ih => rw [h.within, ih, mul_zero]

theorem finite_iff :
    (∀ k, response F c k = 0) ↔ ∀ k < (univ.image a).card, response F c k = 0 :=
  ⟨fun he k _ => he k, fun he => h.of_classes (h.classes he)⟩

theorem classes_iff :
    (∀ k, response F c k = 0) ↔ ∀ b, ∑ i with a i = b, c i * F i 0 = 0 :=
  ⟨fun he => h.classes (fun k _ => he k), h.of_classes⟩

variable (ha : Injective a) (hf : ∀ i, F i 0 ≠ 0)

include ha

omit h in
theorem singleton (i : I) :
    (∑ j with a j = a i, c j * F j 0) = c i * F i 0 := by
  classical
  rw [Finset.sum_filter]
  simp only [ha.eq_iff, Finset.sum_ite_eq', mem_univ, ite_true]

include hf

omit [DecidableEq 𝕜] in
theorem identify (hz : ∀ k < Fintype.card I, response F c k = 0) : c = 0 := by
  classical
  have he : (univ.image a).card = Fintype.card I := card_image_of_injective _ ha
  rw [← he] at hz
  funext i
  have ht := h.classes hz (a i)
  rw [singleton ha] at ht
  exact (mul_eq_zero.mp ht).resolve_right (hf i)

omit [DecidableEq 𝕜] in
theorem bijective (hn : Fintype.card I = n) : Bijective (tests F n) := by
  have hi : Injective (tests F n) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c he
    refine h.identify ha hf fun k hk => ?_
    exact congrFun he ⟨k, hn ▸ hk⟩
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  rw [Module.finrank_pi, Module.finrank_pi, hn, Fintype.card_fin]

omit hf in
/-- The last nonzero case has the usual reciprocal Vandermonde
weights, adjusted for the initial values. -/
theorem last_formula (hn : Fintype.card I = n + 1) (hz : ∀ k < n, response F c k = 0)
    (i : I) :
    c i * F i 0 * (∏ x ∈ (univ.image a).erase (a i), (a i - x)) = response F c n := by
  have he : (univ.image a).card - 1 = n := by
    rw [card_image_of_injective _ ha, card_univ, hn, Nat.add_sub_cancel]
  rw [← he] at hz ⊢
  rw [← singleton ha i]
  exact h.isolate (mem_image_of_mem _ (mem_univ i)) hz

omit [DecidableEq 𝕜] in
/-- Sharpness. Any prescribed last value can be realized after a
zero initial segment. For a nonzero last value all weights are nonzero. -/
theorem last (hn : Fintype.card I = n + 1) {r : 𝕜} (hr : r ≠ 0) :
    ∃ c : I → 𝕜, (∀ i, c i ≠ 0) ∧ (∀ k < n, response F c k = 0) ∧
      response F c n = r := by
  classical
  obtain ⟨c, he⟩ := (h.bijective ha hf hn).2 (fun k => if (k : ℕ) = n then r else 0)
  have hz (k : ℕ) (hk : k < n) : response F c k = 0 :=
    (congrFun he ⟨k, by omega⟩).trans (ite_eq_right hk.ne)
  have hu : response F c n = r := (congrFun he ⟨n, by omega⟩).trans (ite_eq_left rfl)
  refine ⟨c, fun i hi => ?_, hz, hu⟩
  have ht := h.last_formula ha hn hz i
  rw [hu, hi, zero_mul, zero_mul] at ht
  exact hr ht.symm

end MomentRecurrence

/-- Two interleaved recurrences with a common parameter. -/
def ParityRecurrence (a : I → 𝕜) (d : ℕ → 𝕜) (F : I → ℕ → 𝕜) : Prop :=
  ∀ i k, F i (k+2) = (a i + d k) * F i k

namespace ParityRecurrence

open MomentRecurrence
variable {a : I → 𝕜} {d : ℕ → 𝕜} {F : I → ℕ → 𝕜}
  (h : ParityRecurrence a d F) {c : I → 𝕜} {n : ℕ}

include h

theorem stride (p : ℕ) :
    MomentRecurrence a (fun k => d (2*k+p)) (fun i k => F i (2*k+p)) := by
  intro i k
  dsimp only
  rw [show 2*(k+1)+p = 2*k+p+2 by omega, h i _]

theorem same {i j : I} (he : a i = a j) {p : ℕ} (hp : F i p = F j p) (k : ℕ) :
    F i (2*k+p) = F j (2*k+p) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [show 2*(k+1)+p = 2*k+p+2 by omega, h i _, h j _, he, ih]

theorem vanishing {i : I} {p : ℕ} (hp : F i p = 0) (k : ℕ) : F i (2*k+p) = 0 := by
  induction k with
  | zero => simpa using hp
  | succ k ih => rw [show 2*(k+1)+p = 2*k+p+2 by omega, h i _, ih, mul_zero]

variable [Fintype I]

section Classes
variable [DecidableEq 𝕜]

theorem finite_iff :
    (∀ k, response F c k = 0) ↔ ∀ k < 2 * (univ.image a).card, response F c k = 0 := by
  refine ⟨fun he k _ => he k, fun he k => ?_⟩
  have ht := ((h.stride (k%2)).finite_iff (c := c)).mpr
    (fun j hj => he _ (show 2*j+k%2 < _ by omega)) (k/2)
  simpa only [response, show 2*(k/2)+k%2 = k by omega] using ht

theorem classes_iff :
    (∀ k, response F c k = 0) ↔ ∀ b,
      (∑ i with a i = b, c i * F i 0) = 0 ∧ (∑ i with a i = b, c i * F i 1) = 0 := by
  constructor
  · intro he b
    exact ⟨(h.stride 0).classes (c := c) (fun k _ => he _) b,
      (h.stride 1).classes (c := c) (fun k _ => he _) b⟩
  intro he k
  have ht := (h.stride (k%2)).of_classes (c := c) (by
    intro b
    dsimp
    rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with hp|hp <;> rw [hp]
    · exact (he b).1
    exact (he b).2) (k/2)
  simpa only [response, show 2*(k/2)+k%2 = k by omega] using ht

end Classes

/-- With vanishing odd terms the last even order is attainable. -/
theorem last_even (ha : Injective a) (hf : ∀ i, F i 0 ≠ 0) (ho : ∀ i, F i 1 = 0)
    (hn : Fintype.card I = n + 1) {r : 𝕜} (hr : r ≠ 0) :
    ∃ c : I → 𝕜, (∀ i, c i ≠ 0) ∧ (∀ k < 2*n, response F c k = 0) ∧
      response F c (2*n) = r := by
  obtain ⟨c, hc, hz, hu⟩ := (h.stride 0).last ha hf hn hr
  refine ⟨c, hc, fun k hk => ?_, hu⟩
  by_cases he : k = 2*(k/2)
  · simpa only [response, Nat.add_zero, ← he] using hz (k/2) (by omega)
  rw [show k = 2*(k/2)+1 by omega]
  exact Finset.sum_eq_zero fun i _ => by rw [h.vanishing (ho i), mul_zero]

omit h in
/-- Paired components with matching parameters and distinct first
moments attain the last odd order. -/
theorem last_odd {G : I × Bool → ℕ → 𝕜} (hh : ParityRecurrence (a ∘ Prod.fst) d G)
    (ha : Injective a) (hf : ∀ i, G (i, true) 0 = G (i, false) 0)
    (ho : ∀ i, G (i, true) 1 ≠ G (i, false) 1)
    (hn : Fintype.card I = n + 1) {r : 𝕜} (hr : r ≠ 0) :
    ∃ c : I × Bool → 𝕜, (∀ i, c i ≠ 0) ∧ (∀ k < 2*n+1, response G c k = 0) ∧
      response G c (2*n+1) = r := by
  let T (i : I) (k : ℕ) := G (i, true) (2*k+1) - G (i, false) (2*k+1)
  have ht : MomentRecurrence a (fun k => d (2*k+1)) T := by
    intro i k
    unfold T
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega, hh _ _, hh _ _, mul_sub]
    rfl
  obtain ⟨c, hc, hz, hu⟩ := ht.last ha (fun i => sub_ne_zero.mpr (ho i)) hn hr
  let e (i : I × Bool) := if i.2 then c i.1 else -c i.1
  have he (k : ℕ) : response G e k = ∑ i, c i * (G (i, true) k - G (i, false) k) := by
    rw [response, Fintype.sum_prod_type]
    simp only [e, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, neg_mul,
      sub_eq_add_neg, mul_add, mul_neg, add_comm]
  refine ⟨e, ?_, fun k hk => ?_, (he _).trans hu⟩
  · rintro ⟨i, b⟩
    cases b <;> simp [e, hc i]
  rw [he]
  by_cases hodd : k = 2*(k/2)+1
  · rw [hodd]
    exact hz _ (by omega)
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show k = 2*(k/2)+0 by omega,
    hh.same (i := (i, true)) (j := (i, false)) rfl (hf i), sub_self, mul_zero]

section Interleaved

variable {J : Type*} [Fintype J] {a' : I ⊕ J → 𝕜} {G : I ⊕ J → ℕ → 𝕜}
  (g : ParityRecurrence a' d G)

omit h
include g

/-- Parameters must be distinct within each group only. On the
left only even terms are present. The right has nonzero odd initial
terms and can have arbitrary even terms. The first full set of
tests determines the coefficients if the two groups are balanced. -/
theorem interleaved
    (ha : Injective (fun i => a' (.inl i))) (hb : Injective (fun j => a' (.inr j)))
    (he : ∀ i, G (.inl i) 0 ≠ 0) (hz : ∀ i, G (.inl i) 1 = 0)
    (ho : ∀ j, G (.inr j) 1 ≠ 0)
    (hm : Fintype.card J ≤ Fintype.card I) (hn : Fintype.card I ≤ Fintype.card J + 1) :
    Bijective (tests G (Fintype.card I + Fintype.card J)) := by
  have h₁ : MomentRecurrence (fun j => a' (.inr j)) (fun k => d (2*k+1))
      (fun j k => G (.inr j) (2*k+1)) := fun j => g.stride 1 (.inr j)
  have h₀ : MomentRecurrence (fun i => a' (.inl i)) (fun k => d (2*k+0))
      (fun i k => G (.inl i) (2*k+0)) := fun i => g.stride 0 (.inl i)
  have hi : Injective (tests G (Fintype.card I + Fintype.card J)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e hu
    have ht (k : ℕ) (hk : k < Fintype.card I + Fintype.card J) :
        (∑ i, e (.inl i) * G (.inl i) k) + ∑ j, e (.inr j) * G (.inr j) k = 0 := by
      rw [← Fintype.sum_sum_type (fun i => e i * G i k)]
      exact congrFun hu ⟨k, hk⟩
    have hj : (fun j => e (.inr j)) = 0 := by
      apply h₁.identify hb ho
      intro k hk
      simpa only [response, g.vanishing (hz _) k, mul_zero, Finset.sum_const_zero, zero_add]
        using ht (2*k+1) (by omega)
    have hl (j : J) : e (.inr j) = 0 := congrFun hj j
    have hi : (fun i => e (.inl i)) = 0 := by
      apply h₀.identify ha he
      intro k hk
      simpa only [response, hl, zero_mul, Finset.sum_const_zero, add_zero]
        using ht (2*k+0) (by omega)
    funext i
    exact Sum.rec (motive := fun i => e i = (0 : I ⊕ J → 𝕜) i)
      (fun i => congrFun hi i) (fun j => hl j) i
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin]

end Interleaved
end ParityRecurrence
end Rati.SLT.Phase
