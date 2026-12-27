/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitEvent
import Rati.Condensation.BernsteinPositive

/-!
# Simultaneous realization of integer probability polynomials on binary words
-/

noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial Rati.Learning Marginal

open Finset Filter
variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]

def falseSlots (w : Fin n → Bool) := univ.filter (fun i => ¬ w i = true)

def falseCount (w : Fin n → Bool) : Fin (n + 1) :=
  ⟨(falseSlots w).card, Nat.lt_succ_of_le (by
    simpa [falseSlots] using card_filter_le (s := univ) (fun i => ¬ w i = true))⟩

theorem word_weight (w : Fin n → Bool) :
    (∏ i, weight (w i)) = atom n (falseCount w) := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => w i = true)
  rw [card_univ,Fintype.card_fin] at h
  have a : (univ.filter (fun i => w i = true)).card = n - (falseCount w).val := by
    unfold falseCount falseSlots
    simp only
    omega
  simp only [weight, prod_ite, prod_const, a]
  exact mul_comm _ _

theorem word_count (k : Fin (n + 1)) :
    Fintype.card {w : Fin n → Bool // falseCount w = k} = n.choose k := by
  let e : {w : Fin n → Bool // falseCount w = k} ≃ {s : Finset (Fin n) // s.card = k} :=
    { toFun := fun w => ⟨falseSlots w.val, congrArg Fin.val w.property⟩
      invFun := fun s => ⟨fun i => decide (i ∉ s.val),
        Fin.ext (by simp [falseCount,falseSlots,s.property])⟩
      left_inv := fun w => Subtype.ext (funext fun i => by simp [falseSlots])
      right_inv := fun s => Subtype.ext (by simp [falseSlots]) }
  rw [Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_fin]

/-- Probability of label d as a polynomial in the input bias. -/
def massPoly (f : (Fin n → Bool) → D) (d : D) : ℤ[X] :=
  ∑ w, if f w = d then ∏ i, weight (w i) else 0

omit [Fintype D] in
theorem mass_eval (σ : Law Bool) (f : (Fin n → Bool) → D) (d : D) :
    aeval (σ.p true) (massPoly f d) = (σ.iid n).mass f d := by
  rw [massPoly, map_sum, mass]
  refine sum_congr rfl fun w _ => ?_
  split <;> simp [map_prod,weight_prob,iid_apply]

private theorem allocate {P : D → ℤ[X]} (s : ∑ d, P d = 1)
    (l : ∀ d, (P d).natDegree ≤ n) (u : ∀ d k, 0 ≤ layer n k (P d)) :
    ∃ f : (Fin n → Bool) → D, ∀ d, massPoly f d = P d := by
  let B := fun k : Fin (n + 1) => {w : Fin n → Bool // falseCount w = k}
  let A := fun k : Fin (n + 1) => (Σ d, Fin (layer n k (P d)).toNat)
  have card (k : Fin (n + 1)) : Fintype.card (B k) = Fintype.card (A k) := by
    dsimp [B,A]
    rw [word_count, Fintype.card_sigma]
    apply Nat.cast_injective (R := ℤ)
    simp only [Nat.cast_sum, Fintype.card_fin, Int.toNat_of_nonneg (u _ _)]
    rw [← layer_sum, s, layer_one]
  let e (k) : A k ≃ B k := Fintype.equivOfCardEq (card k).symm
  let q := (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv (@falseCount n))
  let f := fun w => (q.symm w).2.1
  refine ⟨f, fun d => ?_⟩
  rw [massPoly, ← Equiv.sum_comp q, Fintype.sum_sigma, ← layers (l d), ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  have eq (x : A k) : falseCount (q ⟨k,x⟩) = k := (e k x).property
  have val (x : A k) : f (q ⟨k,x⟩) = x.1 := by
    unfold f
    rw [q.symm_apply_apply]
  simp only [val, word_weight, eq, A]
  rw [Fintype.sum_sigma, sum_eq_single d]
  · simp only [ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (u _ _)]
    simp
  · intro i _ h
    simp [h]
  simp

/-- Simultaneously realize all labels, at any sufficiently large
length. One deterministic partition works for every input bias. -/
theorem partition {P : D → ℤ[X]} (s : ∑ d, P d = 1) (u : ∀ d, Admissible (P d)) :
    ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → Bool) → D, ∀ d, massPoly f d = P d := by
  have t : ∀ᶠ n : ℕ in atTop, ∀ d, (P d).natDegree ≤ n ∧ ∀ k, 0 ≤ layer n k (P d) :=
    eventually_all.mpr fun d => (eventually_ge_atTop _).and (eventually_atTop.mpr (u d))
  exact t.mono fun _ h => allocate s (fun d => (h d).1) fun d => (h d).2

end Rati.Condensation.Law.BitPoly
