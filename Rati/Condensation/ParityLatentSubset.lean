/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLatentIncrement

/-!
# Extracting a small common record

Maximize the gain on a set of indices minus a charge per
index. The same finite selection works for the support defect
on histories and the conditional entropy of forecasts.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Latent
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order Rigidity

open Relative

variable (p : Noise) {F S T U Y : Type} [Fintype F] {ν : Law F}
    {n r : ℕ} {z : F → Fin n → State} {s : F → S} {t : F → T}
    {x : F → State} {A : Finset (Fin n)} {i : Fin n} {C ε δ : ℝ}
    {B : Finset (Fin n)} {b : F → Fin n → Bool} {τ : ℝ}

theorem select (I : Finset (Fin n)) (g : Finset (Fin n) → ℝ) (u : g ∅ = 0) (a : ℝ) :
    ∃ A ⊆ I, a * A.card ≤ g A ∧ ∀ i ∈ I, g (insert i A) - g A ≤ max a 0 := by
  classical
  let f := fun B => g B - a * B.card
  obtain ⟨A,m,d⟩ := Finset.exists_max_image I.powerset f ⟨∅,by simp⟩
  have l := Finset.mem_powerset.mp m
  have b := d ∅ (by simp)
  rw [show f ∅ = 0 by simp [f,u]] at b
  refine ⟨A,l,sub_nonneg.mp b,fun i e => ?_⟩
  by_cases h : i ∈ A
  · rw [Finset.insert_eq_of_mem h,sub_self]
    exact le_max_right _ _
  have w := d (insert i A) (Finset.mem_powerset.mpr (Finset.insert_subset e l))
  unfold f at w
  rw [Finset.card_insert_of_notMem h,Nat.cast_add,Nat.cast_one] at w
  exact le_max_of_le_left (by linarith only [w])

theorem whole_nonneg : 0 ≤ whole p ν z s A := by
  induction A using Finset.induction_on with
  | empty => rw [whole_empty]
  | insert i A _ ih => exact ih.trans (whole_mono p _ _ _ _ _)

/-- The support defect pays for entropy visible to both readers. -/
theorem common_charge (h : Function.FactorsThrough t (reveal z s A)) :
    (2 * price p - 1) * ν.given t s ≤ whole p ν z s A +
      price p * (ν.given t (past z s A false) + ν.given t (past z s A true)) := by
  let a := fun v => (t v,s v)
  have k := whole_nonneg p (ν := ν) (z := z) (s := a) (A := A)
  have x (j : Bool) := ν.given_chain_pair t (atSet (word n (read j) ∘ z) A) s
  have y := ν.given_chain_pair t (atSet z A) s
  unfold reveal at h
  rw [(ν.given_zero_iff _ _).mpr h] at y
  unfold whole at k ⊢
  unfold past reveal
  unfold a at k
  linarith only [k,y,congrArg (price p * ·) (x false),congrArg (price p * ·) (x true)]

theorem Predictable.entropy (h : Predictable p ν z s A b ε τ)
    (d : B ⊆ Aᶜ) (j : Bool) :
    ν.given (atSet b B) (past z s A j) ≤ B.card * ε := by
  induction B using Finset.induction_on with
  | empty => simp only [Local.empty,Finset.card_empty,Nat.cast_zero,zero_mul,le_refl]
  | @insert i B e ih =>
    obtain ⟨l,u⟩ := Finset.insert_subset_iff.mp d
    rw [step,Finset.card_insert_of_notMem e,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add (ih u) ((ν.given_le _ (fun _ _ g => congrArg Prod.snd g)).trans
      ((h.2 i (Finset.mem_compl.mp l)).1 j))

theorem Predictable.charge (h : Predictable p ν z s A b ε τ)
    (d : B ⊆ Aᶜ) (k : τ * B.card ≤ ν.given (atSet b B) s)
    (e : 4 * price p * ε ≤ (2 * price p - 1) * τ) :
    (2 * price p - 1) * ν.given (atSet b B) s ≤ 2 * whole p ν z s A := by
  have w : Function.FactorsThrough (atSet b B) (reveal z s A) :=
    fun _ _ t => congrArg (fun f => fun i : B => f i.val) (h.1 t)
  have x := mul_le_mul_of_nonneg_left
    (add_le_add (h.entropy p d false) (h.entropy p d true)) (price_pos p).le
  linarith only [common_charge p (ν := ν) w,x,mul_le_mul_of_nonneg_right e (Nat.cast_nonneg B.card),
    mul_le_mul_of_nonneg_left k (coeff_pos p).le]

end Rati.Condensation.NoisyParity.Words.Latent
