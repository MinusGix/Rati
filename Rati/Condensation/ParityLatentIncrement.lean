/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLatentForecast

/-!
# Information gained on inserting a letter

A small increment allows both readers to predict the same
orientation from their own past. Revealing that bit to an
observer with any intermediate history restores a small defect.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Latent
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order Rigidity

open Relative

variable (p : Noise) {F S T U Y : Type} [Fintype F] {ν : Law F}
    {n r : ℕ} {z : F → Fin n → State} {s : F → S} {t : F → T}
    {x : F → State} {A : Finset (Fin n)} {i : Fin n} {C ε δ : ℝ}
    {B : Finset (Fin n)} {b : F → Fin n → Bool} {τ : ℝ}

def past (z : F → Fin n → State) (s : F → S) (A : Finset (Fin n)) (j : Bool) :=
  reveal (word n (read j) ∘ z) s A

def votes (ν : Law F) (z : F → Fin n → State) (s : F → S) (A : Finset (Fin n))
    (v : F) (i : Fin n) := bit p ν (fresh z i) (reveal z s A) v

theorem from_past (ν : Law F) (z : F → Fin n → State) (s : F → S) (A : Finset (Fin n)) :
    Function.FactorsThrough (votes p ν z s A) (reveal z s A) := by
  intro u v e
  funext i
  exact congrArg (label p ν (fresh z i) (reveal z s A)) e

def increment (ν : Law F) (z : F → Fin n → State) (s : F → S) (A : Finset (Fin n))
    (i : Fin n) := whole p ν z s (insert i A) - whole p ν z s A

theorem side_gap (l : i ∉ A) (j : Bool) :
    ν.given (read j ∘ fresh z i) (past z s A j) -
      ν.given (read j ∘ fresh z i) (reveal z s A) ≤ 2 * increment p ν z s A i := by
  let d := fun j => ν.given (read j ∘ fresh z i) (past z s A j) -
    ν.given (read j ∘ fresh z i) (reveal z s A)
  have a (k) : 0 ≤ d k := sub_nonneg.mpr (ν.given_le _ (reveal_read z s A k))
  have b : increment p ν z s A i =
      single p ν (fresh z i) (reveal z s A) + price p * (d false + d true) := by
    rw [increment,whole_step p l,Order.single]
    unfold d past
    ring
  change d j ≤ _
  rw [b]
  have e : d j ≤ d false + d true := by
    cases j <;> linarith only [a false,a true]
  linarith only [e,single_nonneg p ν (fresh z i) (reveal z s A),
    mul_le_mul_of_nonneg_right (price_mem p).1.le (add_nonneg (a false) (a true))]

def Predictable (ν : Law F) (z : F → Fin n → State) (s : F → S) (A : Finset (Fin n))
    (b : F → Fin n → Bool) (ε τ : ℝ) : Prop :=
  Function.FactorsThrough b (reveal z s A) ∧ ∀ i ∉ A,
    (∀ j, ν.given (fresh b i) (past z s A j) ≤ ε) ∧
    ∀ {T : Type} (t : F → T), Function.FactorsThrough t (reveal z s A) →
      Function.FactorsThrough (fresh b i) t → single p ν (fresh z i) t ≤ τ

theorem predictable (e : 0 < ε) (v : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {F S : Type} [Fintype F] {ν : Law F}
      {z : F → Fin n → State} {s : F → S} {A : Finset (Fin n)},
      (∀ i ∉ A, increment p ν z s A i ≤ δ) →
      Predictable p ν z s A (votes p ν z s A) ε τ := by
  obtain ⟨C,u,m⟩ := stability p
  obtain ⟨η,r,a,g⟩ := tolerance e
  have y : 0 < (1/2-p.p)^2 * η :=
    mul_pos (pow_pos (by linarith only [p.small]) _) r
  let δ := min (τ / C) (((1/2-p.p)^2 * η / 2) / (2+C))
  have h : 0 < δ := lt_min (div_pos v u) (div_pos (half_pos y) (by positivity))
  refine ⟨δ,h,fun {_ F S} _ {ν z s A} d => ⟨from_past _ _ _ _ _,fun i l => ?_⟩⟩
  have k : single p ν (fresh z i) (reveal z s A) ≤ δ :=
    (single_le_increment p l).trans (d i l)
  refine ⟨fun j => ?_,fun {T} t f w => ?_⟩
  · refine ((sufficient p (ν := ν) (x := fresh z i) m (reveal_read z s A j) j a ?_).trans g).le
    have q : (2+C) * δ ≤ (1/2-p.p)^2 * η / 2 :=
      (le_div_iff₀' (by positivity : 0 < 2+C)).mp (min_le_right _ _)
    have h' := side_gap p (ν := ν) (z := z) (s := s) l j
    unfold past at h'
    linarith only [q,y,d i l,mul_le_mul_of_nonneg_left k u.le,h']
  exact (restored p (ν := ν) (x := fresh z i) m f w).trans
    ((le_div_iff₀' u).mp (k.trans (min_le_left _ _)))

end Rati.Condensation.NoisyParity.Words.Latent
