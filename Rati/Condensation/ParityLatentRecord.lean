/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLatentSubset

/-!
# A small common supplement to a public message

Apart from a controlled number of exceptional pairs, the supplement
restores the one-letter support inequality to any fixed accuracy.
Both its bit count and its entropy are controlled by the total defect.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Latent
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order Rigidity

open Relative

variable (p : Noise) {F S T U Y : Type} [Fintype F] {ν : Law F}
    {n r : ℕ} {z : F → Fin n → State} {s : F → S} {t : F → T}
    {x : F → State} {A : Finset (Fin n)} {i : Fin n} {C ε δ : ℝ}
    {B : Finset (Fin n)} {b : F → Fin n → Bool} {τ : ℝ}

theorem forget (ν : Law F) (x : F → State) (s : F → S) (t : F → T) :
    single p ν x s ≤ single p ν x (fun v => (t v,s v)) + 2 * ν.given t s := by
  let u := fun v => (t v,s v)
  have a (j) : ν.given (read j ∘ x) s ≤ ν.given (read j ∘ x) u + ν.given t s :=
    le_trans (le_add_of_nonneg_left (ν.given_nonneg _ _)) (ν.given_chain_pair t _ _).le
  have b : ν.given x u ≤ ν.given x s :=
    ν.given_le _ (fun _ _ e => congrArg Prod.snd e)
  change single p ν x s ≤ single p ν x u + _
  unfold Order.single
  linarith only [b,mul_le_mul_of_nonneg_left (add_le_add (a false) (a true)) (price_pos p).le,
    mul_le_mul_of_nonneg_right (price_mem p).2.le (ν.given_nonneg t s)]

theorem Predictable.reduce (h : Predictable p ν z s A b ε τ)
    (u : ν.given (fresh b i) (reveal b s B) ≤ τ) (l : i ∉ A) :
    single p ν (fresh z i) (reveal b s B) ≤ 3 * τ := by
  have a : Function.FactorsThrough (fun v => (fresh b i v,reveal b s B v)) (reveal z s A) := by
    intro v w e
    have g := h.1 e
    exact Prod.ext (congrFun g i) (Local.eq.mpr ⟨fun j _ => congrFun g j,(Local.eq.mp e).2⟩)
  have c := (h.2 i l).2 _ a (fun _ _ e => congrArg Prod.fst e)
  exact (forget p ν (fresh z i) (reveal b s B) (fresh b i)).trans (by linarith only [u,c])

theorem supplement (u : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {F S : Type} [Fintype F] (ν : Law F)
      (z : F → Fin n → State) (s : F → S),
      ∃ A B : Finset (Fin n), B ⊆ Aᶜ ∧
        let t := atSet (votes p ν z s A) B
        δ * A.card ≤ whole p ν z s Finset.univ ∧
        τ * B.card ≤ ν.given t s ∧
        (2 * price p - 1) * ν.given t s ≤ 2 * whole p ν z s Finset.univ ∧
        ∀ i ∉ A, single p ν (fresh z i) (fun v => (t v,s v)) ≤ 3 * τ := by
  let ε := (2 * price p - 1) * τ / (4 * price p)
  have v : 0 < 4 * price p := mul_pos (by norm_num) (price_pos p)
  have e : 0 < ε := div_pos (mul_pos (coeff_pos p) u) v
  obtain ⟨δ,d,q⟩ := predictable p e u
  refine ⟨δ,d,fun {n F S} _ ν z s => ?_⟩
  obtain ⟨A,_,l,h⟩ := select Finset.univ (whole p ν z s) (whole_empty p) δ
  rw [max_eq_left d.le] at h
  let b := votes p ν z s A
  have a : Predictable p ν z s A b ε τ := q (fun i _ => h i (Finset.mem_univ _))
  obtain ⟨B,w,k,g⟩ := select Aᶜ (fun D => ν.given (atSet b D) s) (Local.empty _ _ _) τ
  have c := a.charge p w k (mul_div_cancel₀ _ v.ne').le
  have m := whole_le (ν := ν) (z := z) (s := s) p A
  refine ⟨A,B,w,l.trans m,k,c.trans (mul_le_mul_of_nonneg_left m zero_le_two),fun i r => ?_⟩
  have j := g i (Finset.mem_compl.mpr r)
  rw [step,add_sub_cancel_right,max_eq_left u.le] at j
  exact a.reduce p j r

end Rati.Condensation.NoisyParity.Words.Latent
