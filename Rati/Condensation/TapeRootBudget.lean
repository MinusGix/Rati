/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeAdjust
import Rati.Condensation.TapeStages
import Rati.Condensation.TapeBudget
import Rati.Condensation.RootFee

/-!
# Square-root overhead for each context word

The bound is uniform in the sequence of contexts and applies to
both readers, including tapes that give zero posterior mass to
some states.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E F U J : Type} [Fintype E] [Fintype F] [Fintype U]
    {w : Law F} {κ : Law U} {μ : Law E} {z : J → F → U → E} {C M : ℝ}
    {n r : ℕ} {j : Fin n → J} {d : J → F → U → E → ℝ}
    {v e : Draw (LabelRow F U n)} {η m R : ℝ} {b : (Fin n → F) → ℝ}
    {Q X : Type} {q : J → F → U → Q} {D : ℝ}
    {a : (Fin n → F) → (Fin n → U) → ℝ} {good : LabelRow F U n → Prop}
    {L V W B B' C' C₀ : ℝ}

theorem combined_bound {M N : ℕ} (m : 0 < M) (l : 0 < N)
    (c₀ : 1 ≤ C₀) (B C B' C' : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n r : ℕ} {η : ℝ}, Scale n r η →
      log 2 + 2 * η * log ((M:ℝ) ^ n + 1) + combined M N n r C₀ B C B' C' η ≤ n * (A * √η) := by
  let D := 24 + 2 * (1 + log M) + tableFactor N C₀ + (M+3:ℝ)
  let Y := deviation B (level C 4) + deviation B' (level C' 4)
  have p : 0 ≤ D := by
    have g := log_nonneg (show 1 ≤ (M:ℝ) by exact_mod_cast m)
    have f := tableFactor_pos N c₀
    unfold D
    positivity
  refine ⟨max 1 (2*D + Y),zero_lt_one.trans_le (le_max_left _ _),fun {n r η} s => ?_⟩
  have y : log 8 = 3 * log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,log_pow]; norm_num
  have z := s.sample_le c₀ l
  change _ ≤ tableFactor N C₀ * _ at z
  have a : log 2 + 2 * η * log ((M:ℝ) ^ n + 1) + combined M N n r C₀ B C B' C' η ≤
      D * (n * modulus η) + Y * (n * √η) := by
    unfold D Y combined overhead scoreFee cutoff deviation
    rw [show (2:ℝ)*4 = 8 by norm_num,y]
    linarith only [z,s.log_two,s.list_le M,s.reserve_le m]
  have g := mul_le_mul_of_nonneg_left (modulus_sqrt s.mem.1) (mul_nonneg p (Nat.cast_nonneg n))
  have b := mul_le_mul_of_nonneg_right (le_max_right 1 (2*D + Y))
    (mul_nonneg (Nat.cast_nonneg n) (sqrt_nonneg η))
  linarith only [a,g,b]

theorem private_bound (s : Scale n r η) (M : ℕ) {N : ℕ} (l : 0 < N) :
    listCost M n r + 2*η * (n * log N) ≤ n * ((2 * (M + 3 + 2*log N)) * √η) := by
  have g := log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast l)
  have t := mul_le_mul_of_nonneg_right s.size g
  rw [← s.ratio] at t
  have a := mul_le_mul_of_nonneg_left (modulus_sqrt s.mem.1)
    (show 0 ≤ n * ((M:ℝ) + 3 + 2*log N) by positivity)
  linarith only [s.list_le M,t,a]

theorem root_budget [Finite J] (a : Source w κ μ z) (h : ∀ i, Connected (z i))
    (q : J → F → U → Q) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n r : ℕ} {η : ℝ}, Scale n r η → ∀ j : Fin n → J,
      ∃ v, Budget w κ μ z q j r (A * √η) v := by
  obtain ⟨C₀,c₀,d,p⟩ := probes w κ μ h
  obtain ⟨B,C,B',C',_,_,l⟩ := near_prior a q c₀
  have m := Fintype.card_pos_iff.mpr w.nonempty
  have j₁ := Fintype.card_pos_iff.mpr μ.nonempty
  obtain ⟨A,o,g⟩ := combined_bound m j₁ c₀ B C B' C'
  let Y := 2 * ((Fintype.card U:ℝ) + 3 + 2*log (Fintype.card E))
  refine ⟨max A Y,o.trans_le (le_max_left _ _),fun {n r η} s j => ?_⟩
  obtain ⟨v,e,u,k,b,t,f,w'⟩ := (l s j).restore s a p c₀
  have nn := mul_nonneg (Nat.cast_nonneg n) (sqrt_nonneg η)
  refine ⟨_,t,f,?_,?_⟩
  · unfold expected at w'
    linarith only [w',g s,mul_le_mul_of_nonneg_right (le_max_left A Y) nn]
  intro X x
  have y : 1 - (1-η) ≤ 2*η := by linarith only [s.mem.1]
  refine (reader_mix k s.positive b z x u y).trans ?_
  have a' := mul_le_mul_of_nonneg_right (le_max_right A Y) nn
  unfold Y at a' ⊢
  linarith only [private_bound s (Fintype.card U) j₁,a']

end Rati.Condensation.Law.Marginal.Tape
