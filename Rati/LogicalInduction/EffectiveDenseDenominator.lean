/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveDenseQuestions

/-!
# Asking about the reduced denominators of all prices

The all-negative tape is impossible as soon as there is a claim. Yet every
finite part of it is easy to realize. Take each denominator larger than the
largest one mentioned in the questions, and larger than any prescribed
bound for that coordinate. This works arbitrarily close to any unit row.
-/

namespace Rati.LogicalInduction.Universal.Effective.DensePolicy.Denominator

open Adaptive

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}

/-- Every open rational interval contains a price of arbitrarily large
reduced denominator. A step of size `1 / n` from `l` forces the two
denominators to have product at least `n`. -/
theorem dense {l u : ℚ} (lt : l < u) (k : ℕ) :
    ∃ d : ℚ, l < d ∧ d < u ∧ k < d.den := by
  obtain ⟨n, large⟩ := exists_nat_gt (max (u - l)⁻¹ ((k * l.den : ℕ) : ℚ))
  obtain ⟨small, big⟩ := max_lt_iff.mp large
  have more : k * l.den < n := by exact_mod_cast big
  have pos : 0 < n := (Nat.zero_le _).trans_lt more
  have step : (n : ℚ)⁻¹ < u - l := inv_lt_of_inv_lt₀ (sub_pos.mpr lt) small
  let d := l + (n : ℚ)⁻¹
  refine ⟨d, lt_add_of_pos_right _ (by positivity), lt_sub_iff_add_lt'.mp step, ?_⟩
  have prod := Nat.le_of_dvd (Nat.mul_pos d.den_pos l.den_pos) (Rat.sub_den_dvd d l)
  rw [show d - l = (n : ℚ)⁻¹ from add_sub_cancel_left .., Rat.inv_natCast_den_of_pos pos] at prod
  exact Nat.lt_of_mul_lt_mul_right (more.trans_le prod)

theorem everywhere (K : Φ → ℕ) : Everywhere (fun p : Φ → ℚ => ∀ j, K j < (p j).den) :=
  Everywhere.of_intervals (B := fun j d => K j < d.den) fun j _ _ _ lt _ => dense lt (K j)

/-- The question indexed by `(j, m)` asks whether claim `j` has denominator `m`. -/
def answers (p : Φ → ℚ) (q : Φ × ℕ) : Bool :=
  decide ((p q.1).den = q.2)

theorem center (K : Φ → ℕ) :
    Questions.Center answers (fun p => ∀ j, K j < (p j).den) (fun _ => false) := by
  intro S x valid ε pos
  obtain ⟨y, good, near, large⟩ :=
    everywhere (fun j => max (K j) (S.sup Prod.snd)) x valid ε pos
  refine ⟨y, good, near, fun j => (max_lt_iff.mp (large j)).1, fun q hq => ?_⟩
  have lt : q.2 < (y q.1).den :=
    (Finset.le_sup (f := Prod.snd) hq).trans_lt (max_lt_iff.mp (large q.1)).2
  exact decide_eq_false lt.ne'

/-- A single safe market can exceed history-dependent bounds on all
denominators from day zero. Termination is needed on truthful tapes and
on the all-negative tape. No common finite bound on questions is required. -/
theorem exists_market (K : (n : ℕ) → (Fin n → Φ → ℚ) → Φ → ℕ)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    {A : Set (Φ × ℕ → Bool)}
    (truth : ∀ p, (∀ j, 0 ≤ p j ∧ p j ≤ 1) → answers p ∈ A)
    (silent : (fun _ => false) ∈ A)
    {C : Set ((Φ × ℕ → Bool) → Policy Φ)} (count : C.Countable)
    (done : ∀ r ∈ C, Dialogue.Finishes A r) :
    ∃ P : Market Φ ℚ, Reader.UnitPrices P ∧ (∀ n j, K n (fun i => P i.val) j < (P n j).den) ∧
      IsLogicalInductorStream W eval ((fun r => Questions.execute answers r P) '' C) P :=
  Questions.exists_market_on answers (fun n h p => ∀ j, K n h j < (p j).den) unit truth
    (fun n h => ⟨_, silent, center (K n h)⟩) count done

end Rati.LogicalInduction.Universal.Effective.DensePolicy.Denominator
