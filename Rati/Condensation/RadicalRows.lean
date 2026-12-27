/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitEnds
import Rati.Condensation.BitRows
import Rati.Condensation.BitReduction
import Rati.Condensation.RadicalFair

/-!
# All finite channels for any reciprocal radical of two
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Polynomial BitPoly
variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {σ : Law Bool}
    {x : Bool → E → X} {j : E → Bool} {K : Channel E D ℝ}
    {Q R : ℤ[X]} {n r a b d : ℕ} {q : ℝ}

/-- All inputs true is a draw of the corresponding power of the bias. -/
theorem power_draw (σ : Law Bool) (l : 0 < b) :
    ∃ (τ : Law Bool) (f : (Fin b → Bool) → Bool),
      (σ.iid b).Push τ f ∧ τ.p true = σ.p true ^ b := by
  have v : σ.p true ^ b ∈ Ioo (0 : ℝ) 1 :=
    ⟨pow_pos (σ.pos _) _, pow_lt_one₀ (σ.pos _).le (bit_inside σ true).2 l.ne'⟩
  let τ := toss _ v
  let f (w : Fin b → Bool) := decide (w = fun _ => true)
  have h : (σ.iid b).mass f true = τ.p true := by
    rw [mass,Finset.sum_eq_single (fun _ => true)]
    · simp [f,iid_apply]; rfl
    · intro w _ u
      simp [f,u]
    · simp
  refine ⟨τ,f,fun i => ?_,rfl⟩
  cases i with
  | true => exact h
  | false =>
    have u := τ.p.sum_eq_one
    have y := (σ.iid b).mass_sum f
    rw [Fintype.sum_bool,h] at y
    rw [Fintype.sum_bool] at u
    linarith only [u,y]

theorem half_unique (g : 0 < d) (h : σ.p true ^ d = 1 / 2) :
    ∀ t ∈ Ioo (0 : ℝ) 1, aeval t (radical 2 d) = 0 → t = σ.p true := by
  intro t v w
  rw [radical,map_sub,map_one,map_mul,aeval_C,map_natCast,map_pow,aeval_X] at w
  push_cast at w
  exact (pow_left_inj₀ v.1.le (σ.pos _).le g.ne').mp (by linarith only [w,h])

/-- Up to the direct price test, every surviving row is sampled from
the half radical obtained by taking the odd power of the input bias. -/
theorem half_rows_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (o : Odd b) (h : σ.p true ^ (b * 2 ^ a) = 1 / 2) :
    FreeOrders (ExactCode μ x K) ↔
      directPrice μ x K = 0 ∧ ∀ e y, Value (σ.p true ^ b) (K e y) := by
  have bl : 0 < b := o.pos
  have l : 0 < 2 ^ a := by positivity
  constructor
  · intro s
    refine ⟨s.direct,fun e y => reduce_odd (Nat.mul_pos bl l) h (dvd_mul_right _ _)
      (Nat.coprime_two_right.mpr o) (fun k => ?_)⟩
    obtain ⟨_,v⟩ := s.event u read common e y k
    obtain ⟨P,b,_⟩ := event_contact v
    exact ⟨P,b⟩
  rintro ⟨v,p⟩
  obtain ⟨τ,f,g,t⟩ := power_draw σ bl
  rw [pow_mul,← t] at h
  have z : aeval (τ.p true) (radical 2 (2 ^ a)) = 0 :=
    radical_root Nat.prime_two (by simpa using h)
  refine orders_via_bit u read common v g (radical_irreducible Nat.prime_two l) z
    ((radical_passes Nat.prime_two l).mpr ⟨rfl,a,rfl⟩) fun e y => ?_
  apply Value.positive _ ((K e).nonneg y) (half_unique l h)
  rw [t]
  exact p e y

end Rati.Condensation.TwoReader.Experiment
