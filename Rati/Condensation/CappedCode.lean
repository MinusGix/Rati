/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Capped
import Rati.Condensation.ExactRate

/-!
# Transfer a likelihood bound to a price for exact local views

After subtracting the baseline information, the remaining charges
are logarithmic in length at every fixed inspection size.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

open TwoReader TwoReader.Experiment

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {t : F → D} {C I B R η : ℝ}
    {q f : (Fin n → F) → (Fin n → E) → ℝ} {v u : Book F n}
variable {X : Type} [Fintype D] {z v : ℝ} {K : Channel E D ℝ}

theorem Capped.code (p : Regular w P μ I B C)
    (m : Capped w P μ r (exp (n * I + R)) q) (x : Bool → E → X) (t : F → D)
    (s : Scale n r z) (o : 0 ≤ R) :
    ExactCode μ x (p.mean.push.observe (t ∘ Sigma.fst)) n r
      (price x p.mean.push Sigma.fst +
        (R / n + linearCost (Fintype.card F) (Fintype.card E) C * modulus z)) := by
  obtain ⟨d,h,c⟩ := m.design p t s.mem (exp_pos _).le
  have i : 0 ≤ I := by
    obtain ⟨j⟩ := w.nonempty
    rw [← p.info j]
    exact klDiv_nonneg fun v _ => (μ.pos v).ne'
  have l := s.capped_le (Fintype.card_pos_iff.mpr w.nonempty)
    (Fintype.card_pos_iff.mpr μ.nonempty) i p.size o
  apply h.code p x s.positive
  rw [mul_add,mul_div_cancel₀ _ (zero_lt_one.trans_le s.one_n).ne',mul_left_comm (n:ℝ)]
  exact (add_le_add (sub_le_sub c le_rfl) le_rfl).trans l

theorem Mixture.capped_codes (a : Mixture w P μ) (c : ∀ i, klDiv (P i).p μ.p = I)
    (x : Bool → E → X) (p : price x a.push Sigma.fst ≤ v)
    (g : (a.push.observe Sigma.fst).BlackwellDominates K) :
    ∃ L : ℝ, 0 < L ∧ ∀ {n r : ℕ} {z R : ℝ} {q : (Fin n → F) → (Fin n → E) → ℝ},
      Scale n r z → 0 ≤ R → Capped w P μ r (exp (n * I + R)) q →
        ExactCode μ x K n r (v + (R / n + L * modulus z)) := by
  obtain ⟨B,C,u⟩ := regular a c
  obtain ⟨G,rfl⟩ := g
  obtain ⟨T,j,τ,t,b,e,m⟩ := u.readout x G
  let L := linearCost (Fintype.card (F × T)) (Fintype.card E) C
  refine ⟨max 1 L,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro n r z R q s h l
  rw [← e]
  have w : 0 ≤ modulus z := nonneg_of_mul_nonneg_right
    (zero_le_one.trans s.one) (zero_lt_one.trans_le s.one_n)
  exact ((l.withSeed τ).code b x t s h).mono
    (add_le_add (m.trans_le p) (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_right _ _) w))) le_rfl

end Rati.Condensation.Law.Marginal
