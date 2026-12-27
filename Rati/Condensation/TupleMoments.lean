/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SparseEntropy
import Rati.Condensation.ProductView
import Rati.Condensation.MomentTilt

/-!
# A moment bound from exact tuple laws

A user of the bound only has to supply a centered bounded score
and equality in law on distinct tuples. The target letters can
themselves be functions of an underlying finite source.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

open Function
variable {F G D : Type} [Fintype F] [Fintype G]
    {ν : Law F} {ρ : Law G} {n r m : ℕ}
    {y : F → Fin n → D}
    {p : G → E} {t : G → D} {f : D → ℝ}

/-- All tuples of order at most r have the prescribed product law. -/
def Tuples (ν : Law F) (y : F → Fin n → D) (ρ : Law G) (t : G → D) (r : ℕ) :=
  ∀ ⦃k : ℕ⦄ ⦃j : Fin k → Fin n⦄, Injective j → k ≤ r →
    ν.SameLaw (view j ∘ y) (ρ.iid k) (word k t)

theorem Tuples.degree (a : Tuples ν y ρ t r) {g : (Fin n → D) → ℝ} (h : Degree r g) :
    ν.p.expect (g ∘ y) = (ρ.iid n).p.expect (g ∘ word n t) := by
  induction h with
  | term l b =>
    obtain ⟨u,f,rfl⟩ := b.tuple l
    have j := (positions u).injective
    have v : (ρ.iid n).Push (ρ.iid (min n r)) (view (positions u)) :=
      tensor_view (fun _ => ρ) j
    exact ((a j (min_le_right _ _)).expect f).trans ((v.expect (f ∘ word _ t)).symm)
  | add _ _ p q =>
    simp only [comp_def,ProbDist.expect_add] at *
    rw [p,q]

theorem Tuples.moment (a : Tuples ν y ρ t r) (d : 0 < n) (u : 0 < m) (l : 2 * m ≤ r)
    (h : ρ.p.expect (f ∘ t) = 0) (b : ∀ x, |f (t x)| ≤ 1) :
    ν.p.expect (fun w => ((∑ i, f (y w i)) / n) ^ (2 * m)) ≤
      2 * (exp 4 * (2 * m / (n:ℝ))) ^ m := by
  let k := 2 * m
  let v := √((k:ℝ) / n)
  have o : 0 < (n:ℝ) := by positivity
  have e : 0 < (k:ℝ) := Nat.cast_pos.mpr (by unfold k; omega)
  have w : v ^ 2 = (k:ℝ) / n := sq_sqrt (by positivity)
  have g : Even k := ⟨m,two_mul m⟩
  have p' := product_moment (p := fun _ : Fin n => ρ) (w := fun _ => f ∘ t)
    (fun _ => h) (fun _ => b) g le_rfl e (sqrt_nonneg ((k:ℝ) / n))
  have q := a.degree ((((linear_degree (fun _ => f)).scale (v/k)).power k).mono l)
  let Z := fun a => v / k * ∑ i, f (y a i)
  have c : ν.p.expect (fun a => Z a ^ k) ≤ 2 * exp (n * (2 * v^2)) := q.trans_le p'
  have r (a) : (∑ i, f (y a i)) / n = v * Z a := by
    unfold Z
    rw [← mul_assoc,← mul_div_assoc,← sq,w]
    field_simp
  simp_rw [r,mul_pow]
  rw [ProbDist.expect_const_mul]
  refine (mul_le_mul_of_nonneg_left c (g.pow_nonneg _)).trans_eq ?_
  rw [w,show (n:ℝ) * (2 * (k / (n:ℝ))) = m * 4 by
    rw [mul_left_comm,mul_div_cancel₀ _ o.ne']; simp [k]; ring,exp_nat_mul,
    show v^k = (v^2)^m from pow_mul _ _ _,w]
  simp only [k,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- A shortfall requires a deviation of at least `η` in the mean
score. Each available even moment gives a bound. -/
theorem Tuples.shortfall {S : Type} {s : F → S} {B η : ℝ} (a : Tuples ν y ρ t r)
    (d : 0 < n) (u : 0 < m) (l : 2 * m ≤ r) (o : 0 ≤ B) (e : 0 < η)
    (h : ρ.p.expect (f ∘ t) = 0) (b : ∀ x, |f (t x)| ≤ 1)
    (q : ∀ w, -log (ν.mass s (s w)) < B → η ≤ (∑ i, f (y w i)) / n) :
    ν.shortfall s B ≤ 2 * B * ((2 * exp 4 / η^2) * m / n)^m := by
  have ev : Even (2 * m) := ⟨m,two_mul m⟩
  apply le_of_mul_le_mul_right _ (pow_pos e (2 * m))
  have g (w : F) :
      max (B + log (ν.mass s (s w))) 0 * η ^ (2 * m) ≤
        B * ((∑ i, f (y w i)) / n) ^ (2 * m) := by
    rcases le_or_gt B (-log (ν.mass s (s w))) with c|c
    · rw [max_eq_right (by linarith only [c]),zero_mul]
      exact mul_nonneg o (ev.pow_nonneg _)
    have t : ν.mass s (s w) ≤ 1 := by
      rw [← ν.p.sum_eq_one]
      apply Finset.sum_le_sum
      intro i _
      split <;> simp [ν.p.nonneg]
    rw [max_eq_left (by linarith only [c])]
    exact mul_le_mul (add_le_of_nonpos_right (log_nonpos (ν.mass_pos _ _).le t))
      (pow_le_pow_left₀ e.le (q w c) _) (ev.pow_nonneg _) o
  have v := ν.p.expect_mono g
  rw [ProbDist.expect_mul_const,ProbDist.expect_const_mul] at v
  refine (v.trans (mul_le_mul_of_nonneg_left (a.moment d u l h b) o)).trans_eq ?_
  rw [pow_mul η, mul_assoc (2 * B),← mul_pow,
    show 2 * exp 4 / η^2 * m / n * η^2 = exp 4 * (2 * m / (n:ℝ)) by
      rw [div_mul_eq_mul_div, mul_right_comm,div_mul_cancel₀ _ (by positivity)]
      ring]
  ring

end Rati.Condensation.Law.Marginal
