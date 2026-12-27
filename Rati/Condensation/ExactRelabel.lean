/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LabelShortfall
import Rati.Condensation.ViewComplexity

/-!
# The finite cost of changing a label alphabet

Fix a positive information margin above a budget of b nats per letter.
Each even moment through the inspection order gives a bound. The
constant is independent of both label alphabets and the reports.
Only the combinatorial term counts labels in the new alphabet.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Marginal Function
variable {E : Type} [Fintype E] {n r m : ℕ} {b ε : ℝ}

theorem equivalent_price (μ : Law E) (d : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n r m : ℕ}, 0 < n → 0 < m → 2 * m ≤ r →
      ∀ {F X D T : Type} [Fintype F] [Fintype D] [Fintype T]
        {ν : Law F} {z : F → Fin n → E} {h : ν.Push (μ.iid n) z} {x : Bool → F → X}
        {K : Channel E D ℝ} {L : Channel E T ℝ} {b v : ℝ},
        K.decisions = L.decisions → 0 ≤ b → b + ε ≤ mutualInfo μ.p K →
        ExactCodeOn h x K r v →
        ExactCodeOn h x L r (v + (listSize (Fintype.card T) n r * exp (-(n * b)) / n +
          2 * b * (C * m / n)^m)) := by
  obtain ⟨C,c,z⟩ := exact_shortfall μ d
  refine ⟨C,c,fun {n r m} a w l {F X D T} _ _ _ {ν p h x K L b v} e o i g => ?_⟩
  obtain ⟨G,S,_,_,ρ,f,s,y,w',j,u⟩ := g
  have t := z a w l u o i
  apply ExactCodeOn.comp w'
  apply u.relabel e (n * b)
  refine (add_le_add j (add_le_add le_rfl t)).trans_eq ?_
  have n' := (Nat.cast_pos.mpr a : 0 < (n:ℝ))
  rw [mul_add (n:ℝ) v,mul_add,mul_div_cancel₀ _ n'.ne']
  ring

private theorem list_small (T : Type) [Fintype T] (d : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
      ∀ {n r : ℕ}, 1 ≤ r → (r:ℝ) ≤ δ * n →
        (listSize (Fintype.card T) n r : ℝ) ≤ exp (n * b) := by
  let g := fun t => (Fintype.card T + 3 : ℝ) * modulus t
  have q : g 0 < b := by simpa [g] using d
  obtain ⟨u,h,k⟩ := Metric.continuousAt_iff.mp
    (show Continuous g from continuous_const.mul continuous_modulus).continuousAt
    (b - g 0) (sub_pos.mpr q)
  refine ⟨min (u/2) (1/2),lt_min (half_pos h) (by norm_num),min_le_right _ _,
    fun {n r} l v => ?_⟩
  have t := v.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  have w : 2 * r ≤ n := by
    exact_mod_cast (show 2 * (r:ℝ) ≤ n by linarith only [t])
  have a := scale l w
  have c : 0 < (n:ℝ) := zero_lt_one.trans_le a.one_n
  have z : dist ((r:ℝ)/n) 0 < u := by
    rw [Real.dist_eq,sub_zero,abs_of_pos a.mem.1,div_lt_iff₀ c]
    exact v.trans_lt (mul_lt_mul_of_pos_right
      ((min_le_left _ _).trans_lt (half_lt_self h)) c)
  have y := k z
  rw [Real.dist_eq,abs_lt] at y
  have m : g ((r:ℝ)/n) < b := by linarith only [y.2]
  apply (log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.succ_pos _))).mp
  refine (a.list_le _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left m.le c.le

private theorem moment_decay {C : ℝ} (c : 0 < C) (u : 0 < m)
    (a : C * m / n ≤ exp (-2)) :
    n * (C * m / n)^m ≤ C * exp 2 * exp (-(m:ℝ)) := by
  have t : (m:ℝ) ≤ exp m := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have e : (n:ℝ) * (C * m / n) ≤ C * m := by
    by_cases y : n = 0
    · simp [y,mul_nonneg c.le]
    exact (mul_div_cancel₀ _ (by positivity)).le
  calc
    _ = n * (C * m / n) * (C * m / n)^(m-1) := by
      rw [mul_assoc,← pow_succ',Nat.sub_add_cancel u]
    _ ≤ C * exp m * exp (-2)^(m-1) :=
      mul_le_mul (e.trans (mul_le_mul_of_nonneg_left t c.le))
        (pow_le_pow_left₀ (by positivity) a _) (by positivity) (by positivity)
    _ = _ := by
      rw [← exp_nat_mul,Nat.cast_sub u,Nat.cast_one,mul_assoc,mul_assoc,
        ← exp_add,← exp_add]
      congr 2
      ring

/-- Uniform finite transport, even when the original experiment
or the readers' extra observations depend on the length. At least
two positions and a sufficiently small positive fraction suffice. -/
theorem equivalent_rate (μ : Law E) (T : Type) [Fintype T] (d : 0 < ε) :
    ∃ δ c A : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < c ∧ 0 < A ∧
      ∀ {n r : ℕ}, 2 ≤ r → (r:ℝ) ≤ δ * n →
      ∀ {F X D : Type} [Fintype F] [Fintype D]
        {ν : Law F} {z : F → Fin n → E} {h : ν.Push (μ.iid n) z} {x : Bool → F → X}
        {K : Channel E D ℝ} {L : Channel E T ℝ} {v : ℝ},
        K.decisions = L.decisions → ε ≤ mutualInfo μ.p K → ExactCodeOn h x K r v →
        ExactCodeOn h x L r (v + A * exp (-(c * r)) / n) := by
  let b := ε/3
  have k : 0 < b := by unfold b; positivity
  obtain ⟨C,p,u⟩ := equivalent_price μ k
  obtain ⟨a,l,g,j⟩ := list_small T k
  let δ := min a (exp (-2) / C)
  let c := min b (1/3)
  refine ⟨δ,c,1 + 2 * (2*b) * (C * exp 2),lt_min l (by positivity),
    (min_le_left _ _).trans g,lt_min k (by norm_num),by positivity,
    fun {n r} t w {F X D} _ _ {ν z h x K L v} e i m => ?_⟩
  let q := r / 2
  have bq : 0 < q := by unfold q; omega
  have t' : (r:ℝ) ≤ a * n :=
    w.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have y : (r:ℝ) ≤ n :=
    t'.trans (mul_le_of_le_one_left (by positivity) (g.trans (by norm_num)))
  have o : 0 < n := by
    have : r ≤ n := by exact_mod_cast y
    omega
  have o' : 0 < (n:ℝ) := by positivity
  have z₁ : c * r ≤ q := by
    have e : (r:ℝ) ≤ 3 * q := by exact_mod_cast (show r ≤ 3 * q by unfold q; omega)
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans
      (by linarith only [e])
  have z₂ : c * r ≤ n * b := by
    rw [mul_comm (n:ℝ)]
    exact mul_le_mul (min_le_left _ _) y (by positivity) k.le
  have main := u o bq (show 2 * q ≤ r by unfold q; omega) e (show 0 ≤ 2*b by positivity)
    (le_trans (by unfold b; linarith : 2*b + b ≤ ε) i) m
  refine main.mono (add_le_add le_rfl ?_) le_rfl
  have first : listSize (Fintype.card T) n r * exp (-(n * (2*b))) ≤ exp (-(c*r)) := by
    refine (mul_le_mul_of_nonneg_right (j (by omega) t') (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [z₂]
  have z₃ : C * q / n ≤ exp (-2) := by
    rw [mul_div_assoc,mul_comm,← le_div_iff₀ p,div_le_iff₀ o']
    exact (Nat.cast_le.mpr (show q ≤ r by unfold q; omega)).trans
      (w.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) o'.le))
  have second := (moment_decay p bq z₃).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg z₁)) (by positivity))
  rw [le_div_iff₀ o',add_mul,div_mul_cancel₀ _ o'.ne',add_mul,one_mul,
    mul_assoc (2 * (2*b)),mul_assoc (2 * (2*b)),mul_comm _ (n:ℝ)]
  exact add_le_add first (mul_le_mul_of_nonneg_left second (by positivity))

end Rati.Condensation.TwoReader.Experiment
