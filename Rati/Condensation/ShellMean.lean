/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ShellPrice

/-!
# Favor enough active coordinates on average

On the exceptional counts use the unconditioned fair law.
The loss there is covered by the constant offset in the target.
-/

noncomputable section
namespace Rati.Condensation.Law.Shell
open Real Set Rati.Learning

variable {n m : ℕ} {γ q R : ℝ} {ρ ν : Law Bool} {d : ℕ → ℕ → ℝ}

def selected (γ q : ℝ) (n m k : ℕ) : ℝ := by
  classical
  exact if window γ n m then density m (quota γ q n m) k else 1

def weights (d : ℕ → ℕ → ℝ) (z x : Fin n → Bool) :=
  d (active z).card (count (active z) x)

def reward (ρ ν : Law Bool) (n : ℕ) (d : ℕ → ℕ → ℝ) :=
  (ρ.iid n).p.expect (fun z =>
    (ν.iid n).p.expect (fun x => weights d z x * count (active z) x))

structure Bounded (ν : Law Bool) (n : ℕ) (R : ℝ) (d : ℕ → ℕ → ℝ) : Prop where
  mem : ∀ m ≤ n, ∀ k, d m k ∈ Icc 0 R
  normalized : ∀ z, (ν.iid n).p.expect (weights d z) = 1

theorem selected_bound (a : Parameters γ q) (b : Ready γ q n) (f : ∀ x, ν.p x = 1 / 2) :
    Bounded ν n (budget γ q n) (selected γ q n) := by
  constructor
  · intro m l k
    have u := budget_one a b.pos
    unfold selected
    split
    · next w =>
      unfold density
      split
      · exact ⟨(factor_pos (quota_spec b a w).2.1.le).le,quota_price b a l w⟩
      exact ⟨le_rfl,zero_le_one.trans u⟩
    exact ⟨zero_le_one,u⟩
  intro z
  by_cases w : window γ n (active z).card
  · unfold weights
    simp only [selected,ite_eq_left w]
    exact density_mean f (quota_spec b a w).2.1.le
  unfold weights
  simp only [selected,ite_eq_right w,ProbDist.expect_const]

theorem lost (a : Parameters γ q) (b : Ready γ q n) (h : m ≤ n) : goal γ q n m - 1 ≤ 3*n := by
  have v : (8:ℝ) ≤ n := by exact_mod_cast b.big
  obtain ⟨l,u⟩ := a.active
  have j := mul_le_of_le_one_right (Nat.cast_nonneg m) a.bias.2.le
  have y := mul_le_of_le_one_right (Nat.cast_nonneg n) u
  have k := a.shift
  have e : (m:ℝ) ≤ n := by exact_mod_cast h
  unfold goal
  linarith only [v,e,j,mul_nonneg (Nat.cast_nonneg m) k.1,
    (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg n) l.le) k.2).trans y]

theorem selected_count (a : Parameters γ q) (b : Ready γ q n)
    (f : ∀ x, ν.p x = 1 / 2) (z : Fin n → Bool) :
    goal γ q n (active z).card - 1 - 3*n * outsideWindow γ n (active z).card ≤
      (ν.iid n).p.expect (fun x => weights (selected γ q n) z x * count (active z) x) := by
  by_cases w : window γ n (active z).card
  · obtain ⟨_,h,l,_⟩ := quota_spec b a w
    unfold weights
    simp only [outsideWindow,selected,ite_eq_left w,mul_zero,sub_zero]
    exact l.trans_eq (density_count f h.le).symm
  unfold weights
  simp only [outsideWindow,selected,ite_eq_right w,mul_one,one_mul]
  exact (sub_nonpos.mpr (lost a b (active_bound z))).trans
    (Marginal.expect_nonnegative _ fun x => Nat.cast_nonneg _)

theorem selected_reward (a : Parameters (ρ.p true) q) (b : Ready (ρ.p true) q n)
    (f : ∀ x, ν.p x = 1 / 2) :
    n * (ρ.p true * q) ≤ reward ρ ν n (selected (ρ.p true) q n) := by
  have h := (ρ.iid n).p.expect_mono (selected_count a b f)
  have l : (1:ℝ) ≤ n := by exact_mod_cast b.pos
  have u := zero_lt_one.trans_le l
  have e : 3 * (n:ℝ) * (2 / (n:ℝ)^2) ≤ 6 := by
    field_simp
    linarith
  have g := (mul_le_mul_of_nonneg_left (exceptional ρ b.pos)
    (show 0 ≤ 3 * (n:ℝ) by positivity)).trans e
  refine le_trans ?_ h
  simp only [goal,ProbDist.expect_sub,ProbDist.expect_add,ProbDist.expect_mul_const,
    ProbDist.expect_const_mul,ProbDist.expect_const,active_mean,sub_self,zero_mul]
  linarith only [g]

end Rati.Condensation.Law.Shell
