/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Payoff
import Rati.Math.ActiveConstraints

/-!
# A bound on actions depending only on the reference experiment

Given the prior and the best score attainable at each observation
of K, each action of a weighted payoff table lies in a fixed box
cut by one inequality per observation. Keep representatives of its
faces and let any rival pick among them.
-/

noncomputable section
namespace Rati.Learning.Channel.Menu
open Set Rati.Math

variable {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A]
    (K : Channel X Y ℝ)

def value (y : Y) (v : X → ℝ) := ∑ x, K x y * v x

theorem value_lines (y : Y) : AlongLines (value K y) := by
  intro u v t
  simp only [value,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
    Finset.mul_sum,neg_mul,Finset.sum_neg_distrib,mul_neg]
  simp only [sub_eq_add_neg,mul_left_comm]

def actions (w : X → ℝ) (b : Y → ℝ) : Set (X → ℝ) :=
  Icc 0 w ∩ {v | ∀ y, value K y v ≤ b y}

theorem compact_actions (w : X → ℝ) (b : Y → ℝ) : IsCompact (actions K w b) := by
  apply isCompact_Icc.inter_right
  rw [ofPred_forall]
  apply isClosed_iInter
  intro y
  exact isClosed_le (by unfold value; fun_prop) continuous_const

/-- The set indexing the possible binding constraints depends on
K's alphabets alone. Unused indices can repeat actions. -/
abbrev Actions (X Y : Type*) := Finset (X ⊕ X ⊕ Y)

theorem representatives (w : X → ℝ) (b : Y → ℝ) (ne : (actions K w b).Nonempty) :
    ∃ p : Actions X Y → X → ℝ, (∀ a, p a ∈ actions K w b) ∧
      ∀ f : (X → ℝ) → ℝ, Continuous f → AlongLines f →
        ∃ a, IsMaxOn f (actions K w b) (p a) := by
  let r : X ⊕ X ⊕ Y → (X → ℝ) → ℝ := Sum.elim (fun i v => v i)
    (Sum.elim (fun i v => w i - v i) (fun y v => b y - value K y v))
  apply finite_maximizers _ ne (compact_actions K w b) r
  · rintro (i|i|i) v u t <;>
      simp only [r,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    · ring
    · ring
    rw [value_lines K i v u t]
    ring
  intro v
  simp only [actions,mem_inter_iff,mem_Icc,mem_ofPred_eq,Pi.le_def,Pi.zero_apply,
    Sum.forall,r,Sum.elim_inl,Sum.elim_inr,sub_nonneg,and_assoc]

variable [Nonempty A]

def caps (u : X → A → ℝ) (y : Y) := finMax fun a => value K y (fun x => u x a)

theorem sum_caps (u : X → A → ℝ) : K.optimum u = ∑ y, caps K u y := optimum_sum K u

theorem capped {w : X → ℝ} {b : Y → ℝ} {u : X → A → ℝ}
    (h : ∀ a, (fun x => u x a) ∈ actions K w b) :
    K.optimum u ≤ ∑ y, b y := by
  rw [sum_caps]
  exact Finset.sum_le_sum fun y _ => finMax_le_iff.mpr fun a => (h a).2 y

theorem available (π : ProbDist X ℝ) {u : X → A → ℝ} (h : UnitPayoff u) (a : A) :
    (fun x => weighted π u x a) ∈ actions K π.prob (caps K (weighted π u)) :=
  ⟨⟨fun x => mul_nonneg (π.nonneg x) (h x a).1,
    fun x => mul_le_of_le_one_right (π.nonneg x) (h x a).2⟩,
    fun y => le_finMax (fun i => value K y (fun x => weighted π u x i)) a⟩

/-- One replacement table works for every rival, without
increasing the value to K or decreasing it to any rival. -/
theorem replace_actions (π : ProbDist X ℝ) {u : X → A → ℝ} (h : UnitPayoff u) :
    ∃ v : X → Actions X Y → ℝ, (∀ a, (fun x => v x a) ∈
        actions K π.prob (caps K (weighted π u))) ∧
      ∀ {D : Type*} [Fintype D] (M : Channel X D ℝ), M.bayesValue π u ≤ M.optimum v := by
  obtain ⟨p,f,g⟩ := representatives K _ _
    ⟨_,available K π h (Classical.arbitrary A)⟩
  refine ⟨fun x a => p a x,f,fun M => ?_⟩
  rw [bayesValue,sum_caps,sum_caps]
  apply Finset.sum_le_sum
  intro y _
  obtain ⟨a,t⟩ := g (value M y) (by unfold value; fun_prop) (value_lines M y)
  exact finMax_le_iff.mpr fun i =>
    le_trans (t (available K π h i)) (le_finMax (fun j => value M y (p j)) a)

end Rati.Learning.Channel.Menu
