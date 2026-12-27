/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LayerLevel
import Rati.Condensation.TrimScores

/-!
# Dividing a product law according to additive scores

Remove half the mass under a score ceiling while preserving
all small marginals on both halves. Repeating the step increases
the ceiling by a fixed amount at each stage.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E I : Type} [Fintype E] {n r : ℕ} {η B C V : ℝ}
    {μ : Law E} {a b : (Fin n → E) → ℝ} {f : Fin n → E → ℝ}

/-- Scores in a portion are bounded on the support only. -/
structure PortionScore (μ : Law E) (f : Fin n → E → ℝ) (r : ℕ) (V T : ℝ)
    (b : (Fin n → E) → ℝ) : Prop where
  range : ∀ y, b y ∈ Icc 0 (2*V)
  moments : Agree r (fun y => (μ.iid n).p y * b y) (μ.iid n).p.prob
  score : ∀ y, 0 < b y → (∑ i, f i (y i)) ≤ T

def cutoff (n : ℕ) (η B C V : ℝ) := n * deviation B (level C V * √η)

theorem Remainder.scored (q : Remainder (fun _ => μ) r V a)
    (s : Scale n r η) (h : 1 ≤ V) (c : 1 ≤ C) (u : ∀ y, 1 ≤ C * μ.p y)
    (m : ∀ i, μ.p.expect (f i) = 0) (b : ∀ i x, |f i x| ≤ B) :
    ∃ d, PortionScore μ f r V (cutoff n η B C V) d ∧
      Remainder (fun _ => μ) r (4*V) (fun x => 2*a x - d x) := by
  let T := cutoff n η B C V
  let bad := fun y : Fin n → E => if T < ∑ i, f i (y i) then (1:ℝ) else 0
  have y : ∀ x, bad x ∈ Icc (0 : ℝ) 1 := by intro x; unfold bad; split <;> simp
  have g : 0 ≤ level C V * √η :=
    mul_nonneg (zero_le_two.trans (level_two c h)) (sqrt_nonneg _)
  have d := tail (fun _ => μ) f m b g bad (fun x => (y x).2) (by
    intro x a
    unfold bad at a
    split at a
    · exact le_of_lt (by assumption)
    simp at a)
  obtain ⟨v,l,w⟩ := q.adjust h (zero_le_one.trans c) (fun _ => u) y (d.trans (stage_tail s c h))
  obtain ⟨op,e,t,z⟩ := allowance_spec h
  have k (x) : v x ≤ a x + allowance V := (l x).2.trans
    (mul_le_of_le_one_right (by linarith only [op,t,(q.mem x).1]) (sub_le_self _ (y x).1))
  refine ⟨v,⟨fun x => ⟨(l x).1,by linarith only [k x,e,(q.mem x).2,h]⟩,w,?_⟩,⟨?_,?_⟩⟩
  · intro x p
    have a' := (l x).2
    by_contra! m'
    simp only [bad,T,m',↓reduceIte,sub_self,mul_zero] at a'
    exact p.not_ge a'
  · intro x
    exact ⟨by linarith only [op,z,(q.mem x).1,k x],
      by linarith only [(q.mem x).2,(l x).1,h]⟩
  intro A k g l
  have z₁ := q.moments k g l
  have z₂ := w k g l
  simp only [mul_sub,sub_mul,mul_left_comm _ (2:ℝ),mul_assoc,
    Finset.sum_sub_distrib,← Finset.mul_sum] at z₁ z₂ ⊢
  linarith only [z₁,z₂]

theorem Remainder.scored_all (q : Remainder (fun _ => μ) r V a) (h : 1 ≤ V)
    (v : 1 ≤ level C V * √η) (b : ∀ i x, |f i x| ≤ B) :
    PortionScore μ f r V (cutoff n η B C V) a := by
  refine ⟨fun x => ⟨le_trans (by norm_num)
    ((allowance_spec h).2.2.1.trans (q.mem x).1),by linarith only [h,(q.mem x).2]⟩,
      q.moments,fun x _ => ?_⟩
  have l : B ≤ deviation B (level C V * √η) :=
    (show B ≤ 1+2*B^2 by nlinarith only [sq_nonneg (B-1),sq_nonneg B]).trans
      (le_mul_of_one_le_right (by positivity) v)
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    ((le_abs_self _).trans (b i (x i))).trans l).trans_eq ?_
  simp [cutoff]

end Rati.Condensation.Law.Marginal
