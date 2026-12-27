/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeApprox

/-!
# One level of public labels and one of private scores

Combine a balanced portion of the label law with a balanced portion
of each conditional tape. Each message uses only a short list of
forecast words. The probability of each state word on each message
is controlled by the sum of the two score cutoffs.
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

def labelScore (w : Law F) (κ : Law U) (μ : Law E) (z : J → F → U → E)
    (q : J → F → U → Q) (j : Fin n → J) (i : Fin n) (y : F) :=
  labelCost κ μ z q (j i) y - rate w κ μ z q (j i)

def tapeScore (κ : Law U) (μ : Law E) (z : J → F → U → E) (q : J → F → U → Q)
    (j : Fin n → J) (y : Fin n → F) (i : Fin n) (u : U) :=
  score κ μ (z (j i) (y i)) (q (j i) (y i)) u - labelCost κ μ z q (j i) (y i)

def expected (w : Law F) (κ : Law U) (μ : Law E) (z : J → F → U → E)
    (q : J → F → U → Q) (j : Fin n → J) := ∑ i, rate w κ μ z q (j i)

theorem expected_nonneg (w : Law F) (κ : Law U) (μ : Law E) (z : J → F → U → E)
    (q : J → F → U → Q) (j : Fin n → J) : 0 ≤ expected w κ μ z q j :=
  Finset.sum_nonneg fun _ _ => rate_nonneg _ _ _ _ _ _

variable {H K : ℝ}

omit [Fintype E] [Fintype U] in
private theorem scaled_share (h : 0 < V) {g : Fin n → F → ℝ}
    (l : PortionScore w g r V H b) :
    Share w r (1 / (2*V)) (fun y => b y / (2*V)) := by
  refine ⟨fun y => ⟨div_nonneg (l.range y).1 (by positivity),
    (div_le_one (by positivity)).mpr (l.range y).2⟩,fun A k f u => ?_⟩
  simp only [← mul_div_assoc,div_mul_eq_mul_div,one_mul,← Finset.sum_div,l.moments k f u]

theorem stage (h : 1 ≤ V) (k : 1 ≤ W) (l : PortionScore w (labelScore w κ μ z q j) r V H b)
    (u : ∀ y, PortionScore κ (tapeScore κ μ z q j y) r W K (a y)) :
    ∃ v : Draw (LabelRow F U n), Matched w (fun _ => κ) r v ∧
      (∀ i, list q j r (v.get i) ∧ ∀ x, atom z j (v.get i) x ≤
        2*W * exp (expected w κ μ z q j + H + K) * (μ.iid n).p x) ∧
      total z j v = target w κ z j b a := by
  let T := expected w κ μ z q j + H + K
  have t := zero_lt_one.trans_le h
  have e := zero_lt_one.trans_le k
  have loc (y : Fin n → F) :
      ∃ v : Lot U n, 0 < b y / (2*V) →
        (∀ i, Same r (v.get i) (Draw.ofLaw (κ.iid n)) ∧ list q j r (y,v.get i) ∧
          ∀ x, atom z j (y,v.get i) x ≤ 2*W * exp T * (μ.iid n).p x) ∧
        ∀ x, lotMass v x = (κ.iid n).p x * a y x := by
    by_cases d : 0 < b y / (2*V)
    · have p := (div_pos_iff_of_pos_right (by positivity : 0 < 2*V)).mp d
      have bound (x) (o : 0 < a y x) :
          (∑ i, score κ μ (z (j i) (y i)) (q (j i) (y i)) (x i)) ≤ T := by
        have j₁ := l.score y p
        have j₂ := (u y).score x o
        simp only [labelScore,tapeScore,Finset.sum_sub_distrib] at j₁ j₂
        unfold T expected
        linarith only [j₁,j₂]
      obtain ⟨v,g⟩ := sparse_exact (x := fun i => z (j i) (y i)) (q := fun i => q (j i) (y i))
        (by positivity : 0 ≤ 2*W) (u y).range (u y).moments bound
      exact ⟨v,fun _ => g⟩
    exact ⟨Draw.pure (Draw.ofLaw (κ.iid n)),fun p => (d p).elim⟩
  choose v hv using loc
  obtain ⟨v',m,o,d⟩ := (scaled_share t l).main_by (P := fun _ => κ) (by positivity) v
    (good := fun i => list q j r i ∧ ∀ x, atom z j i x ≤ 2*W * exp T * (μ.iid n).p x)
    (fun y p => (hv y p).1)
  refine ⟨v',m,o,?_⟩
  funext x
  have y := d (observes z j x)
  simp only [eval_observes] at y
  apply mul_left_cancel₀ (show 1 / (2*V) ≠ 0 by positivity)
  refine y.trans ?_
  rw [target,mix,← ProbDist.expect_const_mul]
  apply ProbDist.expect_congr
  intro i
  rcases (l.range i).1.eq_or_lt with r'|p
  · simp [← r']
  rw [lot_eval (v i) (observes z j x i)]
  simp_rw [(hv i (div_pos p (by positivity))).2,mul_assoc,← Finset.mul_sum]
  ring

theorem target_le (h : Source w κ μ z) (k : 1 ≤ V)
    (l : PortionScore w (labelScore w κ μ z q j) r V H b)
    (u : ∀ y, PortionScore κ (tapeScore κ μ z q j y) r W K (a y)) (x : Fin n → E) :
    target w κ z j b a x ≤ (2*V * (2*W)) * (μ.iid n).p x := by
  rw [← base h j,target,mix,mix,← ProbDist.expect_const_mul]
  refine ProbDist.expect_mono _ fun y => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have t := (κ.iid n).p.nonneg v
  have g := mul_le_mul (l.range y).2 ((u y).range v).2 ((u y).range v).1 (by linarith only [k])
  have o : 0 ≤ observes z j x y v := by unfold observes; split <;> simp
  linarith only [mul_le_mul_of_nonneg_right g (mul_nonneg t o)]

end Rati.Condensation.Law.Marginal.Tape
