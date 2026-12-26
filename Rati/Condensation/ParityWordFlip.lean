/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDecoderBound

/-!
# A single orientation choice can hide all individual parities
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

variable (n : Noise) {E B : Type} [Fintype E] {k : ℕ}

/-- Simultaneously complement both parities. -/
def turn (b : Bool) (w : Bool × Bool) : Bool × Bool :=
  (xor w.1 b,xor w.2 b)

theorem turn_push (b : Bool) : (square n).Push (square n) (turn b) := by
  rintro ⟨i,j⟩
  cases b <;> cases i <;> cases j <;>
    norm_num [Law.mass,square,cell,turn,Fintype.sum_prod_type]

/-- One independent choice for the entire word. -/
def rotate (z : E → Fin k → Bool × Bool) (a : E × Bool) :=
  Law.word k (turn a.2) (z a.1)

variable {n} {μ : Law E} {z : E → Fin k → Bool × Bool}

theorem rotate_push (push : μ.Push ((square n).iid k) z) (w : Law Bool) :
    (μ.prod w).Push ((square n).iid k) (rotate z) := by
  intro u
  rw [Law.mass,Fintype.sum_prod_type,Finset.sum_comm]
  have one (b : Bool) :
      (∑ a, @ite ℝ (rotate z (a,b) = u) (Classical.propDecidable _) ((μ.prod w).p (a,b)) 0) =
        ((square n).iid k).p u * w.p b := by
    have r := (push.comp ((turn_push n b).iid k)) u
    rw [← r,Law.mass,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    by_cases e : rotate z (a,b) = u <;> simp [rotate] at e <;> simp [rotate,e,Law.prod_apply]
  simp_rw [one]
  rw [← Finset.mul_sum,w.p.sum_eq_one,mul_one]

omit [Fintype E] in
theorem rotate_bit (z : E → Fin k → Bool × Bool) (i : Bool) (a : E × Bool) (j : Fin k) :
    words k read i (rotate z a) j = xor (words k read i (z a.1) j) a.2 := by
  cases i <;> rfl

private theorem rotate_private (μ : Law E) (z : E → Fin k → Bool × Bool)
    (q : E → B) (w : Law Bool) (i : Bool) :
    (μ.prod w).given (q ∘ Prod.fst) (words k read i ∘ rotate z) ≤
      μ.given q (words k read i ∘ z) + w.H id := by
  let y := words k read i ∘ rotate z
  let s := q ∘ (Prod.fst : E × Bool → E)
  let x := words k read i ∘ z
  have reads : Function.FactorsThrough (x ∘ (Prod.fst : E × Bool → E)) (fun a => (a.2,y a)) := by
    intro a b h
    have eq : a.2 = b.2 := congrArg Prod.fst h
    have e : y a = y b := congrArg Prod.snd h
    funext j
    have u := congrFun e j
    simp only [y,Function.comp_apply,rotate_bit,eq] at u
    simpa [x] using u
  have lo := (μ.prod_fst w).refine_given q reads
  have coin : (μ.prod w).given Prod.snd y ≤ w.H id :=
    ((μ.prod w).given_le_H Prod.snd y).trans_eq ((μ.prod_snd w).H id)
  linarith only [(μ.prod w).given_chain_pair s Prod.snd y,coin,lo,
    (μ.prod w).given_nonneg Prod.snd (fun a => (s a,y a))]

/-- Keep the shared record unchanged. Each reader needs at most the
entropy of the single independent choice to recover its old word. -/
theorem rotate_cost (push : μ.Push ((square n).iid k) z) (q : E → B) (w : Law Bool) :
    objective (μ.prod w) (fun i => words k read i ∘ rotate z) (q ∘ Prod.fst) ≤
      objective μ (fun i => words k read i ∘ z) q + 2 * w.H id := by
  let x := fun i => words k read i ∘ z
  have e := info_pull (rotate_push push w) (words k read)
  rw [← info_pull push] at e
  have l : μ.given q (x false) ≤ objective μ x q := (le_max_left _ _).trans (le_max_left _ _)
  have r : μ.given q (x true) ≤ objective μ x q := (le_max_right _ _).trans (le_max_left _ _)
  have j : info μ x + μ.given q (x false) + μ.given q (x true) - μ.H q ≤ objective μ x q :=
    le_max_right _ _
  have a := rotate_private μ z q w false
  have b := rotate_private μ z q w true
  rw [objective,e,(μ.prod_fst w).H,max_le_iff,max_le_iff]
  exact ⟨⟨by linarith only [a,l,w.H_nonneg id],by linarith only [b,r,w.H_nonneg id]⟩,
    by linarith only [a,b,j]⟩

theorem rotate_error (μ : Law E) (z : E → Fin k → Bool × Bool) (q : E → B) (w : Law Bool)
    (i : Bool) (j : Fin k) (d : B → Bool) :
    (μ.prod w).error (fun a => words k read i (rotate z a) j) (q ∘ Prod.fst) d =
      w.p true + (1-2*w.p true) * μ.error (fun a => words k read i (z a) j) q d := by
  have wf := w.p.sum_eq_one
  rw [Fintype.sum_bool] at wf
  rw [Law.error,Law.error,← ProbDist.expect_const_mul]
  conv_rhs =>
    lhs
    rw [← μ.p.expect_const (w.p true)]
  rw [← ProbDist.expect_add,ProbDist.expect,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Fintype.sum_bool,Law.prod_apply,Function.comp_apply,rotate_bit]
  rw [show w.p false = 1-w.p true by linarith only [wf]]
  cases e : words k read i (z a) j <;> cases f : d (q a) <;> simp [(μ.pos a).ne'] <;> ring

theorem rotate_mistakes (μ : Law E) (z : E → Fin k → Bool × Bool) (q : E → B)
    (w : Law Bool) (i : Bool) (d : B → Fin k → Bool) :
    (μ.prod w).mistakes (words k read i ∘ rotate z) (q ∘ Prod.fst) d =
      k * w.p true + (1-2*w.p true) * μ.mistakes (words k read i ∘ z) q d := by
  simp only [Law.mistakes_sum,Function.comp_apply,rotate_error]
  rw [Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum]
  simp

end Rati.Condensation.NoisyParity.Words
