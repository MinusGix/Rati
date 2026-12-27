/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.IndexedPosterior
import Rati.Condensation.HistoryShift
import Rati.Condensation.PosteriorTransfer

/-!
# How much the past helps at a sampled position

Measure the total correlation of the states given the public
message. Forgetting the past raises the price of the sampled
forecast by at most this quantity divided by the length.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Local Marginal

variable {E F X S : Type} [Fintype E] [Fintype F] {μ : Law E} {ν : Law F}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {ε v : ℝ}

def dependence (ν : Law F) (z : F → Fin n → E) (s : F → S) :=
  (∑ i, ν.given (fresh z i) s) - ν.given z s

def now (z : F → Fin n → E) (w : F × Fin n) := z w.1 w.2

def index (n : ℕ) (s : F → S) (w : F × Fin n) := (s w.1,w.2)

def past (z : F → Fin n → E) (s : F → S) := sampledHistory (fun i => fresh z i) s

variable [NeZero n]

theorem indexed_shift (ν : Law F) (z : F → Fin n → E) (s : F → S) :
    let ρ := ν.prod (position n)
    n * ρ.p.expect (fun v =>
      tvDist (atMessage ρ (now z) (index n s) v) (atMessage ρ (now z) (past z s) v)) =
      1/2 * ∑ a, shift ν z s a := by
  intro ρ
  have a (v : F × Fin n) : ρ.posterior (now z) (index n s) (index n s v) =
      ν.posterior (fresh z v.2) s (s v.1) :=
    indexed_posterior ν (position n) (fresh z) (fun _ => s) v.2 _
  let f (i : Fin n) := history (fun j => fresh z j) s i.val
  have b (v : F × Fin n) : ρ.posterior (now z) (past z s) (past z s v) =
      ν.posterior (fresh z v.2) (f v.2) (f v.2 v.1) :=
    indexed_posterior ν (position n) (fresh z) f v.2 _
  simp only [tvDist,atMessage,a,b]
  rw [ProbDist.expect_const_mul,mul_left_comm,← ρ.sum_expect]
  apply congrArg ((1/2:ℝ) * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [abs_sub_comm (ν.posterior _ s _ _)]
  rw [shift,ν.sum_expect]
  exact sampled_expect ν (fun v i =>
    |ν.posterior (fresh z i) (f i) (f i v) x - ν.posterior (fresh z i) s (s v) x|)

omit [Fintype E] in
theorem dependence_eq (ν : Law F) (z : F → Fin n → E) (s : F → S) :
    let ρ := ν.prod (position n)
    dependence ν z s = n * (ρ.given (now z) (index n s) - ρ.given (now z) (past z s)) := by
  intro ρ
  have a : n * ρ.given (now z) (index n s) = ∑ i, ν.given (fresh z i) s :=
    ν.sampled_given (now z) (fun w => s w.1)
  have b : n * ρ.given (now z) (past z s) = ν.given z s :=
    ν.sampled_chain (fresh z) s
  rw [mul_sub,a,b]
  rfl

theorem dependence_price (x : Bool → E → X) (h : ν.Push (μ.iid n) z) (s : F → S) :
    n * price x h.atPosition (index n s) ≤
      price (words n x) h s + dependence ν z s := by
  let ρ := ν.prod (position n)
  let y := fun w : F × Fin n => z w.1 w.2
  let a := index n s
  let b := past z s
  have d : FactorsThrough a b :=
    fun _ _ e => congrArg (Prod.map Prod.fst id) e
  have k (i) : ρ.given (x i ∘ y) a - ρ.given (x i ∘ y) b ≤ ρ.given y a - ρ.given y b :=
    ρ.given_gap (fun _ _ e => congrArg (x i) e) d
  have t : price x h.atPosition a ≤
      price x h.atPosition b + (ρ.given y a - ρ.given y b) := by
    rw [price_iff]
    obtain ⟨l,r,m⟩ := (price_iff x h.atPosition b).mp le_rfl
    have e := ρ.given_le y d
    exact ⟨by linarith only [l,k false,e],by linarith only [r,k true,e],
      by linarith only [m,k true,k false]⟩
  rw [dependence_eq]
  refine (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add (sampled x h s) le_rfl

theorem dependence_low (μ : Law E) (x : Bool → E → X) (p : 0 < singleRate μ x)
    (e : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n →
      ∀ {F S : Type} [Fintype F] {ν : Law F} {z : F → Fin n → E}
        (h : ν.Push (μ.iid n) z) (s : F → S),
      Independent ν z s r → ∀ {v : ℝ}, price (words n x) h s ≤ n * v →
        v < singleRate μ x + c * modulus (r / (n : ℝ)) →
          dependence ν z s ≤ n * ε := by
  obtain ⟨L,u,a⟩ := posterior_control (Weighted.continuous_entropy (id : E → E)) (half_pos e)
  obtain ⟨c,o,g⟩ := small_shift μ x p (div_pos e u)
  refine ⟨c,o,fun {n r} b l {F S} _ {ν z} h s k {v} w f => ?_⟩
  have h0 := g b l h s k w f
  have y : 0 < n := by omega
  let _ : NeZero n := ⟨y.ne'⟩
  let ρ := ν.prod (position n)
  let A := index n s
  let B := past z s
  have j := a ρ (now z) A B
  rw [ρ.posterior_entropy,ρ.posterior_entropy,id_comp] at j
  have t := indexed_shift ν z s
  have d := mul_le_mul_of_nonneg_left h0 u.le
  rw [mul_left_comm,mul_div_cancel₀ _ u.ne'] at d
  rw [dependence_eq]
  linarith only [mul_le_mul_of_nonneg_left j (Nat.cast_nonneg n),d,congrArg (L * ·) t]

end Rati.Condensation.TwoReader.Experiment
