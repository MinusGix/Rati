/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PeakStability
import Rati.Condensation.MarginalHistory

/-!
# Peak information across any family of inspected positions

The full message must pay the peak likelihood ratio on a
selected subset. On the other positions it pays the ordinary
information. Subtracting this baseline leaves only conditional
dependence and randomness given the input word.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Local Marginal

variable {E F X S : Type} [Fintype E] [Fintype F] {μ : Law E} {ν : Law F}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {ε v : ℝ}

variable [Nonempty E]

def exposure (μ : Law E) (ν : Law F) (z : F → Fin n → E) (s : F → S) (i : Fin n) :=
  ν.p.expect (fun w => spread μ (post ν z s w i))

theorem selected (a : Independent ν z s r) (h : ν.Push (μ.iid n) z)
    {A : Finset (Fin n)} (l : A.card < r) :
    (∑ i ∈ A, exposure μ ν z s i) ≤ ν.given s z + dependence ν z s := by
  classical
  have g (v) : (∑ i ∈ A, spread μ (post ν z s v i)) + (∑ i, mean μ (post ν z s v i)) ≤
      -log (ν.mass s (s v)) := by
    refine le_trans ?_ (a.surprise l h v)
    have k : (∑ i ∈ A, spread μ (post ν z s v i)) =
        ∑ i, if i ∈ A then spread μ (post ν z s v i) else 0 := by
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    rw [k,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases d : i ∈ A <;> simp [d,spread]
  have e (i) : ν.p.expect (fun w => mean μ (post ν z s w i)) =
      μ.H id - ν.given (fresh z i) s := mean_average (h.comp (μ.iid_at n i)) s
  have d := ν.p.expect_mono g
  have k : ν.H z = n * μ.H id := (h.H id).trans (μ.iid_H n id)
  have j : ν.p.expect (fun v => ∑ i ∈ A, spread μ (post ν z s v i)) =
      ∑ i ∈ A, exposure μ ν z s i := by
    simp only [exposure,ProbDist.expect,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [ProbDist.expect_add,j,← ν.sum_expect] at d
  simp only [e,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Fintype.card_fin] at d
  change _ + _ ≤ ν.H s at d
  unfold dependence
  linarith only [d,k,ν.given_swap s z]

theorem indexed_peak [NeZero n] (μ : Law E) (ν : Law F) (z : F → Fin n → E) (s : F → S) :
    let ρ := ν.prod (position n)
    let q := index n s
    n * ρ.p.expect (fun v => spread μ (ρ.posterior (now z) q (q v))) =
      ∑ i, exposure μ ν z s i :=
  ν.indexed_average z (fun _ => s) (spread μ)

theorem peak_budget [NeZero n] (a : Independent ν z s r) (h : ν.Push (μ.iid n) z)
    (l : 1 ≤ r) (k : r ≤ n) {δ : ℝ}
    (b : n * δ ≤ ∑ i, exposure μ ν z s i) :
    ((r : ℝ)-1) * δ ≤ ν.given s z + dependence ν z s := by
  obtain ⟨A,_,e⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := Fin n))
    (show r-1 ≤ _ by simp; omega)
  have t := translate_bound (exposure μ ν z s) A fun B d =>
    selected a h (A := B) (by omega)
  have m := (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg A.card)).trans t
  rw [e,Nat.cast_sub l,Nat.cast_one] at m
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos _) : (0:ℝ) < n)
  linarith only [m]

end Rati.Condensation.TwoReader.Experiment
