/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEventSize
import Rati.Condensation.LawMajorization

/-!
# Lower bounds for the mass left after deleting arbitrary atoms

One event per step suffices. It either fits inside the remaining
set, or contains a deleted atom small enough to put back.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.EventGrid
open Real Set Weak Rati.Learning

variable {U : Type} [Fintype U] {μ : Law U}

/-- If every atom outside s is larger than an available amount,
only atoms in s can pay for it. -/
private theorem inside {x : ℝ} (e : HasEvent μ x) (s : Finset U)
    (h : ∀ i ∉ s, x < μ.p i) : x ≤ ∑ i ∈ s, μ.p i := by
  classical
  obtain ⟨u,rfl⟩ := e
  have eq : μ.mass u true = ∑ i ∈ Finset.univ.filter (fun i => u i = true), μ.p i := by
    rw [Law.mass,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases u i <;> simp
  rw [eq] at h ⊢
  have sub : Finset.univ.filter (fun i => u i = true) ⊆ s := by
    intro i hi
    by_contra no
    apply (h i no).not_ge
    exact Finset.single_le_sum (fun j _ => μ.p.nonneg j) hi
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => μ.p.nonneg i)

/-- An entire tail bound follows from a sequence of single event
tests. The required events need not be nested. -/
theorem tail_of_events {R : ℕ → ℝ} (one : R 0 = 1) (nz : ∀ k, 0 ≤ R k)
    (tests : ∀ k, ∃ x, HasEvent μ x ∧ R (k + 1) ≤ x ∧ x + R (k + 1) ≤ R k) :
    μ.TailBound R := by
  classical
  refine ⟨one,nz,antitone_nat_of_succ_le ?_,?_⟩
  · intro k
    obtain ⟨_,a,_,b⟩ := tests k
    exact (le_add_of_nonneg_left (event_bounds a).1).trans b
  intro s k size
  induction k generalizing s with
  | zero =>
    have e : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using size)
    simp [e,μ.p.sum_eq_one,one]
  | succ k ih =>
    obtain ⟨x,e,l,u⟩ := tests k
    rcases em (∀ i ∉ s, x < μ.p i) with high|low
    · exact l.trans (inside e s high)
    push Not at low
    obtain ⟨i,out,hi⟩ := low
    have a := ih (insert i s) (by rw [Finset.card_insert_of_notMem out]; omega)
    rw [Finset.sum_insert out] at a
    linarith only [a,u,hi]

/-- Include the start of a sequence of residual masses or prices. -/
def prepend (a : ℝ) (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | k + 1 => r k

theorem tail_cost {R : ℕ → ℝ} (h : μ.TailBound (prepend 1 R)) (F : ℕ → ℝ)
    (f a : ℝ → ℝ) (anti : AntitoneOn a (Ioi 0))
    (line : ∀ x y, 0 < x → 0 ≤ y → f y + a x * (x - y) ≤ f x)
    (stop : ∀ k, R k = 0 → F k ≤ 0)
    (step : ∀ k, F k ≤ f (R k - R (k + 1)) + F (k + 1)) :
    f (1 - R 0) + F 0 ≤ ∑ i, f (μ.p i) := by
  apply h.cost_le (F := prepend (f (1 - R 0) + F 0) F) f a anti line
  · rintro (_|k)
    · simp [prepend]
    exact stop k
  rintro (_|k)
  · exact le_rfl
  exact step k

theorem tail_entropy {R : ℕ → ℝ} (h : μ.TailBound (prepend 1 R)) (F : ℕ → ℝ)
    (stop : ∀ k, R k = 0 → F k ≤ 0)
    (step : ∀ k, F k ≤ negMulLog (R k - R (k + 1)) + F (k + 1)) :
    negMulLog (1 - R 0) + F 0 ≤ μ.H id := by
  rw [Law.H_id_eq]
  exact tail_cost h F negMulLog (fun t => -log t - 1)
    (fun _ hx _ _ lt => sub_le_sub (neg_le_neg (log_le_log hx lt)) le_rfl)
    Law.TailBound.tangent stop step

end Rati.Condensation.NoisyParity.Masks.EventGrid
