/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DeterministicPublication
import Rati.Condensation.QueryTests
import Rati.Condensation.DesignPrice
import Rati.Condensation.BudgetMinimum
import Rati.Condensation.GrossAccount

/-!
# Publishing a reference from dependent words

Use a table on a class of words. Only their average marginal
matters for the experiment. The storage comparison separately
accounts for any deficit in the three report entropies.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment

variable {E A D X S : Type} [Fintype E] [Fintype A] [Fintype D] [Fintype S]
    {n : ℕ} [NeZero n] {μ : Law E} {ρ : Law A} {u : A → Sample E n}
    {x : Bool → E → X} {K : Channel E D ℝ} {v t : ℝ}

theorem publication_le {m k N d : ℕ} (l : k ≤ N) (a : m ≤ supportSize k d) (n : ℕ) :
    Law.overhead m (k*d+2) n + announcementCost 2 k d ≤ publicationCost N d n := by
  have b : m ≤ supportSize N d := a.trans (by unfold supportSize; gcongr)
  have w : (k*d+2)^n ≤ (N*d+2)^n := by gcongr
  have r : 0 < log (1 + (↑((k*d+2)^n) : ℝ)) := log_pos (lt_add_of_pos_right _ (by positivity))
  unfold publicationCost Law.overhead Cover.overhead announcementCost
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b)
    (log_nonneg (by simp))) (add_le_add le_rfl (log_le_log r
      (log_le_log (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr w)))))) ?_
  exact log_le_log (by positivity) (by gcongr)

def Deficit (μ : Law E) (ρ : Law A) (u : A → Sample E n) (x : Bool → E → X) (b : ℝ) :=
  (∀ i, n * μ.H (x i) + b ≤ ρ.H (words n x i ∘ u)) ∧
    n * μ.H (reports x) + b ≤ ρ.H (reports (fun i => words n x i ∘ u))

theorem dependent_gross [Nonempty D] (a : ρ.MeanLetters u μ) {v : Option Bool → ℝ}
    (r : v ∈ Budgets μ x K t)
    {N : ℕ} (size : Fintype.card E ≤ N) (emb : A ↪ S) :
    ∃ (f : A → S) (R : Channel (S × Fin n) D ℝ),
      (∀ e, tvDist (K e) (R.comp (ρ.push_id.queried a.position f) e) ≤ t) ∧
      ∀ i, grossCost ρ (fun j => words n x j ∘ u) f i ≤
        n * (v i + accountBase μ x i) + publicationCost N (Fintype.card D) n := by
  classical
  obtain ⟨G,_,ν,p,q,h,j,c,g,k⟩ := small_budgets r
  obtain ⟨s,l,b,m⟩ := a.publish h q (X := fun _ => X) x (K := g.comp (h.observe q)) ⟨g,rfl⟩
  obtain ⟨f,read,eq,H,priv⟩ := recode_read ρ s emb
  have w : (ρ.push_id.queried a.position f).BlackwellDominates
      (ρ.push_id.queried a.position s) := by
    rw [← eq]
    exact ⟨_,a.position.observe_map (fun w => (f w.1,w.2)) (Prod.map read id)⟩
  obtain ⟨R,eq'⟩ := w.trans m
  refine ⟨f,R,by rw [eq']; exact k,fun i => ?_⟩
  rw [Fintype.card_bool,show Fintype.card (Alphabet E D) = _ from
    Fintype.card_fin (Fintype.card E * Fintype.card D + 2),add_assoc] at l
  have common := H.trans_le (l.trans (add_le_add le_rfl (publication_le size j n)))
  have pr (i) : ρ.given (words n x i ∘ u) f ≤ n * ν.given (x i ∘ p) q :=
    (priv _).trans_le (b i)
  have v := mul_le_mul_of_nonneg_left (c i) (Nat.cast_nonneg (α:=ℝ) n)
  rw [grossCost_eq]
  cases i with
  | some j =>
    rw [costs] at v
    simp only [accountBase]
    linarith only [pr j,common,v]
  | none =>
    rw [costs] at v
    simp only [accountBase]
    linarith only [pr false,pr true,common,v]

theorem dependent_budgets [Nonempty D] (a : ρ.MeanLetters u μ) {v : Option Bool → ℝ}
    (r : v ∈ Budgets μ x K t)
    {N : ℕ} (size : Fintype.card E ≤ N) (emb : A ↪ S) :
    ∃ (f : A → S) (R : Channel (S × Fin n) D ℝ),
      (∀ e, tvDist (K e) (R.comp (ρ.push_id.queried a.position f) e) ≤ t) ∧
      ∀ b, Deficit μ ρ u x b → ∀ i,
        account (sharedCosts ρ (fun j => words n x j ∘ u) f) i ≤
          n * v i + publicationCost N (Fintype.card D) n - b := by
  obtain ⟨f,R,l,k⟩ := dependent_gross a r size emb
  refine ⟨f,R,l,fun z h i => ?_⟩
  have e := k i
  have b : n * accountBase μ x i + z ≤
      accountBase ρ (fun j => words n x j ∘ u) i := by
    cases i with
    | some j => exact h.1 j
    | none => exact h.2
  unfold grossCost at e
  linarith only [b,e]

theorem dependent_design [Nonempty D] (a : ρ.MeanLetters u μ) (r : Region μ x K v t)
    {N : ℕ} (size : Fintype.card E ≤ N) (emb : A ↪ S) :
    ∃ (f : A → S) (R : Channel (S × Fin n) D ℝ),
      (∀ e, tvDist (K e) (R.comp (ρ.push_id.queried a.position f) e) ≤ t) ∧
      ∀ b, Deficit μ ρ u x b → objective ρ (fun i => words n x i ∘ u) f ≤
        n * v + publicationCost N (Fintype.card D) n - b := by
  obtain ⟨f,R,k,b⟩ := dependent_budgets a (budgets_uniform.mpr r) size emb
  exact ⟨f,R,k,fun z h => account_le.mp (b z h)⟩

end Rati.Condensation.TwoReader.Histogram
