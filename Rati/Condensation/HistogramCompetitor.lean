/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramFibre

/-!
# Comparing costs inside a histogram

The individual and joint reports have at least their empirical
entropies times the sample length, less the surprise of this
histogram. This pays for conditioning only once in each bill.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

variable {E F D X : Type} [Fintype E] [Fintype F] [Fintype D] {n : ℕ} {m : ℝ}
    {μ : Law E} {κ : Law F} {ρ : Law D} {z : D → Sample E n}
    {p : F → E} {u : D → Sample F n}

theorem empirical_baseline (a : ρ.MeanLetters u κ) (e : word n p ∘ u = z)
    (h : Part (μ.iid n) ρ z m) (v : 0 < m) {Y : Type} [Finite Y] (y : E → Y) :
    n * κ.H (y ∘ p) + log m ≤ ρ.H (word n y ∘ z) := by
  classical
  let _ := Fintype.ofFinite Y
  have l : κ.H (y ∘ p) ≤ κ.p.expect (surprise μ y ∘ p) :=
    (κ.reference_entropy _ (μ.mass y) (μ.mass_nonneg _) (fun _ => μ.mass_pos _ _)
      (μ.mass_sum _).le).1
  refine le_trans ?_ (baseline h v (word n y))
  rw [← e]
  refine add_le_add (le_trans (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)) ?_) le_rfl
  rw [← a]
  exact le_of_eq (ρ.p.expect_congr (fun w => (word_surprise μ n y _).symm))

/-- Extra shared entropy excluding the cost of recording the histogram. -/
def coding (d n : ℕ) : ℝ := Law.overhead (d*(d+2)) (d+2) n + log 3

theorem coding_le {d k t : ℕ} (a : k ≤ d) (b : t ≤ k * (k + 2)) (n : ℕ) :
    Law.overhead t (k+2) n + log (Fintype.card Bool + 1 : ℝ) ≤ coding d n := by
  have e : t ≤ d*(d+2) := b.trans (by gcongr)
  have v : 0 ≤ log (n+1:ℝ) := log_nonneg (by simp)
  have l : (k+2)^n ≤ (d+2)^n := by gcongr
  have g : 0 < log (1 + (↑((k+2)^n) : ℝ)) := log_pos (lt_add_of_pos_right _ (by positivity))
  unfold coding Law.overhead Cover.overhead
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) v)
    (add_le_add le_rfl (log_le_log g (log_le_log (by positivity)
      (add_le_add le_rfl (Nat.cast_le.mpr l)))))) ?_
  norm_num

theorem type_cost [Finite X] (x : Bool → E → X) (a : ρ.MeanLetters u κ)
    (e : word n p ∘ u = z) (size : Fintype.card F ≤ Fintype.card E)
    (h : Part (μ.iid n) ρ z m) (v : 0 < m) (j : Injective z) :
    ∃ s : D → Fin n → Labels E, objective ρ (fun i => words n x i ∘ z) s ≤
      n * singleRate κ (fun i => x i ∘ p) + coding (Fintype.card E) n - log m := by
  classical
  let y := fun i => x i ∘ p
  obtain ⟨G,_,ν,r,q,g,b,o⟩ := small_floor κ y
  obtain ⟨l⟩ := Embedding.nonempty_of_card_le (show Fintype.card E ≤ Fintype.card (Labels E)
    by simp [Labels])
  let code : D ↪ (Fin n → Labels E) :=
    ⟨word n l ∘ z,fun _ _ t => j (funext fun i => l.injective (congrFun t i))⟩
  obtain ⟨s,shared,privateCost⟩ := a.deterministic g q y code
  have c : ρ.H s ≤ n * (κ.H id - ν.given r q) + coding (Fintype.card E) n := by
    rw [show Fintype.card (Labels F) = _ from Fintype.card_fin (Fintype.card F + 2),
      add_assoc] at shared
    exact shared.trans (add_le_add le_rfl (coding_le size b n))
  let w := fun i => words n x i ∘ z
  have pr (i) : ρ.given (w i) s ≤ n * ν.given (y i ∘ r) q := by
    unfold w
    rw [← e]
    exact privateCost i
  have side (i) : n * κ.H (y i) + log m ≤ ρ.H (w i) := empirical_baseline a e h v (x i)
  have joint : n * κ.H (reports y) + log m ≤ ρ.H (reports w) :=
    (empirical_baseline a e h v (reports x)).trans_eq
      (ρ.H_congr fun i j => word_pair_iff n (x false) (x true) (z i) (z j))
  obtain ⟨f,t,both⟩ := (Experiment.price_iff y g q).mp o.le
  have mul {a b : ℝ} (l : a ≤ b) := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) n)
  refine ⟨s,(price_iff _ w _).mpr ?_⟩
  exact ⟨by linarith only [pr false,c,side false,mul f],
    by linarith only [pr true,c,side true,mul t],
    by linarith only [pr false,pr true,c,joint,mul both]⟩

end Rati.Condensation.TwoReader.Histogram
