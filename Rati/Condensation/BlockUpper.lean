/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordCover
import Rati.Condensation.TwoReaderMinimum
import Rati.Condensation.TwoReaderTension

/-!
# Finite block upper bound for exact condensation

Use an auxiliary label to specify a rate triple. Its tension pays for
each position, with a single logarithmic overhead for the whole word.
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

variable {E F X S B : Type} [Fintype E] [Fintype F]
    (μ : Law E) (x : Bool → E → X) (s : E → S)

/-- Common rate in the lossless Gray–Wyner description. -/
def commonRate := μ.H (reports x) - μ.given (reports x) s

theorem help_rate (i : Bool) :
    help μ x s i = μ.given (x i) s + commonRate μ x s - μ.H (x i) := by
  unfold help commonRate hiddenEntropy
  linarith only [μ.given_swap s (x i),μ.given_swap s (reports x)]

/-- The mean of the two private gaps, dropping the joint gap. -/
def meanHelp := (help μ x s false + help μ x s true) / 2

theorem meanHelp_le : meanHelp μ x s ≤ tension μ x s := by
  have l : help μ x s false ≤ tension μ x s := (le_max_left _ _).trans (le_max_left _ _)
  have r : help μ x s true ≤ tension μ x s := (le_max_right _ _).trans (le_max_left _ _)
  unfold meanHelp
  linarith only [l,r]

/-- A bound on the three tension coordinates is exactly the same
bound on all three rate gaps. -/
theorem tension_le_iff {t : ℝ} :
    tension μ x s ≤ t ↔
      μ.given (x false) s + commonRate μ x s - μ.H (x false) ≤ t ∧
      μ.given (x true) s + commonRate μ x s - μ.H (x true) ≤ t ∧
      μ.given (x false) s + μ.given (x true) s + commonRate μ x s - μ.H (reports x) ≤ t := by
  have r (i : Bool) := μ.given_swap s (x i)
  have h := μ.given_swap s (reports x)
  unfold tension help residualInfo hiddenEntropy commonRate
  rw [max_le_iff,max_le_iff,and_assoc]
  refine and_congr ?_ (and_congr ?_ ?_) <;> constructor <;> intro l <;>
    linarith only [l,r false,r true,h]

theorem tension_nonneg : 0 ≤ tension μ x s := by
  have h : μ.given s (reports x) ≤ μ.given s (x false) :=
    μ.given_le s (fun _ _ e => congrArg Prod.fst e)
  exact le_trans (sub_nonneg.mpr h) ((le_max_left _ _).trans (le_max_left _ _))

/-- One reader receives its whole word as a single observation. -/
def words (n : ℕ) (x : Bool → E → X) (i : Bool) := word n (x i)

/-- The usual condensation minimum, with the private words decoded
exactly on any finite extension. This is a total, before division by n. -/
def blockValue (n : ℕ) := (μ.iid n).bestExcess (words n x)

theorem reports_words (n : ℕ) :
    (μ.iid n).H (reports (words n x)) = n * μ.H (reports x) :=
  ((μ.iid n).H_congr (fun a b => (word_pair_iff n (x false) (x true) a b).symm)).trans
    (μ.iid_H n (reports x))

/-- On n repetitions of the auxiliary space a single shared message
attains all three bounds at once, preserving every additive loss
of the auxiliary. The private slots are raw words. -/
theorem cover_statistics [Fintype B] (q : E → B) (n : ℕ) :
    ∃ u : (Fin n → E) → Fin n → B, Decodes (words n x) (raw (words n x) u) ∧
      worst (μ.iid n) (words n x) (raw (words n x) u) ≤
        n * tension μ x q + Law.overhead (Fintype.card E) (Fintype.card B) n ∧
      (∀ i, (μ.iid n).given (words n x i) u ≤ n * μ.given (x i) q) ∧
      ∀ loss : X × X → B → ℝ,
        (μ.iid n).p.expect (fun w => ∑ i, loss (word n (reports x) w i) (u w i)) =
          n * μ.p.expect (fun a => loss (reports x a) (q a)) := by
  obtain ⟨u,c,l,r⟩ := μ.word_cover_losses n (reports x) q
  have h (i) : (μ.iid n).given (words n x i) u ≤ n * μ.given (x i) q := by
    apply r (x i)
    cases i
    · exact fun _ _ e => congrArg Prod.fst e
    exact fun _ _ e => congrArg Prod.snd e
  refine ⟨u,raw_decodes _ _,?_,h,l⟩
  rw [raw_worst]
  refine (objective_le_of_rates (μ.iid n) (words n x) u (h false) (h true) c).trans ?_
  rw [reports_words,max_le_iff,max_le_iff]
  simp only [words,iid_H]
  obtain ⟨l,h,t⟩ := (tension_le_iff μ x q).mp (le_refl _)
  unfold commonRate at l h t
  have nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  exact ⟨⟨by linarith only [mul_le_mul_of_nonneg_left l nn],
    by linarith only [mul_le_mul_of_nonneg_left h nn]⟩,
    by linarith only [mul_le_mul_of_nonneg_left t nn]⟩

theorem cover_losses [Fintype B] (q : E → B) (n : ℕ) :
    ∃ u : (Fin n → E) → Fin n → B, Decodes (words n x) (raw (words n x) u) ∧
      worst (μ.iid n) (words n x) (raw (words n x) u) ≤
        n * tension μ x q + Law.overhead (Fintype.card E) (Fintype.card B) n ∧
      ∀ loss : X × X → B → ℝ,
        (μ.iid n).p.expect (fun w => ∑ i, loss (word n (reports x) w i) (u w i)) =
          n * μ.p.expect (fun a => loss (reports x a) (q a)) := by
  obtain ⟨u,d,h,_,l⟩ := cover_statistics μ x q n
  exact ⟨u,d,h,l⟩

theorem cover [Fintype B] (q : E → B) (n : ℕ) :
    ∃ u : (Fin n → E) → Fin n → B, Decodes (words n x) (raw (words n x) u) ∧
      worst (μ.iid n) (words n x) (raw (words n x) u) ≤
        n * tension μ x q + Law.overhead (Fintype.card E) (Fintype.card B) n := by
  obtain ⟨u,d,h,_⟩ := cover_losses μ x q n
  exact ⟨u,d,h⟩

variable {μ} {ν : Law F} {p : F → E}

/-- Any finite auxiliary extending the original source gives an upper
bound on the existing minimax objective. -/
theorem block_upper [Fintype B] (push : ν.Push μ p) (q : F → B) (n : ℕ) :
    blockValue μ x n ≤ n * tension ν (fun i => x i ∘ p) q +
      Law.overhead (Fintype.card F) (Fintype.card B) n := by
  obtain ⟨u,d,e⟩ := cover ν (fun i => x i ∘ p) q n
  exact (best_le (x := words n x) (push.iid n) d).trans e

end Rati.Condensation.TwoReader
