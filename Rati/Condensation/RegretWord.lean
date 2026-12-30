/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.RegretCenter

/-!
# A converse for weights chosen after seeing the archive design

Even an encoder designed for the actual law and allowed
private records and randomization must pay the full ordinary
condensation rate of the augmented reports in worst regret.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment

variable {E F G X D : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype D]
    {x : Bool → E → X} {K : Channel E D ℝ} {P : ProbDist E ℝ}
    {ν : Law F} {ρ : Law G} {p : F → E} {u : G → F} {d : G → D}
    {r : Option Bool → ℝ} {t v : ℝ}

open Rati.Math

def totalRegret (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ) (P : ProbDist E ℝ)
    (n : ℕ) (r : Option Bool → ℝ) :=
  finMax (fun i => r i - n * floorPrice x K t P i)

theorem totalRegret_le {n : ℕ} :
    totalRegret x K t P n r ≤ v ↔ ∀ i, r i ≤ n * floorPrice x K t P i + v := by
  simp only [totalRegret,finMax_le_iff,sub_le_iff_le_add']

variable [Nonempty D]

theorem totalRegret_weights (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (P : ProbDist E ℝ) (n : ℕ) (r : Option Bool → ℝ) :
    IsGreatest (range fun w : ProbDist (Option Bool) ℝ =>
      w.expect r - n * weightedRate x K t w P) (totalRegret x K t P n r) := by
  constructor
  · obtain ⟨i,b⟩ := finMax_exists (fun i => r i - n * floorPrice x K t P i)
    exact ⟨dirac i,by simp only [expect_dirac]; exact b.symm⟩
  rintro _ ⟨w,rfl⟩
  obtain ⟨s,b,e⟩ := (least_rate x K a w P).1
  dsimp only
  rw [← e,← expect_const_mul,← expect_sub]
  refine (w.expect_le_finMax _).trans (finMax_mono fun i => ?_)
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (floor_le_budget a b i) (Nat.cast_nonneg n))

variable {n : ℕ} [NeZero n]

theorem regret_lower (b : (fun i => r i / n) ∈ profiles x K 0 P) :
    n * regretPrice x K P ≤ totalRegret x K 0 P n r := by
  obtain ⟨i,l⟩ := regret_witness b
  have u := (le_div_iff₀' (Nat.cast_pos.mpr (NeZero.pos n))).mp l
  refine le_trans ?_ (le_finMax _ i)
  simp only [regretProfile,Pi.add_apply,mul_add] at u
  exact le_sub_iff_add_le'.mpr u

theorem word_profile {z : G → Sample F n} {B : Finset Bool → Type}
    [Fintype (B Finset.univ)] (h : ρ.Push (ν.iid n) z)
    (s : (A : Finset Bool) → G → B A) (a : 0 ≤ t)
    (b : Decodes (fun i => words n (fun i => x i ∘ p) i ∘ z) s)
    (l : Protects (h.withIndex (s Finset.univ)) (onStates K p) t)
    (e : ν.mass p = P.prob) :
    let y := fun i => words n (fun j => x j ∘ p) i ∘ z
    (fun i => account (excesses ρ y s) i / n) ∈ profiles x K t P := by
  intro y
  have : Nonempty F := ν.nonempty
  have m : (h.withIndex (s Finset.univ)).Simulates (onStates K p) t :=
    (Channel.bayes_iff a).mpr fun prior v g => sub_le_iff_le_add'.mp (l prior v g)
  rw [profiles_mass x K t ν p e]
  refine budgets_mono (budgets_iff.mpr
    ⟨_,_,_,word_allocation (fun i => x i ∘ p) h (s Finset.univ),m⟩) ?_
  intro i
  exact div_le_div_of_nonneg_right (account_mono (sharedCosts_le ρ b) i) (Nat.cast_nonneg n)

theorem regret_converse {z : G → Sample F n} {B : Finset Bool → Type}
    [Fintype (B Finset.univ)] (h : ρ.Push (ν.iid n) z)
    (s : (A : Finset Bool) → G → B A)
    (b : Decodes (fun i => words n (fun j => x j ∘ p) i ∘ z) s)
    (l : Protects (h.withIndex (s Finset.univ)) (onStates K p) 0)
    (e : ν.mass p = P.prob) :
    let y := fun i => words n (fun j => x j ∘ p) i ∘ z
    n * regretPrice x K P ≤ totalRegret x K 0 P n (account (excesses ρ y s)) :=
  regret_lower (word_profile h s le_rfl b l e)

end Rati.Condensation.TwoReader.Histogram
