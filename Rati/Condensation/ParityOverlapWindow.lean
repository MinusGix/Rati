/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOverlapLoss

/-!
# The adjustable positions of a public word

One statistic counts hidden agreements. Two more control the
upper and lower deviations of the log likelihood before the
choice of count.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Overlap
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order Marginal Counts

open Marked

variable (p : Noise) {F U : Type} [Fintype U] (κ : Law U)
    (v : F → U → Option Bool) {n r : ℕ} {η D c : ℝ}

def localLaw (j : F) (u : U) := base p (v j u)

def letters (j : F) := Marked.joint κ (localLaw p v) j

def pattern (y : Fin n → F) (u : Fin n → U) (i : Fin n) := v (y i) (u i)

def room (j : F) := (letters p κ v j).p.expect (fun t => slot (v j t.1) t.2)

theorem room_eq (j : F) :
    room p κ v j = κ.p.expect (fun u => if v j u = none then 1 - p.p else 0) := by
  unfold room letters Marked.joint
  rw [compound_expect]
  exact κ.p.expect_congr fun u => slot_mean p (v j u)

private def score (i : Bool) (j : F) (t : Letter U State) :=
  if i then center p (v j t.1) t.2 - common p else common p - center p (v j t.1) t.2

def testScore : Option Bool → F → Letter U State → ℝ
  | none, j, t => room p κ v j - slot (v j t.1) t.2
  | some i, j, t => score p v i j t

theorem centered (i : Option Bool) (j : F) :
    (letters p κ v j).p.expect (testScore p κ v i j) = 0 := by
  cases i with
  | none =>
    change (letters p κ v j).p.expect (fun t => room p κ v j - slot (v j t.1) t.2) = _
    rw [ProbDist.expect_sub,ProbDist.expect_const]
    exact sub_self _
  | some i =>
    have h : (letters p κ v j).p.expect (fun t => center p (v j t.1) t.2) = common p := by
      unfold letters Marked.joint
      rw [compound_expect]
      exact (κ.p.expect_congr fun u => center_mean p (v j u)).trans (κ.p.expect_const _)
    change (letters p κ v j).p.expect (fun t => score p v i j t) = 0
    cases i <;> simp [score,ProbDist.expect_sub,ProbDist.expect_const,h]

theorem charge_mean (i : Bool) (j : F) :
    (letters p κ v j).p.expect (fun t => allowance p i (v j t.1) t.2) = p.p := by
  unfold letters Marked.joint
  rw [compound_expect]
  exact (κ.p.expect_congr fun u => allowance_mean p i (v j u)).trans (κ.p.expect_const _)

def Window (y : Fin n → F) (w : Fin n → Letter U State) (D η : ℝ) : Prop :=
  let b := pattern v y (marks w)
  let z := states w
  (∑ i, room p κ v (y i)) - n * D * √(modulus η) ≤ (slots b z).card ∧
    |totalLog p b z + (slots b z).card * Shell.level (Counts.bias p) - n * common p| ≤
      n * D * √(modulus η)

private theorem window_of_tests (y : Fin n → F) (w : Fin n → Letter U State)
    (h : ∀ j, ∑ i, testScore p κ v j (y i) (w i) ≤ n * D * √(modulus η)) :
    Window p κ v y w D η := by
  let b := pattern v y (marks w)
  let z := states w
  have l := h none
  change (∑ i, (room p κ v (y i) - slot (b i) (z i))) ≤ _ at l
  rw [Finset.sum_sub_distrib,slot_count] at l
  have u := h (some true)
  have t := h (some false)
  change (∑ i, (center p (b i) (z i) - common p)) ≤ _ at u
  change (∑ i, (common p - center p (b i) (z i))) ≤ _ at t
  simp only [Finset.sum_sub_distrib,center_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at u t
  exact ⟨by dsimp only [b,z] at l; linarith only [l],abs_le.mpr ⟨by
    dsimp only [b,z] at t
    linarith only [t],u⟩⟩

theorem windows [Finite F] :
    ∃ D : ℝ, 0 < D ∧ ∀ {n r : ℕ} {η : ℝ}, Scale n r η → ∀ y : Fin n → F,
      ∃ a, Normalized (letters p κ v ∘ y) r η a ∧ ∀ w, 0 < a w → Window p κ v y w D η := by
  obtain ⟨D,o,u⟩ := normalized_family (letters p κ v) (testScore p κ v) (centered p κ v)
  refine ⟨D,o,fun s y => ?_⟩
  obtain ⟨a,t,h⟩ := u s y
  exact ⟨a,t,fun w e => window_of_tests p κ v y w (h w e)⟩

end Rati.Condensation.NoisyParity.Words.Overlap
