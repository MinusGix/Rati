/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOverlapLetter

/-!
# Conditioning the hidden forecasts on a count

The density is uniform on one layer of the hidden agreements.
On a disagreement the forecast is still fair.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Overlap
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order Marginal Counts

variable (p : Noise) {n : ℕ}
    {b : Fin n → Option Bool} {z : Fin n → State} {k : ℕ}

def slots (b : Fin n → Option Bool) (z : Fin n → State) :=
  Finset.univ.filter fun i => free (b i) (z i)

def wanted (b : Fin n → Option Bool) (h : Fin n → Bool) (i : Fin n) := guess (b i) (h i)

def density (b : Fin n → Option Bool) (z : Fin n → State) (k : ℕ) (h : Fin n → Bool) :=
  Shell.density (slots b z).card k (Shell.count (slots b z) (favor h z))

theorem slot_count (b : Fin n → Option Bool) (z : Fin n → State) :
    ∑ i, slot (b i) (z i) = ((slots b z).card : ℝ) := by
  simp [slots,slot]

theorem win_count (b : Fin n → Option Bool) (z : Fin n → State) (h : Fin n → Bool) :
    ∑ i, win (b i) (z i) (h i) = (Shell.count (slots b z) (favor h z) : ℝ) := by
  rw [Shell.count_sum]
  simp [win,slots,favor]

theorem density_mean (u : k ≤ (slots b z).card) :
    ((uniform Bool).iid n).p.expect (density b z k) = 1 :=
  ((favor_law z).expect (fun x => Shell.density (slots b z).card k
    (Shell.count (slots b z) x))).trans (Shell.density_mean Counts.fair u)

theorem outside (u : k ≤ (slots b z).card)
    {i : Fin n} (l : i ∉ slots b z) (g : Bool → ℝ) :
    ((uniform Bool).iid n).p.expect (fun h => density b z k h * g (h i)) =
      (uniform Bool).p.expect g := by
  let f := Shell.density (slots b z).card k
  let y := fun x => g ((z i).1 == x)
  have e (h) : y (favor h z i) = g (h i) := by
    unfold y favor
    cases (z i).1 <;> cases h i <;> rfl
  have a := (favor_law z).expect (fun x => f (Shell.count (slots b z) x) * y (x i))
  simp only [e] at a
  refine a.trans ((Shell.outside Counts.fair f l y).trans ?_)
  rw [Shell.density_mean Counts.fair u,one_mul]
  cases v : (z i).1 <;> simp [y,v,ProbDist.expect,Counts.fair,add_comm]

theorem density_bill (u : k ≤ (slots b z).card) (j : Bool) (i : Fin n) :
    ((uniform Bool).iid n).p.expect
      (fun h => density b z k h * bill p j (b i) (z i) (h i)) =
      (uniform Bool).p.expect (bill p j (b i) (z i)) := by
  by_cases h : i ∈ slots b z
  · have l := (Finset.mem_filter.mp h).2.2
    have a : bill p j (b i) (z i) = fun _ => log (2 * Counts.bias p) := by
      funext t; simp [bill,l]
    simp [a,ProbDist.expect_const,ProbDist.expect_mul_const,density_mean u]
  exact outside u h _

def totalLog (b : Fin n → Option Bool) (z : Fin n → State) := ∑ i, visible p (b i) (z i)

theorem center_sum (b : Fin n → Option Bool) (z : Fin n → State) :
    ∑ i, center p (b i) (z i) =
      totalLog p b z + (slots b z).card * Shell.level (Counts.bias p) := by
  unfold center totalLog
  rw [Finset.sum_add_distrib,← Finset.sum_mul,slot_count]

theorem gain_sum (h : Fin n → Bool) :
    ∑ i, gain p (b i) (z i) (h i) =
      totalLog p b z + (slots b z).card * Shell.level (Counts.bias p) +
      (Shell.count (slots b z) (favor h z) - (slots b z).card * Counts.bias p) *
        Shell.slope (Counts.bias p) := by
  unfold gain
  rw [Finset.sum_add_distrib,center_sum,← Finset.sum_mul,Finset.sum_sub_distrib,win_count,
    ← Finset.sum_mul,slot_count]

end Rati.Condensation.NoisyParity.Words.Overlap
