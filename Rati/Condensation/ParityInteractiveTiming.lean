/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveAccount

/-!
# Charging for the exact conditional distribution of an exit time
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {I J S : Type} [Fintype I] [Fintype J] {x : Axis I} {y : Axis J}
  {s : I × J → S} {u a : I → Bool} {v b : J → Bool} {α β : ℝ}

/-- Entropy of an early exit, a later exit, or no exit. The second
argument includes the first. -/
def timeH (p q : ℝ) := negMulLog p + negMulLog (q-p) + negMulLog (1-q)

theorem stage_entropy (n : Noise) (y : Axis J) (i : Bool) (h : v ≤ b) :
    (conditional n y i).H (stage v b) = timeH (Local.chance n y v i) (Local.chance n y b i) := by
  let μ := conditional n y i
  have e : μ.mass (stage v b) (some true) = Local.chance n y v i := by
    rw [← mass_true]
    apply Finset.sum_congr rfl
    intro j _
    have k := h j
    cases t : v j
    · cases u : b j <;> simp [stage,t,u]
    have u := Bool.eq_true_of_true_le (show true ≤ b j by rwa [t] at k)
    simp [stage,t,u,μ]
  have l : μ.mass (stage v b) none = 1 - Local.chance n y b i := by
    rw [← mass_true,eq_sub_iff_add_eq,Law.mass,Law.mass,← Finset.sum_add_distrib,← μ.p.sum_eq_one]
    apply Finset.sum_congr rfl
    intro j _
    cases u : b j <;> simp [stage,u,μ]
  have g : (∑ z, μ.mass (stage v b) z) = 1 := by
    simpa [μ.p.sum_eq_one] using μ.group_on (stage v b) Finset.univ
      (fun _ => Finset.mem_univ _) (fun _ => 1)
  simp only [Fintype.sum_option,Fintype.sum_bool,e,l] at g
  have k : μ.mass (stage v b) (some false) = Local.chance n y b i - Local.chance n y v i := by
    linarith only [g]
  change μ.H _ = _
  rw [Law.H_sum,Fintype.sum_option,Fintype.sum_bool,e,l,k,timeH,add_comm]

/-- Keep the exact price of distinguishing the two times on
surviving rows. This version only needs the lower bounds on one
row and a pair of opposite rows. -/
theorem timing [Finite S] (n : Noise) (x : Axis I) (y : Axis J)
    (h : u ≤ a) (g : v ≤ b) (ha : width x a ≤ 1) (l : Reads s u v) (r : Reads s a b)
    (both : α ≤ timeH (Local.chance n y v false) (Local.chance n y b false) +
      timeH (Local.chance n y v true) (Local.chance n y b true))
    (one : ∀ i, β ≤ timeH (Local.chance n y v i) (Local.chance n y b i)) :
    (1-width x a)*α + width x a*β ≤ 2 * Axis.cost n x y s := by
  let k := fun i => timeH (Local.chance n y v i) (Local.chance n y b i)
  have e := account n x y (s := s) (u := a) (a := a) le_rfl ha k (fun _ => 0)
    (fun i z => (stage_entropy n y _ g).symm.trans_le (Law.H_mono _ (l.stage r h i z)))
    (fun i _ => Law.H_nonneg _ _) both one (γ := 0) (fun i => by simpa using one (!i))
  linarith only [e,cost_fst n x y s]

end Rati.Condensation.NoisyParity.Masks.Interactive
