/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveLayer
import Rati.Condensation.ParityDialogueCosts

/-!
# Conditional distributions for an arbitrary public transcript
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {I J S B : Type} [Fintype I] [Fintype J]
  (n : Noise) (x : Axis I) (y : Axis J)

theorem rate_top (b : Bool) : rate y (fun _ => true) b = 1 := by
  simpa [rate,Law.mass] using rate_compl y (fun _ => false) b

private theorem pos (b : Bool) (j : J) :
    0 < y.marginal.p j * (4 * cell n b (y.bit j)) := by
  apply mul_pos (y.marginal.pos j)
  unfold cell
  split <;> linarith only [n.pos,n.small]

/-- The distribution of the opposite report given this bit. -/
def conditional (b : Bool) : Law J where
  p := {
    prob := fun j => y.marginal.p j * (4 * cell n b (y.bit j))
    nonneg := fun j => (pos n y b j).le
    sum_eq_one := by
      simpa [Local.chance,rate_top,mix] using chance_sum n y (fun _ => true) b }
  pos := pos n y b

theorem mass_true (v : J → Bool) (b : Bool) :
    (conditional n y b).mass v true = Local.chance n y v b := by
  rw [← chance_sum]
  exact Finset.sum_congr rfl fun j _ => by cases v j <;> simp [conditional]

theorem mass_label (f : J → B) (z : B) (b : Bool) :
    (conditional n y b).mass f z = Local.chance n y (hit f z) b := by
  rw [← mass_true]
  unfold Law.mass
  exact Finset.sum_congr rfl fun j _ => by by_cases e : f j = z <;> simp [hit,e]

theorem row_eq [Fintype B] (f : J → B) (b : Bool) :
    (conditional n y b).H f = rowPrice n y f b := by
  rw [Law.H_sum]
  simp only [mass_label,rowPrice]

/-- Any transcript can be charged by averaging over rows. -/
theorem rows [Finite S] (s : I × J → S) :
    (tableCosts n x y s).1 =
      ∑ i, x.marginal.p i * (conditional n y (x.bit i)).H (fun j => s (i,j)) := by
  let _ := Fintype.ofFinite S
  simp_rw [row_eq]
  refine Eq.trans ?_ (first_cost n x y id (fun i j => s (i,j)))
  unfold tableCosts Law.given
  dsimp only
  apply congrArg (· - (Axis.table n x y).H Prod.fst)
  apply Law.H_congr
  intro w z
  simp [talk]
  tauto

theorem cost_flip (s : I × J → S) :
    (tableCosts n x y s).2.1 = (tableCosts n y x (s ∘ Prod.swap)).1 := by
  exact ((Axis.swap n y x).given s Prod.snd).symm

theorem tableCosts_swap (s : I × J → S) :
    tableCosts n y x (s ∘ Prod.swap) = ((tableCosts n x y s).2.1,
      (tableCosts n x y s).1,(tableCosts n x y s).2.2) := by
  have l := cost_flip n x y s
  have k := cost_flip n y x (s ∘ Prod.swap)
  change (tableCosts n y x (s ∘ Prod.swap)).2.1 = (tableCosts n x y s).1 at k
  simp only [tableCosts] at l k ⊢
  rw [← l,k,(Axis.swap n y x).H s,add_right_comm _ ((Axis.table n x y).given s Prod.snd)]

theorem cost_fst (s : I × J → S) :
    (tableCosts n x y s).1 ≤ Axis.cost n x y s :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem cost_snd (s : I × J → S) :
    (tableCosts n x y s).2.1 ≤ Axis.cost n x y s :=
  (le_max_right _ _).trans (le_max_left _ _)

variable {u v : J → Bool}

theorem rate_le (h : u ≤ v) (b : Bool) : rate y u b ≤ rate y v b := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold Law.mass
  apply Finset.sum_le_sum
  intro j _
  split
  · case isTrue e =>
      have k : v j = true := Bool.eq_true_of_true_le ((Prod.mk.inj e).2 ▸ h j)
      simp [k,(Prod.mk.inj e).1]
  split
  · exact (y.marginal.pos _).le
  exact le_rfl

theorem width_le (h : u ≤ v) : width y u ≤ width y v :=
  add_le_add (rate_le y h false) (rate_le y h true)

theorem total (u : J → Bool) (b : Bool) :
    rate y u b + rate y u (!b) = width y u := by
  cases b <;> simp [width,add_comm]

theorem free (u : J → Bool) (small : width y u < 2) : ∃ j, u j = false := by
  by_contra! h
  have e : u = fun _ => true := funext fun j => by simpa using h j
  rw [e,width,rate_top,rate_top] at small
  norm_num at small

end Rati.Condensation.NoisyParity.Masks.Interactive
