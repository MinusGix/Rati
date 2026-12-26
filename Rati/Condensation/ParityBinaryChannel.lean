/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagPacking
import Rati.Condensation.ParityFlagDual

/-!
# Conditional label laws on a noisy parity table
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

/-- Distribution of the shared record conditional on each pair of reports.
The label z singles out silence. No determinism is required. -/
structure Channel (n : Noise) (I J S : Type) [Fintype I] [Fintype J] [Fintype S] where
  x : Axis I
  y : Axis J
  z : S
  law : I × J → ProbDist S ℝ

variable {S : Type} [Fintype S]

def entropy (a : ProbDist S ℝ) := ∑ s, negMulLog (a s)

theorem unit (a : ProbDist S ℝ) (s : S) : a s ∈ Icc (0 : ℝ) 1 :=
  ⟨a.nonneg s,(Finset.single_le_sum (f := fun i => a i) (fun i _ => a.nonneg i)
    (Finset.mem_univ s)).trans_eq a.sum_eq_one⟩

theorem pair_le (a : ProbDist S ℝ) {s t : S} (ne : s ≠ t) : a s + a t ≤ 1 := by
  classical
  have b := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {s,t})
    (f := fun j => a j) (fun i _ _ => a.nonneg i)
  simpa [ne,a.sum_eq_one] using b

theorem average_sum {A : Type} [Fintype A] (p : ProbDist A ℝ) (k : A → ProbDist S ℝ) :
    ∑ s, p.expect (fun i => k i s) = 1 := by
  rw [show (∑ s, p.expect (fun i => k i s)) =
      ∑ i, p i * ∑ s, k i s by simp only [ProbDist.expect,Finset.mul_sum]; rw [Finset.sum_comm]]
  simp [ProbDist.sum_eq_one]

def average {A : Type} [Fintype A] (p : ProbDist A ℝ) (k : A → ProbDist S ℝ) : ProbDist S ℝ where
  prob s := p.expect fun i => k i s
  nonneg s := mean_nonneg _ fun i => (k i).nonneg s
  sum_eq_one := average_sum p k

namespace Channel

variable {n : Noise} {I J : Type} [Fintype I] [Fintype J]
    (T : Channel n I J S)

def swap : Channel n J I S := ⟨T.y,T.x,T.z,T.law ∘ Prod.swap⟩

/-- Use the parity table's marginal and conditional laws. -/
def grid : RareEvent n I J := ⟨T.x,T.y,fun _ => 0,fun _ => Or.inl rfl⟩

abbrev P := T.grid.P

def d (w : I × J) := 1 - T.law w T.z

def line (i : I) := average (T.grid.cond i) (fun j => T.law (i,j))

def total := average T.P T.law

def mass := 1 - T.total T.z

def freq (i : I) := 1 - T.line i T.z

def cost := T.x.marginal.p.expect (fun i => entropy (T.line i))

def joint := information n + T.cost + T.swap.cost - entropy T.total

theorem swap_total : T.swap.total = T.total := by
  ext s
  exact T.grid.mean_swap (fun w => T.law w.swap s)

theorem swap_mass : T.swap.mass = T.mass := by rw [mass,swap_total]; rfl

theorem swap_joint : T.swap.joint = T.joint := by
  rw [joint,joint,swap_total,show T.swap.swap = T from rfl]
  ring

theorem d_mem (w : I × J) : T.d w ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (unit _ _).2,sub_le_self _ ((T.law w).nonneg _)⟩

theorem freq_mem (i : I) : T.freq i ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (unit _ _).2,sub_le_self _ ((T.line i).nonneg _)⟩

theorem mean_d : T.P.expect T.d = T.mass := by
  unfold d
  simp only [ProbDist.expect_sub,ProbDist.expect_const]
  rfl

theorem cond_d (i : I) : (T.grid.cond i).expect (fun j => T.d (i,j)) = T.freq i := by
  simp only [d,ProbDist.expect_sub,ProbDist.expect_const]
  rfl

theorem mean_freq : T.x.marginal.p.expect T.freq = T.mass := by
  rw [← T.mean_d,T.grid.mean_row]
  simp only [cond_d]
  rfl

theorem line_eq (i : I) (s : S) : T.x.marginal.p i * T.line i s =
    ∑ j, T.P (i,j) * T.law (i,j) s := by
  change T.x.marginal.p i * (∑ j, T.grid.cond i j * T.law (i,j) s) = _
  simp only [Finset.mul_sum,RareEvent.cond_eq,RareEvent.P_eq,mul_assoc]
  rfl

theorem at_cell (i : I) (j : J) (s : S) : T.grid.cond i j * T.law (i,j) s ≤ T.line i s :=
  Finset.single_le_sum (f := fun k => T.grid.cond i k * T.law (i,k) s)
    (fun k _ => mul_nonneg ((T.grid.cond i).nonneg _) ((T.law (i,k)).nonneg _))
    (Finset.mem_univ j)

theorem mean_label (s : S) : T.x.marginal.p.expect (fun i => T.line i s) = T.total s :=
  (T.grid.mean_row (fun w => T.law w s)).symm

theorem one_cell (i : I) (j : J) (a : S) :
    T.line i a + T.grid.cond i j * (1 - T.law (i,j) a) ≤ 1 := by
  let f (k : J) := 1 - T.law (i,k) a
  have h : T.grid.cond i j * f j ≤ (T.grid.cond i).expect f :=
    Finset.single_le_sum (f := fun k => T.grid.cond i k * f k) (fun k _ =>
      mul_nonneg ((T.grid.cond i).nonneg k) (sub_nonneg.mpr (unit _ _).2)) (Finset.mem_univ j)
  simp only [f,ProbDist.expect_sub,ProbDist.expect_const] at h
  change _ ≤ 1 - T.line i a at h
  linarith only [h]

theorem pair_cell (i : I) (j : J) {a b : S} (ne : a ≠ b) :
    T.line i a + T.line i b + T.grid.cond i j * (1 - T.law (i,j) a - T.law (i,j) b) ≤ 1 := by
  let f (k : J) := 1 - T.law (i,k) a - T.law (i,k) b
  have h : T.grid.cond i j * f j ≤ (T.grid.cond i).expect f :=
    Finset.single_le_sum (f := fun k => T.grid.cond i k * f k) (fun k _ =>
      mul_nonneg ((T.grid.cond i).nonneg k) (by unfold f; linarith only [pair_le (T.law (i,k)) ne]))
      (Finset.mem_univ j)
  simp only [f,ProbDist.expect_sub,ProbDist.expect_const] at h
  change _ ≤ 1 - T.line i a - T.line i b at h
  linarith only [h]

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
