/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRefinedTable

/-!
# A nine-world experiment attaining the ordered flag optimum
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority

namespace Ternary

/-- An unmarked bit value, or the chosen bit value with the test outcome. -/
abbrev Letter := Option Bool
abbrev Space := Letter × Letter

def bit (c : Bool) (z : Letter) := if z.isSome then c else !c

def fires (z : Letter) := z.getD false

def report (j : Bool) (w : Space) := if j then w.2 else w.1

def bitsOf (c : Bool) (w : Space) := (bit c w.1,bit c w.2)

def win (i : Bool) := announce (fires ∘ report i) (fires ∘ report (!i))

def prob (t : ℝ) : Letter → ℝ
  | none => 1/2
  | some false => (1-t)/2
  | some true => t/2

def axis (c : Bool) (t : ℝ) (h : t ∈ Ioo (0 : ℝ) 1) : Axis Letter :=
  have pos : ∀ j, 0 < prob t j := by
    rintro (_|(_|_)) <;> simp only [prob] <;> linarith [h.1,h.2]
  { marginal := {
      p := {
        prob := prob t
        nonneg := fun j => (pos j).le
        sum_eq_one := by rw [Fintype.sum_option,Fintype.sum_bool]; simp only [prob]; ring }
      pos := pos }
    bit := bit c
    fair := by
      intro j
      cases c <;> cases j <;>
        norm_num [Law.mass,Fintype.sum_option,Fintype.sum_bool,bit,prob] <;> ring }

def rate (n : Noise) (i j : Bool) := if j = i then Risk.first n else Risk.second n

theorem rate_mem (n : Noise) (hi : star.p ≤ n.p) (i j : Bool) :
    rate n i j ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨a,lt,b⟩ := (pinScore_pinned n hi).biases
  unfold rate
  split
  · exact ⟨a,lt.trans b⟩
  exact ⟨a.trans lt,b⟩

def axes (n : Noise) (hi : star.p ≤ n.p) (i c j : Bool) :=
  axis c (rate n i j) (rate_mem n hi i j)

/-- The unique three-by-three table for priority i and marked value c. -/
def source (n : Noise) (hi : star.p ≤ n.p) (i c : Bool) :=
  Axis.table n (axes n hi i c false) (axes n hi i c true)

variable (n : Noise) (hi : star.p ≤ n.p) (i c : Bool)

theorem experiment : Experiment n (source n hi i c) report (bitsOf c) := by
  refine ⟨Cells.bits_push n (axes n hi i c false) (axes n hi i c true),?_,?_⟩
  · intro j w v eq
    cases j <;> exact congrArg (bit c) eq
  rw [info_pair]
  exact (Cells.table_info n (axes n hi i c false) (axes n hi i c true)).le

theorem marginal (j) : (source n hi i c).Push (axes n hi i c j).marginal (report j) := by
  cases j
  · exact Axis.fst n _ _
  exact Axis.snd n _ _

theorem mark (j a : Bool) :
    markRate (source n hi i c) (bitsOf c) j (fires ∘ report j) a =
      if a = c then rate n i j else 0 := by
  have eq : (fun w => (Words.read j (bitsOf c w),(fires ∘ report j) w)) =
      (fun z => (bit c z,fires z)) ∘ report j := by cases j <;> rfl
  rw [markRate,eq,(marginal n hi i c j).mass]
  cases c <;> cases a <;> norm_num [Law.mass,Fintype.sum_option,Fintype.sum_bool,
    axes,axis,bit,fires,prob] <;> ring

theorem tests : Tests n (source n hi i c) report (bitsOf c) i
    (fires ∘ report i) (fires ∘ report (!i)) := by
  refine ⟨fun _ _ h => congrArg fires h,fun _ _ h => congrArg fires h,?_⟩
  simp only [Local.Aligned,mark]
  cases c <;> cases i <;> simp [rate]

theorem optimal : worst (source n hi i c) report (raw report (win i)) = optimum n := by
  rw [raw_worst,(experiment n hi i c).optimal_iff_shared]
  exact Or.inr ⟨hi,i,_,_,tests n hi i c,fun _ _ => Iff.rfl⟩

end Ternary

end Rati.Condensation.NoisyParity.Refined
