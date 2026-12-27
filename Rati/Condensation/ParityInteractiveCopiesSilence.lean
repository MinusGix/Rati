/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesPlan
import Rati.Condensation.ParityDialogueExperiment
import Rati.Learning.DisclosureOrder

/-!
# Statistics of a marked reply
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Parallel Rati.Learning

variable (μ : Law Bool) (i : Binary.Report) (m : Mode)

theorem two_faces {Z : Type} [DecidableEq Z] (f : Bool → Z) (r : Bool) (z : Z) :
    μ.mass f z = (if f r = z then μ.p r else 0) +
      if f (!r) = z then 1 - μ.p r else 0 := by
  rw [← other_prob]
  cases r <;> simp [Law.mass,add_comm] <;>
    congr 1 <;> split_ifs <;> rfl

theorem complete_mark : (experiment μ (Binary.event i)).Complete := by
  intro f g h a
  have off : f false = g false := by
    simpa [Rati.Learning.ProbDist.expect,Fintype.sum_bool,experiment_apply,two_faces μ _ i.2,
      Binary.event,Prod.ext_iff] using h (!i.1)
  have on : μ.p i.2 * f true = μ.p i.2 * g true := by
    simpa [Rati.Learning.ProbDist.expect,Fintype.sum_bool,experiment_apply,two_faces μ _ i.2,
      Binary.event,Prod.ext_iff,off] using h i.1
  cases a
  · exact off
  exact mul_left_cancel₀ (μ.pos _).ne' on

/-- After a hit, the silence rates on the agreeing and disagreeing
bits determine the information in the answer. -/
def silence (q : ℝ) (i : Binary.Report) (m : Mode) (x : Bool) : ℝ :=
  match m with
  | .full | .stop => 1
  | .both => if x = i.1 then 1 - q else 1
  | .rare => if x = i.1 then 1 else 1 - q
  | .heavy => if x = i.1 then 1 else q
  | .bit | .split => 0

theorem silence_mem (x : Bool) :
    0 ≤ silence (μ.p i.2) i m x ∧ silence (μ.p i.2) i m x ≤ 1 := by
  have b := μ.pos i.2
  have c := μ.p.le_one i.2
  by_cases e : x = i.1 <;> cases m <;> simp [silence,e,b.le,c]

private def decode (i : Binary.Report) (m : Mode) (a : Bool × Bool) : Option Bool :=
  match m with
  | .bit | .split => some (if a.1 then !i.1 else i.1)
  | .both => if a.1 then some i.1 else none
  | _ => if a.1 then some (!i.1) else none

def erased := Channel.disclosure (silence (μ.p i.2) i m) (silence_mem μ i m)

private theorem decoded (x : Bool) (z : Option Bool) :
    μ.mass (fun u => decode i m (probe i m (x, u))) z = erased μ i m x z := by
  rw [two_faces μ _ i.2,erased]
  have h : x = i.1 ∨ x = !i.1 := by cases x <;> cases i.1 <;> simp
  rcases h with rfl|rfl <;> cases m <;> cases z <;>
    simp [decode,probe,differs,Binary.event,Binary.mate,far,other,silence,Prod.ext_iff,eq_comm] <;>
    split <;> simp

theorem probe_erased :
    (experiment μ (probe i m)).BlackwellDominates (erased μ i m) := by
  refine ⟨Channel.ofDet (decode i m),?_⟩
  ext x z
  rw [← decoded]
  simp only [Channel.comp_apply,Channel.ofDet_apply,experiment_apply,Law.mass,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Bool × Bool))]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  simp [eq_comm]

theorem erased_probe :
    (erased μ i m).BlackwellDominates (experiment μ (probe i m)) := by
  rw [erased,Channel.disclosure_dominates_iff]
  refine ⟨ProbDist.dirac (false, false),fun x y => ?_⟩
  by_cases k : y = (false, false)
  · subst y
    rw [ProbDist.dirac_apply,ite_eq_left rfl,mul_one]
    have a : ∀ (i : Binary.Report) (m : Mode) j,
        decode i m (probe i m j) = none → probe i m j = (false, false) := by decide
    have b := decoded μ i m x none
    rw [erased,Channel.disclosure_none] at b
    rw [← b,experiment_apply,Law.mass,Law.mass]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases e : decode i m (probe i m (x, u)) = none
    · rw [ite_eq_left e,ite_eq_left (a _ _ _ e)]
    rw [ite_eq_right e]
    split
    · exact (μ.pos _).le
    exact le_rfl
  rw [ProbDist.dirac_apply,ite_eq_right k,mul_zero]
  exact (experiment μ (probe i m) x).nonneg _

variable {μ i m} {k : Mode}

/-- Randomized decision makers can use a probe in place of another
precisely when its two silence rates are no larger. -/
theorem probe_order :
    (experiment μ (probe i m)).BlackwellDominates (experiment μ (probe i k)) ↔
      silence (μ.p i.2) i m ≤ silence (μ.p i.2) i k := by
  have h : (experiment μ (probe i m)).BlackwellDominates (experiment μ (probe i k)) ↔
      (erased μ i m).BlackwellDominates (erased μ i k) :=
    ⟨fun d => (erased_probe _ _ _).trans (d.trans (probe_erased _ _ _)),
      fun d => (probe_erased _ _ _).trans (d.trans (erased_probe _ _ _))⟩
  rw [h,erased,erased,Channel.disclosure_order]
  refine or_iff_left_iff_imp.mpr fun a x => ?_
  have off := a i.1 (!i.1)
  have p := (μ.pos i.2).ne'
  have q : 1 - μ.p i.2 ≠ 0 := by rw [← other_prob]; exact (μ.pos _).ne'
  have e : silence (μ.p i.2) i m x = 0 := by
    cases m <;> simp [silence,p,q] at off ⊢
  rw [e]
  exact (silence_mem μ i k x).1

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
