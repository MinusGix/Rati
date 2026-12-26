/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityTernary

/-!
# The two tests determine a local projection
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority
variable {E X S : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool} {s : E → S}
  {i c : Bool} {u v : E → Bool}

namespace Ternary

/-- Local projection to the nine-cell source, preserving the original
pair pointwise as well as the law of the three-way reports. -/
structure Projection (n : Noise) (μ : Law E) (x : Bool → E → X)
    (b : E → Bool × Bool) (hi : star.p ≤ n.p) (i c : Bool) (proj : E → Space) : Prop where
  push : μ.Push (source n hi i c) proj
  small : ∀ j, Function.FactorsThrough (report j ∘ proj) (x j)
  bits : ∀ w, bitsOf c (proj w) = b w

variable {hi : star.p ≤ n.p} {proj : E → Space}

theorem Projection.tests (h : Projection n μ x b hi i c proj) :
    Tests n μ x b i (fires ∘ report i ∘ proj) (fires ∘ report (!i) ∘ proj) := by
  have eq (j a) : markRate μ b j (fires ∘ report j ∘ proj) a =
      markRate (source n hi i c) (bitsOf c) j (fires ∘ report j) a := by
    rw [markRate,markRate,← h.push.mass]
    simp only [Function.comp_def,h.bits]
  refine ⟨fun _ _ e => congrArg fires (h.small i e),fun _ _ e => congrArg fires (h.small (!i) e),?_⟩
  simp only [eq]
  exact (Ternary.tests n hi i c).2.2

private theorem encode (e : Experiment n μ x b) (hi : star.p ≤ n.p) (i c j : Bool)
    (u : E → Bool) (small : Function.FactorsThrough u (x j))
    (marked : ∀ a, markRate μ b j u a = if a = c then rate n i j else 0) :
    ∃ z : E → Letter, Function.FactorsThrough z (x j) ∧
      (∀ w, bit c (z w) = Words.read j (b w)) ∧
      μ.Push (axes n hi i c j).marginal z ∧ fires ∘ z = u := by
  let y := Words.read j ∘ b
  let z (w) := if y w = c then some (u w) else none
  have off (w) (ne : y w ≠ c) : u w = false := by
    by_contra! h
    have k : u w = true := Bool.eq_true_of_not_eq_false h
    have a : 0 < markRate μ b j u (y w) := by
      rw [markRate,← k]
      exact mul_pos (by norm_num) (μ.mass_pos _ w)
    rw [marked,ite_eq_right ne] at a
    exact lt_irrefl _ a
  have zero : μ.mass z none = 1/2 := by
    rw [← fair n j (!c),← e.push.mass]
    change μ.mass z none = μ.mass y (!c)
    unfold mass
    apply Finset.sum_congr rfl
    intro w _
    cases c <;> cases hw : y w <;> simp [z,hw]
  have hit : μ.mass z (some true) = rate n i j / 2 := by
    have ht := marked c
    rw [markRate,ite_eq_left rfl] at ht
    have eq : μ.mass z (some true) = μ.mass (fun w => (y w,u w)) (c,true) := by
      unfold mass
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : y w = c <;> simp [z,hw]
    rw [eq]
    unfold y
    simp only [Function.comp_apply]
    linarith only [ht]
  refine ⟨z,?_,?_,?_,?_⟩
  · intro w v eq
    have same : y w = y v := e.reads j eq
    simp [z,same,small eq]
  · intro w
    change bit c (z w) = y w
    cases c <;> cases hw : y w <;> simp [z,hw,bit]
  · have t := μ.mass_sum z
    rw [Fintype.sum_option,Fintype.sum_bool] at t
    intro a
    change μ.mass z a = prob (rate n i j) a
    rcases a with _|(_|_)
    · exact zero
    · simp only [prob]
      linarith only [t,hit,zero]
    exact hit
  funext w
  by_cases hw : y w = c
  · simp [z,hw,fires]
  simp [z,hw,fires,off w hw]

end Ternary

open Ternary

/-- The actual two flag events can always be read on a canonical table.
Every coarse bit and every test outcome is preserved pointwise. -/
theorem Tests.project (h : Tests n μ x b i u v) (e : Experiment n μ x b) (hi : star.p ≤ n.p) :
    ∃ c proj, Projection n μ x b hi i c proj ∧
      fires ∘ report i ∘ proj = u ∧ fires ∘ report (!i) ∘ proj = v := by
  let f (j : Bool) := if j = i then u else v
  have fit : ∃ c : Bool, ∀ j a,
      markRate μ b j (f j) a = if a = c then rate n i j else 0 := by
    rcases h.2.2 with ⟨a,d,l,r⟩|⟨a,d,l,r⟩
    · refine ⟨true,?_⟩
      rintro (_|_) (_|_) <;> cases i <;> simp_all [f,rate]
    refine ⟨false,?_⟩
    rintro (_|_) (_|_) <;> cases i <;> simp_all [f,rate]
  obtain ⟨c,hit⟩ := fit
  have small (j) : Function.FactorsThrough (f j) (x j) := by
    have a := h.1
    have d := h.2.1
    cases j <;> cases i <;> first | exact a | exact d
  choose z loc keep law test using fun j => Ternary.encode e hi i c j (f j) (small j) (hit j)
  have read (j) : report j ∘ reports z = z j := by cases j <;> rfl
  refine ⟨c,reports z,⟨e.table (axes n hi i c) loc keep law,?_,?_⟩,?_,?_⟩
  · intro j
    rw [read]
    exact loc j
  · exact fun w => Prod.ext (keep false w) (keep true w)
  · rw [read,test]
    simp [f]
  rw [read,test]
  simp [f]

end Rati.Condensation.NoisyParity.Refined
