/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityVeto
import Rati.Condensation.ParityBracket

/-!
# A strict separation with uniform masks

At noise 0.499, allowing the other mask to veto saves one alphabet
value compared to the best one-sided disclosure. All numerical
comparisons are rational inequalities checked by the kernel.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

namespace Veto

open Rati.Condensation.Bracket
open Rati.Learning

private def p : ℚ := 0.499
private def q : ℚ := 1 / 4238195

/-- A rational certificate for a veto that succeeds where a one-sided
mark of the same probability fails. -/
def Separates (p q : ℚ) : Prop :=
  let i := add (ln 2) (neg (binary p))
  let y := binary ((1 - p) * q)
  let t := Bracket.scale (1 / 2) (add (binary (p * q)) y)
  let b := Bracket.scale (q / 2) y
  let m := (1 - (1 - p) * q) * q / 2
  p ∈ Ioo (0 : ℚ) 1 ∧ 0 ≤ q / 2 ∧ p * q ∈ Ioo (0 : ℚ) 1 ∧
    (1 - p) * q ∈ Ioo (0 : ℚ) 1 ∧ m ∈ Ioo (0 : ℚ) 1 ∧
    (add t (neg b)).hi < i.lo ∧ b.hi < i.lo ∧ t.hi < (binary m).lo ∧ i.hi < t.lo

instance (p q : ℚ) : Decidable (Separates p q) := by unfold Separates; dsimp only; infer_instance

theorem Separates.sound {x y : ℚ} (h : Separates x y) :
    let i := log 2 - binEntropy (x : ℝ)
    let b := charge x y y
    let t := side x y
    t - b < i ∧ b < i ∧ t < binEntropy (Priority.second x y y) ∧ i < t := by
  obtain ⟨hp,hq,hx,hy,hz,ha,hb,hc,hd⟩ := h
  have cost := ((binary_spec hx).add (binary_spec hy)).scale
    (show (0 : ℚ) ≤ 1 / 2 by decide +kernel)
  have penalty := (binary_spec hy).scale hq
  have i := (ln_spec (show (0 : ℚ) < 2 by decide +kernel)).add (binary_spec hp).neg
  have a := (cost.add penalty.neg).lt i ha
  have b := penalty.lt i hb
  have c := cost.lt (binary_spec hz) hc
  have d := i.lt cost hd
  dsimp only
  norm_num [charge,side,Priority.second] at a b c d ⊢
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [c],by linarith only [d]⟩

private theorem separation :
    let i := log 2 - binEntropy (0.499 : ℝ)
    let r := (1 : ℝ) / 4238195
    let b := charge 0.499 r r
    let t := side 0.499 r
    t - b < i ∧ b < i ∧ t < binEntropy (Priority.second 0.499 r r) ∧ i < t := by
  have h := (show Separates p q by decide +kernel).sound
  norm_num [p,q] at h ⊢
  exact h

private theorem next :
    side 0.499 (1 / 4238196) < log 2 - binEntropy (0.499 : ℝ) := by
  have p0 := binary_spec (show p ∈ Ioo (0 : ℚ) 1 by decide +kernel)
  have x := binary_spec (show p * (1 / 4238196) ∈ Ioo (0 : ℚ) 1 by decide +kernel)
  have y := binary_spec (show (1 - p) * (1 / 4238196) ∈ Ioo (0 : ℚ) 1 by decide +kernel)
  have cost := (x.add y).scale (show (0 : ℚ) ≤ 1 / 2 by decide +kernel)
  have i := (ln_spec (show (0 : ℚ) < 2 by decide +kernel)).add p0.neg
  have a := cost.lt i (by decide +kernel)
  norm_num [p,side] at a ⊢
  linarith only [a]

variable {n : Noise} {U V : Type} [Fintype U] [Fintype V] [Nonempty U]

private theorem weak (h : n.p = 0.499) : corr n ≤ 1 / 32 := by
  norm_num [corr,h]

/-- Two independent uniforms, each of size 4,238,195, admit a strict
saving. Mark a single atom on each side and send only the reply. -/
theorem saves_at (h : n.p = 0.499) (size : Fintype.card U = 4238195) :
    CanSave n (uniform U) (uniform U) := by
  let i : U := Classical.arbitrary _
  have m : (uniform U).mass (mark i) true = 1 / 4238195 := by
    rw [mark_mass]
    simp [uniform,size]
  apply saves _ _ (weak h) m m <;> simp only [information,h]
  · exact separation.1
  · exact separation.2.1
  exact separation.2.2.1

/-- A uniformly chosen atom alone needs at least one more value,
even when all subsets are allowed. -/
theorem no_disclosure_below (h : n.p = 0.499) (size : Fintype.card U ≤ 4238195)
    (ν : Law V) (u : U → Bool) : ¬ Improves n (uniform U) ν u := by
  have pos : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have le : 1 / (Fintype.card U : ℝ) ≤ 1 :=
    (div_le_iff₀ pos).mpr (by rw [one_mul]; exact_mod_cast Fintype.card_pos (α := U))
  have a : 1 / (4238195 : ℝ) ≤ 1 / Fintype.card U :=
    one_div_le_one_div_of_le pos (by exact_mod_cast size)
  have mem : information n ∈ Priority.budgets n :=
    ⟨(info_pos n).le,by linarith only [info_regime (weak h)]⟩
  have b := Priority.fill_le_iff n mem zero_lt_one
    (show 1 / (4238195 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  have c := Priority.fill_le_iff n mem zero_lt_one ⟨(one_div_pos.mpr pos).le,le⟩
  rw [Priority.left_zero] at b c
  apply no_disclosure u (weak h)
  exact c.mp ((b.mpr (by rw [information,h]; exact separation.2.2.2.le)).trans a)

theorem one_more (h : n.p = 0.499) (size : Fintype.card U = 4238196)
    (ν : Law V) (i : U) : Improves n (uniform U) ν (mark i) := by
  have m : (uniform U).mass (mark i) true = 1 / 4238196 := by
    rw [mark_mass]
    simp [uniform,size]
  rw [improves_iff,m,Masks.cost,target_of_weak (weak h)]
  have a := side_lt n (q := 1 / 4238196) (by norm_num) (by norm_num)
  refine max_lt (by rw [information,h]; exact next) ?_
  unfold information
  linarith only [a]

end Veto

end Rati.Condensation.NoisyParity.Masks.Weak
