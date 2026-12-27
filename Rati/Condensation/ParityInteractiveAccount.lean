/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveEntries
import Rati.Condensation.ParityInteractivePrefix

/-!
# Charging a public conversation for two nested rectangles
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {I J S T : Type} [Fintype I] [Fintype J]
  {u a : I → Bool} {v b : J → Bool} {s : I × J → S}

/-- On each row still in play, a person knowing that row can read
the local message f from the transcript. -/
def Reads (s : I × J → S) (u : I → Bool) (f : J → T) : Prop :=
  ∀ i, u i = false → Function.FactorsThrough f (fun j => s (i, j))

omit [Fintype I] [Fintype J] in
theorem Reads.stage (l : Reads s u v) (r : Reads s a b) (h : u ≤ a) :
    Reads s a (Interactive.stage v b) := by
  intro i e j k g
  have p : u i = false := Bool.eq_false_of_le_false (by simpa only [e] using h i)
  simp only [Interactive.stage,l i p g,r i e g]

variable (n : Noise) (x : Axis I) (y : Axis J)

/-- An average over three kinds of row. Some saw no messages from the
other sender, some saw the first part, and the rest saw both parts. -/
private theorem average_rows [Finite S] (h : u ≤ a) (k l : Bool → ℝ)
    (base : ∀ i, a i = false → k (x.bit i) ≤ (conditional n y (x.bit i)).H (fun j => s (i, j)))
    (start : ∀ i, u i = false → l (x.bit i) ≤ (conditional n y (x.bit i)).H (fun j => s (i, j))) :
    (1-rate x a false) * k false + (1-rate x a true) * k true +
        (rate x a false - rate x u false)*l false + (rate x a true - rate x u true)*l true ≤
      2 * (tableCosts n x y s).1 := by
  have e :
      (∑ i, if !a i then x.marginal.p i * k (x.bit i) else 0) +
      (∑ i, if a i then x.marginal.p i * l (x.bit i) else 0) -
      (∑ i, if u i then x.marginal.p i * l (x.bit i) else 0) ≤ (tableCosts n x y s).1 := by
    rw [rows,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have p := (x.marginal.pos i).le
    cases q : a i
    · have z := Bool.eq_false_of_le_false (show u i ≤ false by simpa only [q] using h i)
      simpa [z] using mul_le_mul_of_nonneg_left (base i q) p
    cases z : u i
    · simpa using mul_le_mul_of_nonneg_left (start i z) p
    simpa using mul_nonneg p ((conditional n y (x.bit i)).H_nonneg (fun j => s (i, j)))
  rw [average x (fun i => !a i),average x a,average x u,rate_compl,rate_compl] at e
  linarith only [e]

/-- Charge every row not yet excluded, and use opposite-bit pairs
for the remainder. This keeps the sharp price of an aligned mark. -/
theorem account [Finite S] {α β γ : ℝ} (h : u ≤ a) (ha : width x a ≤ 1) (k l : Bool → ℝ)
    (base : ∀ i, a i = false → k (x.bit i) ≤ (conditional n y (x.bit i)).H (fun j => s (i, j)))
    (start : ∀ i, u i = false → l (x.bit i) ≤ (conditional n y (x.bit i)).H (fun j => s (i, j)))
    (both : α ≤ k false + k true) (one : ∀ b, β ≤ k b)
    (plus : ∀ b, β + γ ≤ k (!b) + l b) :
    (1-width x a)*α + width x a*β + (width x a-width x u)*γ ≤
      2 * (tableCosts n x y s).1 := by
  refine le_trans ?_ (average_rows n x y h k l base start)
  have m := mul_le_mul_of_nonneg_left both (sub_nonneg.mpr ha)
  have p (i : Bool) := mul_le_mul_of_nonneg_left (one (!i)) (rate_mem x u i).1
  have t (i : Bool) := mul_le_mul_of_nonneg_left (plus i) (sub_nonneg.mpr (rate_le x h i))
  have e := p true
  have f := p false
  have g := t true
  have d := t false
  simp only [Bool.not_false,Bool.not_true] at e f g d
  simp only [width] at m ⊢
  linarith only [e,f,g,d,m]

theorem layer_le [Finite S] (h : u ≤ a) (g : v ≤ b) (ha : width x a ≤ 1)
    (hb : width y b ≤ 1) (l : Reads s u v) (r : Reads s a b) :
    layer n (width x a) (width y b) (width x u) (width y v) ≤
      2 * (tableCosts n x y s).1 := by
  let k := fun i => (conditional n y i).H (stage v b)
  let m := fun i => (conditional n y i).H v
  have read := l.stage r h
  have late (i) : (conditional n y i).H b ≤ k i := by
    apply Law.H_mono
    intro j t e
    have p := congrArg Option.isSome e
    simpa [stage,apply_ite] using p
  have e := account n x y h ha k m (s := s)
    (fun i z => Law.H_mono _ (read i z)) (fun i z => Law.H_mono _ (l i z))
    (stages n y g hb) (fun i => (single_bit n y hb i).trans (late i))
    (γ := width y v / width y b * peakH n (width y b))
    (fun i => (both_bits n y g hb i).trans (add_le_add (late _) le_rfl))
  unfold layer Priority.left
  unfold side at e
  linarith only [e]

end Rati.Condensation.NoisyParity.Masks.Interactive
