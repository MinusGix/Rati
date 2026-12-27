/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesVotes
import Rati.Condensation.ParityBinaryMargins
import Rati.Condensation.DecisionFrontier

/-!
# Moving error between the two predictions
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

variable {n : Noise} {μ : Law Bool} {i : Binary.Report} {q : ℝ}

theorem weights (n : Noise) (k : q ∈ Icc (0 : ℝ) 1) (m : Mode) :
    0 ≤ weightOf n.p q m false ∧ 0 ≤ weightOf n.p q m true ∧
      weightOf n.p q m false + weightOf n.p q m true ≤ n.p*q/2 := by
  have r : 0 ≤ rareMass n.p q := div_nonneg (mul_nonneg n.pos.le (sq_nonneg _)) zero_le_two
  have b : 0 ≤ heavyMass n.p q :=
    div_nonneg (mul_nonneg (mul_nonneg n.pos.le k.1) (sub_nonneg.mpr k.2)) zero_le_two
  have h : rareMass n.p q + heavyMass n.p q = n.p*q/2 := by unfold rareMass heavyMass; ring
  have c := mul_nonneg n.pos.le k.1
  cases m <;> simp only [weightOf,Bool.false_eq_true,↓reduceIte] <;>
    refine ⟨?_,?_,?_⟩ <;> linarith only [r,b,h,c]

theorem rest_nonneg (n : Noise) (k : q ∈ Icc (0 : ℝ) 1)
    (small : (1 - n.p) * q ≤ 1 - 2 * n.p) (m : Mode) (j : Bool) :
    0 ≤ rest n.p q m j := by
  have p := mul_nonneg n.pos.le k.1
  have c := mul_nonneg (show 0 ≤ 1-2*n.p by linarith only [n.small]) k.1
  have e := mul_le_mul_of_nonneg_right small k.1
  by_cases b : m = .both
  · subst m
    cases j <;> simp [rest,weightOf,shift,agreement,Risk.firstGain] <;>
      linarith only [p,c,e]
  obtain ⟨l,r,t⟩ := weights n k m
  cases j <;> simp only [rest,agreement,b,↓reduceIte,shift,Risk.firstGain,Bool.false_eq_true] <;>
    linarith only [p,c,e,l,r,t]

/-- The four choices are subset sums. Repeated sums give the same
loss pair when either one or both conflict labels are absent. -/
def frontier (p q : ℝ) (m : Mode) :=
  range (fun z => shift (Binary.baseError p q) (move p q m z))

theorem frontier_eq (p q : ℝ) (m : Mode) :
    frontier p q m =
      shift (Binary.baseError p q) ''
        {0,weightOf p q m false,weightOf p q m true,
          weightOf p q m false + weightOf p q m true} := by
  ext f
  constructor
  · rintro ⟨d,rfl⟩
    refine ⟨_,?_,rfl⟩
    cases a : d false <;> cases b : d true <;> simp [move,a,b]
  rintro ⟨x,k,rfl⟩
  simp only [mem_insert_iff,mem_singleton_iff] at k
  rcases k with rfl|rfl|rfl|rfl
  · exact ⟨fun _ => false,by simp [move]⟩
  · exact ⟨(!·),by simp [move]⟩
  · exact ⟨id,by simp [move]⟩
  exact ⟨fun _ => true,rfl⟩

theorem shift_mono {a b : ℝ} (h : a ≤ b) (t : ℝ) (j : Bool) :
    shift a t j ≤ shift b t j := by
  cases j <;> simp [shift,h]

theorem incomparable {a b e : ℝ} (h : shift e a ≤ shift e b) : a = b := by
  have x := h false
  have y := h true
  simp only [shift,Bool.false_eq_true,↓reduceIte,add_le_add_iff_left] at x y
  exact x.antisymm (by linarith only [y])

/-- On a miss, use the mark. On a hit, guess the marked bit
except on the disagreement labels selected by z. -/
def choose (i : Binary.Report) (z : Bool → Bool) : Guess := fun w =>
  if w.1 then
    if w.2.1 && z w.2.2 then !i.1 else i.1
  else if w.2.1 then i.1 else !i.1

theorem chosen (i : Binary.Report) (z : Bool → Bool) : choices i (choose i z) = z := by
  funext b
  cases e : z b <;> simp [choices,choose,e]

variable {m : Mode}

/-- The fourth label of both marks is agreement, never a conflict. -/
def select (m : Mode) (z : Bool → Bool) : Bool → Bool := if m = .both then fun _ => false else z

theorem trade (n : Noise) (μ : Law Bool) (i : Binary.Report) (h : m ≠ .full)
    (z : Bool → Bool) (j : Bool) :
    (law n μ μ).error (parity j) (record i m) (choose i (select m z)) =
      shift (Binary.baseError n.p (μ.p i.2)) (move n.p (μ.p i.2) m z) j := by
  have a : Risk.Marks μ (Binary.event i) i.1 (μ.p i.2) := Binary.event_rate μ i
  have e := vote_identity n μ i h j (choose i (select m z))
  dsimp only at e
  rw [chosen,Risk.rule n a a] at e
  rw [e,← Binary.base_eq _ _ j]
  by_cases k : m = .both
  · simp [k,select,wrong,baseline,choose,Risk.rate,Risk.vote,move,weightOf]
  simp [k,select,agreement,wrong,baseline,choose,Risk.rate,Risk.vote]

theorem mark_frontier (n : Noise) (μ : Law Bool) (i : Binary.Report) (h : m ≠ .full)
    (small : (1 - n.p) * μ.p i.2 ≤ 1 - 2 * n.p) :
    (law n μ μ).DecisionFrontier parity (record i m) (frontier n.p (μ.p i.2) m) := by
  have l := (μ.pos i.2).le
  have u : μ.p i.2 ≤ 1 := by
    linarith only [other_prob μ i.2,μ.pos (!i.2)]
  have a : Risk.Marks μ (Binary.event i) i.1 (μ.p i.2) := Binary.event_rate μ i
  constructor
  · rintro _ ⟨z,rfl⟩
    exact ⟨choose i (select m z),trade n μ i h z⟩
  · intro d
    refine ⟨_,⟨choices i d,rfl⟩,fun j => ?_⟩
    have t := ((Risk.both n a a l l small).errors j).2 ⟨baseline i d,rfl⟩
    rw [Binary.base_eq] at t
    have b (w) : 0 ≤ wrong i d w := by unfold wrong; split <;> norm_num
    have k : 0 ≤ agreement n.p (μ.p i.2) m := by
      unfold agreement
      split
      · exact div_nonneg (mul_nonneg (by linarith only [n.small]) (sq_nonneg _)) zero_le_two
      exact le_rfl
    rw [vote_identity n μ i h j d]
    exact ((shift_mono t _ _).trans
      (le_add_of_nonneg_right (mul_nonneg (rest_nonneg n ⟨l,u⟩ small _ j) (b _)))).trans
        (le_add_of_nonneg_right (mul_nonneg k (b _)))
  rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩ e
  exact congrArg _ (incomparable e)

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
