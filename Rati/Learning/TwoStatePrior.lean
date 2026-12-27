/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateChords
import Rati.Learning.PriorFamily

/-!
# The best error at a specified prior is the upper concave envelope

Include the two point masses and the breakpoints of the reference.
Any weight vector is a sum of scaled priors from two of these points.
The largest combined gain over all such decompositions is sharp.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Rati.Math

variable {Y Z : Type*} [Fintype Y] [Fintype Z] (K : Channel Bool Y ℝ)
    (L : Channel Bool Z ℝ) {w : Bool → ℝ} {ε : ℝ}

def knot : Y ⊕ Bool → ℝ := Sum.elim (cut K) (fun i => if i then 1 else 0)

def height (i : Y ⊕ Bool) := gap K L (knot K i)

theorem knot_mem (i : Y ⊕ Bool) : knot K i ∈ Icc 0 1 := by
  rcases i with y|(_|_)
  · exact cut_mem K y
  all_goals simp [knot]

@[simp] theorem height_left : height K L (.inr false) = 0 := by simp [height,gap,knot,curve_zero]
@[simp] theorem height_right : height K L (.inr true) = 0 := by simp [height,gap,knot,curve_one]

/-- A pair of weighted guessing games uses exactly the two
prescribed state weights. The weights need not sum to one. -/
def Chords (w : Bool → ℝ) (ε : ℝ) : Prop :=
  ∀ i j, knot K i ≤ knot K j → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    a * knot K i + b * knot K j = w false →
    a * (1 - knot K i) + b * (1 - knot K j) = w true →
      a * height K L i + b * height K L j ≤ ε

theorem chords_of_mean (G : Channel Y Z ℝ) (h : K.meanError L G w ≤ ε) :
    Chords K L w ε := by
  let d x := tvDist (L x) (G.comp K x)
  have g : K.SimulatesRows L d := ⟨G,fun _ => le_rfl⟩
  intro i j _ a b p q u v
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (gap_le_of_rows g (knot_mem K i)) p) (mul_le_mul_of_nonneg_left
      (gap_le_of_rows g (knot_mem K j)) q)).trans ?_
  refine le_trans (le_of_eq ?_) h
  change _ = ∑ x, w x * d x
  rw [Fintype.sum_bool,← u,← v]
  ring

theorem Chords.above (h : Chords K L w ε) (p : 0 < w false + w true) :
    Above (knot K) (height K L) (w false / (w false + w true)) (ε / (w false + w true)) := by
  intro i j l a b x y z v
  have u := (eq_div_iff p.ne').mp v
  have f : a * (w false + w true) * knot K i + b * (w false + w true) * knot K j =
      w false := by linarith only [u]
  have r : a * (w false + w true) * (1 - knot K i) +
      b * (w false + w true) * (1 - knot K j) = w true := by
    linarith only [u,congrArg (· * (w false + w true)) z]
  apply (le_div_iff₀ p).mpr
  linarith only [h i j l _ _ (mul_nonneg x p.le) (mul_nonneg y p.le) f r]

theorem mean_iff [Nonempty Z] (p : ∀ x, 0 ≤ w x) :
    (∃ G, K.meanError L G w ≤ ε) ↔ Chords K L w ε := by
  refine ⟨fun ⟨G,h⟩ => chords_of_mean K L G h,fun h => ?_⟩
  rcases (add_nonneg (p false) (p true)).eq_or_lt with z|z
  · have a : w false = 0 := by linarith only [p false,p true,z]
    have b : w true = 0 := by linarith only [p false,p true,z]
    refine ⟨⟨fun _ => L false⟩,?_⟩
    simpa [meanError,Fintype.sum_bool,a,b] using
      h (.inr false) (.inr false) le_rfl 0 0 le_rfl le_rfl (by simp [a]) (by simp [b])
  let t := w false + w true
  obtain ⟨m,f⟩ := line_of_above _ _ (Chords.above K L h z)
  let r x := ε / t + m * (x - w false / t)
  let d := fun i : Bool => if i then r 0 else r 1
  have g (i) : 0 ≤ d i := by
    have e := f (.inr (!i))
    cases i <;> simpa [d,r,t,knot,height,gap,curve_zero,curve_one] using e
  have s : K.SimulatesRows L d := by
    apply (rows_iff_cut g).mpr
    intro y
    refine (f (.inl y)).trans_eq ?_
    change r (cut K y) = cut K y * r 1 + (1 - cut K y) * r 0
    unfold r
    ring
  obtain ⟨G,k⟩ := s
  refine ⟨G,(Finset.sum_le_sum (g := fun i => w i * d i) fun i _ =>
    mul_le_mul_of_nonneg_left (k i) (p i)).trans_eq ?_⟩
  rw [Fintype.sum_bool]
  change w true * r 0 + w false * r 1 = _
  unfold r t
  field_simp
  ring

theorem normalized_iff [Nonempty Z] (p : ∀ x, 0 ≤ w x) (v : w false + w true = 1) :
    (∃ G, K.meanError L G w ≤ ε) ↔ Above (knot K) (height K L) (w false) ε := by
  rw [mean_iff K L p]
  constructor
  · intro h
    simpa [v] using Chords.above K L h (by rw [v]; exact zero_lt_one)
  intro h i j l a b x y u r
  exact h i j l a b x y (by linarith only [u,r,v]) u

/-- Chords may be checked one prior at a time, even though a
single simulator must handle the entire convex family. -/
theorem family_iff [Nonempty Z] {W : Set (Bool → ℝ)}
    (c : Convex ℝ W) (p : ∀ w ∈ W, ∀ x, 0 ≤ w x) :
    K.SimulatesOn L W ε ↔ ∀ w ∈ W, Chords K L w ε := by
  refine ⟨fun ⟨G,h⟩ w f => chords_of_mean K L G (h w f),fun t => ?_⟩
  apply (simulatesOn_iff c p).mpr
  rintro u ⟨w,f,g⟩
  obtain ⟨G,h⟩ := (mean_iff K L (p w f)).mpr (t w f)
  obtain ⟨a,b⟩ := deterministic G K u
  exact ⟨a,(score_le_mean K L G g).trans (add_le_add b h)⟩

end Rati.Learning.Channel.TwoState
