/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesTransfers
import Rati.Condensation.RandomizedFrontier

/-!
# Exact costs of deterministic and randomized compromises
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

variable {p q : ℝ} {n : Noise} {m : Mode}

/-- Total separately identifiable disagreement mass. -/
def width (p q : ℝ) (m : Mode) := weightOf p q m false + weightOf p q m true

theorem zero_mem (p q : ℝ) (m : Mode) :
    shift (Binary.baseError p q) 0 ∈ frontier p q m := by
  rw [frontier_eq]
  exact ⟨0,by simp,rfl⟩

theorem width_mem (p q : ℝ) (m : Mode) :
    shift (Binary.baseError p q) (width p q m) ∈ frontier p q m := by
  rw [frontier_eq]
  exact ⟨_,by simp [width],rfl⟩

theorem moves (k : q ∈ Icc (0 : ℝ) 1) (n : Noise) (m : Mode) :
    frontier n.p q m ⊆ shift (Binary.baseError n.p q) '' Icc 0 (width n.p q m) := by
  obtain ⟨a,b,_⟩ := weights n k m
  rw [frontier_eq]
  apply Set.image_mono
  intro x hx
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  unfold width
  rcases hx with rfl|rfl|rfl|rfl <;> simp [a,b,add_nonneg a b]

private theorem affine_shift (e t u a b : ℝ) (h : a + b = 1) :
    shift e (a*t + b*u) = a • shift e t + b • shift e u := by
  have x := congrArg (· * e) h
  funext i
  cases i <;> simp [shift] <;> linarith only [x]

/-- Only the endpoints of the deterministic frontier matter once
the decoder can randomize. -/
theorem frontier_hull (k : q ∈ Icc (0 : ℝ) 1) (n : Noise) (m : Mode) :
    convexHull ℝ (frontier n.p q m) =
      shift (Binary.baseError n.p q) '' Icc 0 (width n.p q m) := by
  apply Set.Subset.antisymm
  · apply convexHull_min (moves k n m)
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb h
    exact ⟨_,(convex_Icc 0 _ hx hy ha hb h),affine_shift _ _ _ _ _ h⟩
  rintro _ ⟨t,⟨a,b⟩,rfl⟩
  have x := subset_convexHull ℝ _ (zero_mem n.p q m)
  have y := subset_convexHull ℝ _ (width_mem n.p q m)
  rcases (a.trans b).eq_or_lt with e|h
  · rw [← a.antisymm (b.trans_eq e.symm)]
    exact x
  let u := t / width n.p q m
  have p : 0 ≤ u := div_nonneg a h.le
  have l : u ≤ 1 := (div_le_one h).mpr b
  have r := sub_add_cancel (1 : ℝ) u
  have s : (1 - u) * 0 + u * width n.p q m = t := by
    rw [mul_zero,zero_add,show u * width n.p q m = t from div_mul_cancel₀ t h.ne']
  have w := convex_convexHull ℝ _ x y (sub_nonneg.mpr l) p r
  rwa [← affine_shift _ _ _ _ _ r,s] at w

theorem random_caps {E S : Type} [Fintype E] [Finite S]
    {ρ : Law E} {x : Bool → E → Bool} {s : E → S}
    (h : ρ.DecisionFrontier x s (frontier n.p q m))
    (k : q ∈ Icc (0 : ℝ) 1) (b : Bool → ℝ) :
    (∃ G, ∀ i, ρ.mixedError (x i) s G ≤ b i) ↔
      ∃ t ∈ Icc 0 (width n.p q m), shift (Binary.baseError n.p q) t ≤ b := by
  rw [h.randomized_iff,frontier_hull k]
  exact ⟨fun ⟨_,⟨t,a,rfl⟩,l⟩ => ⟨t,a,l⟩,fun ⟨t,a,l⟩ => ⟨_,⟨t,a,rfl⟩,l⟩⟩

theorem masses (p q : ℝ) : heavyMass p q + rareMass p q = p * q / 2 := by
  unfold heavyMass rareMass
  ring

theorem width_bit (p q : ℝ) : width p q .bit = p * q / 2 := by simp [width,weightOf]

theorem width_split (p q : ℝ) : width p q .split = p * q / 2 := masses p q

/-- A decoder with no fresh randomness can get every compromise
of the split answer if it chooses its protocol after it sees the task. -/
theorem split_union (p q : ℝ) :
    frontier p q .split = frontier p q .bit ∪ frontier p q .rare ∪ frontier p q .heavy := by
  ext f
  simp [frontier_eq,weightOf,masses]
  tauto

/-- For a fixed protocol the split answer really does add an
intermediate compromise. -/
theorem split_strict (n : Noise) (a : q ∈ Ioo (0 : ℝ) 1) :
    frontier n.p q .bit ⊂ frontier n.p q .split := by
  rw [split_union]
  refine ⟨fun f h => .inl (.inl h),?_⟩
  intro h
  have r : 0 < rareMass n.p q := div_pos (mul_pos n.pos (sq_pos_of_pos a.1)) zero_lt_two
  have t : 0 < heavyMass n.p q :=
    div_pos (mul_pos (mul_pos n.pos a.1) (sub_pos.mpr a.2)) zero_lt_two
  have k : shift (Binary.baseError n.p q) (rareMass n.p q) ∈ frontier n.p q .rare := by
    simpa [width,weightOf] using width_mem n.p q .rare
  obtain ⟨z,b,e⟩ := (frontier_eq n.p q .bit) ▸ h (.inl (.inr k))
  have u := incomparable e.le
  simp only [weightOf,Bool.false_eq_true,↓reduceIte,mem_insert_iff,mem_singleton_iff,add_zero] at b
  rcases b with rfl|rfl|rfl|rfl <;> linarith only [r,t,u,masses n.p q]

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
