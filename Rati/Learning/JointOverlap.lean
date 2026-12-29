/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.LabelRecovery

/-!
# Common mass of a finite family of observation laws

The two-state quantity is one minus total variation. For several
states it measures how much mass they all have in common, even if
their pairwise overlaps are large.
-/

noncomputable section
namespace Rati.Learning.Channel.JointOverlap
open Set Filter Rati.Math
open scoped Topology

variable {Θ Y : Type} [Fintype Y] (K : Channel Θ Y ℝ) {S T : Finset Θ}

def floorMass (S : Finset Θ) (y : Y) :=
  if h : S.Nonempty then S.inf' h (fun i => K i y) else 0

def mass (S : Finset Θ) := ∑ y, floorMass K S y

theorem at_min {y : Y} (h : S.Nonempty) : ∃ i ∈ S, floorMass K S y = K i y := by
  rw [floorMass, dite_eq_left h]
  exact Finset.exists_mem_eq_inf' h _

theorem floor_nonneg (S : Finset Θ) (y : Y) : 0 ≤ floorMass K S y := by
  rw [floorMass]
  split
  next h => exact (Finset.le_inf'_iff h _).mpr fun i _ => (K i).nonneg y
  exact le_rfl

theorem floor_le {i : Θ} (h : i ∈ S) (y : Y) : floorMass K S y ≤ K i y := by
  rw [floorMass, dite_eq_left (show S.Nonempty from ⟨i, h⟩)]
  exact Finset.inf'_le _ h

theorem mass_nonneg (S : Finset Θ) : 0 ≤ mass K S :=
  Finset.sum_nonneg fun y _ => floor_nonneg K S y

theorem mass_anti (h : S.Nonempty) (k : S ⊆ T) : mass K T ≤ mass K S := by
  refine Finset.sum_le_sum fun y _ => ?_
  obtain ⟨i, l, e⟩ := at_min K (y := y) h
  exact (floor_le K (k l) y).trans_eq e.symm

theorem positive (h : S.Nonempty) : 0 < mass K S ↔ ∃ y, ∀ i ∈ S, 0 < K i y := by
  constructor
  · intro l
    obtain ⟨y, _, a⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun y _ => floor_nonneg K S y)).mp l
    exact ⟨y, fun _ k => a.trans_le (floor_le K k _)⟩
  rintro ⟨y, a⟩
  obtain ⟨i, k, e⟩ := at_min K (y := y) h
  exact Finset.sum_pos' (fun z _ => floor_nonneg K S z)
    ⟨y, Finset.mem_univ y, e.symm ▸ a i k⟩

@[simp] theorem singleton (i : Θ) : mass K {i} = 1 := by
  simp [mass, floorMass, ProbDist.sum_eq_one]

theorem pair [DecidableEq Θ] (i j : Θ) :
    mass K {i, j} = 1 - tvDist (K i) (K j) := by
  rw [← sum_min_eq_one_sub_tvDist]
  apply Finset.sum_congr rfl
  intro y _
  simp [floorMass, Finset.inf'_insert]

variable {Z : ℕ → Type} [∀ n, Fintype (Z n)] (F : ∀ n, Channel Θ (Z n) ℝ)

/-- A nonempty group whose common mass does not disappear. -/
def Persists (S : Finset Θ) := ¬ Tendsto (fun n => mass (F n) S) atTop (𝓝 0)

theorem persists_singleton (i : Θ) : Persists F {i} := by
  intro h
  simp only [singleton] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

variable {F} in
theorem Persists.nonempty (h : Persists F S) : S.Nonempty := by
  by_contra e
  apply h
  simp [mass, floorMass, e]

variable {F} in
theorem Persists.subset (h : Persists F T) (a : S.Nonempty) (b : S ⊆ T) : Persists F S :=
  fun k => h (squeeze_zero (fun n => mass_nonneg (F n) T)
    (fun n => mass_anti (F n) a b) k)

theorem persists_pair [DecidableEq Θ] (i j : Θ) :
    Persists F {i, j} ↔
      ¬ Tendsto (fun n => tvDist (F n i) (F n j)) atTop (𝓝 1) := by
  apply not_congr
  simp only [pair]
  constructor
  · intro a
    simpa only [sub_sub_cancel, sub_zero] using a.const_sub 1
  intro a
  simpa only [sub_self] using a.const_sub 1

end Rati.Learning.Channel.JointOverlap
