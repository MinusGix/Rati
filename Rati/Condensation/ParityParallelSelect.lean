/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelSlice

/-!
# Simultaneous reduction of exceptional labels to two pure announcements
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local

variable {A : Type} {s : Finset A} {x y q r : ℝ} {a b : A → ℝ}

/-- A subset of labels supplies this much probability on one slice. -/
def Portion (s : Finset A) (a : A → ℝ) (q : ℝ) := ∃ u ⊆ s, ∑ i ∈ u, a i = q

theorem Portion.bounds (w : Portion s a q) (h : ∀ i ∈ s, 0 ≤ a i) :
    0 ≤ q ∧ q ≤ ∑ i ∈ s, a i := by
  obtain ⟨u,sub,rfl⟩ := w
  exact ⟨Finset.sum_nonneg fun i hi => h i (sub hi),
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => h i hi)⟩

theorem Portion.insert [DecidableEq A] {i : A} (w : Portion s a q) (out : i ∉ s)
    (hr : r = 0 ∨ r = a i) : Portion (insert i s) a (r+q) := by
  obtain ⟨u,sub,rfl⟩ := w
  rcases hr with rfl|rfl
  · exact ⟨u,sub.trans (Finset.subset_insert _ _),(zero_add _).symm⟩
  exact ⟨insert i u,Finset.insert_subset_insert i sub,
    Finset.sum_insert (fun h => out (sub h))⟩

/-- Start with a large label of masses x,y. Each remaining label
keeps just one slice, and the rest joins the large label. All pure
reports of the same bit are merged. -/
theorem select (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : ∀ i ∈ s, a i ∈ Icc (0 : ℝ) y)
    (hb : ∀ i ∈ s, b i ∈ Icc (0 : ℝ) x) :
    ∃ q r, Portion s a q ∧ Portion s b r ∧
      (∀ n : Noise, entry n.p (x + ∑ i ∈ s, a i - q) (y + ∑ i ∈ s, b i - r) +
          entry n.p q 0 + entry n.p r 0 ≤
        entry n.p x y + ∑ i ∈ s, entry n.p (a i) (b i)) ∧
      ∀ F, IncreasingHomogeneous F →
        F (x + ∑ i ∈ s, a i - q) (y + ∑ i ∈ s, b i - r) ≤
          F x y + ∑ i ∈ s, F (a i) (b i) := by
  classical
  induction s using Finset.induction_on generalizing x y with
  | empty =>
    refine ⟨0,0,⟨∅,le_rfl,by simp⟩,⟨∅,le_rfl,by simp⟩,?_,?_⟩ <;> simp [entry_zero]
  | @insert i s out ih =>
    have ai := ha i (Finset.mem_insert_self _ _)
    have bi := hb i (Finset.mem_insert_self _ _)
    obtain ⟨u,v,cu,cv,cost,rest⟩ := choose_slice hx hy ai.1 bi.1 bi.2 ai.2
    have dx : x ≤ x+a i-u := by rcases cu with rfl|rfl <;> linarith only [ai.1]
    have dy : y ≤ y+b i-v := by rcases cv with rfl|rfl <;> linarith only [bi.1]
    have ra (j : A) (hj : j ∈ s) := ha j (Finset.mem_insert_of_mem hj)
    have rb (j : A) (hj : j ∈ s) := hb j (Finset.mem_insert_of_mem hj)
    obtain ⟨q,r,l,k,small,less⟩ := ih (hx.trans dx) (hy.trans dy)
      (fun j hj => ⟨(ra j hj).1,(ra j hj).2.trans dy⟩)
      (fun j hj => ⟨(rb j hj).1,(rb j hj).2.trans dx⟩)
    refine ⟨u+q,v+r,l.insert out cu,k.insert out cv,?_⟩
    have eq (w z t m h : ℝ) : w + (z+t) - (m+h) = w+z-m+t-h := by ring
    simp only [Finset.sum_insert out,eq]
    constructor
    · intro n
      have pu : 0 ≤ u := by rcases cu with rfl|rfl <;> first | exact le_rfl | exact ai.1
      have pv : 0 ≤ v := by rcases cv with rfl|rfl <;> first | exact le_rfl | exact bi.1
      have cq := pure_merge n.p pu (l.bounds (fun j hj => (ra j hj).1)).1
      have cr := pure_merge n.p pv (k.bounds (fun j hj => (rb j hj).1)).1
      linarith only [cost n,small n,cq,cr]
    intro F m
    linarith only [rest F m,less F m]

end Rati.Condensation.NoisyParity.Masks.Parallel
