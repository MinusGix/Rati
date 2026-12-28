/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.OrderApproximation
import Rati.Condensation.ExactCutoff

/-!
# Every strict decrease yields densely many exact cutoffs

At a given order prescribe a whole residue class modulo the next
stage and open intervals at all visible embeddings. A nonzero
class gives success precisely through that order.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Marginal Marginal.Arithmetic
variable {E : Type} [Fintype E] {σ : Law E} {r : ℕ}

theorem cutoff_interpolation (m : Mixed σ) (a : (eligible σ).Nonempty)
    (x : algebraicField σ) (b : Signed σ r x.val) (d : ¬Signed σ (r+1) x.val)
    (U : Arithmetic.visibleEmbeddings σ (algebraicField σ) → Set ℝ)
    (o : ∀ i, IsOpen (U i)) (n : ∀ i, (U i).Nonempty) (h : ∀ i, U i ⊆ Ioo 0 1) :
    ∃ y : algebraicField σ, y.val ∈ cutoffBits σ (r+1) ∧
      Signed σ (r+1) (y.val-x.val) ∧ ∀ i, i.val y ∈ U i := by
  obtain ⟨y,v,c⟩ := signed_interpolation a (r+1) x U o n
  have s : Signed σ r y.val := by
    have k := (signedRing σ r).add_mem (v.mono (Nat.le_succ r)) b
    rw [sub_add_cancel] at k
    exact k
  have g : y.val ∈ eligible σ := by
    rw [eligible_interior]
    exact ⟨s.mem,y.property,fun i l => h ⟨i,l⟩ (c _)⟩
  refine ⟨y,(cutoffBits_signed_iff m (.inr g.1)).mpr ⟨g,s,fun e => d ?_⟩,v,c⟩
  simpa only [sub_sub_cancel] using e.sub v

/-- Each nonempty layer above the first is dense throughout
the open unit interval. -/
theorem dense_of_strict (m : Mixed σ) (a : (eligible σ).Nonempty)
    (l : 1 ≤ r) (u : signedRing σ (r + 1) < signedRing σ r)
    {V : Set ℝ} (o : IsOpen V) (n : (V ∩ Ioo (0 : ℝ) 1).Nonempty) :
    (V ∩ cutoffBits σ (r+1)).Nonempty := by
  obtain ⟨x,b,d⟩ := Set.exists_of_ssubset u
  have f := algebraicField_mem (Signed.mem b) (Signed.algebraic b l)
  obtain ⟨y,v,_,t⟩ := cutoff_interpolation m a ⟨x,f⟩ (r := r) b d
    (fun _ => V ∩ Ioo (0 : ℝ) 1) (fun _ => o.inter isOpen_Ioo) (fun _ => n)
    (fun _ => inter_subset_right)
  exact ⟨_,(t ⟨_,original_visible σ _⟩).1,v⟩

theorem cutoffBits_nonempty_iff (m : Mixed σ) (l : 1 ≤ r) :
    (cutoffBits σ (r+1)).Nonempty ↔
      (eligible σ).Nonempty ∧ signedRing σ (r + 1) < signedRing σ r := by
  constructor
  · rintro ⟨x,b⟩
    obtain ⟨a,s,t⟩ := (cutoffBits_signed_iff m (.inl l)).mp b
    exact ⟨⟨x,a⟩,lt_of_le_not_ge (signedRing_anti σ (Nat.le_succ r)) fun h => t (h s)⟩
  rintro ⟨a,u⟩
  simpa only [univ_inter] using dense_of_strict m a l u isOpen_univ
    (by simp)

end Rati.Condensation.TwoReader.Experiment
