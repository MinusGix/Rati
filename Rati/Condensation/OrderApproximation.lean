/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FiniteBits
import Rati.Condensation.InteriorApproximation

/-!
# Approximation in every additive class at once

One algebraic probability with strict signs permits arbitrary
real targets at the visible embeddings, while fixing the residue
modulo any chosen finite stage.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Set
variable {E : Type} [Fintype E] {σ : Law E} {r : ℕ}

theorem signed_generates (σ : Law E) (l : 1 ≤ r) :
    Generates (signedRing σ r) (algebraicField σ) := by
  have e : signedRing σ r ≤ (algebraicField σ).toSubring :=
    fun _ b => algebraicField_mem (Signed.mem b) (Signed.algebraic b l)
  unfold Generates
  rw [inf_eq_left.mpr e,signed_field σ l]

/-- The translated ring is dense simultaneously at all the
relevant embeddings. The same bit can witness every inequality. -/
theorem signed_interpolation (a : (eligible σ).Nonempty) (r : ℕ)
    (x : algebraicField σ)
    (U : visibleEmbeddings σ (algebraicField σ) → Set ℝ)
    (o : ∀ i, IsOpen (U i)) (n : ∀ i, (U i).Nonempty) :
    ∃ y : algebraicField σ, Signed σ r (y.val-x.val) ∧ ∀ i, i.val y ∈ U i := by
  rw [eligible_interior] at a
  obtain ⟨q,b,h,t⟩ := a
  obtain ⟨M,l,v⟩ := signed_conductor σ r
  let V (i : visibleEmbeddings σ (algebraicField σ)) :=
    (fun z : ℝ => i.val x + M*z) ⁻¹' U i
  have u (i) : IsOpen (V i) :=
    (o i).preimage (continuous_const.add (continuous_const.mul continuous_id))
  have p (i) : (V i).Nonempty := by
    obtain ⟨z,e⟩ := n i
    refine ⟨(z-i.val x)/M,?_⟩
    change i.val x + M*((z-i.val x)/M) ∈ U i
    rwa [mul_div_cancel₀ _ (show (M:ℝ) ≠ 0 by positivity),add_sub_cancel]
  obtain ⟨w,m,c⟩ := (algebraic_generates σ).interpolate
    (q := ⟨q,h⟩) b _ t V u p
  refine ⟨x+M*w,?_,fun i => ?_⟩
  · have d : (x+M*w).val - x.val = M*w.val := by
      change (algebraicField σ).subtype (x+M*w) - (algebraicField σ).subtype x = _
      rw [map_add,map_mul,map_intCast,add_sub_cancel_left]
      rfl
    rw [d]
    exact v _ m (algebraicField_spec w.property).2
  rw [map_add,map_mul,map_intCast]
  exact c i

theorem finiteBits_nonempty (m : Mixed σ) (l : 1 ≤ r) :
    (finiteBits σ r).Nonempty ↔ (eligible σ).Nonempty := by
  refine ⟨fun ⟨_,h⟩ => ⟨_,((finiteBits_iff m l).mp h).1⟩,fun a => ?_⟩
  obtain ⟨y,b,t⟩ := signed_interpolation a r 0 (fun _ => Ioo (0 : ℝ) 1)
    (fun _ => isOpen_Ioo) (fun _ => Set.nonempty_Ioo.mpr zero_lt_one)
  change Signed σ r (y.val-0) at b
  rw [sub_zero] at b
  rw [finiteBits_interior m l]
  exact ⟨y.val,b,y.property,fun i h => t ⟨i,h⟩⟩

theorem finiteBits_ring (m : Mixed σ) (l : 1 ≤ r) (a : (finiteBits σ r).Nonempty) :
    Subring.closure (finiteBits σ r) = signedRing σ r := by
  rw [finiteBits_interior m l] at a ⊢
  rw [interior_ring (visible_finite σ _) a]
  exact inf_eq_left.mpr fun _ b =>
    algebraicField_mem (Signed.mem b) (Signed.algebraic b l)

theorem finiteBits_field (m : Mixed σ) (l : 1 ≤ r) (a : (finiteBits σ r).Nonempty) :
    Subfield.closure (finiteBits σ r) = algebraicField σ := by
  rw [finiteBits_interior m l] at a ⊢
  exact interior_field (signed_generates σ l) (visible_finite σ _) a

theorem finiteBits_visible (m : Mixed σ) (l : 1 ≤ r) (a : (finiteBits σ r).Nonempty)
    (i : algebraicField σ →ₐ[ℚ] ℝ) :
    i ∈ visibleEmbeddings σ (algebraicField σ) ↔
      ∀ x : algebraicField σ, x.val ∈ finiteBits σ r → i x ∈ Ioo (0 : ℝ) 1 := by
  rw [finiteBits_interior m l] at a ⊢
  exact (signed_generates σ l).visible_iff a i

end Rati.Condensation.Law.Marginal.Arithmetic
