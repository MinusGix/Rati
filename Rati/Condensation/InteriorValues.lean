/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.VisibleFields

/-!
# Recovering a subring from simultaneous open intervals

Take the elements of a subring that lie strictly between zero
and one at each of a finite set of embeddings. Once a single
such element exists, these elements generate the intersection
of the ring and the field.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Set Filter Topology
variable {K : Subfield ℝ} {A : Subring ℝ} {T : Set (K →ₐ[ℚ] ℝ)}

def interiorValues (A : Subring ℝ) (K : Subfield ℝ) (T : Set (K →ₐ[ℚ] ℝ)) :=
  {x : ℝ | x ∈ A ∧ ∃ h : x ∈ K, ∀ i ∈ T, i ⟨x,h⟩ ∈ Ioo (0 : ℝ) 1}

theorem interior_iff (x : K) : x.val ∈ interiorValues A K T ↔
    x.val ∈ A ∧ ∀ i ∈ T, i x ∈ Ioo (0 : ℝ) 1 :=
  ⟨fun h => ⟨h.1,h.2.choose_spec⟩,fun h => ⟨h.1,x.property,h.2⟩⟩

private theorem split_small (uT : T.Finite) (q x : K)
    (a : ∀ ι ∈ T, ι q ∈ Ioo (0 : ℝ) 1) (b : ∀ ι ∈ T, 0 < ι x) :
    ∃ n : ℕ, ∀ j k : ℕ, j+k = n →
      ∀ ι ∈ T, ι (x*q^j*(1-q)^k) ∈ Ioo (0 : ℝ) 1 := by
  let z (ι : K →ₐ[ℚ] ℝ) := max (ι q) (1-ι q)
  have h : ∀ᶠ n : ℕ in atTop, ∀ ι ∈ T, ι x * z ι ^ n < 1 := by
    refine uT.eventually_all.mpr fun ι u => ?_
    obtain ⟨l,r⟩ := a ι u
    have d := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ z ι from l.le.trans (le_max_left _ _))
      (show z ι < 1 from max_lt r (by linarith))
    exact (d.const_mul (ι x)).eventually_lt_const (by simp)
  obtain ⟨n,t⟩ := h.exists
  refine ⟨n,fun j k e ι u => ?_⟩
  obtain ⟨l,r⟩ := a ι u
  have v := b ι u
  have w := sub_pos.mpr r
  rw [map_mul,map_mul,map_pow,map_pow,map_sub,map_one,mul_assoc]
  refine ⟨by positivity,lt_of_le_of_lt ?_ (t ι u)⟩
  rw [← e,pow_add]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ l.le (le_max_left _ _) _)
      (pow_le_pow_left₀ w.le (le_max_right _ _) _) (by positivity)
      (pow_nonneg (l.le.trans (le_max_left _ _)) _)) v.le

theorem sum_of_visible (uT : T.Finite) (a : (interiorValues A K T).Nonempty)
    (x : K) (i : x.val ∈ A) (p : ∀ ι ∈ T, 0 < ι x) :
    x.val ∈ AddSubmonoid.closure (interiorValues A K T) := by
  obtain ⟨z,r,b,t⟩ := a
  let q : K := ⟨z,b⟩
  obtain ⟨n,l⟩ := split_small uT q x t p
  have v (d j k : ℕ) (u : j+k+d = n) :
      (x*q^j*(1-q)^k).val ∈ AddSubmonoid.closure (interiorValues A K T) := by
    induction d generalizing j k with
    | zero =>
      have y : (x*q^j*(1-q)^k).val ∈ A :=
        mul_mem (mul_mem i (pow_mem r _)) (pow_mem (sub_mem (one_mem _) r) _)
      exact AddSubmonoid.subset_closure ((interior_iff _).mpr ⟨y,l _ _ u⟩)
    | succ d ih =>
      rw [show x*q^j*(1-q)^k = x*q^(j+1)*(1-q)^k + x*q^j*(1-q)^(k+1) by ring]
      exact add_mem (ih _ _ (by omega : j+1+k+d = n)) (ih _ _ (by omega : j+(k+1)+d = n))
  simpa using v n 0 0 (by simp)

theorem interior_ring (uT : T.Finite) (a : (interiorValues A K T).Nonempty) :
    Subring.closure (interiorValues A K T) = A ⊓ K.toSubring := by
  refine le_antisymm (Subring.closure_le.mpr fun _ h => ⟨h.1,h.2.choose⟩) ?_
  rintro x ⟨m,v⟩
  let y : K := ⟨x,v⟩
  obtain ⟨c,w⟩ := (uT.image (fun ι => -ι y)).bddAbove
  obtain ⟨n,l⟩ := exists_nat_gt c
  have b : ∀ ι ∈ T, 0 < ι (y+n) := by
    intro ι h
    rw [map_add,map_natCast]
    have f : -ι y ≤ c := w (Set.mem_image_of_mem _ h)
    linarith
  have t : ∀ z ∈ AddSubmonoid.closure (interiorValues A K T),
      z ∈ Subring.closure (interiorValues A K T) := by
    intro z h
    induction h using AddSubmonoid.closure_induction with
    | mem z u => exact Subring.subset_closure u
    | zero => exact zero_mem _
    | add _ _ _ _ u v => exact add_mem u v
  have g := t (x+n) (sum_of_visible uT a (y+n) (add_mem m (natCast_mem _ _)) b)
  simpa only [add_sub_cancel_right] using sub_mem g (natCast_mem _ n)

theorem interior_field (g : Generates A K) (uT : T.Finite)
    (a : (interiorValues A K T).Nonempty) :
    Subfield.closure (interiorValues A K T) = K := by
  refine le_antisymm (Subfield.closure_le.mpr fun _ h => h.2.choose) ?_
  apply g.trans
  refine Subfield.closure_le.mpr fun x h => ?_
  apply Subfield.subring_closure_le (interiorValues A K T)
  rw [interior_ring uT a]
  exact h

end Rati.Condensation.Law.Marginal.Arithmetic
