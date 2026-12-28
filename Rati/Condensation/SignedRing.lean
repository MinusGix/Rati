/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SignedContact
import Rati.Condensation.SignedBlocks
import Rati.Condensation.IsolatedAlgebraic

/-!
# A decreasing sequence of subrings

Signed conditional means form an integer algebra. A single
inspection already removes all transcendental elements.
The calculation with two evaluations works in arbitrary
coefficient rings, including rings with zero divisors.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open BitPoly Filter TrivSqZeroExt
variable {E R : Type} [Fintype E] {σ : Law E} {n r : ℕ} {x y : ℝ}

theorem Signed.mem (a : Signed σ r x) : x ∈ sourceRing σ := by
  obtain ⟨_,_,h⟩ := a
  exact Jet.score_mem h

theorem Signed.mono (a : Signed σ r x) {s : ℕ} (l : s ≤ r) : Signed σ s x := by
  obtain ⟨n,f,h⟩ := a
  exact ⟨n,f,OrthogonalBelow.mono h (Nat.succ_le_succ l)⟩

theorem Signed.sub (a : Signed σ r x) (b : Signed σ r y) : Signed σ r (x-y) := by
  obtain ⟨n,⟨f,u⟩,⟨g,v⟩⟩ := (a.eventually.and b.eventually).exists
  exact ⟨n,_,u.sub v⟩

theorem Signed.mul (a : Signed σ r x) (b : Signed σ r y) : Signed σ r (x*y) := by
  obtain ⟨n,f,u⟩ := a
  obtain ⟨m,g,v⟩ := b
  exact ⟨n+m,_,u.blocks v⟩

def signedRing (σ : Law E) (r : ℕ) : Subring ℝ where
  carrier := {x | Signed σ r x}
  zero_mem' := ⟨0,_,by simpa using Realizes.const σ 0 r 0⟩
  one_mem' := ⟨0,_,by simpa using Realizes.const σ 0 r 1⟩
  mul_mem' := Signed.mul
  neg_mem' := by
    intro x h
    have v : Signed σ r 0 := ⟨0,_,by simpa using Realizes.const σ 0 r 0⟩
    simpa using v.sub h
  add_mem' := by
    intro x y a b
    obtain ⟨n,⟨f,u⟩,⟨g,v⟩⟩ := (Signed.eventually a |>.and (Signed.eventually b)).exists
    exact ⟨n,_,u.add v⟩

theorem signedRing_zero (σ : Law E) : signedRing σ 0 = sourceRing σ :=
  le_antisymm (fun _ a => Signed.mem a) (fun _ h => signed_zero h)

theorem signedRing_anti (σ : Law E) : Antitone (signedRing σ) :=
  fun _ _ h _ a => Signed.mono a h

theorem Signed.contact [CommRing R] {q : sourceRing σ} (a : Signed σ r q.val)
    (φ ψ : sourceRing σ →+* R) {I : Ideal R}
    (d : ∀ i, ψ (weight σ i) - φ (weight σ i) ∈ I) : ψ q - φ q ∈ I ^ (r+1) := by
  obtain ⟨n,f,b⟩ := a
  let u (w) := (f w : sourceRing σ) - q
  have t : Centered (fun _ => σ) r (fun w => (u w).val) := by
    change Centered (fun _ => σ) r (fun w => (sourceRing σ).subtype (u w))
    simp only [u,map_sub,map_intCast]
    exact below_succ.mp b
  have e : ∑ w, (∏ i, weight σ (w i)) * (f w : sourceRing σ) = q := by
    apply (sourceRing σ).subtype_injective
    simp only [map_sum,map_mul,map_prod,map_intCast]
    exact b.mean
  have y := congrArg ψ e
  simp only [map_sum,map_mul,map_prod,map_intCast] at y
  have p : ∑ w : Fin n → E, ∏ i, ψ (weight σ (w i)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => E) (fun _ i => ψ (weight σ i))]
    simp only [← map_sum,weight_sum,map_one,prod_const_one]
  have l := ideal_contact t φ (v := fun i => ψ (weight σ i)) d
  simpa only [u,map_sub,map_intCast,mul_sub,sum_sub_distrib,← sum_mul,p,one_mul,y] using l

theorem Signed.algebraic (a : Signed σ r x) (h : 1 ≤ r) : IsAlgebraic ℚ x := by
  by_contra t
  obtain ⟨f,b,v⟩ := move_transcendental t
  let φ := (inlHom ℝ ℝ).comp (sourceRing σ).subtype
  let ψ := f.comp (sourceRing σ).subtype
  have d (i) : ψ (weight σ i) - φ (weight σ i) ∈ kerIdeal ℝ ℝ := by
    change (f (σ.p i) - inl (σ.p i)).fst = 0
    rw [fst_sub,b,fst_inl,sub_self]
  have u := (a.mono h).contact (q := ⟨x,a.mem⟩) φ ψ d
  rw [kerIdeal_sq,Ideal.mem_bot,sub_eq_zero] at u
  change f x = inl x at u
  rw [u,snd_inl] at v
  exact zero_ne_one v

end Rati.Condensation.Law.Marginal.Arithmetic
