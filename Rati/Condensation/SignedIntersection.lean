/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PermanentScores
import Rati.Condensation.AverageUniform
import Rati.Condensation.CompareSupply
import Rati.Condensation.RationalSupply

/-!
# The intersection of all finite-order rings

An auxiliary uniform alphabet supplies a repeatable bit. Average it
out to obtain a signed score over the original law scaled by a power
of the alphabet size. Doing this for two and three clears both
scales by Bézout. No condition on the original source is needed.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open TwoReader.Experiment
variable {E : Type} [Fintype E] {σ : Law E} {x : ℝ} {r : ℕ}

theorem split_of_uniform {N : ℕ} (l : 1 < N) (u : σ.DrawsUniform N) :
    (splitValues σ).Nonempty := by
  have p : 0 < N := by omega
  let _ : NeZero N := ⟨p.ne'⟩
  let _ : Nontrivial (Fin N) := ⟨⟨⟨0,p⟩,⟨1,l⟩,by simp⟩⟩
  let τ := uniformOn (Fin N)
  have w : HasDenominator (N ^ 1) τ.p := by
    intro d
    refine ⟨1,?_⟩
    rw [pow_one,Nat.cast_one,uniformOn_uniform.value,Fintype.card_fin,
      mul_inv_cancel₀ (by positivity)]
  obtain ⟨L,a,t⟩ := draw_supply_rate (κ := τ) u p w
  have c : FreeFraction (ExactCode σ (fun _ => id) (withTag σ id τ)) :=
    ⟨L,a,fun _ _ h d => tag_iff.mpr (t h d)⟩
  exact ⟨_,finite_tag_split_iff.mp c ⟨0,p⟩⟩

theorem scaled_of_field (m : x ∈ sourceRing σ) (f : x ∈ sourceField σ)
    {N : ℕ} (l : 1 < N) (r : ℕ) : ∃ n : ℕ, Signed σ r ((N : ℝ)^n*x) := by
  have p : 0 < N := by omega
  let _ : NeZero N := ⟨p.ne'⟩
  let τ := uniformOn (Fin N)
  have d : (σ.prod τ).DrawsUniform N := by
    have b := ((σ.prod τ).iid_at 1 0).comp (σ.prod_snd τ)
    refine ⟨1,zero_lt_one,Prod.snd ∘ (fun w => w 0),fun i => ?_⟩
    exact (b i).trans ((uniformOn_uniform.value i).trans (by rw [Fintype.card_fin]))
  have a := ring_of_push (σ.prod_fst τ)
  obtain ⟨n,e⟩ := (signed_of_split (split_of_uniform l d) (a m) (field_mono a f) r).average
    uniformOn_uniform
  exact ⟨n,by simpa only [Fintype.card_fin] using e⟩

theorem signed_of_field (m : x ∈ sourceRing σ) (f : x ∈ sourceField σ) (r : ℕ) :
    Signed σ r x := by
  obtain ⟨n,a⟩ := scaled_of_field m f (by decide : 1 < 2) r
  obtain ⟨k,b⟩ := scaled_of_field m f (by decide : 1 < 3) r
  have c : IsCoprime (2 : ℤ) 3 := ⟨-1,1,by norm_num⟩
  obtain ⟨u,v,e⟩ := c.pow (m := n) (n := k)
  have w : (u : ℝ) * 2^n + (v : ℝ) * 3^k = 1 := by exact_mod_cast e
  have d := add_mem (mul_mem (intCast_mem (signedRing σ r) u) a)
    (mul_mem (intCast_mem (signedRing σ r) v) b)
  simp only [Nat.cast_ofNat,← mul_assoc,← add_mul,w,one_mul] at d
  exact d

theorem signed_all_iff :
    (∀ r, Signed σ r x) ↔ x ∈ sourceRing σ ∧ x ∈ sourceField σ :=
  ⟨fun a => ⟨(a 0).mem,field_of_signed a⟩,fun ⟨m,f⟩ => signed_of_field m f⟩

theorem signed_intersection (σ : Law E) :
    (⨅ r, signedRing σ r) = sourceRing σ ⊓ (sourceField σ).toSubring := by
  ext x
  rw [Subring.mem_iInf]
  exact signed_all_iff

end Rati.Condensation.Law.Marginal.Arithmetic
