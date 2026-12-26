/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DensityBound
import Rati.Condensation.BlockMasks

/-!
# Repetition multiplies density ratios and independent masks preserve them
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open TwoReader
variable {E X Y U V : Type} [Fintype E] [Fintype U] [Fintype V]
  {μ : Law E} {x : E → X} {y : E → Y} {K : ℝ}

open Classical in
theorem mass_congr {a : X} {b : Y} (h : ∀ w, x w = a ↔ y w = b) :
    μ.mass x a = μ.mass y b :=
  Finset.sum_congr rfl fun w _ => if_congr (h w) rfl rfl

theorem DensityBound.of_support (hk : 0 ≤ K)
    (le : ∀ w, μ.mass (fun v => (x v, y v)) (x w, y w) ≤
      K * μ.mass x (x w) * μ.mass y (y w)) : μ.DensityBound x y K := by
  intro i j
  rcases (μ.mass_nonneg (fun v => (x v,y v)) (i,j)).eq_or_lt with h|h
  · exact h.symm.trans_le
      (mul_nonneg (mul_nonneg hk (μ.mass_nonneg _ _)) (μ.mass_nonneg _ _))
  obtain ⟨w,e⟩ := (μ.mass_pos_iff _ _).mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact le w

/-- Mass of a pair of words as a product of the pair masses. -/
theorem pair_word_mass (μ : Law E) (x : E → X) (y : E → Y) (k : ℕ)
    (a : Fin k → X) (b : Fin k → Y) :
    (μ.iid k).mass (fun w => (word k x w,word k y w)) (a,b) =
      ∏ i, μ.mass (fun v => (x v,y v)) (a i,b i) := by
  rw [← μ.iid_mass k (fun v => (x v,y v)) (fun i => (a i,b i))]
  apply mass_congr
  intro w
  simp only [word,Prod.mk.injEq,funext_iff,forall_and]

theorem DensityBound.iid (h : μ.DensityBound x y K) (k : ℕ) :
    (μ.iid k).DensityBound (word k x) (word k y) (K^k) := by
  intro a b
  rw [pair_word_mass,iid_mass,iid_mass]
  have a := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => μ.mass_nonneg (fun v => (x v,y v)) (a i,b i)) (fun i _ => h (a i) (b i))
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    using a

variable (μ) (r : Bool → E → X) (α : Law U) (β : Law V)

/-- Probability of the selected private mask atom. -/
def maskAtom (i : Bool) (w : E × U × V) := if i then β.p w.2.2 else α.p w.2.1

theorem masked_mass (i : Bool) (w : E × U × V) :
    (μ.prod (α.prod β)).mass (masked r i) (masked r i w) =
      μ.mass (r i) (r i w.1) * maskAtom α β i w := by
  let h (v : U × V) : U ⊕ V := if i then Sum.inr v.2 else Sum.inl v.1
  rw [show masked (U := U) (V := V) r i = Prod.map (r i) h from rfl,prod_mass]
  congr 1
  cases i
  · change (α.prod β).mass h (h w.2) = α.p w.2.1
    rw [← α.prod_fst β w.2.1]
    exact mass_congr (by simp [h])
  change (α.prod β).mass h (h w.2) = β.p w.2.2
  rw [← α.prod_snd β w.2.2]
  exact mass_congr (by simp [h])

theorem masked_pair_mass (i : Bool) (w : E × U × V) :
    (μ.prod (α.prod β)).mass (fun v => (masked r i v,masked r (!i) v))
        (masked r i w,masked r (!i) w) =
      μ.mass (fun v => (r i v,r (!i) v)) (r i w.1,r (!i) w.1) *
        (maskAtom α β i w * maskAtom α β (!i) w) := by
  let f v := (r i v,r (!i) v)
  have a := μ.prod_mass (α.prod β) f id (f w.1,w.2)
  rw [(α.prod β).push_id,prod_apply] at a
  have b : maskAtom α β i w * maskAtom α β (!i) w = α.p w.2.1 * β.p w.2.2 := by
    cases i <;> simp [maskAtom,mul_comm]
  rw [b,← a]
  apply mass_congr
  rintro ⟨u,j,k⟩
  rcases w with ⟨a,b,c⟩
  cases i <;> simp [f,masked,and_assoc,and_left_comm,and_comm]

theorem DensityBound.mask {μ : Law E} {r : Bool → E → X}
    (h : μ.DensityBound (r false) (r true) K) (hk : 0 ≤ K) :
    (μ.prod (α.prod β)).DensityBound (masked r false) (masked r true) K := by
  apply DensityBound.of_support hk
  intro w
  rw [masked_mass,masked_mass]
  have a := μ.masked_pair_mass r α β false w
  rw [Bool.not_false] at a
  rw [a]
  have t := mul_le_mul_of_nonneg_right (h (r false w.1) (r true w.1))
    (mul_nonneg (α.p.nonneg w.2.1) (β.p.nonneg w.2.2))
  simp only [maskAtom,Bool.false_eq_true,↓reduceIte]
  linarith only [t]

end Rati.Condensation.Law
