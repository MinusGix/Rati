/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveTwo

/-!
# A forbidden interval for the first message
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J]
  {x : Axis I} {y : Axis J} {s : I × J → S} {b c t : ℝ}

theorem endpoint {a l r : ℝ} (u : a ≤ 1) (v : 0 ≤ l) (i : l ≤ r) (j : r ≤ 1)
    (p : t ≤ Priority.left n.p a l) (q : t ≤ Priority.left n.p a 1) :
    t ≤ Priority.left n.p a r := by
  rcases i.eq_or_lt with e|e
  · exact e ▸ p
  rcases j.eq_or_lt with k|k
  · exact k.symm ▸ q
  exact (le_min p q).trans (left_between n u v e k).le

/-- An interval free of possible first widths gives a lower bound
for arbitrary message and reply alphabets. Only the speaker's law
needs a gap. The reply may have any independent law. -/
theorem width_gap {a : ℝ} (gap : ∀ z, Width x z → z ≤ a ∨ b ≤ z)
    (ha : a ≤ 1) (hb : 0 ≤ b) (hc : c ∈ Icc (0 : ℝ) 1)
    (first : t ≤ side n.p b) (bit : t ≤ binEntropy n.p)
    (next : t ≤ Priority.left n.p a c) (full : t ≤ Priority.left n.p a 1)
    (silent : t ≤ joint n.p a c) (h : Transcript.Reply s) :
    t ≤ Axis.cost n x y s := by
  obtain ⟨A,B,_,_,f,g,k⟩ := h
  obtain ⟨q,i,r,j,l⟩ := reduce_widths n x y f g
  change t ≤ maxExcess (tableCosts n x y s)
  rw [tableCosts_congr n x y (t := talk f g) k]
  refine le_trans ?_ (maxExcess_mono l)
  have u := Width.bounds x i
  have v := Width.bounds y j
  simp only [prices,maxExcess,le_max_iff]
  rcases gap q i with e|e
  · rcases le_total r c with w|w
    · exact Or.inr (silent.trans (joint_anti n e ha w hc.2))
    exact Or.inl (Or.inl ((endpoint ha hc.1 w v.2 next full).trans (left_anti n e v)))
  left
  right
  rw [← left_zero]
  exact endpoint zero_le_one hb e u.2 (by rwa [left_zero]) (by rwa [left_zero,side_one])

/-- Recover a finite representative on the prescribed source from any
public scheme, discarding excess private information. -/
theorem public_table {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
    {z : ℝ × ℝ × ℝ} {d : ℕ} (h : z ∈ (protocol d).available n μ ν) :
    ∃ (A : Type) (_ : Finite A) (f : World U V → A), Transcript d f ∧
      tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) f ≤ z := by
  classical
  obtain ⟨E,_,ρ,proj,Y,a,push,dec,⟨A,g,k,e⟩,rfl⟩ := h
  let f := Set.rangeFactorization g
  have eq (w z) : f w = f z ↔ g w = g z := Subtype.ext_iff
  have m := Protocol.table_le push dec (s := f)
    (fun w z => (e w z).trans (eq _ _).symm)
  exact ⟨_,inferInstance,f,k.rename eq,m⟩

/-- A lower bound for partitions on the two given axes applies
also to decodable private records on arbitrary extensions. -/
theorem on_source {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
    {z : ℝ × ℝ × ℝ} {d : ℕ}
    (lower : ∀ {A : Type} [Finite A] {f : World U V → A}, Transcript d f →
      t ≤ Axis.cost n (Axis.ofMask μ) (Axis.ofMask ν) f)
    (h : z ∈ (protocol d).available n μ ν) : t ≤ maxExcess z := by
  obtain ⟨_,_,_,k,m⟩ := public_table h
  exact (lower k).trans (maxExcess_mono m)

end Rati.Condensation.NoisyParity.Masks.Interactive
