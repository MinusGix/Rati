/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryMeeting

/-!
# Three endpoint tests for a marked line
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

/-- Certificate for a marked line. If w is the silence probability,
the available entropy is at least k h(w) + add, after including the
line's share of the joint budget. -/
structure Line where
  lo : ℚ
  hi : ℚ
  k : ℚ
  add : ℚ
  cash : ℚ
  limit : ℚ

def Line.fee (l : Line) (r w : ℝ) :=
  negMulLog w + r * (l.k * binEntropy w + l.add) + l.cash

theorem Line.concave {l : Line} {r : ℝ} (hk : 0 ≤ l.k) (hr : 0 ≤ r) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (l.fee r) := by
  have a := concaveOn_negMulLog.subset Icc_subset_Ici_self (convex_Icc (0 : ℝ) 1)
  have b := strictConcave_binEntropy.concaveOn.smul
    (mul_nonneg hr ((Rat.cast_nonneg (K := ℝ)).mpr hk))
  convert (a.add b).add (concaveOn_const (r*l.add + l.cash) (convex_Icc (0:ℝ) 1)) using 1
  funext w
  simp only [fee,Pi.add_apply,smul_eq_mul]
  ring

/-- At most q mass can be missing on disagreements. -/
def deduction (A : Side) (q w : ℝ) :=
  w * A.on + min w q * max 0 (A.off - A.on)

def At (l : Line) (A : Side) (p q w : ℝ) :=
  A.lower ≤ l.fee A.rate w + (p * A.off + (1 - p) * A.on) - deduction A q w

variable {l : Line} {A B : Side} {p q d e w : ℝ}

private theorem segment (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f)
    (hd : 0 ≤ d) (he : e ≤ 1) (hw : w ∈ Icc d e)
    {R c k : ℝ} (a : R ≤ f d + c - d * k) (b : R ≤ f e + c - e * k) :
    R ≤ f w + c - w * k := by
  have h : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun z => c - z * k) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x _ y _ i j _ _ eq
    simp only [smul_eq_mul]
    apply le_of_eq
    linear_combination c * eq
  simp only [add_sub_assoc] at a b ⊢
  exact between (f := fun z => f z + (c - z*k)) (hf.add h) hd he hw a b

private theorem edge (hk : 0 ≤ l.k) (hr : 0 ≤ A.rate)
    (hd : 0 ≤ d) (he : e ≤ 1) (hw : w ∈ Icc d e)
    (side : e ≤ q ∨ q ≤ d) (a : At l A p q d) (b : At l A p q e) : At l A p q w := by
  have f := Line.concave hk hr
  have de := hw.1.trans hw.2
  unfold At deduction at a b ⊢
  rcases side with h|h
  · rw [min_eq_left (de.trans h)] at a
    rw [min_eq_left h] at b
    rw [min_eq_left (hw.2.trans h)]
    simp only [← mul_add] at a b ⊢
    exact segment _ f hd he hw a b
  rw [min_eq_right h] at a
  rw [min_eq_right (h.trans de)] at b
  rw [min_eq_right (h.trans hw.1)]
  let c := p * A.off + (1 - p) * A.on - q * max 0 (A.off - A.on)
  have m := segment _ f hd he hw (R := A.lower) (c := c) (k := A.on)
    (by unfold c; linarith only [a]) (by unfold c; linarith only [b])
  unfold c at m
  linarith only [m]

/-- The worst placement of the missing mass changes slope only at q. -/
theorem at_all (hk : 0 ≤ l.k) (hr : 0 ≤ A.rate)
    (hd : 0 ≤ d) (he : e ≤ 1) (hw : w ∈ Icc d e)
    (a : At l A p q d) (b : At l A p q e)
    (c : At l A p q (max d (min q e))) : At l A p q w := by
  rcases le_total e q with u|u
  · exact edge hk hr hd he hw (Or.inl u) a b
  rcases le_total q d with h|h
  · exact edge hk hr hd he hw (Or.inr h) a b
  rw [min_eq_left u,max_eq_right h] at c
  rcases le_total w q with v|v
  · exact edge hk hr hd (u.trans he) ⟨hw.1,v⟩ (Or.inl le_rfl) a c
  exact edge hk hr (hd.trans h) he ⟨v,hw.2⟩ (Or.inr le_rfl) c b

theorem deduction_ge {u v : ℝ} (a : u ∈ Icc (0 : ℝ) p) (b : v ≤ 1 - p)
    (q0 : p ≤ q) (e : u + v = 1 - w) :
    p * A.off + (1 - p) * A.on - deduction A q w ≤ u * A.off + v * A.on := by
  have h : p - u ≤ min w q := le_min (by linarith only [e,b]) (by linarith only [q0,a.1])
  have t := mul_le_mul_of_nonneg_left (le_max_right 0 (A.off - A.on)) (sub_nonneg.mpr a.2)
  unfold deduction
  linarith only [t,mul_le_mul_of_nonneg_right h (le_max_left 0 (A.off - A.on)),
    congrArg (· * A.on) e]

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (T : Channel n I J S)

/-- The scalar grant is an allowance per unit of marked probability. -/
def Pays (l : Line) (grant : ℝ) : Prop :=
  ∀ i, 1 / 2 ≤ T.freq i → T.line i T.z ∈ Icc (l.lo : ℝ) l.hi ∧
    ∀ r ∈ Icc (0 : ℝ) l.limit,
      r * (l.k * binEntropy (T.line i T.z) + l.add) + l.cash ≤ r * entropy (T.line i) + grant

theorem payment_of_edges {a : ℝ} (pay : T.Pays l a) (hq : n.p ≤ q)
    (low : 0 ≤ l.lo) (high : l.hi ≤ 1) (hk : 0 ≤ l.k)
    (hr : A.rate ∈ Icc (0 : ℝ) l.limit)
    (fst : At l A n.p q l.lo) (last : At l A n.p q l.hi)
    (mid : At l A n.p q (max l.lo (min q l.hi))) : T.Marked (1 / 2) A a := by
  intro i big
  obtain ⟨u,v,h,w,split,price⟩ := T.split_credit i A
  obtain ⟨mem,b⟩ := pay i big
  have high' : (l.hi:ℝ) ≤ 1 := by exact_mod_cast high
  have m := at_all hk hr.1 (Rat.cast_nonneg.mpr low) high' mem fst last mid
  have d := deduction_ge (A := A) v w.2 hq (w := T.line i T.z) split
  rw [price]
  unfold At Line.fee at m
  linarith only [m,d,b _ hr]

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
