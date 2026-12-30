/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.WorldlessPacking

/-!
# A safe market that cannot be represented by scalar worlds

Take an unresolved one-claim cut α and the two formal profiles (1, α)
and (−1, −α). These give coherent closed evidence on two claims. The
zero quote protects against all schedules by symmetry. Any scalar profile
satisfying the evidence and positive on the first claim would realize α
as a ratio. Yet the evidence permits a positive first claim.

Thus the incompleteness obstruction to exact representation persists
even after requiring both a scalar solution and a safe price path.
-/

namespace Rati.LogicalInduction.Worldless

open Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

namespace Symmetry

variable (w : CutWorld Unit R)

/-- The two opposite formal profiles, expressed entirely as field comparisons. -/
def mirror : QuoteCone Bool R :=
  {z | (Finsupp.single () (z.1 true), z.2 - z.1 false) ∈ w.cone ∧
    (-Finsupp.single () (z.1 true), z.2 + z.1 false) ∈ w.cone}

theorem regular : Regular (mirror w) := by
  let ok := w.regular.ok
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro b
    simp [mirror, ok.cash]
  · intro q r a b h k
    change (_ ∈ w.cone ∧ _ ∈ w.cone) at h k
    simp only [mirror, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_add, neg_add]
    rw [show a + b - (q false + r false) = a - q false + (b - r false) by ring,
      add_add_add_comm a b (q false) (r false)]
    exact ⟨ok.add h.1 k.1, ok.add h.2 k.2⟩
  · intro q b h c hc
    have lo := ok.scale h.1 c hc
    have hi := ok.scale h.2 c hc
    simpa only [mirror, Set.mem_ofPred_eq, Finsupp.smul_apply, smul_neg,
      Finsupp.smul_single, smul_eq_mul, mul_sub, mul_add] using And.intro lo hi
  · intro q b h
    refine ⟨w.regular.closed _ _ (fun t ht => ?_), w.regular.closed _ _ (fun t ht => ?_)⟩
    · simpa only [add_sub_cancel_right] using (h (t + q false) (lt_sub_iff_add_lt.mp ht)).1
    · simpa only [sub_add_cancel] using (h (t - q false) (sub_lt_iff_lt_add.mpr ht)).2
  intro q
  obtain ⟨a, ha⟩ := w.regular.unit (Finsupp.single () (q true))
  obtain ⟨b, hb⟩ := w.regular.unit (-Finsupp.single () (q true))
  exact ⟨min (a + q false) (b - q false), ok.weaken ha (sub_le_iff_le_add.mpr (min_le_left _ _)),
    ok.weaken hb (le_sub_iff_add_le.mp (min_le_right _ _))⟩

theorem opposite {q : Portfolio Bool R} {b : R} (h : (q, b) ∈ mirror w) :
    (-q, b) ∈ mirror w := by
  simpa [mirror, sub_eq_add_neg, and_comm] using h

/-- At zero prices the lower risk bound is also an upper profit bound. -/
theorem safe : Safe (fun _ => mirror w) (fun _ _ => 0) Set.univ := by
  rintro T _ ⟨⟨B, risk⟩, high⟩
  obtain ⟨n, miss⟩ := high B
  have free : outlay (fun _ _ => 0) T n = 0 := by simp [outlay, value]
  apply miss
  simp only [Upper, free, add_zero]
  exact opposite w (by simpa only [Lower, free, add_zero] using risk n)

variable [Archimedean R]

private theorem tight {q : Portfolio Unit R} {b δ : R} (mem : (q, b) ∈ w.cone)
    (pos : 0 < δ) :
    ∃ a ≥ b, (q, a) ∈ w.cone ∧ (-q, -(a+δ)) ∈ w.cone := by
  let S := {a | (q, a) ∈ w.cone}
  obtain ⟨c, hc⟩ := w.regular.unit (-q)
  have cap : BddAbove S := ⟨-c, fun _ h => w.regular.ok.compare h (by simpa using hc)⟩
  obtain ⟨r, hr, near⟩ := near_max (show S.Nonempty from ⟨b, mem⟩) cap (half_pos pos)
  have lower : (q, max b r) ∈ w.cone := by
    rcases max_choice b r with eq | eq
    · rw [eq]; exact mem
    · rw [eq]; exact hr
  refine ⟨_, le_max_left b r, lower, (w.decides q _).resolve_left (fun h => ?_)⟩
  linarith [near _ h, le_max_right b r]

/-- A profile with positive first coordinate would read the scalar value
of the original cut as a quotient of its coordinates. -/
theorem project {p : Bool → R} (valid : p ∈ profiles (mirror w)) (pos : 0 < p false) :
    (fun _ => p true / p false) ∈ profiles w.cone := by
  intro q b hb
  have solo : Finsupp.single () (q ()) = q := by ext; simp
  have value_eq : value (fun _ => p true / p false) q = q () * p true / p false := by
    conv_lhs => rw [← solo, value_single, ← mul_div_assoc]
  rw [value_eq, le_div_iff₀ pos]
  by_contra! lt
  let δ := (b * p false - q () * p true) / 2
  have small : 0 < δ := half_pos (sub_pos.mpr lt)
  obtain ⟨a, ba, lo, hi⟩ := tight w hb small
  let x : Portfolio Bool R := Finsupp.single true (q ()) + Finsupp.single false (-a)
  have floor : (x, -δ) ∈ mirror w := by
    suffices (q, -δ - -a) ∈ w.cone ∧ (-q, -δ + -a) ∈ w.cone by
      simpa [x, mirror, solo] using this
    constructor
    · exact w.regular.ok.weaken lo (by linarith)
    · exact w.regular.ok.weaken hi (by linarith)
  have lim := valid x _ floor
  simp only [x, value_add, value_single, neg_mul] at lim
  unfold δ at lim
  linarith [mul_le_mul_of_nonneg_right ba pos.le]

theorem no_representation (gap : ¬ (profiles w.cone).Nonempty)
    (s : Set World) (eval : World → Bool → R) : bounds s eval ≠ mirror w := by
  intro eq
  let q : Portfolio Bool R := -Finsupp.single false 1
  have zero : (q, 0) ∈ bounds s eval := by
    rw [mem_bounds]
    intro x hx
    have valid : eval x ∈ profiles (mirror w) := by
      rw [← eq]
      exact fun _ _ h => h x hx
    have le : eval x false ≤ 0 := le_of_not_gt fun pos => gap ⟨_, project w valid pos⟩
    simpa [q] using le
  rw [eq] at zero
  exact (show (0 : R) < 1 from zero_lt_one).not_ge (by
    simpa [q, mirror, w.regular.ok.cash] using zero)

end Symmetry

end Rati.LogicalInduction.Worldless
