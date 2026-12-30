/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalTwoDates
import Rati.LogicalInduction.UniversalSimplex

/-!
# Evidence collapsing onto a simplex

There are `k` claims. Initially the possible payoff vectors are zero,
the unit vectors and the same vectors stretched by `D ≥ 2`. Only the
unit vectors remain after the first update. Persistence costs exactly
`D` and the uniform mean covers the surviving simplex at factor `k`.
-/

namespace Rati.LogicalInduction.Universal.Face

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {k n m : ℕ} {D F : R}

/-- Only the unstretched vectors survive the first night. -/
def worlds (k : ℕ) : WorldStream (Option (Bool × Fin k)) where
  atDay n := {w | n = 0 ∨ ∃ i, w = some (false, i)}
  anti m n le _ hw := hw.imp_left (fun h => by omega)

def payoff (D : R) : Option (Bool × Fin k) → Fin k → R
  | none => 0
  | some (false, i) => Simplex.payoff R (some i)
  | some (true, i) => D • Simplex.payoff R (some i)

abbrev Bet (k : ℕ) (D : R) := Ticket (worlds k) (payoff D) 0

theorem survives (i : Fin k) (n : ℕ) : some (false, i) ∈ (worlds k).atDay n :=
  Or.inr ⟨i, rfl⟩

theorem live (hk : 0 < k) (n : ℕ) : ((worlds k).atDay n).Nonempty :=
  ⟨_, survives ⟨0, hk⟩ n⟩

theorem later (hn : 0 < n) {w} (hw : w ∈ (worlds k).atDay n) :
    ∃ i, w = some (false, i) :=
  hw.resolve_left hn.ne'

theorem nonneg (pos : 0 ≤ D) (w : Option (Bool × Fin k)) (j : Fin k) :
    0 ≤ payoff D w j := by
  rcases w with _ | ⟨_ | _, i⟩ <;> simp [payoff, Simplex.payoff] <;>
    split <;> simp [pos]

/-- Compare each possible upside to a specific surviving vertex.
For the origin, a lower bound at a stretched vertex supplies the
comparison because the stretching factor is at least two. -/
private theorem relocate (hk : 0 < k) (two : 2 ≤ D) (q : Portfolio (Fin k) R) (b : R)
    (low : ∀ w ∈ (worlds k).atDay m, b ≤ value (payoff D w) q)
    (w) (hw : w ∈ (worlds k).atDay m) :
    ∃ i, value (payoff D w) q - b ≤ D * (value (payoff D (some (false, i))) q - b) := by
  have unit (i : Fin k) :=
    le_mul_of_one_le_left (sub_nonneg.mpr (low _ (survives i m))) (show 1 ≤ D by linarith)
  rcases hw with early | ⟨i, rfl⟩
  · have zero : b ≤ 0 := by simpa [payoff, value] using low none (Or.inl early)
    have mul := mul_le_mul_of_nonpos_right two zero
    rcases w with _ | ⟨_ | _, i⟩
    · let j : Fin k := ⟨0, hk⟩
      have bound := low (some (true, j)) (Or.inl early)
      refine ⟨j, ?_⟩
      rw [show value (payoff D (none : Option (Bool × Fin k))) q = 0 by simp [payoff, value]]
      simp only [payoff, value_smul_left] at bound ⊢
      linarith
    · exact ⟨i, unit i⟩
    · refine ⟨i, ?_⟩
      simp only [payoff, value_smul_left]
      linarith
  exact ⟨i, unit i⟩

/-- The whole basket witnesses the exact cost of persistence. -/
theorem persists_iff (hk : 0 < k) (two : 2 ≤ D) (F : R) :
    PersistsAt (worlds k) (payoff D) 0 F ↔ D ≤ F := by
  constructor
  · intro keep
    let j : Fin k := ⟨0, hk⟩
    have bound := keep 0 le_rfl 1 (by decide) (Simplex.basket R univ) 0 1
      (fun w _ => by
        rcases w with _ | ⟨_ | _, i⟩
        · simp [payoff, value]
        · simp [payoff, Simplex.basket_some]
        · simp [payoff, value_smul_left, Simplex.basket_some]
          linarith)
      (fun w hw => by
        obtain ⟨i, rfl⟩ := later (by decide) hw
        simp [payoff, Simplex.basket_some])
      (some (true, j)) (Or.inl rfl)
    simpa [payoff, value_smul_left, Simplex.basket_some] using bound
  intro big m _ n _ q b B low high w hw
  obtain ⟨i, cmp⟩ := relocate hk two q b low w hw
  exact cmp.trans (mul_le_mul big (sub_le_sub (high _ (survives i n)) le_rfl)
    (sub_nonneg.mpr (low _ (survives i m))) (by linarith))

theorem persists (hk : 0 < k) (two : 2 ≤ D) : PersistsAt (worlds k) (payoff D) 0 D :=
  (persists_iff hk two D).mpr le_rfl

/-- The surviving profiles, independent of the size of the initial stretch. -/
def vertices (R : Type*) [Field R] [LinearOrder R] (k : ℕ) : Finset (Fin k → R) :=
  univ.image fun i => Simplex.payoff R (some i)

def mean (R : Type*) [Field R] [LinearOrder R] (k : ℕ) : Fin k → R :=
  BooleanFrontier.uniform (vertices R k)

/-- The mean of the surviving vertices prices every later ticket. -/
theorem centered_later (k : ℕ) (D : R) (hn : 0 < n) :
    Centered ((worlds k).atDay n) (payoff D) (mean R k) ((k : R) - 1) := by
  have image : payoff D '' (worlds k).atDay n = ↑(vertices R k) := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨i, rfl⟩ := later hn hw
      exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
    intro hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp (show v ∈ vertices R k from hv)
    exact ⟨_, survives i n, rfl⟩
  have small : (vertices R k).card ≤ k := by
    unfold vertices
    exact card_image_le.trans (by simp)
  exact fun q risk w hw => (BooleanFrontier.uniform_centered image q risk w hw).trans
    (sub_le_sub (Nat.cast_le.mpr small) le_rfl)

/-- A single price works across the update at the product factor. -/
theorem centered (hk : 0 < k) (two : 2 ≤ D) (enough : D * k ≤ F) (m : ℕ) :
    Centered ((worlds k).atDay m) (payoff D) (mean R k) (F - 1) := by
  rw [centered_floor_iff, sub_add_cancel]
  intro q b low w hw
  have tail := centered_floor_iff.mp (centered_later k D (Nat.succ_pos m)) q b
    (fun v hv => low v ((worlds k).anti (Nat.le_succ _) hv))
  rw [sub_add_cancel] at tail
  obtain ⟨i, cmp⟩ := relocate hk two q b low w hw
  have part := tail _ (survives i (m+1))
  have pos : (0 : R) < k := by exact_mod_cast hk
  have nn := nonneg_of_mul_nonneg_right ((sub_nonneg.mpr (low _ (survives i m))).trans part) pos
  exact cmp.trans ((mul_le_mul_of_nonneg_left part (by linarith : 0 ≤ D)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right enough nn))

theorem finiteUpside (hk : 0 < k) (two : 2 ≤ D) (m : ℕ) :
    FiniteUpside ((worlds k).atDay m) (payoff D) Set.univ :=
  (centered hk two le_rfl m).finiteUpside

end Rati.LogicalInduction.Universal.Face
