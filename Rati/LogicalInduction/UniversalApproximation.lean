/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalExtension

/-!
# Simultaneous approximation on a countable claim language

The tolerance is relative to today's uncertainty of the *whole portfolio*.
Every quote respects every affine identity exactly. No common bound on all
claims is required, and the construction does not complete the quote field.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}

variable {s : Set World} {C : QuoteCone Φ R} {p : Φ → R} {ε : R}

/-- Meet every demand up to an error at most `ε` times the payoff range. -/
def Tracks (C : QuoteCone Φ R) (s : Set World) (eval : World → Φ → R)
    (ε : R) (p : Φ → R) : Prop :=
  ∀ q b, (q,b) ∈ C → ∀ d ≥ 0, Spread s eval q d → b ≤ value p q + ε*d

theorem Coherent.empty (ok : Coherent C) (s : Set World) (eval : World → Φ → R)
    (p : Φ → R) {a : R} (ha : 0 ≤ a) : FitsOn C s eval ∅ a p := by
  intro q sub b mem d hd _
  have h : q = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp sub)
  rw [h, ok.cash] at mem
  rw [h, value_zero, zero_add]
  exact mem.trans (mul_nonneg ha hd)

/-- Successively extend the finite approximations and take their union.
Countability is used only in this step. -/
theorem Coherent.tracks [Archimedean R] [Countable Φ] (ok : Coherent C)
    (valid : Valid C s eval) (live : s.Nonempty)
    (pos : 0 < ε) :
    ∃ p, Tracks C s eval ε p := by
  classical
  cases isEmpty_or_nonempty Φ with
  | inl empty =>
    exact ⟨0, fun q => ok.empty s eval (0 : Φ → R) pos.le q
      (fun x _ => (empty.false x).elim)⟩
  | inr nonempty =>
    obtain ⟨f, surj⟩ := exists_surjective_nat Φ
    choose g hg using surj
    let t (n : ℕ) := (Finset.range n).image f
    have inc {n m : ℕ} (h : n ≤ m) : t n ⊆ t m :=
      Finset.image_mono f (Finset.range_mono h)
    have hit (x) : x ∈ t (g x + 1) :=
      Finset.mem_image.mpr ⟨g x, Finset.mem_range.mpr (Nat.lt_succ_self _), hg x⟩
    let a (n : ℕ) := ε - ε * (1/2 : R)^n
    have lt (n : ℕ) : a n < a (n+1) := by
      unfold a
      rw [pow_succ, ← mul_assoc]
      exact sub_lt_sub_left (mul_lt_of_lt_one_right (by positivity)
        (by norm_num : (1/2 : R) < 1)) _
    let State (n : ℕ) := {v : Φ → R // FitsOn C s eval (t n) (a n) v}
    have start : FitsOn C s eval (t 0) (a 0) 0 := by
      simpa [t, a] using ok.empty s eval (0 : Φ → R) (le_refl (0 : R))
    have step (n) (u : State n) : ∃ v : State (n+1), ∀ x ∈ t n, v.val x = u.val x := by
      obtain ⟨v, fit, keep⟩ := u.property.extend (x := f n) ok valid live (lt n)
      have eq : t (n+1) = insert (f n) (t n) := by
        simp only [t, Finset.range_add_one, Finset.image_insert]
      exact ⟨⟨v, eq.symm ▸ fit⟩, keep⟩
    choose next keep using step
    let seq : ∀ n, State n := Nat.rec ⟨0, start⟩ next
    have stable (x : Φ) (n : ℕ) (hn : g x + 1 ≤ n) :
        (seq n).val x = (seq (g x + 1)).val x := by
      induction hn with
      | refl => rfl
      | @step n h ih => exact (keep n (seq n) _ (inc h (hit x))).trans ih
    let p (x : Φ) := (seq (g x + 1)).val x
    refine ⟨p, fun q b hq d hd width => ?_⟩
    let n := q.support.sup fun x => g x + 1
    have large (x) (hx : x ∈ q.support) : g x + 1 ≤ n :=
      Finset.le_sup (f := fun x => g x + 1) hx
    have small : q.support ⊆ t n := fun x hx => inc (large x hx) (hit x)
    have eq : value (seq n).val q = value p q :=
      value_congr (fun x hx => stable x n (large x hx))
    have bound := (seq n).property q small b hq d hd width
    rw [eq] at bound
    have le : a n ≤ ε := sub_le_self _ (by positivity)
    exact bound.trans (add_le_add_right (mul_le_mul_of_nonneg_right le hd) _)

end Rati.LogicalInduction.Universal
