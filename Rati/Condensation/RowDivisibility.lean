/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LabelMap
import Rati.Condensation.ScoreDivisibility

/-!
# An arithmetic obstruction in each row of the label law

Fix the shared letter at a chosen position. Every score centered
in that row remains orthogonal to all tests of fewer than r
letters, even those touching the fixed position.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {G J D : Type} [Fintype G] [Fintype J]
    {ρ : Law G} {σ : Law J} {j : G → J} {t : G → D}
    {n r : ℕ} {d : (Fin n → J) → Fin n → D}
    {W : J → ℕ} {N b : ℕ} {a : J}

open Classical in
theorem row_centered
    (h : Tuples (σ.iid n) (fun w i => (w i, d w i)) ρ (fun z => (j z, t z)) (r + 1))
    (i : Fin n) (x : J) {f : D → ℝ}
    (e : ρ.p.expect (fun z => if j z = x then f (t z) else 0) = 0) :
    Centered (fun _ => σ) r (fun w => f (d (update w i x) i)) := by
  let g := fun w : J × D => if w.1 = x then f w.2 else 0
  let s := fun w : Fin n → J => g (w i,d w i)
  have c : Centered (fun _ => σ) r s := by
    intro A l v u
    let y := fun w : Fin n → J × D => v (update (word n Prod.fst w) i x)
    have k : Uses (A.erase i) y := (u.fix i x).word Prod.fst
    have p : Degree (r+1) (fun w => g (w i) * y w) :=
      ((Degree.letter i g).mul (Degree.term (A.card_erase_le.trans l) k)).mono
        (Nat.add_comm 1 r).le
    have o := h.degree p
    have z := (uses_letter i (fun w => g (j w,t w))).factor (fun _ => ρ)
      (k.word (fun z => (j z,t z))) (by simp)
    rw [expect_letter _ i (fun w => g (j w,t w)),
      show ρ.p.expect (fun w => g (j w,t w)) = 0 from e,zero_mul] at z
    refine Eq.trans ?_ (o.trans z)
    refine (σ.iid n).p.expect_congr fun w => ?_
    by_cases a : w i = x
    · subst x
      change s w * v w = s w * v (update w i (w i))
      rw [update_eq_self]
    simp [s,y,g,a]
  have p : avg (fun _ => σ) i s = fun w => σ.p x * f (d (update w i x) i) := by
    funext w
    simp [avg,s,g,ProbDist.expect]
  have k := c.avg i
  rw [p] at k
  intro A l v u
  have m := k l v u
  simp only [mul_assoc,ProbDist.expect_const_mul] at m
  exact (mul_eq_zero.mp m).resolve_left (σ.pos _).ne'

open Classical in
theorem row_divides
    (h : Tuples (σ.iid n) (fun w i => (w i, d w i)) ρ (fun z => (j z, t z)) r)
    (i : Fin n) (x : J) {f : D → ℤ}
    (e : ρ.p.expect (fun z => if j z = x then (f (t z) : ℝ) else 0) = 0)
    (m : ∀ y, (W y : ℝ) = N * σ.p y)
    (o : Nat.Coprime b (W a)) (v : ∀ y, y ≠ a → b ∣ W y) :
    b^r ∣ (f (d (update (fun _ => a) i x) i)).natAbs := by
  cases r with
  | zero => simp
  | succ r =>
    have l := row_centered h i x (f := fun z => (f z : ℝ)) e
    apply score_divides (s := fun w => f (d (update w i x) i)) _ m o v
    intro A c u
    exact l (Nat.le_of_lt_succ c) _ (fun _ _ p => Finset.prod_congr rfl
      fun j b => by rw [p j b])

theorem LabelMap.row_residue (h : LabelMap σ ρ j t n r)
    (l : 0 < n) (m : ∀ y, (W y : ℝ) = N * σ.p y)
    (o : Nat.Coprime b (W a)) (v : ∀ y, y ≠ a → b ∣ W y)
    {x : J} {y : D} {k q : ℕ} (a' : k ≤ q)
    (p : (q : ℝ) * ρ.mass (fun z => (j z, t z)) (x, y) = k * ρ.mass j x) :
    b^r ∣ k ∨ b^r ∣ q - k := by
  classical
  obtain ⟨d,h⟩ := h
  let f := fun z => (if z = y then (q:ℤ) else 0) - k
  have u : ρ.p.expect (fun z => if j z = x then (f (t z) : ℝ) else 0) = 0 := by
    rw [← sub_eq_zero] at p
    refine Eq.trans ?_ p
    rw [ProbDist.expect,mass,mass,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    by_cases a : j z = x <;> by_cases b : t z = y <;> simp [a,b,f] <;> ring
  have e := row_divides h ⟨0,l⟩ x (f := f) u m o v
  unfold f at e
  split at e
  · right
    simpa [← Int.ofNat_sub a'] using e
  left
  simpa only [zero_sub,Int.natAbs_neg,Int.natAbs_natCast] using e

end Rati.Condensation.TwoReader.Experiment
