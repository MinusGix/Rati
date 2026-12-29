/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRecall

/-!
# A conservation law for forgotten opening quotes

Take any permitted history. After the last remembered opening,
construct three alternatives. One flips the opening each round,
one always opens low and one always opens high. A fixed positive
weighted sum of profits on these histories cannot change.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Recall

open Announcement Announcement.Branch
open Game (Strategy)

variable {P Q R S : Market Unit ℚ} {U : Set ℕ} {z : Strategy Unit}
  {J : Library Unit} {k n t : ℕ} {p : Unit → ℚ} {x : (Unit → ℚ) → ℚ}

def FiniteRecall (z : Strategy Unit) (n : ℕ) :=
  ∀ P Q, Panel.Fits menus P → Panel.Fits menus Q → ∀ t, P t = Q t →
    (∀ k < n, 2 * k < t → P (2 * k) = Q (2 * k)) → z P t = z Q t

theorem Remembers.bounded (h : Remembers U z) (last : ∀ k ∈ U, k < n) : FiniteRecall z n :=
  fun _ _ hp hq _ eq past => h _ _ hp hq _ eq fun k hk => past k (last k hk)

def change (n : ℕ) (P : Market Unit ℚ) (f : (Unit → ℚ) → Unit → ℚ) : Market Unit ℚ :=
  fun t => if 2 * n ≤ t ∧ t % 2 = 0 then f (P t) else P t

def flip (p : Unit → ℚ) := if p () = 1/4 then high else low

def Pair (P Q R S : Market Unit ℚ) (n : ℕ) :=
  (∀ k < n, P (2 * k) = Q (2 * k) ∧ P (2 * k) = R (2 * k) ∧ P (2 * k) = S (2 * k)) ∧
  ∀ k ≥ n, R (2 * k) = low ∧ S (2 * k) = high ∧
    ((P (2 * k) = low ∧ Q (2 * k) = high) ∨ (P (2 * k) = high ∧ Q (2 * k) = low))

theorem partners (hp : Panel.Fits menus P) (n) :
    ∃ Q R S, Panel.Fits menus Q ∧ Panel.Fits menus R ∧ Panel.Fits menus S ∧ Pair P Q R S n := by
  have valid (f : (Unit → ℚ) → Unit → ℚ) (ok : ∀ p, f p = low ∨ f p = high) :
      Panel.Fits menus (change n P f) := by
    intro i
    unfold change
    split
    next yes =>
      simpa only [menus, yes.2, ite_true, Set.mem_insert_iff, Set.mem_singleton_iff]
        using (ok (P i))
    exact hp i
  refine ⟨_, _, _, valid flip (fun p => by unfold flip; split <;> simp),
    valid (fun _ => low) (fun _ => .inl rfl), valid (fun _ => high) (fun _ => .inr rfl),
    fun k lt => ?_, fun k le => ?_⟩
  · simp [change, show ¬ 2 * n ≤ 2 * k by omega]
  rcases opened.mp (hp (2 * k)) with l | r
  · simp [change, show 2 * n ≤ 2 * k by omega, flip, l, low]
  norm_num [change, show 2 * n ≤ 2 * k by omega, flip, r, high]

def mix (P Q R S : Market Unit ℚ) (g : Market Unit ℚ → Bool → ℚ) :=
  g P false + g P true + g Q false + g Q true + 2 * g R false + 2 * g S true

def day (z : Strategy Unit) (t : ℕ) (P : Market Unit ℚ) (w : Bool) :=
  dayProfit P pay (z P) w t

theorem per_share (z : Strategy Unit) (t : ℕ) (P : Market Unit ℚ) (w : Bool) :
    day z t P w = (z P t) () * (pay w () - P t ()) := by
  rw [day, dayProfit, Universal.profit_value]
  simp only [Universal.value, Finsupp.sum, mul_sub]
  have eq (v : Unit → ℚ) :
      (∑ j ∈ (z P t).support, (z P t) j * v j) = (z P t) () * v () := by
    rw [sum_eq_single ()]
    · intro j _ ne
      exact (ne (Subsingleton.elim ..)).elim
    intro miss
    rw [Finsupp.notMem_support_iff.mp miss, zero_mul]
  rw [eq, eq]

theorem cancels (memory : FiniteRecall z n) (hp : Panel.Fits menus P)
    (hq : Panel.Fits menus Q) (hr : Panel.Fits menus R) (hs : Panel.Fits menus S)
    (paths : Pair P Q R S n) (le : 2 * n ≤ t) : mix P Q R S (day z t) = 0 := by
  have pr (e : P t = R t) := memory P R hp hr t e fun k lt _ => (paths.1 k lt).2.1
  have ps (e : P t = S t) := memory P S hp hs t e fun k lt _ => (paths.1 k lt).2.2
  have qr (e : Q t = R t) := memory Q R hq hr t e fun k lt _ =>
    (paths.1 k lt).1.symm.trans (paths.1 k lt).2.1
  have qs (e : Q t = S t) := memory Q S hq hs t e fun k lt _ =>
    (paths.1 k lt).1.symm.trans (paths.1 k lt).2.2
  simp only [mix, per_share, pay, Bool.false_eq_true, ite_false, ite_true]
  rcases parity t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨r, s, ⟨p, q⟩ | ⟨p, q⟩⟩ := paths.2 k (by omega)
    · rw [pr (p.trans r.symm), qs (q.trans s.symm), p, q, r, s]
      unfold low high
      ring
    rw [ps (p.trans s.symm), qr (q.trans r.symm), p, q, r, s]
    unfold low high
    ring
  have p := closed.mp (hp (2 * k + 1))
  have q := closed.mp (hq (2 * k + 1))
  have r := closed.mp (hr (2 * k + 1))
  have s := closed.mp (hs (2 * k + 1))
  rw [← pr (p.trans r.symm), ← ps (p.trans s.symm), p, q, r, s]
  unfold middle
  ring

end Recall

end Rati.LogicalInduction.Compact
