/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchUpper

/-!
# An extremal family for the cost of prediction

Start in the left state. Predict the last bit, allowing at most `d`
changes, including an initial move to the right. The exact gross wealth
threshold is `6 · 5^d`. There is a rational strategy at equality.
-/

namespace Rati.LogicalInduction.Branching.Odds

open Universal Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y : Path} {n : ℕ} {p v B C G : R} {b : Bool} {q : Portfolio Unit R}
  {P : Market Unit R} {S : Set Path} {M : Rule (Unit → R)} {A : Rule (Bool → R)}
  {k d : ℕ}

/-- Repeat the previous bit with an initial default of false. -/
def echo (x : Path) : ℕ → Bool
  | 0 => false
  | n+1 => x n

theorem echo_online : Online echo := by
  rintro x y (_ | n) same
  · rfl
  exact same n (Nat.lt_succ_self n)

/-- At most `d` switches away from the previous bit. -/
def turns (d : ℕ) : Set Path := {x | ∀ n, errors echo x n ≤ d}

theorem turns_rank (d : ℕ) : ¬ Splits (turns d) (d+1) :=
  mistakes_iff.mp ⟨echo, echo_online, fun _ hx => hx⟩

private theorem extend (x : Path) (n : ℕ) (b : Bool)
    (small : errors echo x n + (if echo x n = b then 0 else 1) ≤ d) :
    ∃ y ∈ turns d, Same y x n ∧ y n = b := by
  let y (i) := if i < n then x i else b
  have same : Same y x n := fun _ hi => ite_eq_left hi
  have atN : y n = b := ite_eq_right (lt_irrefl _)
  have lim : errors echo y (n+1) ≤ d := by
    rw [errors_succ, errors_online echo_online y x n same, echo_online y x n same, atN]
    exact small
  refine ⟨y, fun i => ?_, same, atN⟩
  rcases le_total i (n+1) with le | h
  · exact (errors_mono echo y le).trans lim
  induction h with
  | refl => exact lim
  | @step i hi ih =>
    change n+1 ≤ i at hi
    have e : echo y i = y i := by
      cases i with
      | zero => omega
      | succ i => simp [echo, y, show ¬ i < n by omega, show ¬ i+1 < n by omega]
    rwa [errors_succ, ite_eq_left e, Nat.add_zero]

private def splitCash (j : Bool) (V : R) (b : Bool) : R :=
  if j = b then 5 * V else V

private theorem carry_eq (j : Bool) (V : R) : pull j (splitCash j V) = splitCash j V := by
  funext b
  cases j <;> cases b <;> simp [pull, total, splitCash] <;> ring

private def cashRule (R : Type*) [Field R] (d : ℕ) : Rule (Bool → R) :=
  fun x n => splitCash (echo x n) (5 ^ (d - errors echo x n))

/-- The wealth budget is split in the ratio five to one in favor of
the current prediction. Divide both reserves by five at a switch and
exchange their roles. -/
theorem turns_finance (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (d : ℕ) :
    Finance (turns d) ((6 : R) * 5 ^ d) := by
  apply Reserves.finance (A := cashRule R d)
  constructor
  · intro x y n same
    unfold cashRule
    rw [echo_online x y n same, errors_online echo_online x y n same]
  · intro x _ n b
    have le : 1 ≤ (5 : R) ^ (d - errors echo x n) := one_le_pow₀ (by norm_num)
    unfold cashRule splitCash
    split <;> linarith
  · intro x hx n b
    unfold cashRule
    rw [show echo x (n+1) = x n from rfl, carry_eq, errors_succ]
    by_cases same : echo x n = x n
    · simp [same]
    have le := hx (n+1)
    rw [errors_succ, ite_eq_right same] at le
    rw [ite_eq_right same, show d - errors echo x n =
      d - (errors echo x n + 1) + 1 by omega, pow_succ]
    have nn : 0 ≤ (5 : R) ^ (d - (errors echo x n + 1)) := by positivity
    unfold splitCash
    split <;> split <;> linarith
  · intro x _
    simp [cashRule, total, echo, splitCash]
    linarith

private theorem same_step (j : Bool) (a : Bool → R) :
    pull j a j = (7 * a j + 5 * a (!j)) / 8 := by
  cases j <;> simp [pull, total] <;> ring

/-- If the opposite side always requires `B`, repeated opportunities
to continue in the same direction force `5 * B` on that direction.
An initial positive deficit would grow by at least a factor `8/7` at
each such step. -/
private theorem sustain [Archimedean R] (cert : Reserves (turns d) A G)
    (opp : ∀ x ∈ turns d, ∀ n, errors echo x n + k ≤ d → B ≤ A x n (!(echo x n)))
    (hx : x ∈ turns d) (room : errors echo x n + k ≤ d) : 5 * B ≤ A x n (echo x n) := by
  by_contra! bad
  let U := {z | ∃ y ∈ turns d, ∃ i, errors echo y i + k ≤ d ∧ z = 5*B - A y i (echo y i)}
  have cap : BddAbove U := by
    refine ⟨5*B, ?_⟩
    rintro _ ⟨z, hz, i, _, rfl⟩
    exact sub_le_self _ (zero_le_one.trans (cert.unit z hz i _))
  have old : 5*B - A x n (echo x n) ∈ U := ⟨x, hx, n, room, rfl⟩
  obtain ⟨_, ⟨y, hy, i, hi, rfl⟩, best⟩ := near_max (show U.Nonempty from ⟨_, old⟩) cap
    (show 0 < (5*B - A x n (echo x n))/16 by linarith)
  obtain ⟨z, hz, same, hit⟩ := extend (d := d) y i (echo y i) (by simpa using hy i)
  have next : errors echo z (i+1) + k ≤ d := by
    rw [errors_succ, errors_online echo_online z y i same, echo_online z y i same, hit]
    simpa using hi
  have paid := cert.carry z hz i (z i)
  rw [same_step, cert.online z y i same, hit] at paid
  have rival := opp z hz _ next
  have le := best _ ⟨z, hz, i+1, next, rfl⟩
  change 5*B - A z (i+1) (echo z (i+1)) ≤ _ at le
  rw [echo, hit] at le rival
  linarith [best _ old]


private theorem necessary [Archimedean R] (cert : Reserves (turns d) A G) (k : ℕ) :
    ∀ x ∈ turns d, ∀ n, errors echo x n + k ≤ d →
      5 ^ k ≤ A x n (!(echo x n)) := by
  induction k with
  | zero =>
    intro x hx n _
    rw [pow_zero]
    exact cert.unit x hx n _
  | succ k ih =>
    intro x hx n room
    let j := !(echo x n)
    have miss : echo x n ≠ j := by unfold j; cases echo x n <;> decide
    obtain ⟨y, hy, same, bit⟩ := extend (d := d) x n j (by rw [ite_eq_right miss]; omega)
    have next : errors echo y (n+1) + k ≤ d := by
      rw [errors_succ, errors_online echo_online y x n same, echo_online y x n same,
        bit, ite_eq_right miss]
      omega
    have lo := ih y hy _ next
    have hi := sustain cert ih hy next
    rw [echo] at lo hi
    have paid := cert.carry y hy n (y n)
    rw [same_step, cert.online y x n same] at paid
    rw [pow_succ, show (!(echo x n)) = y n from bit.symm]
    linarith

theorem turns_lower [Archimedean R] (h : Finance (turns d) G) :
    6 * 5 ^ d ≤ G := by
  obtain ⟨A, cert⟩ := h.reserves
  obtain ⟨x, hx, _, _⟩ := extend (d := d) (fun _ => false) 0 false (by simp [echo])
  have room : errors echo x 0 + d ≤ d := by simp
  have lo := necessary cert d x hx _ room
  have hi := sustain cert (necessary cert d) hx room
  simp only [echo, Bool.not_false] at lo hi
  refine le_trans ?_ (cert.start x hx)
  unfold total
  linarith

theorem Finance.mono {G' : R} (h : Finance S G) (le : G ≤ G') :
    Finance S G' := by
  obtain ⟨A, cert⟩ := h.reserves
  exact Reserves.finance (A := A) { cert with start := fun x hx => (cert.start x hx).trans le }

/-- Equality is attainable for the switching family even over ℚ. -/
theorem turns_iff [Archimedean R] :
    Finance (turns d) G ↔ 6 * 5 ^ d ≤ G :=
  ⟨turns_lower, (turns_finance R d).mono⟩

/-- Sharp universal guarantee from the mistake bound alone. A particular
class may need less. -/
theorem worst_iff [Archimedean R] (lub : HasSuprema R) :
    (∀ S, ¬ Splits S (d+1) → Finance S G) ↔ 6 * 5 ^ d ≤ G := by
  refine ⟨fun h => turns_lower (h _ (turns_rank d)), fun le S limit => ?_⟩
  obtain ⟨f, online, fits⟩ := mistakes_iff.mpr limit
  exact (finance_of_errors lub online fits).mono le

/-- The two sides have exactly the same strict thresholds even if the
field is incomplete. -/
theorem worst_strict_iff [Archimedean R] :
    (∃ B < G, ∀ S, ¬ Splits S (d+1) → Finance S B) ↔ 6 * 5 ^ d < G := by
  constructor
  · rintro ⟨B, lt, h⟩
    exact (turns_lower (h _ (turns_rank d))).trans_lt lt
  intro lt
  let δ := (G - 6 * 5 ^ d) / 2
  refine ⟨6 * 5 ^ d + δ, by unfold δ; linarith, fun S limit => ?_⟩
  obtain ⟨f, online, fits⟩ := mistakes_iff.mpr limit
  exact finance_of_errors_slack online fits (half_pos (sub_pos.mpr lt))

end Rati.LogicalInduction.Branching.Odds
