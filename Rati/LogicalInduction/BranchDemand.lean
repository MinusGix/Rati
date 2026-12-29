/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchNecessity
import Rati.LogicalInduction.BranchRank

/-!
# A backwards recursion for finite horizons

A leaf needs one unit at each endpoint. At each earlier history take the
larger demand for each endpoint across both possible children, allowing
immediate settlement too. This uses the possible prefixes alone.
-/

namespace Rati.LogicalInduction.Branching.Odds

open Universal Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y : Path} {n : ℕ} {p v B C G : R} {b : Bool} {q : Portfolio Unit R}
  {P : Market Unit R} {S : Set Path} {M : Rule (Unit → R)} {A : Rule (Bool → R)}
  {h k d : ℕ}

open Classical in
private noncomputable def request (T : Set Path) (A : Rule (Bool → R))
    (n : ℕ) (y b : Bool) : R :=
  if e : T.Nonempty then pull y (A e.choose (n+1)) b else 0

private noncomputable def ask (S : Set Path) (A : Rule (Bool → R))
    (x : Path) (n : ℕ) (y b : Bool) : R :=
  request (child S x n y) A n y b

/-- The least endpoint balances for up to `h` transitions from the prefix.
An unreachable prefix is given the harmless default of unit balances. -/
noncomputable def need (R : Type*) [Field R] [LinearOrder R] (S : Set Path) :
    ℕ → Rule (Bool → R)
  | 0 => fun _ _ _ => 1
  | h+1 => fun x n b => max 1
      (max (ask S (need R S h) x n false b) (ask S (need R S h) x n true b))

omit [IsStrictOrderedRing R] in
theorem need_online (R : Type*) [Field R] [LinearOrder R] (S : Set Path) (h : ℕ) :
    Online (need R S h) := by
  intro x y n same
  have eq (j) : child S x n j = child S y n j := by
    ext z
    exact ⟨fun t => ⟨⟨t.1.1, t.1.2.trans same⟩, t.2⟩,
      fun t => ⟨⟨t.1.1, t.1.2.trans same.symm⟩, t.2⟩⟩
  cases h with
  | zero => rfl
  | succ h =>
    simp only [need, ask, eq]

omit [IsStrictOrderedRing R] in
theorem need_one (R : Type*) [Field R] [LinearOrder R] (S : Set Path)
    (h : ℕ) (x : Path) (n : ℕ) (b : Bool) : 1 ≤ need R S h x n b := by
  cases h with
  | zero => exact le_rfl
  | succ h => exact le_max_left ..

private theorem ask_le_iff (one : 1 ≤ B) (j : Bool) :
    ask S (need R S h) x n j b ≤ B ↔
      ∀ y ∈ child S x n j, pull j (need R S h y (n+1)) b ≤ B := by
  unfold ask request
  split
  · next live =>
    refine ⟨fun le y hy => ?_, fun f => f _ live.choose_spec⟩
    have g := live.choose_spec
    have same : Same y live.choose (n+1) :=
      (hy.1.2.trans g.1.2.symm).next (hy.2.trans g.2.symm)
    rwa [need_online R S h _ _ _ same]
  next empty =>
    exact ⟨fun _ y hy => (empty ⟨y, hy⟩).elim,
      fun _ => zero_le_one.trans one⟩

theorem need_succ_le :
    need R S (h+1) x n b ≤ B ↔ 1 ≤ B ∧
      ∀ y ∈ S, Same y x n → pull (y n) (need R S h y (n+1)) b ≤ B := by
  rw [need, max_le_iff, max_le_iff]
  apply and_congr_right
  intro one
  rw [ask_le_iff one, ask_le_iff one]
  constructor
  · rintro ⟨l, r⟩ y hy same
    cases eq : y n
    · exact l y ⟨⟨hy, same⟩, eq⟩
    · exact r y ⟨⟨hy, same⟩, eq⟩
  intro f
  have all (j) (y) (hy : y ∈ child S x n j) : pull j (need R S h y (n+1)) b ≤ B := by
    rw [← hy.2]
    exact f y hy.1.1 hy.1.2
  exact ⟨all false, all true⟩

theorem pull_need (hx : x ∈ S) (h n : ℕ) (b : Bool) :
    pull (x n) (need R S h x (n+1)) b ≤ need R S (h+1) x n b :=
  (need_succ_le.mp le_rfl).2 x hx (Same.refl x n)

theorem total_mono {a a' : Bool → R} (le : ∀ b, a b ≤ a' b) :
    total a ≤ total a' := add_le_add (le true) (le false)

theorem need_mono (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (S : Set Path) (x : Path) (n : ℕ) (b : Bool) :
    Monotone fun h => need R S h x n b := by
  apply monotone_nat_of_le_succ
  intro h
  induction h generalizing x n b with
  | zero => exact need_one ..
  | succ h ih =>
    refine need_succ_le.mpr ⟨need_one .., fun y hy same => ?_⟩
    rw [need_online R S (h+1+1) _ _ _ same.symm]
    exact (pull_mono (fun j => ih y (n+1) j) _ _).trans (pull_need hy _ _ _)

theorem Reserves.meet (cert : Reserves S A G) (hx : x ∈ S) (h n : ℕ) (b : Bool) :
    need R S h x n b ≤ A x n b := by
  induction h generalizing x n b with
  | zero => exact cert.unit x hx n b
  | succ h ih =>
    refine need_succ_le.mpr ⟨cert.unit x hx n b, fun y hy same => ?_⟩
    rw [cert.online _ _ _ same.symm]
    exact (pull_mono (fun j => ih hy (n+1) j) _ _).trans (cert.carry _ hy _ _)

/-- A single bound on the outputs of the finite recursions at the root. -/
def Affordable (S : Set Path) (G : R) : Prop :=
  ∀ x ∈ S, ∀ h, total (need R S h x 0) ≤ G

theorem Finance.affordable (fin : Finance S G) : Affordable S G := by
  obtain ⟨A, cert⟩ := fin.reserves
  exact fun x hx h => (total_mono (cert.meet hx h 0)).trans (cert.start x hx)

theorem Affordable.at_day (bound : Affordable S G) (hx : x ∈ S) (h n : ℕ) :
    total (need R S h x n) ≤ G := by
  induction n generalizing h with
  | zero => exact bound _ hx _
  | succ n ih =>
    rw [← pull_total (x n)]
    exact (total_mono (pull_need hx h n)).trans (ih _)

end Rati.LogicalInduction.Branching.Odds
