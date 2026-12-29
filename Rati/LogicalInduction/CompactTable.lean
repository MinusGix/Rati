/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactReads

/-!
# Finite evidence of non-exploitation

An input x can be a price path or an entire prediction rule. A case i
can be a trader, or a trader together with a choice of environment.
Each date gives the plausible worlds and the marks on them. A mark
above the ceiling requires a witness of insolvency for every proposed
risk budget. The search region is fixed before finite tests are chosen.
-/

namespace Rati.LogicalInduction.Compact

open Finset

variable {C V I World R : Type*}

structure Day (World R : Type*) where
  live : Set World
  mark : World → R

abbrev Table (C V I World R : Type*) := I → ℕ → (C → V) → Day World R

structure Test (I World R : Type*) where
  who : I
  budget : R
  date : ℕ
  world : World

def Allowed (menu : C → Finset V) (x : C → V) := ∀ c, x c ∈ menu c

variable [LinearOrder R] [Neg R]

def Safe (T : Table C V I World R) (x : C → V) : Prop :=
  ∀ i, ¬ ((∃ A, ∀ n w, w ∈ (T i n x).live → -A ≤ (T i n x).mark w) ∧
    ∀ B, ∃ n w, w ∈ (T i n x).live ∧ B < (T i n x).mark w)

def Breach (T : Table C V I World R) (i : I) (a : R) (x : C → V) (z : ℕ × World) : Prop :=
  z.2 ∈ (T i z.1 x).live ∧ (T i z.1 x).mark z.2 < -a

def Pass (T : Table C V I World R) (b : I → R) (L : I → R → Set (ℕ × World))
    (q : Test I World R) (x : C → V) : Prop :=
  q.world ∈ (T q.who q.date x).live →
    (T q.who q.date x).mark q.world ≤ b q.who ∨
      ∃ z ∈ L q.who q.budget, Breach T q.who q.budget x z

/-- One assignment per finite trial. The price menus, ceilings and
loss search regions stay fixed across all the trials. -/
def Trials (menu : C → Finset V) (T : Table C V I World R) (b : I → R)
    (L : I → R → Set (ℕ × World)) : Prop :=
  ∀ (S : Finset (Test I World R)) (F : Finset C), ∃ x : C → V,
    (∀ a ∈ S, Pass T b L a x) ∧ ∀ c ∈ F, x c ∈ menu c

variable {T : Table C V I World R} {menu : C → Finset V} {b : I → R}
  {L : I → R → Set (ℕ × World)} {x : C → V}

/-- A solution to all tests is safe even if each search region is
infinite. Restricted regions only make these tests stronger. -/
theorem safe_of_pass (all : ∀ q, Pass T b L q x) : Safe T x := by
  rintro i ⟨⟨a, low⟩, high⟩
  obtain ⟨n, w, live, win⟩ := high (b i)
  obtain ⟨z, _, yes, loss⟩ := (all ⟨i, a, n, w⟩ live).resolve_left win.not_ge
  exact loss.not_ge (low z.1 z.2 yes)

/-- Local failure certificates allow all the finite solutions to
be replaced by one simultaneous solution. -/
theorem safe_of_trials (ok : Trials menu T b L)
    (closed : ∀ q x, Allowed menu x → ¬ Pass T b L q x →
      ∃ F : Finset C, ∀ y, (∀ c ∈ F, x c = y c) → ¬ Pass T b L q y) :
    ∃ x, Allowed menu x ∧ Safe T x := by
  obtain ⟨x, legal, all⟩ := simultaneous menu (Pass T b L) closed ok
  exact ⟨x, legal, safe_of_pass all⟩

theorem trials_of_pass (legal : Allowed menu x) (all : ∀ q, Pass T b L q x) :
    Trials menu T b L := fun _ _ => ⟨x, fun _ _ => all _, fun _ _ => legal _⟩

variable [Zero R]

/-- A trader with bounded upside needs just a ceiling. For every
other trader one loss per proposed budget suffices on a safe path.
No nonempty-world hypothesis is needed. -/
theorem Safe.certificates (safe : Safe T x) :
    ∃ b : I → R, ∀ i a n w, w ∈ (T i n x).live → b i < (T i n x).mark w →
      ∃ z, Breach T i a x z := by
  classical
  have one (i : I) : ∃ B : R, ∀ a n w, w ∈ (T i n x).live → B < (T i n x).mark w →
      ∃ z, Breach T i a x z := by
    by_cases high : ∀ B, ∃ n w, w ∈ (T i n x).live ∧ B < (T i n x).mark w
    · refine ⟨0, fun a _ _ _ _ => ?_⟩
      by_contra fail
      apply safe i
      exact ⟨⟨a, fun d y yes => le_of_not_gt fun loss =>
        fail ⟨(d,y), yes, loss⟩⟩, high⟩
    push Not at high
    obtain ⟨B, cap⟩ := high
    exact ⟨B, fun _ n w yes over => (over.not_ge (cap n w yes)).elim⟩
  exact Classical.axiomOfChoice one

/-- Each budget can use a date and world chosen once and for all, or
no loss sample at all if the ceiling already suffices. -/
theorem Safe.samples (safe : Safe T x) :
    ∃ (b : I → R) (F : I → R → Finset (ℕ × World)),
      (∀ i a, (F i a).card ≤ 1) ∧ ∀ q, Pass T b (fun i a => F i a) q x := by
  classical
  obtain ⟨b, ok⟩ := safe.certificates
  let F (i : I) (a : R) : Finset (ℕ × World) :=
    if h : ∃ z, Breach T i a x z then {Classical.choose h} else ∅
  refine ⟨b, F, fun i a => ?_, fun q yes => or_iff_not_imp_left.mpr fun high => ?_⟩
  · unfold F
    split <;> simp
  have hit := ok _ q.budget _ _ yes (lt_of_not_ge high)
  refine ⟨Classical.choose hit, ?_, Classical.choose_spec hit⟩
  change _ ∈ F _ _
  unfold F
  rw [dite_eq_left hit]
  exact mem_singleton_self _

end Rati.LogicalInduction.Compact
