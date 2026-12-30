/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceRange

/-!
# Targeting a menu that need only hold eventually

A component starts at a chosen date. Only later diagonal prices
need belong to the prescribed finite sets. Earlier and off-diagonal
quotes are entirely unrestricted. The component is funded on all
price paths and places no orders before its start.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Catalogue

open Profile (Bits Path)
open Profile.Syntax (Feature Legal code Code)
open OpenFrontier Universal.Effective
open Diagonal (orders discount mark)
open Existence.Language

abbrev Menu := ℕ → Finset ℚ
abbrev Text := ℕ → Feature

variable {m n i j k : ℕ} {S : Menu} {P Q : Path} {H : ℕ → Text}

def Follows (S : Menu) (k : ℕ) (P : Path) := ∀ n ≥ k, P n n ∈ S n

def start (k : ℕ) : Bits := fun n => decide (k ≤ n)

def grid (S : Menu) (k : ℕ) : Interpolation.Grid ℕ := fun c =>
  {q | k ≤ c.1 → c.1 = c.2 → q ∈ S c.1}

theorem fits (ok : Follows S k P) :
    Interpolation.Fits (grid S k) (Function.uncurry P) := by
  rintro ⟨i, j⟩ le eq
  change i = j at eq
  subst j
  exact ok i le

theorem local_quantity (le : k ≤ n) (eq : ∀ j, k ≤ j → j ≤ n → P j j = Q j j) :
    Pulse.quantity (start k) P n = Pulse.quantity (start k) Q n := by
  have earlier : Pulse.sales (start k) P n = Pulse.sales (start k) Q n := by
    apply Spread.Stage.past
    intro j lt
    funext a
    by_cases active : k ≤ j
    · simp only [Pulse.hit, discount, eq j active lt.le]
      rfl
    simp [Pulse.hit, start, active]
  simp only [Pulse.quantity, Pulse.hit, earlier, discount, eq n le le_rfl]
  rfl

theorem one_day (S : Menu) (k n : ℕ) :
    ∃ f : Feature, f.rank ≤ n ∧ (n < k → f = .const 0) ∧ ∀ P, Follows S k P →
      f.eval P = Pulse.quantity (start k) P n := by
  by_cases early : n < k
  · exact ⟨.const 0, Nat.zero_le _, fun _ => rfl, fun P _ => by
      simp [Pulse.quantity, Pulse.hit, start, early.not_ge, ExpressibleFeature.eval]⟩
  let s := ((range (n+1)).filter fun j => k ≤ j).image (fun j => (j, j))
  have time (c : ℕ × ℕ) (mem : c ∈ s) : c.1 ≤ n := by
    obtain ⟨j, h, rfl⟩ := mem_image.mp mem
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)
  have thin (c : ℕ × ℕ) (mem : c ∈ s) : (grid S k c).Finite := by
    obtain ⟨j, h, rfl⟩ := mem_image.mp mem
    exact (S j).finite_toSet.subset fun _ yes => yes (mem_filter.mp h).2 rfl
  let f (x : Interpolation.Board ℕ) := Pulse.quantity (start k) (Function.curry x) n
  have law : Interpolation.Depends (grid S k) s f := by
    intro x y _ _ eq
    exact local_quantity (P := Function.curry x) (Q := Function.curry y)
      (Nat.le_of_not_lt early) fun j le date =>
      eq _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le date), le⟩))
  obtain ⟨a, valid, matchAt⟩ := Interpolation.interpolate time thin law
  exact ⟨a, valid, fun lt => (early lt).elim, fun P ok => matchAt _ (fits ok)⟩

noncomputable def order (r : Text) (P : Path) := orders fun n => (r n).eval P

def Dormant (k : ℕ) (r : Text) := ∀ P : Path, ∀ n < k, (r n).eval P = 0

theorem component (S : Menu) (k : ℕ) :
    ∃ r : Text, Legal r ∧ Dormant k r ∧ Profile.Funded (order r) ∧
      ∀ P, Follows S k P → ExploitsStream bits bitPayoff P (order r P) := by
  choose r rank early good using one_day S k
  have ok : Legal r := rank
  have correct (P) : (Profile.Syntax.code (Shield.legal ok)).toTrader P =
      order (Shield.guarded r) P :=
    Profile.Syntax.code_eq (Shield.legal ok) P
  refine ⟨_, Shield.legal ok, fun P n lt => ?_, fun P => ?_, fun P hit => ?_⟩
  · simp [Shield.eval, Shield.clip, early n lt, ExpressibleFeature.eval]
  · rw [← correct]
    exact Shield.floor ok P
  have eq : orders (fun n => (r n).eval P) = Pulse.trade (start k) P := by
    rw [Pulse.trade_eq]
    exact congrArg orders (funext fun n => good n P hit)
  rw [← correct, Shield.unchanged ok eq, Pulse.wins]
  exact fun N => ⟨max N k, le_max_left .., decide_eq_true (le_max_right ..)⟩

end Catalogue

end Rati.LogicalInduction.Compact
