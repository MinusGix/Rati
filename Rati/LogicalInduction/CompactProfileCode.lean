/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfileReserve

/-!
# Lifting the sharp bounds to legal expressible traders

The lifting preserves the entire order, on every binary price path.
For the funded trader it also provides the universal loss bound on
all ambient prices. The market has no obligation to stay binary.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

open OpenFrontier Universal.Effective
open Diagonal (discount mark orders)

namespace Syntax

variable {S T : Set Bits} {A : ℕ → Set Bits} {m n i j : ℕ} {u v : Bits}
variable {P Q : Path} {f g : Bits → Bits}
variable {a : Path → ℕ → ℚ} {H : ℕ → Feature}

def one (f : Bits → Bits) (P : Path) := Pulse.quantity (f (tape P)) P

theorem one_eq (f : Bits → Bits) (P : Path) :
    orders (one f P) = run f P := (Pulse.trade_eq ..).symm

theorem one_causal (early : Past f) : IsCausal (fun P => orders (one f P)) := by
  rw [show (fun P => orders (one f P)) = run f from funext (one_eq f)]
  exact early.causal

/-- At either endpoint the active order has zero possible loss. -/
theorem free (f : Bits → Bits) (u : Bits) (n : ℕ) :
    one f (quote u) n * (quote u n n - 1) ≤ 0 ∧ one f (quote u) n * quote u n n ≤ 0 := by
  let k := Pulse.sales (f (tape (quote u))) (quote u) n
  have hi : Signal.limit k < 1 :=
    (Moving.Gate.limit_anti (Nat.zero_le _)).trans_lt (by norm_num [Signal.limit])
  have lo := (Moving.Gate.limit_unit k).1.le
  by_cases act : f (tape (quote u)) n = true
  · by_cases yes : u n = true
    · have price : quote u n n = 1 := by simp [quote, yes]
      have hit : Pulse.hit (f (tape (quote u))) (quote u) n k = true := by
        simp [Pulse.hit, act, discount, price, lo]
      rw [one, Pulse.quantity]
      simp only [show Pulse.sales _ _ _ = k from rfl, hit, ite_true, price]
      constructor <;> linarith only [Nat.cast_nonneg (α := ℚ) k]
    have price : quote u n n = 0 := by simp [quote, yes]
    have miss : Pulse.hit (f (tape (quote u))) (quote u) n k = false := by
      simp [Pulse.hit, discount, price, hi.not_ge]
    simp only [one, Pulse.quantity, show Pulse.sales _ _ _ = k from rfl, act, miss, price]
    norm_num
  simp [one, Pulse.quantity, Pulse.hit, act]

/-- Interpolate the unprotected order and then enforce both loss limits. -/
def pulse (f : Bits → Bits) : Code := code (legal (one f)).protect

theorem pulse_funded (f : Bits → Bits) : Funded (pulse f).toTrader :=
  funded (legal (one f))

theorem pulse_copy (early : Past f) (u : Bits) :
    (pulse f).toTrader (quote u) = run f (quote u) := by
  unfold pulse
  rw [preserve (legal (one f)) (quote u), copy (one_causal early), one_eq]
  intro n
  rw [exact_quote (one_causal early)]
  exact free _ _ _

/-- Without a loss limit we can directly interpolate the signed order. -/
def both (f g : Bits → Bits) : Code := code (legal (Downside.size f g))

theorem both_copy (first : Past f) (second : Past g) (u : Bits) :
    (both f g).toTrader (quote u) = Downside.trade f g (quote u) :=
  copy (a := Downside.size f g) (Downside.causal first second) u

def Represents (t : Code) (S : Set Bits) :=
  ∀ u, ¬ ExploitsStream bits bitPayoff (quote u) (t.toTrader (quote u)) ↔ u ∈ S

def RepresentsAll {I : Type*} (T : I → Code) (S : Set Bits) :=
  ∀ u, Protects bits bitPayoff (fun i => (T i).toTrader) (quote u) ↔ u ∈ S

theorem funded_iff : FSigma S ↔ ∃ t : Code, Funded t.toTrader ∧ Represents t S := by
  constructor
  · intro h
    obtain ⟨f, early, law⟩ := h.schedule
    refine ⟨pulse f, pulse_funded f, fun u => ?_⟩
    rw [pulse_copy early, run_safe, tape_quote, law]
  rintro ⟨t, low, ok⟩
  have eq : S = Passes (sheet (fun _ : Unit => t.toTrader)) () := Set.ext fun u => (ok u).symm
  rw [eq]
  exact Profile.funded (sheet_reads fun _ => local_orders _) () fun u => ⟨1, low (quote u)⟩

theorem single_iff : Single S ↔ ∃ t, Represents t S := by
  constructor
  · rintro ⟨B, C, b, c, law⟩
    obtain ⟨f, first, left⟩ := b.schedule
    obtain ⟨g, second, right⟩ := c.schedule
    refine ⟨both f g, fun u => ?_⟩
    rw [both_copy first second, Downside.safe, tape_quote, law, left, right]
  rintro ⟨t, ok⟩
  have eq : S = Passes (sheet (fun _ : Unit => t.toTrader)) () := Set.ext fun u => (ok u).symm
  rw [eq]
  exact single (sheet_reads fun _ => local_orders _) ()

theorem team_iff : Team n S ↔ ∃ T : Fin n → Code, RepresentsAll T S := by
  constructor
  · rintro ⟨B, C, b, c, law⟩
    have one (i) : Single (B i ∪ (C i)ᶜ) := ⟨_, _, b i, c i, fun _ => Iff.rfl⟩
    choose T ok using fun i => single_iff.mp (one i)
    refine ⟨T, fun u => ?_⟩
    rw [protects_iff, law]
    exact forall_congr' fun i => ok i u
  rintro ⟨T, ok⟩
  have eq : S = {u | Protects bits bitPayoff (fun i => (T i).toTrader) (quote u)} :=
    Set.ext fun u => (ok u).symm
  rw [eq]
  exact team_chart fun _ => local_orders _

theorem countable_iff :
    PiThree S ↔ ∃ T : ℕ → Code, (∀ i, Funded (T i).toTrader) ∧ RepresentsAll T S := by
  constructor
  · rintro ⟨B, b, law⟩
    choose T low ok using fun i => funded_iff.mp (b i)
    refine ⟨T, low, fun u => ?_⟩
    rw [protects_iff, law]
    exact forall_congr' fun i => ok i u
  rintro ⟨T, _, ok⟩
  have eq : S = {u | Safe (sheet (fun i => (T i).toTrader)) u} := by
    ext u
    have agree := ok u
    rw [protects_iff] at agree
    exact agree.symm
  rw [eq]
  exact countable (sheet_reads fun _ => local_orders _)

end Syntax

end Rati.LogicalInduction.Compact.Profile
