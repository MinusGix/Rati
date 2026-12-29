/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupProgram

/-!
# A bounded certificate for one requested forecast

Only the orders through the requested day and the one requested quote
need return. The certificate additionally gives a prefix of the target
which fixes every forecast up to that day under the completed simulation.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program.Inspection

open Nat.Partrec (Code)
open Encodable (encode decode₂)

/-- Refuse malformed output as well as timeouts. -/
def attempt {α : Type*} [Encodable α] (code : Code) (t input : ℕ) : Option α :=
  (Code.evaln t code input).bind (decode₂ α)

theorem sound {α : Type*} [Encodable α] {code : Code} {t input : ℕ} {a : α}
    (ok : attempt code t input = some a) : encode a ∈ code.eval input := by
  obtain ⟨v, hv, ha⟩ := Option.bind_eq_some_iff.mp ok
  rw [Encodable.decode₂_eq_some.mp ha]
  exact Code.evaln_sound hv

theorem eventually {α : Type*} [Encodable α] {code : Code} {input : ℕ} {a : α}
    (done : encode a ∈ code.eval input) : ∃ T, ∀ t ≥ T, attempt code t input = some a := by
  obtain ⟨T, hT⟩ := Code.evaln_complete.mp done
  exact ⟨T, fun _ ht => Option.bind_eq_some_iff.mpr
    ⟨_, Code.evaln_mono ht hT, Encodable.decode₂_encode a⟩⟩

/-- One plus the greatest queried coordinate, or zero for an empty order. -/
def width (o : Order) : ℕ := o.foldr (fun x n => max (x.1 + 1) n) 0

def price (p : ℕ → ℚ) (o : Order) : ℚ := o.foldr (fun x y => x.2 * p x.1 + y) 0

theorem price_eq (p : ℕ → ℚ) (o : Order) : price p o = value p (shares o) := by
  induction o with
  | nil => simp [price, shares]
  | cons x o ih =>
    change x.2 * p x.1 + price p o = value p (Finsupp.single x.1 x.2 + shares o)
    rw [ih, value_add, value_single]

theorem price_congr {p q : ℕ → ℚ} (o : Order) (same : ∀ k < width o, p k = q k) :
    price p o = price q o := by
  induction o with
  | nil => rfl
  | cons x o ih =>
    change ∀ k < max (x.1 + 1) (width o), p k = q k at same
    change x.2 * p x.1 + price p o = x.2 * q x.1 + price q o
    rw [same x.1 ((Nat.lt_succ_self _).trans_le (le_max_left ..)),
      ih (fun k hk => same k (hk.trans_le (le_max_right ..)))]

abbrev State := ℕ × List ℚ

/-- Extend the history by a single exact response. A failed computation
invalidates the entire run. -/
def advance (ask : Code) (p : ℕ → ℚ) (t : ℕ) (prev : Option State) : Option State :=
  prev.bind fun s => (attempt ask t (encode s.2)).map fun o : Order =>
    (max s.1 (width o), s.2 ++ [price p o])

def run (ask : Code) (p : ℕ → ℚ) (t i : ℕ) : Option State :=
  (advance ask p t)^[i] (some (0, []))

def check (ask publish : Code) (p : ℕ → ℚ) (i j t : ℕ) : Option (ℕ × ℚ) :=
  (run ask p t (i + 1)).bind fun s =>
    (attempt publish t (encode (s.2, j))).map fun x => (s.1, x)

variable {ask publish : Code} {p y : ℕ → ℚ} {i j t n : ℕ} {H : List ℚ}

theorem history_succ (y : ℕ → ℚ) (i : ℕ) :
    history y (i + 1) = history y i ++ [y i] := by
  unfold history
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

theorem run_succ (ask : Code) (p : ℕ → ℚ) (t i : ℕ) :
    run ask p t (i + 1) = advance ask p t (run ask p t i) := by
  rw [run, Function.iterate_succ_apply']
  rfl

/-- A bounded run gives the exact transcript on every target agreeing
with the tested prefix. We need no promise about future programs. -/
theorem run_sound (ok : run ask p t i = some (n, H)) :
    ∀ q, (∀ k < n, p k = q k) →
      history ((oracle ask).truthful (fun _ => q)) i = H := by
  induction i generalizing n H with
  | zero =>
    change some (0, []) = some (n, H) at ok
    cases ok
    simp [history]
  | succ i ih =>
    rw [run_succ] at ok
    obtain ⟨⟨m, h⟩, prev, result⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨o, asks, eq⟩ := Option.map_eq_some_iff.mp result
    cases eq
    intro q same
    have earlier := ih prev q (fun k hk => same k (hk.trans_le (le_max_left ..)))
    have quote := price_congr (p := p) (q := q) o
      (fun k hk => same k (hk.trans_le (le_max_right ..)))
    rw [history_succ, earlier, Probe.truthful_eq]
    change h ++ [value q (shares (complete ask
      (encode (history ((oracle ask).truthful (fun _ => q)) i))))] = h ++ [price p o]
    rw [earlier, complete_eq (sound asks), quote, price_eq]

theorem check_sound {x : ℚ} (ok : check ask publish p i j t = some (n, x)) :
    simulate (ask, publish) p i j = x ∧
      ∀ q, (∀ k < n, p k = q k) → ∀ s ≤ i,
        simulate (ask, publish) p s = simulate (ask, publish) q s := by
  obtain ⟨⟨m, h⟩, prev, result⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v, forecast, eq⟩ := Option.map_eq_some_iff.mp result
  cases eq
  have exact_history := run_sound prev p (fun _ _ => rfl)
  constructor
  · change complete publish
      (encode (history ((oracle ask).truthful (fun _ => p)) (i + 1), j)) = x
    rw [exact_history]
    exact complete_eq (sound forecast)
  intro q same s hs
  have eq := List.ofFn_injective (exact_history.trans (run_sound prev q same).symm)
  exact causal publish _ _ _ fun k hk => congrFun eq ⟨k, Nat.lt_succ_of_le (hk.trans hs)⟩

theorem run_eventually (replies : Replies ask p y) (i : ℕ) :
    ∃ n T, ∀ t ≥ T, run ask p t i = some (n, history y i) := by
  induction i with
  | zero =>
    refine ⟨0, 0, fun t _ => ?_⟩
    simp [run, history]
  | succ i ih =>
    obtain ⟨m, T, prev⟩ := ih
    obtain ⟨o, done, quote⟩ := replies i
    obtain ⟨U, asking⟩ := eventually done
    refine ⟨max m (width o), max T U, fun t ht => ?_⟩
    rw [run_succ, prev t (le_of_max_le_left ht)]
    simp only [advance, Option.bind_some, asking t (le_of_max_le_right ht),
      Option.map_some, history_succ, price_eq, quote]

/-- On a promised run the bounded samples eventually return the very
same certificate, including the exact requested output. -/
theorem check_eventually {Q : Market ℕ ℚ} (replies : Replies ask p y)
    (quotes : Quotes publish y Q) (i j : ℕ) :
    ∃ n T, ∀ t ≥ T, check ask publish p i j t = some (n, Q i j) := by
  obtain ⟨n, T, runDone⟩ := run_eventually replies (i + 1)
  obtain ⟨U, quoted⟩ := eventually (quotes i j)
  refine ⟨n, max T U, fun t ht => ?_⟩
  simp only [check, runDone t (le_of_max_le_left ht), Option.bind_some,
    quoted t (le_of_max_le_right ht), Option.map_some]

end Rati.LogicalInduction.Universal.Groups.Program.Inspection
