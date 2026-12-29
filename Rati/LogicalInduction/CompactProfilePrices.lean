/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfileUpper
import Rati.LogicalInduction.CompactProfileSearch
import Rati.LogicalInduction.CompactPulse

/-!
# Reading binary histories from actual prices

Use one earlier price comparison per observed bit. The private order
on the current claim comes from the pulse trader. Every price path
induces an input tape and every tape is realized by a unit price
path. The upper bounds permit arbitrary finite reads.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

open OpenFrontier

variable {S T : Set Bits} {A : ℕ → Set Bits} {m n i j : ℕ} {u v : Bits}
variable {I : Type*}

abbrev Path := Market ℕ ℚ
abbrev Strategy := Path → Trader ℕ ℚ

def bit (q : ℚ) := decide (q = 1)
def tape (P : Path) : Bits := fun n => bit (P n n)
def quote (u : Bits) : Path := fun n _ => if u n then 1 else 0

theorem tape_quote (u : Bits) : tape (quote u) = u := by
  funext n
  cases yn : u n <;> simp [tape, bit, quote, yn]

theorem unit (u : Bits) (n j : ℕ) : 0 ≤ quote u n j ∧ quote u n j ≤ 1 := by
  unfold quote
  split <;> simp

def Local (t : Strategy) := ∀ n, Reads (fun x : ℕ × ℕ → ℚ => t (Function.curry x) n)

def Funded (t : Strategy) :=
  ∀ (P : Path) (n : ℕ) (w : Bits), w ∈ bits.atDay n →
    -1 ≤ worldProfit P bitPayoff (t P) w n

def Outcome (t : Strategy) (S : Set Bits) :=
  ∀ P : Path, ¬ ExploitsStream bits bitPayoff P (t P) ↔ tape P ∈ S

def Joint (T : I → Strategy) (S : Set Bits) :=
  ∀ P : Path, Protects bits bitPayoff T P ↔ tape P ∈ S

def sheet (T : I → Strategy) :=
  records (fun _ _ => bits) (fun _ => bitPayoff) (fun _ => quote)
    (fun i u => T i (quote u))

theorem quote_reads (n j) : Reads (fun u => quote u n j) :=
  (Reads.get n).map fun z : Bool => if z then (1 : ℚ) else 0

theorem sheet_reads {T : I → Strategy} (read : LocalOrders T) : Pointwise (sheet T) := by
  apply (records_daily (fun _ n j => quote_reads n j) _
    (fun _ n => Reads.const (bits.atDay n))).pointwise
  intro i n
  exact (read i n).comp (u := fun u => Function.uncurry (quote u)) (fun a => quote_reads a.1 a.2)

theorem Outcome.chart {t : Strategy} (ok : Outcome t S) :
    S = Passes (sheet (fun _ : Unit => t)) () := by
  ext u
  rw [← tape_quote u, ← ok, tape_quote]
  rfl

theorem Joint.chart {T : I → Strategy} (ok : Joint T S) : S = {u | Safe (sheet T) u} := by
  ext u
  rw [← tape_quote u, ← ok, protects_iff, Set.mem_ofPred_eq, tape_quote]
  rfl

theorem Outcome.single {t : Strategy} (ok : Outcome t S) (locality : Local t) : Single S := by
  rw [ok.chart]
  exact Profile.single (sheet_reads (fun _ => locality)) ()

theorem Outcome.fsigma {t : Strategy} (ok : Outcome t S) (locality : Local t)
    (low : Funded t) : FSigma S := by
  rw [ok.chart]
  exact funded (sheet_reads (fun _ => locality)) () fun u => ⟨1, low (quote u)⟩

theorem Joint.piThree {T : ℕ → Strategy} (ok : Joint T S) (locality : LocalOrders T) :
    PiThree S := by rw [ok.chart]; exact countable (sheet_reads locality)

theorem Joint.compl [Finite I] {T : I → Strategy} (ok : Joint T S)
    (locality : LocalOrders T) : PiThree Sᶜ := by
  rw [ok.chart]
  exact finite (sheet_reads locality)

end Rati.LogicalInduction.Compact.Profile
