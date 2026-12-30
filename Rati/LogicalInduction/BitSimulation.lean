/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.BitTape

/-!
# One polynomial interpreter for each polynomial clock

The interpreter accepts every finite machine table and every constant
multiplier of the clock. Its time may grow polynomially in the encoded
table size. The table and multiplier stay fixed throughout a run on a
stream of disclosures.
-/

@[expose] public section

namespace Rati.LogicalInduction.BitCost

open Clock

namespace Tape

def tick (u : ℕ × Config) := (u.1, advance u.1 u.2)

theorem tick_iterate (i m : ℕ) (c : Config) :
    tick^[i] (m,c) = (m, (advance m)^[i] c) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl

theorem simulate {α : Type} [Packed α] {t : α → Bits} {m : α → ℕ} {c : α → Config}
    (ht : Fast t) (hm : Fast m) (hc : Fast c) :
    Fast (fun x => (advance (m x))^[(t x).length] (c x)) := by
  have ha := hm.pair hc
  obtain ⟨B, b⟩ := ha.size_bound
  obtain ⟨p, a⟩ := ht.size_bound
  let lim := plus B (times p (plus (times (num 2) B) (num 4)))
  have small (x : α) (i : ℕ) (hi : i ≤ (t x).length) :
      size (tick^[i] (m x, c x)) ≤ lim.atSize (size x) := by
    have hl := hi.trans ((length_le _).trans (a x))
    have h := b x
    have ml : (m x).size ≤ B.atSize (size x) := by
      rw [size_pair, size_nat] at h
      omega
    have mu := Nat.mul_le_mul hl (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ml) 4)
    have hs := space (m x) (c x) i
    rw [tick_iterate]
    simp only [size_pair, lim, atSize] at h ⊢
    omega
  have ft : Fast tick := Fast.fst.pair fast_advance
  simpa only [tick_iterate] using Fast.snd.comp (ht.iterate ha ft lim small)

/-- Read a scale and a finite tape program from one natural index. -/
def fuel (p : Clock) (z : ℕ × Bits) : Bits :=
  (blanks z.1.unpair.1).flatMap fun _ => p.tape z.2

def universal (p : Clock) (e : ℕ) (w : Bits) : Config :=
  (advance e.unpair.2)^[(fuel p (e,w)).length] (start w)

theorem fast_universal (p : Clock) :
    Fast (fun z : ℕ × Bits => universal p z.1 z.2) := by
  have a : Fast (fun z : ℕ × Bits => z.1.unpair) := Fast.fst.unpair
  have t : Fast (fuel p) :=
    (fast_blanks.comp (Fast.fst.comp a)).flatMap
      (f := fun z : (ℕ × Bits) × Bool => p.tape z.1.2) (p.fast.comp (Fast.snd.comp Fast.fst))
  exact simulate t (Fast.snd.comp a) (fast_start.comp Fast.snd)

def index (l : Table) (a : ℕ) := Nat.pair (marker a) (encode l)

theorem universal_index (p : Clock) (l : Table) (a : ℕ) (w : Bits) :
    universal p (index l a) w = (step l)^[a * p.atSize w.length] (start w) := by
  simp [universal, fuel, index, advance_encode, blanks, Clock.tape_length]

end Tape

end Rati.LogicalInduction.BitCost
