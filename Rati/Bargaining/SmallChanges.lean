/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Rati.Bargaining.Worlds

/-!
# Small changes in what people want

`0` holds a thing worth `e` to `0` and `2` to `1`. If `e` is slightly negative, both want it handed
over, and by `NoBlackmailAt` nothing is paid. If `e` is slightly positive, it is an ordinary sale.
So a rule that shares the gains of every sale must jump (`sharing_sales_jumps`).

A grudge, where `0` may burn something of `1`'s and gains `e` by it, is the same world with the
wants of `1` counted from another zero (`grudge_is_sale`). What separates selling from extortion is
therefore not in the moves and gains, but in where `1` started.

Knowing the start does not remove the jump, since the mark is arbitrary in `sharing_sales_jumps`. But
if one also pays for a thing its holder would gladly give away, a smooth rule exists that pays for
harm at most what it is worth to its owner (`fromStart_spec`).
-/

namespace Rati.Bargaining.Worlds

open Finset World

variable {α ρ : Type}

/-- The same world with `c` added to what everybody ends up with. -/
def World.shift (c : α → ℝ) : World α ρ → World α ρ
  | done r u => done r (u + c)
  | act r g m n next => act r g m n fun i => (next i).shift c

/-- `0` keeps a thing worth `e` to `0`, or hands it to `1`, to whom it is worth `2`. -/
def sale (r : ρ) (e : ℝ) : World (Fin 2) ρ := act r id 0 1 ![done r ![0, 2], done r ![e, 0]]

/-- `0` leaves things alone, or burns something: worth `e` to `0`, and a loss of `2` to `1`. -/
def grudge (r : ρ) (e : ℝ) : World (Fin 2) ρ := act r id 0 1 ![done r 0, done r ![e, -2]]

/-- **Not burning is selling.** The two worlds differ only in where the wants of `1` are counted
from. A rule for which that makes no difference pays `0` the same in both. -/
theorem grudge_is_sale {V : Rule (Fin 2) ρ} (r : ρ) (e : ℝ)
    (hV : ∀ c W, V (W.shift c) = V W + c) : V (grudge r e) 0 = V (sale r e) 0 := by
  have : grudge r e = (sale r e).shift ![0, -2] := by
    simp only [grudge, sale, shift]
    congr 1
    funext i
    fin_cases i
    · change done r 0 = done r (![0, 2] + ![0, -2])
      congr 1; funext a; fin_cases a <;> norm_num
    · change done r ![e, -2] = done r (![e, 0] + ![0, -2])
      congr 1; funext a; fin_cases a <;> norm_num
  rw [this, hV]
  simp

/-- **Sharing the gains of every sale forces a jump.** If nothing is paid when both want the thing
handed over, and otherwise the holder gets at least a part `s` of the gain, then moving `e` from
`-ε` to `ε` moves the holder by at least `2 s`, however small `ε` is. -/
theorem sharing_sales_jumps {V : Rule (Fin 2) ρ} (r : ρ) {s : ℝ} (hs : s ≤ 1)
    (hb : ∀ e, NoBlackmailAt V (sale r e))
    (hshare : ∀ e, 0 < e → e < 2 → e + s * (2 - e) ≤ V (sale r e) 0)
    {ε : ℝ} (h0 : 0 < ε) (h2 : ε < 2) :
    2 * s ≤ V (sale r ε) 0 - V (sale r (-ε)) 0 := by
  have h := hb (-ε) ![![0, 2], ![-ε, 0]] (fun i => ⟨r, by fin_cases i <;> rfl⟩) 0
    (fun i a => by
      fin_cases i <;> fin_cases a <;> simp [held, sum_filter, h0.le]) 0
  change held id 0 (V (sale r (-ε))) = _ at h
  have h' : V (sale r (-ε)) 0 = 0 := by
    simpa [held, sum_filter, Fin.sum_univ_two] using h
  nlinarith [hshare ε h0 h2]

/-- What the holder gets if keeping the thing leaves the other `h` below where the other started: the
holder's own stake, and a part `s` of what is gained above that start. A sale has `h = 0`, a grudge
has `h = 2`. -/
noncomputable def fromStart (s e h : ℝ) : ℝ := max e 0 + s * max 0 (2 - h - max e 0)

/-- **With the start known, sharing can be smooth without paying for threats.** The holder does not
gain by acting before talking. A sale is shared in fixed parts, and a grudge earns only what the harm
is worth to its owner. The price is the next to last line: something for a thing the holder would
gladly give away. The last line is what is left to the other in a grudge: `e` below the start. -/
theorem fromStart_spec {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fun p : ℝ × ℝ => fromStart s p.1 p.2) ∧ (∀ e h, e ≤ fromStart s e h) ∧
      (∀ e, 0 ≤ e → e ≤ 2 → fromStart s e 0 = e + s * (2 - e)) ∧
      (∀ e, fromStart s e 2 = max e 0) ∧
      (∀ e, e ≤ 0 → fromStart s e 0 = 2 * s) ∧
      ∀ e, 0 ≤ e → e ≤ 2 → max 0 (e - 2) - fromStart s e 2 = -e := by
  have hg : ∀ e, fromStart s e 2 = max e 0 := fun e => by
    have : 2 - 2 - max e 0 ≤ 0 := by linarith [le_max_right e 0]
    rw [fromStart, max_eq_left this, mul_zero, add_zero]
  refine ⟨by unfold fromStart; fun_prop, fun e h => ?_, fun e h0 h2 => ?_, hg, fun e h => ?_,
    fun e h0 h2 => ?_⟩
  · exact (le_max_left e 0).trans (le_add_of_nonneg_right (mul_nonneg hs (le_max_left _ _)))
  · rw [fromStart, max_eq_left h0, max_eq_right (by linarith), sub_zero]
  · rw [fromStart, max_eq_right h, max_eq_right (by norm_num)]
    ring
  · rw [hg, max_eq_left h0, max_eq_left (by linarith), zero_sub]

end Rati.Bargaining.Worlds
