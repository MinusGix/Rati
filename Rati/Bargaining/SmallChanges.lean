/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.Worlds

/-!
# Small changes in what people want

`0` holds a thing worth `e` to `0` and `2` to `1`. If `e` is slightly negative, both want it handed
over, and by `NoBlackmailAt` nothing is paid. If `e` is slightly positive, it is an ordinary sale.
So a rule that shares the gains of every sale must jump (`sharing_sales_jumps`).

A grudge, where `0` may burn something of `1`'s and gains `e` by it, is the same world with the
wants of `1` counted from another zero (`grudge_is_sale`). What separates selling from extortion is
therefore not in the moves and gains, but in where `1` started.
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

end Rati.Bargaining.Worlds
