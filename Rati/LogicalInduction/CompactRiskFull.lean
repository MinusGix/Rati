/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskComplete
import Rati.LogicalInduction.CompactRiskCoverIff

/-!
# Absolute and relative gap tests

When every unsettled claim can still pay zero, a common fraction
of its largest possible loss is just an absolute width. One large
gap on a late day can be tested with a single unit purchase.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}


def Full (W : WorldStream World) (eval : World → Φ → ℚ) :=
  ∀ i, Open W eval i → ∃ w ∈ W.atDay i.1, eval w i.2 = 0

theorem RelativePosition.absolute (h : Model W eval) (pos : 0 < c)
    (good : RelativePosition W eval D c m S x d) : Position W eval D c m S x d := by
  refine ⟨good.1, fun i hi => ?_⟩
  obtain ⟨late, w, live, hole⟩ := good.2 i hi
  have exposed : Open W eval i := by
    intro known
    obtain ⟨_, dp, lt, top, _⟩ := hole
    rw [known w live, sub_self, mul_zero] at top
    exact (dp.trans lt).not_ge top.le
  exact ⟨late, exposed, hole.mono (mul_le_of_le_one_right pos.le
    (sub_le_self _ (h.unit w (W.anti (Nat.zero_le _) live) i.2).1))⟩

theorem Position.relative (full : Full W eval) (good : Position W eval D c m S x d) :
    RelativePosition W eval D c m S x d := by
  refine ⟨good.1, fun i hi => ?_⟩
  obtain ⟨late, active, hole⟩ := good.2 i hi
  obtain ⟨w, live, zero⟩ := full _ active
  exact ⟨late, w, live, by simpa only [zero, sub_zero, mul_one] using hole⟩

theorem cheap_iff_affordable (h : Model W eval) (full : Full W eval) :
    Cheap W eval D ↔ Affordable W eval D := by
  rw [cheap_iff_cap h]
  constructor
  · rintro ⟨c, pos, le, m, B, bound⟩
    exact ⟨c, pos, le, m, B, fun S x d good => bound S x d (good.absolute h pos)⟩
  rintro ⟨c, pos, le, m, B, bound⟩
  exact ⟨c, pos, le, m, B, fun S x d good => bound S x d (good.relative full)⟩

theorem priceable_iff_viable (h : Model W eval) (full : Full W eval) :
    Priceable W eval D ↔ Viable W eval D := by
  rw [Priceable, Viable, cheap_iff_affordable h full]
  exact ⟨fun ok => ⟨ok.2.1, ok.2.2 h.live⟩, fun ok => ⟨h.ceiling.bound, ok.1, fun _ => ok.2⟩⟩

theorem Cap.single (h : Model W eval) (bound : Cap W eval D c m B)
    {i : ℕ × Φ} (late : m ≤ i.1) (fresh : Open W eval i) {l : ℚ} (hole : Hole (D i.1 i.2) c l) :
    l ≤ B := by
  have one := bound {i} (fun _ => 1) (fun _ => l) (by
    refine ⟨⟨fun _ _ => zero_le_one, fun t w live => ?_⟩, ?_⟩
    · rw [sum_singleton, one_mul, loss]
      split
      · exact sub_le_self _ (h.unit w (W.anti (Nat.zero_le _) live) _).1
      exact zero_le_one
    intro j mem
    rw [mem_singleton.mp mem]
    exact ⟨late, fresh, hole⟩)
  simpa using one

theorem Hole.not_window {l k : ℚ} (hole : Hole A c l) (lt : k < l) :
    ¬ Band.Window A k c := by
  obtain ⟨r, _, gap, hi, miss⟩ := hole
  intro window
  obtain ⟨p, fit, left, right⟩ := window l r lt gap hi
  exact right.not_ge (miss p fit left)

theorem covers_iff : Band.Covers A c ↔ ∀ l, ¬ Hole A c l := by
  constructor
  · intro cover l hole
    exact hole.not_window hole.choose_spec.1 cover
  intro none l r low gap top
  by_contra miss
  exact none l ⟨r, low, gap, top, fun p fit lo => le_of_not_gt fun hi =>
    miss ⟨p, fit, lo, hi⟩⟩
end Risk

end Rati.LogicalInduction.Compact
