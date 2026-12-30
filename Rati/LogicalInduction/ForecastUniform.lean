/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastAvoidance

/-!
# Uniform simulation over finite advice

The same index is available at all earlier prefixes. We charge its
encoding at every replay and charge the loss bound as an input as well.
A polynomial may depend on the interpreter but applies to all indices.
-/

namespace Rati.LogicalInduction.Forecast

open BitCost

variable {α β : Type} [Packed α] [Packed β]

def Uniform (F : α → Word → β) := Fast (fun z : α × Word => F z.1 z.2)

namespace Uniform

theorem atInputs {γ : Type} [Packed γ] {F : α → Word → β} {i : γ → α} {w : γ → Word}
    (h : Uniform F) (hi : Fast i) (hw : Fast w) : Fast (fun x => F (i x) (w x)) :=
  Fast.comp h (hi.pair hw)

private theorem onPrefix {F : α → Word → β} (h : Uniform F) :
    Fast (fun z : (α × Word) × ℕ => F z.1.1 (z.1.2.take z.2)) :=
  h.atInputs (Fast.fst.comp Fast.fst) ((Fast.snd.comp Fast.fst).take Fast.snd)

theorem settle {F : α → Desk} (h : Uniform F) :
    Uniform (fun i => Forecast.settle (F i)) := by
  have b := fast_quantity.comp (h.onPrefix.pair (Fast.snd.comp Fast.fst).length)
  unfold Uniform Forecast.settle
  simpa only [sum_range_eq] using (Fast.snd.range_succ.map b).sum

theorem balance {q : α → Rule} (h : Uniform q) :
    Uniform (fun i => Forecast.balance coin (q i)) := by
  have r : Fast (fun z : (α × Word) × ℕ => read z.1.2 z.2) :=
    fast_read.comp ((Fast.snd.comp Fast.fst).pair Fast.snd)
  have b := h.onPrefix.mul ((fast_bit.comp r).sub (Fast.const (1/2)))
  unfold Uniform Forecast.balance edge coin
  simpa only [sum_range_eq] using (Fast.snd.range.map b).sum

theorem recover {F : α → Desk} {B : α → ℚ} (h : Uniform F) (hb : Fast B) :
    Uniform (fun i => Forecast.recover (F i) (B i)) := by
  have a : Uniform (fun i => account coin (Forecast.settle (F i)) (B i)) :=
    (hb.comp Fast.fst).add h.settle.balance
  have child := a.atInputs (Fast.fst (β := Word)) (Fast.snd.append (Fast.const [true]))
  exact fast_clip.comp (((Fast.const (1/2)).mul child).div a)

theorem capital {f : α → Rule} (h : Uniform f) :
    Uniform (fun i => Forecast.capital coin (f i)) := by
  have r : Fast (fun z : (α × Word) × ℕ => read z.1.2 z.2) :=
    fast_read.comp ((Fast.snd.comp Fast.fst).pair Fast.snd)
  have b := (fast_mass.comp (h.onPrefix.pair r)).div
    (fast_mass.comp ((Fast.const (1/2)).pair r))
  unfold Uniform Forecast.capital coin
  simpa only [prod_range_eq] using (Fast.snd.range.map b).prod

end Uniform

theorem uniform_accounts {D : Family} (h : Uniform D) :
    Uniform (fun z : ℕ × ℕ => accounts D z.1 z.2) := by
  have a : Uniform (fun z : ℕ × ℕ => D z.2) :=
    h.atInputs (Fast.snd.comp Fast.fst) Fast.snd
  exact (a.recover (Fast.fst.asRat.add (Fast.const 1))).capital

end Rati.LogicalInduction.Forecast
