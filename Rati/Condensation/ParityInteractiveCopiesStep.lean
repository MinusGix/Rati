/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesEvents
import Rati.Condensation.ParityInteractiveReadable

/-!
# Following the affordable cuts for identical binary coins
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Parallel

variable {U V S : Type} [Fintype U] [Fintype V] [Finite S]
  {μ : Law U} {ν : Law V} {n : Noise} {t x : ℝ} {s : World U V → S}
  {u : Bool × U → Bool} {v : Bool × V → Bool}

/-- The width of the excluded part of one axis. Equality requires
both the full budget and an actual event of that probability. -/
def Live (n : Noise) (μ : Law U) (t x : ℝ) :=
  x ≤ rate n ∧ (x = rate n → value n ≤ t ∧ Weak.HasEvent μ (rate n))

theorem live_of_lt (h : x < rate n) : Live n μ t x :=
  ⟨h.le,fun e => (h.ne e).elim⟩

theorem Live.unit (a : Live n μ t x) : x ≤ 1 := a.1.trans (Copies.unit n).2

/-- From this point on the two readers cannot afford a full bit
unless the required event already exists on the other side. -/
theorem Live.early (a : Live n μ t x) (bad : value n ≤ t → ¬ Events n μ ν)
    (e : x = rate n) : switchNoise.p < n.p :=
  lt_of_not_ge fun l => bad (a.2 e).1 (.inl ⟨l,.inl (a.2 e).2⟩)

theorem first (small : width (Axis.ofMask ν) v < 1 / 2)
    (zero : width (Axis.ofMask μ) u = 0) (m : Reads s u v)
    (cheap : Axis.cost n (Axis.ofMask μ) (Axis.ofMask ν) s ≤ value n) :
    Live n ν (Axis.cost n (Axis.ofMask μ) (Axis.ofMask ν) s) (width (Axis.ofMask ν) v) := by
  have h := m.lower n (zero.trans_le zero_le_one) (small.le.trans (by norm_num))
  rw [zero,left_zero] at h
  refine ⟨((side_rises n).le_iff_le ⟨width_nonneg _ _,small.le⟩
    (Ioo_subset_Icc_self (rate_mem n))).mp (h.trans cheap),fun e => ?_⟩
  rw [e] at h
  refine ⟨h,?_⟩
  rw [← e]
  apply of_zero
  by_contra! k
  have a := lt_of_le_of_ne (Local.rate_mem (Axis.ofMask ν) v false).1 k.1.symm
  have b := lt_of_le_of_ne (Local.rate_mem (Axis.ofMask ν) v true).1 k.2.symm
  have r := Local.single_strict n a b (small.le.trans (by norm_num))
  have c := cheap.trans_eq (congrArg (side n.p) e.symm)
  exact (r.trans_le (m.first n zero)).not_ge c

/-- After a positive cut by the first reader, any affordable new cut
is no wider. At equality the second reader has the required event. -/
theorem later (agree : AgreeBelowHalf μ ν)
    (a : Live n μ t (width (Axis.ofMask μ) u)) (pos : 0 < width (Axis.ofMask μ) u)
    (small : width (Axis.ofMask ν) v < 1 / 2) (m : Reads s u v)
    (cheap : Axis.cost n (Axis.ofMask μ) (Axis.ofMask ν) s ≤ value n) :
    Live n ν t (width (Axis.ofMask ν) v) := by
  rcases lt_or_ge (width (Axis.ofMask ν) v) (rate n) with l|h
  · exact live_of_lt l
  rcases agree.swap.cut small ⟨pos,a.1.trans_lt (rate_mem n).2⟩ with ⟨k,event⟩|⟨r,e⟩
  · refine ⟨k.trans a.1,fun f => ⟨(a.2 (a.1.antisymm (h.trans k))).1,?_⟩⟩
    rwa [← f]
  rw [width,e,e] at small h
  have g := uninformative a.1 h (by linarith only [small])
  exact False.elim (g.not_ge ((m.neutral n a.unit e).trans cheap))

theorem advance (agree : AgreeBelowHalf μ ν)
    (cheap : Axis.cost n (Axis.ofMask μ) (Axis.ofMask ν) s ≤ t)
    (budget : t ≤ value n) (bad : value n ≤ t → ¬ Events n μ ν)
    (a : Live n μ t (width (Axis.ofMask μ) u)) (b : width (Axis.ofMask ν) v ≤ 1)
    (m : Reads s u v) : Live n ν t (width (Axis.ofMask ν) v) := by
  have k := cheap.trans budget
  have small : width (Axis.ofMask ν) v < 1/2 :=
    lt_of_not_ge fun h => (large a.1 (a.early bad) h b).not_ge ((m.lower n a.unit b).trans k)
  rcases (width_nonneg (Axis.ofMask μ) u).eq_or_lt with e|p
  · have w := first small e.symm m k
    exact ⟨w.1,fun l => ⟨(w.2 l).1.trans cheap,(w.2 l).2⟩⟩
  exact later agree a p small m k

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
