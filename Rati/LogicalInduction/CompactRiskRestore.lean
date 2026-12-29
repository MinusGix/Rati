/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskScaledPosition

/-!
# Publishing the original prices

The public quote uses the copy bearing today's date. A compiled
order reads each old price with its own date's scale. At every live
mark all orders so far have exactly their original profit, even when
the scales vary and the two claim languages are different.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

variable {u : ℕ → Φ → ℚ} {i : ℕ × Φ} {j : Φ}
open Moving (QuoteMap)

open Uniform (Selects Described)
variable {C V Ψ : Type*} {E : ℕ → Ψ → Set ℚ} {v : World → Ψ → ℚ}

theorem select_map (f : QuoteMap Φ Ψ)
    (same : ∀ n, ∀ w ∈ W.atDay n, ∀ j, eval w j = f.quote n (v w) j)
    (allow : ∀ P : Market Ψ ℚ, Fits E P → Fits D (f.market P))
    (can : Selects C V W v E) : Selects C V W eval D := by
  intro e visible
  have read : Described fun u k => f.policy (e u k) :=
    fun k n P => (visible k n (f.market P)).map (f.day n)
  obtain ⟨P, localRow, ok, safe⟩ := can _ read
  refine ⟨fun u => f.market (P u), fun n => (localRow n).map (f.quote n),
    fun u => allow (P u) (ok u), fun u => protects_iff.mpr fun k win => ?_⟩
  have eq (n : ℕ) (w : World) (live : w ∈ W.atDay n) :
      worldProfit (P u) v ((f.policy (e u k)).toTrader (P u)) w n =
        worldProfit (f.market (P u)) eval ((e u k).toTrader (f.market (P u))) w n := by
    refine sum_congr rfl fun i hi => ?_
    exact f.day_profit (P u) i (((e u k).freeze (f.market (P u))).day i)
      (same i w (W.anti (Nat.le_of_lt_succ (mem_range.mp hi)) live))
  apply protects_iff.mp (safe u) k
  obtain ⟨⟨B, fund⟩, gain⟩ := win
  refine ⟨⟨B, fun n w hw => (fund n w hw).trans_eq (eq n w hw).symm⟩, fun L => ?_⟩
  obtain ⟨n, w, hw, high⟩ := gain L
  exact ⟨n, w, hw, high.trans_eq (eq n w hw).symm⟩

/-- Small tail costs already suffice without any recovery assumption. -/
theorem Small.select (h : Limits W eval) (face : Face W eval)
    (filled : ∀ n j, (D n j).Nonempty) (precise : Precise W eval D)
    (small : Small W eval D) : Selects C V W eval D := by
  obtain ⟨u, a⟩ := h.scale
  exact select_map (E := requests D u) (restore u) a.restore (fun _ fit n j => fit n (n, j) rfl)
    ((a.viable filled precise small).select (a.cube h face))

theorem Admissible.select_of_renewal (h : Limits W eval) (face : Face W eval)
    (renew : Renews W eval D) (ok : Admissible W eval D) : Selects C V W eval D :=
  (ok.2.2.small renew).select h face ok.1 ok.2.1

theorem Admissible.select (h : Ceiling W eval) (ok : Admissible W eval D) :
    Selects C V W eval D :=
  ok.select_of_renewal h.toLimits (h.fades.face h.live) h.fades.renews

end Risk

end Rati.LogicalInduction.Compact
