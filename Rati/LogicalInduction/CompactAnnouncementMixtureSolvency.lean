/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementMixtureCriterion

/-!
# Which barriers can be detected in one day?

No restriction on the payoffs or the menus is needed for the
horizon reduction near one. A single loss budget suffices, even
though positions in the game may carry arbitrary holdings.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

namespace Mixtures

open Game.Replay (Request)
open Rati.Math.Sperner (InSimplex)

variable {A : Set (Φ → ℚ)} {L : Request Φ} {F : Finset Φ}
  {k : ℕ} {α β : Fin (k + 1) → ℚ} {u : Fin (k + 1) → Φ → ℚ}

def ClearsRisk (s : Set World) (eval : World → Φ → ℚ) (A : Set (Φ → ℚ)) :=
  ∀ L, Bid Φ L → (∀ p, ∀ w ∈ s, -1 ≤ gain L p (eval w)) →
    ∀ ε : ℚ, 0 < ε → ∃ p ∈ A, ∀ w ∈ s, gain L p (eval w) ≤ ε

theorem scaled (c t : ℚ) (L : Request Φ) (p r : Φ → ℚ) :
    value (next (c, 0) p (t • L p)) r = c + t * gain L p r := by
  rw [mark_next, value_cash, Universal.value_smul, Universal.value_smul, ← mul_sub, gain]

theorem FirstDay.risk (h : FirstDay W eval D n) :
    ClearsRisk (W.atDay n) eval (D n) := by
  intro L bid low ε pos
  by_contra! gap
  let c := 1 / (1 + ε)
  have den : 0 < 1 + ε := by positivity
  have cp : 0 < c := one_div_pos.mpr den
  have eq : c * (1 + ε) = 1 := div_mul_cancel₀ _ den.ne'
  apply h c cp ((div_lt_one den).mpr (lt_add_of_pos_right _ pos))
  rw [Within]
  refine ⟨_, bid.scale (.const c), fun p w hw => ?_, fun p fit => .inl ?_⟩
  · rw [scaled]
    linarith only [mul_le_mul_of_nonneg_left (low p w hw) cp.le]
  obtain ⟨w, hw, high⟩ := gap p fit
  refine ⟨w, hw, ?_⟩
  rw [scaled]
  linarith only [eq, mul_lt_mul_of_pos_left high cp]

theorem ClearsRisk.cap (ok : ClearsRisk s eval A) : FiniteUpside s eval Set.univ := by
  intro q _ b floor
  let cost p := max 1 (Universal.value p q - b)
  have pos p : 0 < cost p := zero_lt_one.trans_le (le_max_left ..)
  let L p := (1 / cost p) • q
  have rule : Bid Φ L := (Bid.fixed q).scale ((Scalar.cost q).sub (.const b)).safeInv
  have eq p r : gain L p r = (Universal.value r q - Universal.value p q) / cost p := by
    unfold gain L
    rw [Universal.value_smul, Universal.value_smul, ← mul_sub, one_div, inv_mul_eq_div]
  have low p w (hw : w ∈ s) : -1 ≤ gain L p (eval w) := by
    rw [eq, le_div_iff₀ (pos p)]
    unfold cost
    linarith only [floor w hw, le_max_right (1:ℚ) (Universal.value p q - b)]
  obtain ⟨p, _, bound⟩ := ok L rule low 1 one_pos
  refine ⟨cost p + Universal.value p q, fun w hw => ?_⟩
  have le := bound w hw
  rw [eq, div_le_iff₀ (pos p)] at le
  linarith only [le]

theorem risk_defends (all : ∀ i ≥ n, ClearsRisk (W.atDay i) eval (D i))
    (lt : c < 1) (small : ∀ w ∈ W.atDay n, value a (eval w) ≤ c) :
    ¬ Wins W eval D n a := by
  intro win
  apply win (fun i b => n ≤ i → ∀ d : ℚ, d < 1 →
    (∀ w ∈ W.atDay i, value b (eval w) ≤ d) → False) _ le_rfl c lt small
  rintro i b ⟨L, run, solvent, hit⟩ le d room paid
  have low p w (hw : w ∈ W.atDay i) : -1 ≤ gain L p (eval w) := by
    have h := solvent p w hw
    rw [mark_next] at h
    unfold gain
    linarith only [h, room, paid w hw]
  let e := (1-d)/2
  obtain ⟨p, hp, limit⟩ := all i le L run low e (half_pos (sub_pos.mpr room))
  have bound w (hw : w ∈ W.atDay i) : value (next b p (L p)) (eval w) ≤ d + e := by
    rw [mark_next]
    exact add_le_add (paid w hw) (limit w hw)
  have enough : d + e < 1 := by unfold e; linarith only [room]
  rcases hit p hp with ⟨w, hw, gt⟩ | later
  · exact gt.not_ge ((bound w hw).trans enough.le)
  exact later (le.trans (Nat.le_succ _)) _ enough fun w hw => bound w (W.anti (Nat.le_succ _) hw)

theorem risk_iff :
    AlmostOne W eval D n ↔ ∀ i ≥ n, ClearsRisk (W.atDay i) eval (D i) :=
  ⟨fun ok _ le => (ok.later le).first.risk, fun all _ _ lt =>
    risk_defends all lt (by simp)⟩

theorem first_risk_iff : FirstDay W eval D n ↔ ClearsRisk (W.atDay n) eval (D n) := by
  refine ⟨FirstDay.risk, fun ok c _ lt win => ?_⟩
  rw [Within] at win
  obtain ⟨L, bid, low, hit⟩ := win
  have safe p w (hw : w ∈ W.atDay n) : -1 ≤ gain L p (eval w) := by
    have h := low p w hw
    rw [mark_next, value_cash] at h
    unfold gain
    linarith only [h, lt]
  obtain ⟨p, fit, bound⟩ := ok L bid safe _ (sub_pos.mpr lt)
  rcases hit p fit with ⟨w, hw, high⟩ | impossible
  · rw [mark_next, value_cash] at high
    exact high.not_ge (add_le_of_le_sub_left (bound w hw))
  exact (show False from impossible).elim

/-- Checking only losses on permitted rows gives the very same test.
There are no size assumptions on the orders or the price menu. -/
def OnMenu (s : Set World) (eval : World → Φ → ℚ) (A : Set (Φ → ℚ)) :=
  ∀ L, Bid Φ L → (∀ p ∈ A, ∀ w ∈ s, -1 ≤ gain L p (eval w)) →
    ∀ ε : ℚ, 0 < ε → ∃ p ∈ A, ∀ w ∈ s, gain L p (eval w) ≤ ε

theorem on_menu_iff : OnMenu s eval A ↔ ClearsRisk s eval A := by
  refine ⟨fun ok L bid low => ok L bid (fun p _ => low p), fun ok L bid low ε pos => ?_⟩
  by_cases live : s.Nonempty
  · have start : Solvent (.const s) eval 0 (1, 0) := by intro; simp
    obtain ⟨M, run, floor, keep⟩ := safeguard live ok.cap start bid one_pos (1+ε)
    have safe p w (hw : w ∈ s) : -1 ≤ gain (fun p => (1/2 : ℚ) • M p) p (eval w) := by
      have h := floor p w hw
      rw [mark_next, value_cash] at h
      rw [gain, Universal.value_smul, Universal.value_smul]
      linarith only [h]
    obtain ⟨p, fit, small⟩ := ok _ (run.scale (.const (1/2))) safe _ (half_pos pos)
    have bound w (hw : w ∈ s) : gain M p (eval w) ≤ ε := by
      have h := small w hw
      rw [gain, Universal.value_smul, Universal.value_smul] at h
      unfold gain
      linarith only [h]
    have active : Solvent (.const s) eval 0 (next (1, 0) p (L p)) := by
      intro w hw
      rw [mark_next, value_cash]
      exact neg_le_iff_add_nonneg'.mp (low p fit w hw)
    rcases keep p active with eq | ⟨w, hw, high⟩
    · refine ⟨p, fit, fun w hw => ?_⟩
      simpa only [gain, eq] using bound w hw
    rw [mark_next, value_cash] at high
    exact (high.not_ge (add_le_add_right (bound w hw) 1)).elim
  exact ok L bid (fun _ w hw => (live ⟨w, hw⟩).elim) ε pos

theorem local_iff :
    AlmostOne W eval D n ↔ ∀ i ≥ n, OnMenu (W.atDay i) eval (D i) := by
  simp only [risk_iff, on_menu_iff]

theorem future_iff : AlmostOne W eval D n ↔ ∀ i ≥ n, FirstDay W eval D i := by
  simp only [risk_iff, first_risk_iff]

end Mixtures

end Announcement

end Rati.LogicalInduction.Compact
