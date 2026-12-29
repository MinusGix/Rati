/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchLookahead

/-!
# Traders and evidence generators reading a common noisy display

Prices settle at their actual values. Both a trader and tomorrow's
evidence may depend on the displayed prices through today. We measure
the worst display error in units of today's radius. At error two thirds
a display of midpoints can conceal a safe market from any such response.
-/

namespace Rati.LogicalInduction.Branching.Display

open Universal Universal.Interval Odds

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S T : ℕ → R} {D : Rule R} {F : (ℕ → R) → Path} {P : Market Unit R}
  {x y : Path} {L i j n : ℕ} {δ w : R}

/-- Both rules may remember the displayed tape through today.
The true transaction price is not another input. -/
def Causal {α : Type*} (f : (ℕ → R) → ℕ → α) : Prop :=
  ∀ S T n, (∀ i ≤ n, S i = T i) → f S n = f T n

/-- A price path consistent with the displayed numbers. -/
def Compatible (δ : R) (S : ℕ → R) (P : Market Unit R) : Prop :=
  ∀ n, |P n () - S n| ≤ δ * radius R n

/-- A single response and trader must work for every price and noise
sequence satisfying the error guarantee on the induced path. -/
def Forces (δ : R) : Prop :=
  0 ≤ δ ∧ ∃ (F : (ℕ → R) → Path) (H : (ℕ → R) → Trader Unit R),
    Causal F ∧ Causal H ∧ ∀ S P, Compatible δ S P →
      ExploitsStream (stream R (F S)) payoff P (H S)

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem response_online (obs : Online D) (act : Causal F) :
    Online (fun x => F (D x)) :=
  fun x y n pre => act _ _ n fun i hi => obs x y i (pre.mono hi)

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
/-- Every online display and causal response define one history. This
also applies when the noise varies with the prefix and actual quote. -/
theorem play (obs : Online D) (act : Causal F) : ∃! x, x = F (D x) := by
  have h := response_online obs act
  let z : Path := fun _ => false
  refine ⟨rollout (fun x => F (D x)) z 0, funext fun n =>
    rollout_follows h z (Nat.zero_le n), fun x ok => ?_⟩
  exact rollout_unique h (fun i hi => (Nat.not_lt_zero _ hi).elim) (fun i _ => congrFun ok i)

/-- There is no reliance on inconsistent combinations of signals and
evidence. In particular, choose the online display after fixing any online
true price rule. -/
theorem induced (force : Forces δ) :
    ∃ (F : (ℕ → R) → Path) (H : (ℕ → R) → Trader Unit R), Causal F ∧ Causal H ∧
      ∀ (M : Rule (Unit → R)) (D : Rule R), Online M → Online D →
        (∀ x, Compatible δ (D x) (M x)) →
        ∃ x, x = F (D x) ∧ ExploitsStream (stream R x) payoff (M x) (H (D x)) := by
  obtain ⟨_, F, H, act, trade, win⟩ := force
  refine ⟨F, H, act, trade, fun M D _ obs close => ?_⟩
  obtain ⟨x, hx, _⟩ := play obs act
  exact ⟨x, hx, by
    have h := win (D x) (M x)
    rw [← hx] at h
    exact h (close x)⟩

/-- Respond to displayed midpoints. On that history a predictor with
the whole history as advice gives a safe sequence of hidden dyadic quotes.
Each quote is within two thirds of the current radius of the display. -/
theorem hidden [Archimedean R] (act : Causal F) (large : 2 / 3 ≤ δ) :
    ∃ S P, Compatible δ S P ∧
      IsLogicalInductorStream (stream R (F S)) payoff Set.univ P := by
  obtain ⟨x, hx, _⟩ := play (center_online R) act
  let f : Rule Bool := fun _ => x
  have online : Online f := fun _ _ _ _ => rfl
  have none : ∀ n, errors f x n ≤ 0 := fun n => by simp [errors, f]
  refine ⟨center R x, forecast R f x, ?_⟩
  rw [← hx]
  refine ⟨fun n => ?_, safe_of_errors online none⟩
  let y := rollout f x n
  have h := centers R y (show n ≤ n+(n+1) by omega)
  rw [center_online R y x n (rollout_agrees f x n)] at h
  exact h.trans (by linarith [radius_pos R (n+(n+1)),
    mul_le_mul_of_nonneg_right large (radius_pos R n).le])

theorem impossible [Archimedean R] (large : 2 / 3 ≤ δ) : ¬ Forces δ := by
  rintro ⟨_, F, H, act, _, win⟩
  obtain ⟨S, P, ok, safe⟩ := hidden act large
  exact safe (H S) trivial (win S P ok)

end Rati.LogicalInduction.Branching.Display
