/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderValue

/-!
# Computing witnesses to unbounded profits

With computable payoff and price tables, an enumeration of plausible
worlds suffices to find a large gain by a given computable trader. This
lets us refute exploitation by showing that producing such witnesses
would solve a different impossible search problem.
-/

namespace Rati.LogicalInduction.Universal.Effective

open Finset
open scoped Groups.Program

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {P : Market Φ ℚ} {T : Trader Φ ℚ} {allowed : ℕ → Set (Portfolio Φ ℚ)}

theorem rat_lt_computable {α : Type*} [Primcodable α] {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) :
    ComputablePred (fun a => f a < g a) :=
  (Groups.Program.le_prim.decide.to_comp.comp hg hf).computablePred.not.of_eq
    (fun _ => not_le)

theorem true_re (α : Type*) [Primcodable α] : REPred (fun _ : α => True) :=
  ComputablePred.to_re ⟨inferInstance, Computable.const true⟩

variable [Primcodable Φ] [Primcodable World]

open Computable in
theorem winners_of_worlds (pay : Computable₂ eval)
    (live : REPred fun p : ℕ × World => p.2 ∈ W.atDay p.1) : Winners W eval := by
  let I := ℕ × Order Φ × ℚ
  have possible : REPred (fun p : I × World => p.2 ∈ W.atDay p.1.1) :=
    re_comp (f := fun p : I × World => (p.1.1, p.2)) live ((fst.comp fst).pair snd)
  have worth : Computable (fun p : I × World => value (eval p.2) (shares p.1.2.1)) :=
    (price_computable pay).comp snd (fst.comp (snd.comp fst))
  exact re_exists (p := fun x : I => fun w => w ∈ W.atDay x.1 ∧
    x.2.2 < value (eval w) (shares x.2.1))
    (re_and possible (rat_lt_computable (snd.comp (snd.comp fst)) worth).to_re)

open Computable in
theorem profit_computable (pay : Computable₂ eval) (quote : Computable₂ P)
    (ht : T ∈ schedules Φ) :
    Computable₂ fun (n : ℕ) (w : World) => worldProfit P eval T w n := by
  obtain ⟨o, comp, eq⟩ := ht
  have step : Computable₂ fun u : ℕ × World => fun i => dayProfit P eval T u.2 i := by
    have f : Computable (fun x : (ℕ × World) × ℕ => value (eval x.1.2) (shares (o x.2))) :=
      (price_computable pay).comp (snd.comp fst) (comp.comp snd)
    have g : Computable (fun x : (ℕ × World) × ℕ => value (P x.2) (shares (o x.2))) :=
      (price_computable quote).comp snd (comp.comp snd)
    refine (Groups.Program.sub_prim.to_comp.comp f g).of_eq fun x => ?_
    rw [eq]
    exact (profit_value ..).symm
  exact sum_computable step (succ.comp fst)

open Computable in
/-- If the trader's profits are unbounded, a program can return an
actual witness for every rational target. -/
theorem witnesses (pay : Computable₂ eval) (quote : Computable₂ P)
    (live : REPred fun p : ℕ × World => p.2 ∈ W.atDay p.1)
    (ht : T ∈ schedules Φ) (big : UnboundedAboveStream W eval P T) :
    ∃ f : ℚ → ℕ × World, Computable f ∧ ∀ b, (f b).2 ∈ W.atDay (f b).1 ∧
      b < worldProfit P eval T (f b).2 (f b).1 := by
  let wins (b : ℚ) (x : ℕ × World) :=
    x.2 ∈ W.atDay x.1 ∧ b < worldProfit P eval T x.2 x.1
  have price : Computable (fun p : ℚ × ℕ × World => worldProfit P eval T p.2.2 p.2.1) :=
    (profit_computable pay quote ht).comp (fst.comp snd) (snd.comp snd)
  refine choose_re (p := wins)
    (re_and
      (re_comp (f := fun x : ℚ × ℕ × World => x.2) live snd)
      (rat_lt_computable fst price).to_re) fun b => ?_
  obtain ⟨n, w, mem, gain⟩ := big b
  exact ⟨(n, w), mem, gain⟩

end Rati.LogicalInduction.Universal.Effective
