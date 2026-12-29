/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderValue

/-!
# Effective presentations suffice to search for profitable blocks

Compute the cost of each order at that day's prices. After pooling the
shares and shifting the thresholds by the total cost, certify a lower
bound on all worlds through settlement. A second lower bound at settlement
certifies guaranteed gain. A winning witness suffices for possible gain.
The search can proceed without detecting a failed test.
-/

namespace Rati.LogicalInduction.Universal.Effective

open Finset
open scoped Groups.Program
open Groups.Program (add_prim mul_prim)

variable {Φ World α : Type*} [Primcodable Φ] [Primcodable α]
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {P : Market Φ ℚ} {allowed : ℕ → Set (Portfolio Φ ℚ)}
  {f : α → ℕ → Order Φ} {n : α → ℕ} {b : α → ℚ}

/-- A finite history of orders reduces to one portfolio and a rational outlay. -/
private theorem accounting (comp : Computable₂ P) (hf : Computable₂ f) (hn : Computable n) :
    ∃ (batch : α → Order Φ) (cost : α → ℚ), Computable batch ∧ Computable cost ∧
      ∀ (a : α) (p : Φ → ℚ),
        ∑ i ∈ range (n a + 1), (value p (shares (f a i)) - value (P i) (shares (f a i))) =
          value p (shares (batch a)) - cost a := by
  obtain ⟨batch, cb, eq⟩ := append_range hf (Computable.succ.comp hn)
  have daily : Computable₂ fun a i => value (P i) (shares (f a i)) :=
    (price_computable comp).comp Computable.snd hf
  refine ⟨batch, _, cb, sum_computable daily (Computable.succ.comp hn), fun a p => ?_⟩
  rw [eq, sum_sub_distrib]
  congr 1
  rw [Nat.succ_eq_add_one]
  induction n a + 1 with
  | zero => simp
  | succ k ih => rw [sum_range_succ, sum_range_succ, ih, value_add]

private theorem margins (comp : Computable₂ P) (floors : Floors W eval)
    (hf : Computable₂ f) (hn : Computable n) (hb : Computable b) :
    REPred fun a => Margin W eval P (fun i => shares (f a i)) (n a) (b a) := by
  obtain ⟨batch, cost, cb, cc, eq⟩ := accounting comp hf hn
  refine (re_comp floors (hn.pair (cb.pair (add_prim.to_comp.comp hb cc)))).of_eq fun a => ?_
  change StrictFloor W eval (n a) (batch a) (b a + cost a) ↔ _
  simp only [Margin, worldProfit, dayProfit, profit_value, eq]
  constructor
  · rintro ⟨d, gt, low⟩
    exact ⟨d - cost a, lt_sub_iff_add_lt.mpr gt, fun w hw => sub_le_sub_right (low w hw) _⟩
  · rintro ⟨d, gt, low⟩
    exact ⟨d + cost a, add_lt_add_left gt _, fun w hw => le_sub_iff_add_le.mp (low w hw)⟩

private theorem gains (comp : Computable₂ P) (winners : Winners W eval)
    (hf : Computable₂ f) (hn : Computable n) (hb : Computable b) :
    REPred fun a => ∃ w ∈ W.atDay (n a),
      b a < worldProfit P eval (fun i => shares (f a i)) w (n a) := by
  obtain ⟨batch, cost, cb, cc, eq⟩ := accounting comp hf hn
  refine (re_comp winners (hn.pair (cb.pair (add_prim.to_comp.comp hb cc)))).of_eq fun a => ?_
  simp only [worldProfit, dayProfit, profit_value, eq, lt_sub_iff_add_lt]

private theorem risk_prim : Primrec (fun i => -blockRisk (R := ℚ) i) := by
  refine (Primrec.nat_rec₁ (-(1 / 2) : ℚ)
    (mul_prim.comp₂ Primrec₂.right (Primrec₂.const (1 / 2)))).of_eq ?_
  intro i
  induction i with
  | zero => simp [blockRisk]
  | succ i ih =>
    change _ * _ = _
    rw [ih, blockRisk, blockRisk, pow_succ _ (i + 1), neg_mul]

private abbrev Trial (Φ : Type*) := (ℕ × ℕ) × Window Φ

open Computable

private theorem orders : Computable₂ fun x : Trial Φ => fun i => order x.1.2 x.2 i := by
  have data : Computable fun x : Trial Φ × ℕ => (x.1.1.2, x.1.2, x.2) :=
    (snd.comp (fst.comp fst)).pair ((snd.comp fst).pair snd)
  exact (order_prim.to_comp.comp data).to₂

private theorem valid : REPred fun x : Trial Φ => x.1.2 ≤ x.2.1 :=
  (Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst)
    (Primrec.fst.comp Primrec.snd)).computablePred.to_re

private theorem stop : Computable fun x : Trial Φ => x.2.1 := fst.comp snd

private theorem target : Computable fun x : Trial Φ => (x.1.1 : ℚ) + 1 :=
  add_prim.to_comp.comp (natCast_prim.to_comp.comp (fst.comp fst)) (const 1)

private theorem risks (comp : Computable₂ P) (floors : Floors W eval) :
    REPred fun x : Trial Φ × ℕ =>
      Margin W eval P (run x.1.1.2 x.1.2) x.2 (-blockRisk x.1.1.1) := by
  have index : Computable fun x : Trial Φ => x.1.1 := fst.comp fst
  have dates : Computable₂ fun x : Trial Φ × ℕ => fun i => order x.1.1.2 x.1.2 i :=
    (orders.comp (fst.comp fst) snd).to₂
  exact margins comp floors dates snd (risk_prim.to_comp.comp (index.comp fst))

/-- Computable prices and one-sided tests for admissibility, floors and
winning payoffs suffice. The worlds themselves need no coding. -/
theorem searchable_of_prices (comp : Computable₂ P)
    (menu : REPred (fun x : ℕ × Order Φ => shares x.2 ∈ allowed x.1))
    (floors : Floors W eval) (winners : Winners W eval) :
    Searchable W eval allowed P := by
  have offer : Computable fun x : Trial Φ × ℕ => (x.2, order x.1.1.2 x.1.2 x.2) :=
    snd.pair (orders.comp fst snd)
  have ready := re_comp menu offer
  have allDays := re_forall_le (p := fun (x : Trial Φ) i => run x.1.2 x.2 i ∈ allowed i ∧
      Margin W eval P (run x.1.2 x.2) i (-blockRisk x.1.1))
    (re_and ready (risks comp floors)) stop
  have gain := gains comp winners orders stop target
  exact re_and valid (re_and allDays gain)

/-- A block earning a strict uniform gain at settlement. -/
def Secures (W : WorldStream World) (eval : World → Φ → ℚ)
    (P : Market Φ ℚ) (i s : ℕ) (u : Window Φ) : Prop :=
  s ≤ u.1 ∧ (∀ n ≤ u.1, Margin W eval P (run s u) n (-blockRisk i)) ∧
  Margin W eval P (run s u) u.1 (i + 1)

/-- Lower bounds alone let us recognize blocks that secure a gain. -/
theorem secures_re (comp : Computable₂ P) (floors : Floors W eval) :
    REPred fun x : (ℕ × ℕ) × Window Φ => Secures W eval P x.1.1 x.1.2 x.2 := by
  have allDays := re_forall_le (p := fun (x : Trial Φ) i =>
    Margin W eval P (run x.1.2 x.2) i (-blockRisk x.1.1)) (risks comp floors) stop
  have gain := margins comp floors orders stop target
  exact re_and valid (re_and allDays gain)

end Rati.LogicalInduction.Universal.Effective
