/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderStatic
import Rati.LogicalInduction.EffectiveTraderCriterion

/-!
# Scheduling tests of certified floors against moving prices

Revisit each certificate on arbitrarily late dates. At each visit wait
for a price no higher than the certified floor, or for a tolerable loss
from unwinding tomorrow. The two alternatives cannot both keep failing
because a sequence bounded below cannot drop by a fixed amount forever.
-/

namespace Rati.LogicalInduction.Universal.Effective.Sweep

open scoped Groups.Program
open Groups.Program (add_prim mul_prim le_prim)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {P : Market Φ ℚ}

/-- First valid date, holding, and strict lower bound on the payoff. -/
abbrev Ticket (Φ : Type*) := ℕ × Order Φ × ℚ

def Certified (W : WorldStream World) (eval : World → Φ → ℚ) (x : Ticket Φ) : Prop :=
  StrictFloor W eval x.1 x.2.1 x.2.2

noncomputable def price (P : Market Φ ℚ) (x : Ticket Φ) (n : ℕ) : ℚ :=
  value (P n) (shares x.2.1)

/-- A purchase at this date can be kept forever or closed tomorrow
with loss at most the current risk budget. -/
def Ready (P : Market Φ ℚ) (x : Ticket Φ) (i n : ℕ) : Prop :=
  price P x n ≤ max x.2.2 (price P x (n + 1) + blockRisk i)

theorem available (P : Market Φ ℚ) (x : Ticket Φ) (i s : ℕ) :
    ∃ n ≥ s, Ready P x i n := by
  by_contra h
  have bad (n : ℕ) (hn : s ≤ n) :
      max x.2.2 (price P x (n + 1) + blockRisk i) < price P x n :=
    lt_of_not_ge fun yes => h ⟨n, hn, yes⟩
  have fall (k : ℕ) : price P x (s + k) ≤ price P x s - k * blockRisk i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, Nat.add_succ]
      have step := (le_max_right ..).trans_lt (bad (s + k) (Nat.le_add_right ..))
      linarith only [ih, step]
  obtain ⟨k, large⟩ := Archimedean.arch (price P x s - x.2.2) (blockRisk_pos i)
  rw [nsmul_eq_mul] at large
  have low := (le_max_left ..).trans_lt (bad (s + k) (Nat.le_add_right ..))
  linarith only [large, fall k, low]

variable [Primcodable Φ]

/-- The scheduling data are computable even though their guarantees
range over worlds with no encoding. -/
structure Plan (W : WorldStream World) (eval : World → Φ → ℚ) (P : Market Φ ℚ) where
  ticket : ℕ → Ticket Φ
  day : ℕ → ℕ
  tickets : Computable ticket
  dates : Computable day
  valid : ∀ i, Certified W eval (ticket i)
  often : ∀ x, Certified W eval x → ∀ N, ∃ i ≥ N, ticket i = x
  inc : StrictMono day
  started : ∀ i, (ticket i).1 ≤ day i
  ready : ∀ i, Ready P (ticket i) i (day i)

open Primrec in
private theorem risk_prim : Primrec (fun i => blockRisk (R := ℚ) i) := by
  refine (nat_rec₁ (1 / 2 : ℚ) (mul_prim.comp₂ Primrec₂.right (Primrec₂.const (1 / 2)))).of_eq ?_
  intro i
  induction i with
  | zero => simp [blockRisk]
  | succ i ih =>
    change _ * _ = _
    rw [ih, blockRisk, blockRisk, pow_succ _ (i + 1)]

open Primrec in
private theorem max_prim : Primrec₂ (max : ℚ → ℚ → ℚ) :=
  (Primrec.ite (le_prim.comp fst snd) snd fst).to₂.of_eq
    fun a b => by simp only [max_def]

open Computable in
private theorem recognizable (comp : Computable₂ P) {x : ℕ → Ticket Φ} (eff : Computable x) :
    REPred fun z : (ℕ × ℕ) × ℕ =>
      max z.1.2 (x z.1.1).1 ≤ z.2 ∧ Ready P (x z.1.1) z.1.1 z.2 := by
  have item : Computable (fun z : (ℕ × ℕ) × ℕ => x z.1.1) :=
    eff.comp (fst.comp fst)
  have pay : Computable₂ fun z : (ℕ × ℕ) × ℕ => price P (x z.1.1) :=
    (price_computable comp).comp snd (fst.comp (snd.comp (item.comp fst)))
  have latest := Primrec.nat_max.to_comp.comp (snd.comp fst) (fst.comp item)
  have bound := max_prim.to_comp.comp (snd.comp (snd.comp item))
    (add_prim.to_comp.comp (pay.comp Computable.id (succ.comp snd))
      (risk_prim.to_comp.comp (fst.comp fst)))
  have leN : REPred (fun y : ℕ × ℕ => y.1 ≤ y.2) :=
    PrimrecPred.computablePred Primrec.nat_le |>.to_re
  have leQ : REPred (fun y : ℚ × ℚ => y.1 ≤ y.2) :=
    PrimrecPred.computablePred le_prim |>.to_re
  have first := re_comp leN (latest.pair snd)
  have second := re_comp leQ ((pay.comp Computable.id snd).pair bound)
  exact re_and first second

/-- Every certificate is tried infinitely often. No negative answer
from a recognizer and no forecast of which tests will pay is needed. -/
theorem plan (floors : Floors W eval) (comp : Computable₂ P) : Nonempty (Plan W eval P) := by
  have blank : Certified W eval (0, [], -1) := ⟨0, by norm_num, fun _ _ => by simp⟩
  obtain ⟨h, prim, all⟩ := Static.enumerate (pred := Certified W eval) floors blank
  let x (i : ℕ) := h i.unpair.1
  have eff : Computable x := (prim.comp (Primrec.fst.comp Primrec.unpair)).to_comp
  obtain ⟨pick, calcPick, ok⟩ := choose_re
    (p := fun z : ℕ × ℕ => fun n => max z.2 (x z.1).1 ≤ n ∧ Ready P (x z.1) z.1 n)
    (recognizable comp eff) (fun z => available P (x z.1) z.1 _)
  let first := blockStart (fun i s => pick (i, s))
  let d (i) := pick (i, first i)
  have start : Computable first :=
    blockStart_computable (last := fun i s => pick (i, s)) calcPick
  have bound (i) : max (first i) (x i).1 ≤ d i := (ok (i, first i)).1
  have ordered : StrictMono d :=
    strictMono_nat_of_lt_succ fun i => (le_max_left ..).trans (bound (i + 1))
  refine ⟨x, d, eff, calcPick.comp (Computable.id.pair start), fun i => ?_, ?_, ordered,
    fun i => (le_max_right ..).trans (bound i), fun i => (ok (i, first i)).2⟩
  · exact (all _).mpr ⟨_, rfl⟩
  intro u hu N
  obtain ⟨k, rfl⟩ := (all u).mp hu
  exact ⟨Nat.pair k N, Nat.right_le_pair .., by simp [x]⟩

end Rati.LogicalInduction.Universal.Effective.Sweep
