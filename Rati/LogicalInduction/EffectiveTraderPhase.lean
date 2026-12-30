/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderGame

/-!
# Forcing a large settlement from a small reserve premium

Start with one unit plus `2^-a`. While capital is `C`, short `H` shares
as soon as the discount `d` satisfies `H * d ≤ C - 1`, then stop.
Otherwise buy `C` shares. The all-true continuation always retains at
least one unit. A short sale makes the other settlement reach the target.

During uninterrupted purchases the fraction `(C - 1) / C` grows by a
factor of at least `1 + 1 / (2H)` each round. It starts at or above
`2^-(a+1)`, doubles every `2H` rounds and can never reach one.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

open scoped Groups.Program
open Groups.Program (le_prim add_prim sub_prim mul_prim)

private def opening (a : ℕ) : ℚ := 1 + (1 / 2 : ℚ) ^ a

private def advance (H : ℕ) (d : ℚ) (old : Option ℚ) : Option ℚ :=
  old.bind fun c => if (H : ℚ) * d ≤ c - 1 then none else some (c + c * d)

private def active (H a : ℕ) (s : List ℚ) : Option ℚ :=
  s.foldr (advance H) (some (opening a))

/-- Buy with all current capital until a short sale of `H` shares can
be financed from the surplus over one. After selling, place no orders. -/
def phase (H a : ℕ) : Rule := fun s d =>
  Option.casesOn (active H a s) 0 fun c =>
    if (H : ℚ) * d ≤ c - 1 then -(H : ℚ) else c

private theorem active_cons (H a : ℕ) (s : List ℚ) (d : ℚ) :
    active H a (d :: s) = advance H d (active H a s) := rfl

private theorem phase_live {H a : ℕ} {s : List ℚ} {c : ℚ} (live : active H a s = some c)
    (d : ℚ) : phase H a s d = if (H : ℚ) * d ≤ c - 1 then -(H : ℚ) else c := by
  unfold phase
  rw [live]

private theorem active_capital {H a : ℕ} {s : List ℚ} {c : ℚ}
    (live : active H a s = some c) : capital (opening a) (phase H a) s = c := by
  induction s generalizing c with
  | nil => exact Option.some.inj live
  | cons d s ih =>
    rw [active_cons, advance, Option.bind_eq_some_iff] at live
    obtain ⟨old, openBefore, eq⟩ := live
    split at eq
    · contradiction
    next expensive =>
      rw [capital, ih openBefore, phase_live openBefore, ite_eq_right expensive]
      exact Option.some.inj eq

private theorem phase_step (H a : ℕ) (pos : 0 < H) (s : List ℚ) (d : ℚ)
    (reserve : 1 ≤ capital (opening a) (phase H a) s) (nn : 0 ≤ d) :
    1 ≤ capital (opening a) (phase H a) (d :: s) ∧ 0 ≤ branch (opening a) (phase H a) s d := by
  unfold branch
  rw [capital]
  cases live : active H a s with
  | none =>
    have flat : phase H a s d = 0 := by unfold phase; rw [live]
    rw [flat]
    constructor <;> linarith
  | some c =>
    have eq := active_capital live
    rw [eq] at reserve
    rw [eq, phase_live live]
    split
    · next cheap =>
      have hp : (0 : ℚ) < H := by exact_mod_cast pos
      constructor <;> linarith
    · have gain := mul_nonneg (zero_le_one.trans reserve) nn
      constructor <;> linarith

theorem phase_retain (H a : ℕ) (pos : 0 < H) (s : List ℚ) (valid : Valid s) :
    1 ≤ capital (1 + (1 / 2 : ℚ) ^ a) (phase H a) s := by
  induction s with
  | nil =>
    rw [capital]
    exact le_add_of_nonneg_right (by positivity)
  | cons d s ih =>
    exact (phase_step H a pos s d (ih (fun _ h => valid _ (List.mem_cons_of_mem d h)))
      (valid d List.mem_cons_self).1).1

theorem phase_safe (H a : ℕ) (pos : 0 < H) :
    Solvent (1 + (1 / 2 : ℚ) ^ a) (phase H a) := by
  refine ⟨by positivity, fun s valid d nn _ => ?_⟩
  obtain ⟨kept, safe⟩ := phase_step H a pos s d (phase_retain H a pos s valid) nn
  exact ⟨zero_le_one.trans kept, safe⟩

private def fraction (c : ℚ) : ℚ := (c - 1) / c

private def factor (H : ℕ) : ℚ := 1 + 1 / (2 * (H : ℚ))

private theorem start_fraction (a : ℕ) : (1 / 2 : ℚ) ^ (a + 1) ≤ fraction (opening a) := by
  have small : (1 / 2 : ℚ) ^ a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have pos : 0 < (1 / 2 : ℚ) ^ a := by positivity
  rw [fraction, opening, pow_succ, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left small pos.le]

private theorem grow {H : ℕ} {c d : ℚ} (pos : 0 < H) (kept : 1 ≤ c)
    (nn : 0 ≤ d) (small : d ≤ 1) (expensive : c - 1 < (H : ℚ) * d) :
    fraction c * factor H ≤ fraction (c + c * d) := by
  have cp : 0 < c := zero_lt_one.trans_le kept
  have hp : (0 : ℚ) < H := by exact_mod_cast pos
  have bound : (c - 1) * (1 + d) ≤ 2 * H * d := by
    have le := mul_le_mul_of_nonneg_left (show 1 + d ≤ 2 by linarith) (sub_nonneg.mpr kept)
    linarith
  rw [show c + c * d = c * (1 + d) by ring]
  unfold fraction factor
  field_simp
  linarith only [bound]

private theorem below_growth (H a : ℕ) (pos : 0 < H) (s : List ℚ) (valid : Valid s)
    (low : Below (opening a) (phase H a) H s) :
    active H a s = some (capital (opening a) (phase H a) s) ∧
    (1 / 2 : ℚ) ^ (a + 1) * factor H ^ s.length ≤
      fraction (capital (opening a) (phase H a) s) := by
  induction s with
  | nil => exact ⟨rfl, by simpa [capital] using start_fraction a⟩
  | cons d s ih =>
    have past : Valid s := fun _ h => valid _ (List.mem_cons_of_mem d h)
    obtain ⟨nn, small⟩ := valid d List.mem_cons_self
    obtain ⟨live, growth⟩ := ih past low.1
    let c := capital (opening a) (phase H a) s
    have expensive : ¬ (H : ℚ) * d ≤ c - 1 := by
      intro cheap
      have lowBranch := low.2.2
      have kept : 1 ≤ capital (opening a) (phase H a) (d :: s) :=
        phase_retain H a pos _ valid
      rw [branch, phase_live live, ite_eq_left cheap] at lowBranch
      linarith
    have bought : capital (opening a) (phase H a) (d :: s) = c + c * d := by
      rw [capital, phase_live live, ite_eq_right expensive]
    rw [bought, active_cons, advance, live, Option.bind_some, ite_eq_right expensive]
    refine ⟨rfl, ?_⟩
    rw [List.length_cons, pow_succ (factor H), ← mul_assoc]
    have fp : 0 ≤ factor H := by unfold factor; positivity
    exact (mul_le_mul_of_nonneg_right growth fp).trans
      (grow pos (phase_retain H a pos s past) nn small (lt_of_not_ge expensive))

private theorem doubles (H : ℕ) (pos : 0 < H) :
    (2 : ℚ) ≤ factor H ^ (2 * H) := by
  have hp : (0 : ℚ) < H := by exact_mod_cast pos
  have step : (0 : ℚ) < 1 / (2 * H) := by positivity
  apply le_trans _ (one_add_mul_le_pow (show (-2 : ℚ) ≤ 1 / (2 * H) by linarith) (2 * H))
  push_cast
  field_simp
  linarith

/-- Every valid path up to the deadline has a settlement reaching the target. -/
theorem phase_forces (H a : ℕ) (pos : 0 < H) :
    Forces (1 + (1 / 2 : ℚ) ^ a) (phase H a) H (2 * H * (a + 1)) := by
  intro s valid length low
  have growth := (below_growth H a pos s valid low).2
  rw [length, pow_mul] at growth
  have large : 1 ≤ fraction (capital (opening a) (phase H a) s) := by
    calc
      (1 : ℚ) = (1 / 2 : ℚ) ^ (a + 1) * 2 ^ (a + 1) := by rw [← mul_pow]; norm_num
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (doubles H pos) (a + 1)) (by positivity)).trans growth
  have cp : 0 < capital (opening a) (phase H a) s :=
    zero_lt_one.trans_le (phase_retain H a pos s valid)
  rw [fraction, le_div_iff₀ cp] at large
  linarith

private theorem opening_prim : Primrec opening := by
  have premium : Primrec fun a : ℕ => (1 / 2 : ℚ) ^ a := by
    refine (Primrec.nat_rec₁ (1 : ℚ)
      (mul_prim.comp₂ Primrec₂.right (Primrec₂.const (1 / 2)))).of_eq ?_
    intro a
    induction a with
    | zero => exact (pow_zero _).symm
    | succ a ih => rw [pow_succ, ← ih]
  exact add_prim.comp (.const 1) premium

private theorem sale_prim {α : Type*} [Primcodable α] {H : α → ℕ} {d c : α → ℚ}
    (target : Primrec H) (discount : Primrec d) (cash : Primrec c) :
    PrimrecPred fun x => (H x : ℚ) * d x ≤ c x - 1 :=
  le_prim.comp (mul_prim.comp (natCast_prim.comp target) discount) (sub_prim.comp cash (.const 1))

open Primrec in
private theorem advance_prim :
    Primrec₂ fun H : ℕ => fun x : ℚ × Option ℚ => advance H x.1 x.2 := by
  let next (p : ℕ × ℚ × Option ℚ) (c : ℚ) :=
    if (p.1 : ℚ) * p.2.1 ≤ c - 1 then none else some (c + c * p.2.1)
  have target : Primrec fun x : (ℕ × ℚ × Option ℚ) × ℚ => x.1.1 := fst.comp fst
  have price : Primrec fun x : (ℕ × ℚ × Option ℚ) × ℚ => x.1.2.1 :=
    fst.comp (snd.comp fst)
  have step : Primrec₂ next :=
    Primrec.ite (sale_prim target price snd) (const none)
      (option_some.comp (add_prim.comp snd (mul_prim.comp snd price)))
  exact option_bind (snd.comp snd) step

open Primrec in
/-- A single primitive recursive program, uniform in the target and premium,
computes the order from the reversed history and current discount. -/
theorem phase_prim :
    Primrec (fun x : (ℕ × ℕ) × List ℚ × ℚ => phase x.1.1 x.1.2 x.2.1 x.2.2) := by
  let Input := (ℕ × ℕ) × List ℚ × ℚ
  have height : Primrec fun x : Input => x.1.1 := fst.comp fst
  have step : Primrec₂ fun x : Input => fun p : ℚ × Option ℚ => advance x.1.1 p.1 p.2 :=
    advance_prim.comp (height.comp fst) snd
  have state : Primrec fun x : Input => active x.1.1 x.1.2 x.2.1 :=
    list_foldr (fst.comp snd) (option_some.comp (opening_prim.comp (snd.comp fst))) step
  let action (x : Input) (c : ℚ) := if (x.1.1 : ℚ) * x.2.2 ≤ c - 1 then -(x.1.1 : ℚ) else c
  have negative : Primrec (fun n : ℕ => -(n : ℚ)) :=
    (sub_prim.comp (const 0) natCast_prim).of_eq fun _ => zero_sub _
  have order : Primrec₂ action :=
    Primrec.ite (sale_prim (height.comp fst) (snd.comp (snd.comp fst)) snd)
      (negative.comp (height.comp fst)) snd
  exact option_casesOn state (const 0) order

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
