/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderGame

/-!
# Locally constant rounding for a single diagonal order

Fix a rule and its synthetic history. Try rational discounts in code
order. Accept a discount when the error in the trade's proceeds passes
a quadratic test. Its boundary has no rational points for a positive
budget. Consequently each test is locally constant, even if the rule
itself is discontinuous.

The actual discount always passes on the unit interval. This gives
a primitive recursive search bound. Only the tests through the first
success matter for local constancy.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

open scoped Groups.Program
open Encodable (encode)

namespace Rounding

/-- Unused rational codes repeat zero. -/
def candidate (i : ℕ) : ℚ := (Encodable.decode (α := ℚ) i).getD 0

theorem candidate_encode (d : ℚ) : candidate (encode d) = d := by
  simp [candidate]

/-- Arithmetic check given the proposed discount and order size. -/
abbrev fits (q d e a : ℚ) : Prop :=
  0 ≤ e ∧ e ≤ 1 ∧ 2 * (a * (d - e)) ^ 2 ≤ q ^ 2

/-- The order is evaluated at the candidate, which is fixed as `d` varies. -/
def test (f : Rule) (q : ℚ) (s : List ℚ) (d : ℚ) (i : ℕ) : Prop :=
  fits q d (candidate i) (f s (candidate i))

instance (f : Rule) (q : ℚ) (s : List ℚ) (d : ℚ) (i : ℕ) :
    Decidable (test f q s d i) := by unfold test; infer_instance

/-- After `n` steps this counter gives the first success or `n` itself. -/
def scan (f : Rule) (q : ℚ) (s : List ℚ) (d : ℚ) : ℕ → ℕ :=
  Nat.rec 0 (fun _ i => if test f q s d i then i else i + 1)

def first (f : Rule) (q : ℚ) (s : List ℚ) (d : ℚ) : ℕ :=
  scan f q s d (encode d)

variable {f : Rule} {s : List ℚ} {q d : ℚ}

theorem scan_spec (f : Rule) (q : ℚ) (s : List ℚ) (d : ℚ) (n : ℕ) :
    (test f q s d (scan f q s d n) ∨ scan f q s d n = n) ∧
      ∀ i < scan f q s d n, ¬ test f q s d i := by
  induction n with
  | zero => exact ⟨Or.inr rfl, fun i h => (Nat.not_lt_zero i h).elim⟩
  | succ n ih =>
    let i := scan f q s d n
    have step : scan f q s d (n + 1) = if test f q s d i then i else i + 1 := rfl
    rw [step]
    split
    · next yes => exact ⟨Or.inl yes, ih.2⟩
    · next no =>
      refine ⟨Or.inr (congrArg Nat.succ (ih.1.resolve_left no)), fun j hj => ?_⟩
      rcases (Nat.le_of_lt_succ hj).lt_or_eq with lt | rfl
      · exact ih.2 j lt
      exact no

theorem first_spec (f : Rule) (q : ℚ) (s : List ℚ) (lo : 0 ≤ d) (hi : d ≤ 1) :
    test f q s d (first f q s d) ∧ ∀ i < first f q s d, ¬ test f q s d i := by
  obtain ⟨h, lt⟩ := scan_spec f q s d (encode d)
  refine ⟨?_, lt⟩
  rcases h with done | eq
  · exact done
  · rw [first, eq]
    simp [test, fits, candidate_encode, lo, hi, sq_nonneg]

end Rounding

open Rounding

/-- Replace the current discount by the earliest candidate whose trade
has sufficiently small pricing error. -/
def round (f : Rule) (q : ℚ) (s : List ℚ) (d : ℚ) : ℚ :=
  candidate (first f q s d)

theorem round_spec (f : Rule) (s : List ℚ) {q d : ℚ}
    (pos : 0 < q) (lo : 0 ≤ d) (hi : d ≤ 1) :
    0 ≤ round f q s d ∧ round f q s d ≤ 1 ∧
      |f s (round f q s d) * (d - round f q s d)| ≤ q := by
  obtain ⟨low, high, small⟩ := (first_spec f q s lo hi).1
  refine ⟨low, high, ?_⟩
  have bound : (f s (round f q s d) * (d - round f q s d)) ^ 2 ≤ q ^ 2 := by
    apply le_trans _ small
    exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
  simpa [abs_of_pos pos] using sq_le_sq.mp bound

namespace Rounding

variable {q d : ℚ}

/-- A tie would give a rational square root of two. -/
theorem no_tie (pos : 0 < q) (x : ℚ) : 2 * x ^ 2 ≠ q ^ 2 := by
  intro eq
  have nonsquare : ¬ IsSquare (2 : ℚ) := by
    rw [Rat.isSquare_ofNat_iff]
    rintro ⟨n, hn⟩
    rcases le_or_gt n 1 with le | gt
    · have := Nat.mul_le_mul le le
      omega
    · have ge : 2 ≤ n := gt
      have := Nat.mul_le_mul ge ge
      omega
  apply nonsquare
  refine ⟨2 * x / q, ?_⟩
  field_simp
  linarith

/-- On the unit interval a single test changes by at most `4 * a ^ 2`
times the movement of the actual discount. -/
theorem movement {x e : ℚ} (a : ℚ) (lo : 0 ≤ d) (hi : d ≤ 1)
    (el : 0 ≤ e) (eh : e ≤ 1) (xl : 0 ≤ x) (xh : x ≤ 1) :
    |2 * (a * (x - e)) ^ 2 - 2 * (a * (d - e)) ^ 2| ≤ 4 * a ^ 2 * |x - d| := by
  have factor : |x + d - 2 * e| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ = |2 * a ^ 2 * (x - d) * (x + d - 2 * e)| := by congr 1; ring
    _ = 2 * a ^ 2 * |x - d| * |x + d - 2 * e| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * a ^ 2)]
    _ ≤ 2 * a ^ 2 * |x - d| * 2 := mul_le_mul_of_nonneg_left factor (by positivity)
    _ = _ := by ring

/-- A positive radius preserves the result of one candidate test. -/
theorem test_local (f : Rule) (s : List ℚ) (pos : 0 < q) (lo : 0 ≤ d) (hi : d ≤ 1)
    (i : ℕ) : ∃ δ : ℚ, 0 < δ ∧ ∀ x : ℚ, 0 ≤ x → x ≤ 1 → |x - d| ≤ δ →
      (test f q s x i ↔ test f q s d i) := by
  let e := candidate i
  by_cases ok : 0 ≤ e ∧ e ≤ 1
  · obtain ⟨el, eh⟩ := ok
    let a := f s e
    let cost (x : ℚ) := 2 * (a * (x - e)) ^ 2
    have ne : cost d ≠ q ^ 2 := no_tie pos _
    let δ := |cost d - q ^ 2| / (4 * a ^ 2 + 1)
    have den : 0 < 4 * a ^ 2 + 1 := by positivity
    have dp : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) den
    refine ⟨δ, dp, fun x xl xh close => ?_⟩
    have small : |cost x - cost d| < |cost d - q ^ 2| := calc
      _ ≤ 4 * a ^ 2 * |x - d| := movement a lo hi el eh xl xh
      _ ≤ 4 * a ^ 2 * δ := mul_le_mul_of_nonneg_left close (by positivity)
      _ < (4 * a ^ 2 + 1) * δ := by linarith only [dp]
      _ = _ := mul_div_cancel₀ _ den.ne'
    change (0 ≤ e ∧ e ≤ 1 ∧ cost x ≤ q ^ 2) ↔ (0 ≤ e ∧ e ≤ 1 ∧ cost d ≤ q ^ 2)
    simp only [el, eh, true_and]
    rcases ne.lt_or_gt with lt | gt
    · rw [abs_of_neg (sub_neg.mpr lt)] at small
      exact iff_of_true (by linarith only [(abs_lt.mp small).2]) lt.le
    · rw [abs_of_pos (sub_pos.mpr gt)] at small
      exact iff_of_false (by linarith only [(abs_lt.mp small).1]) gt.not_ge
  · refine ⟨1, zero_lt_one, fun x _ _ _ => ?_⟩
    exact iff_of_false (fun h => ok ⟨h.1, h.2.1⟩) (fun h => ok ⟨h.1, h.2.1⟩)

/-- Preserve every decision in a finite initial segment with a common radius. -/
theorem prefix_local (f : Rule) (s : List ℚ) (pos : 0 < q) (lo : 0 ≤ d) (hi : d ≤ 1)
    (n : ℕ) : ∃ δ : ℚ, 0 < δ ∧ ∀ x : ℚ, 0 ≤ x → x ≤ 1 → |x - d| ≤ δ →
      ∀ i ≤ n, test f q s x i ↔ test f q s d i := by
  induction n with
  | zero =>
    obtain ⟨δ, dp, stable⟩ := test_local f s pos lo hi 0
    refine ⟨δ, dp, fun x xl xh close i le => ?_⟩
    rw [Nat.eq_zero_of_le_zero le]
    exact stable x xl xh close
  | succ n ih =>
    obtain ⟨δ, dp, past⟩ := ih
    obtain ⟨ε, ep, last⟩ := test_local f s pos lo hi (n + 1)
    refine ⟨min δ ε, lt_min dp ep, fun x xl xh close i le => ?_⟩
    obtain ⟨left, right⟩ := le_min_iff.mp close
    rcases le.lt_or_eq with lt | rfl
    · exact past x xl xh left i (Nat.le_of_lt_succ lt)
    exact last x xl xh right

end Rounding

/-- The same candidate wins throughout a rational neighborhood. The search
bounds can vary there because only the first successful prefix matters. -/
theorem round_local (f : Rule) (s : List ℚ) {q d : ℚ}
    (pos : 0 < q) (lo : 0 ≤ d) (hi : d ≤ 1) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ x : ℚ, 0 ≤ x → x ≤ 1 → |x - d| ≤ δ →
      round f q s x = round f q s d := by
  obtain ⟨δ, dp, keep⟩ := prefix_local f s pos lo hi (first f q s d)
  refine ⟨δ, dp, fun x xl xh close => congrArg candidate ?_⟩
  have same := keep x xl xh close
  obtain ⟨dx, before⟩ := first_spec f q s lo hi
  obtain ⟨xx, earlier⟩ := first_spec f q s xl xh
  rcases lt_trichotomy (first f q s x) (first f q s d) with lt | eq | gt
  · exact (before _ lt ((same _ lt.le).mp xx)).elim
  · exact eq
  exact (earlier _ gt ((same _ le_rfl).mpr dx)).elim

namespace Rounding

open Groups.Program (le_prim sub_prim mul_prim)

theorem candidate_prim : Primrec candidate :=
  Primrec.option_getD.comp Primrec.decode (.const 0)

private abbrev Trial := ℚ × ℚ × ℕ × ℚ
private abbrev Input := ℚ × List ℚ × ℚ

/-- The arithmetic update takes the rule's output as an additional input. -/
private def advance (x : Trial) :=
  if fits x.1 x.2.1 (candidate x.2.2.1) x.2.2.2 then x.2.2.1 else x.2.2.1 + 1

open Primrec in
private theorem advance_prim : Primrec advance := by
  have q : Primrec (fun x : Trial => x.1) := fst
  have i : Primrec (fun x : Trial => x.2.2.1) := fst.comp (snd.comp snd)
  have e := candidate_prim.comp i
  have pay := mul_prim.comp (snd.comp (snd.comp snd)) (sub_prim.comp (fst.comp snd) e)
  have check : PrimrecPred fun x : Trial =>
      fits x.1 x.2.1 (candidate x.2.2.1) x.2.2.2 := by
    simp only [fits, pow_two]
    exact (le_prim.comp (const 0) e).and ((le_prim.comp e (const 1)).and
      (le_prim.comp (mul_prim.comp (const 2) (mul_prim.comp pay pay)) (mul_prim.comp q q)))
  exact Primrec.ite check i (Primrec.succ.comp i)

private def step (f : Rule) (x : Input) (y : ℕ × ℕ) : ℕ :=
  advance (x.1, x.2.2, y.2, f x.2.1 (candidate y.2))

private theorem scan_eq (f : Rule) (x : Input) :
    Nat.rec 0 (fun n i => step f x (n, i)) (encode x.2.2) = first f x.1 x.2.1 x.2.2 :=
  rfl

open Primrec in
private theorem step_prim {f : Rule} (hf : Primrec₂ f) : Primrec₂ (step f) := by
  have i : Primrec (fun x : Input × ℕ × ℕ => x.2.2) := snd.comp snd
  have d := snd.comp (snd.comp (fst (α := Input) (β := ℕ × ℕ)))
  have a := hf.comp (fst.comp (snd.comp fst)) (candidate_prim.comp i)
  exact (advance_prim.comp ((fst.comp fst).pair (d.pair (i.pair a)))).to₂

open Computable in
private theorem step_comp {f : Rule} (hf : Computable₂ f) : Computable₂ (step f) := by
  have i : Computable (fun x : Input × ℕ × ℕ => x.2.2) := snd.comp snd
  have d := snd.comp (snd.comp (fst (α := Input) (β := ℕ × ℕ)))
  have a := hf.comp (fst.comp (snd.comp fst)) (candidate_prim.to_comp.comp i)
  exact (advance_prim.to_comp.comp ((fst.comp fst).pair (d.pair (i.pair a)))).to₂

end Rounding

/-- The rounding algorithm is primitive recursive jointly in the budget,
synthetic history and observed discount when the rule is primitive recursive. -/
theorem round_prim {f : Rule} (hf : Primrec₂ f) :
    Primrec (fun x : ℚ × List ℚ × ℚ => round f x.1 x.2.1 x.2.2) := by
  have bound : Primrec (fun x : Input => encode x.2.2) :=
    Primrec.encode.comp (Primrec.snd.comp Primrec.snd)
  have run := Primrec.nat_rec' bound (.const 0) (step_prim hf)
  exact candidate_prim.comp (run.of_eq (scan_eq f))

/-- The same algorithm preserves computability. -/
theorem round_comp {f : Rule} (hf : Computable₂ f) :
    Computable (fun x : ℚ × List ℚ × ℚ => round f x.1 x.2.1 x.2.2) := by
  have bound : Computable (fun x : Input => encode x.2.2) :=
    Computable.encode.comp (Computable.snd.comp Computable.snd)
  have run := Computable.nat_rec bound (.const 0) (step_comp hf)
  exact candidate_prim.to_comp.comp (run.of_eq (scan_eq f))

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
