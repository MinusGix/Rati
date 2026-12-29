/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderSubsequence

/-!
# Positive rational costs with no computable fast subsequence

Give date `n` a baseline of `2^-(n+2)`. Program `e` controls a further
`2^-(e+2)`. It can add this amount to at most one date, its output on
input `e+2`, provided that date is greater than `e`. Both budgets together
sum to at most one.

At any fixed date only finitely many programs matter. The bounded
simulations give increasing rational approximations that eventually
become exact. Every computable strictly increasing selector defeats
its own proposed geometric bound at the input assigned to its code.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal

open Encodable Denumerable Finset
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln evaln_complete evaln_mono exists_code)
open scoped Groups.Program
open Groups.Program (add_prim mul_prim le_prim)

private def mass (k : ℕ) : ℚ := (1 / 2 : ℚ) ^ (k + 2)

private def charge (result : Option ℕ) (n e : ℕ) : ℚ :=
  if result = some n then mass e else 0

private def simulate (s e : ℕ) : Option ℕ :=
  evaln s (ofNat Code e) (e + 2)

private noncomputable def result (e : ℕ) : Option ℕ := by
  classical
  exact ((ofNat Code e).eval (e + 2)).toOption

/-- The cost visible at date `n` with simulation budget `s`. -/
def spikeStage (n s : ℕ) : ℚ :=
  mass n + ∑ e ∈ range n, charge (simulate s e) n e

/-- The final cost uses all outputs of the finitely many eligible programs. -/
noncomputable def spikes (n : ℕ) : ℚ :=
  mass n + ∑ e ∈ range n, charge (result e) n e

private theorem mass_pos (k : ℕ) : 0 < mass k := by
  unfold mass
  positivity

private theorem mass_sum (N : ℕ) : ∑ k ∈ range N, mass k < 1 / 2 := by
  have eq : (∑ k ∈ range N, mass k) + 2 * mass N = 1 / 2 := by
    induction N with
    | zero => norm_num [mass]
    | succ n ih =>
      have step : mass (n + 1) = mass n * (1 / 2) := pow_succ _ (n + 2)
      rw [sum_range_succ, step]
      linarith
  linarith [mass_pos N]

private theorem charge_nn (r : Option ℕ) (n e : ℕ) : 0 ≤ charge r n e := by
  unfold charge
  split
  · exact (mass_pos e).le
  exact le_rfl

theorem spikes_pos (n : ℕ) : 0 < spikes n :=
  add_pos_of_pos_of_nonneg (mass_pos n) (sum_nonneg fun _ _ => charge_nn ..)

theorem spikes_lt_half (n : ℕ) : spikes n < 1 / 2 := by
  apply lt_of_le_of_lt _ (mass_sum (n + 1))
  rw [sum_range_succ, add_comm]
  unfold spikes
  apply add_le_add le_rfl
  refine sum_le_sum fun e _ => ?_
  unfold charge
  split
  · exact le_rfl
  exact (mass_pos e).le

private theorem charge_once (e N : ℕ) :
    ∑ n ∈ range N, charge (result e) n e ≤ mass e := by
  unfold charge
  cases result e with
  | none => simpa using (mass_pos e).le
  | some n =>
    simp only [Option.some.injEq, sum_ite_eq]
    split
    · exact le_rfl
    exact (mass_pos e).le

theorem spikes_sum_le_one (N : ℕ) : ∑ n ∈ range N, spikes n ≤ 1 := by
  have extra : (∑ n ∈ range N, ∑ e ∈ range n, charge (result e) n e) ≤
      ∑ e ∈ range N, mass e := by
    calc
      _ ≤ ∑ n ∈ range N, ∑ e ∈ range N, charge (result e) n e :=
        sum_le_sum fun n hn => sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hn).le)
          (fun _ _ _ => charge_nn ..)
      _ = ∑ e ∈ range N, ∑ n ∈ range N, charge (result e) n e := sum_comm
      _ ≤ _ := sum_le_sum fun _ _ => charge_once ..
  unfold spikes
  rw [sum_add_distrib]
  linarith [mass_sum N]

theorem spikes_cost : FiniteCost spikes :=
  ⟨fun n => (spikes_pos n).le, 1, spikes_sum_le_one⟩

private theorem result_iff (e n : ℕ) :
    result e = some n ↔ n ∈ (ofNat Code e).eval (e + 2) := by
  classical
  exact Part.toOption_eq_some_iff

/-- Each program that returns a sufficiently late date forces a charge there. -/
theorem spikes_at_output {c : Code} {n : ℕ} (late : encode c < n)
    (out : n ∈ c.eval (encode c + 2)) :
    (1 / 2 : ℚ) ^ (encode c + 2) < spikes n := by
  have hit : result (encode c) = some n := (result_iff _ _).mpr (by simpa using out)
  have le := single_le_sum (f := fun e => charge (result e) n e)
    (fun e _ => charge_nn ..) (mem_range.mpr late)
  have paid : charge (result (encode c)) n (encode c) = mass (encode c) := ite_eq_left hit
  rw [paid] at le
  exact lt_of_le_of_lt le (lt_add_of_pos_left _ (mass_pos n))

/-- Shifting the input to the program forces arbitrarily late violations
even of the larger bound `2^-k`. The selector need only satisfy `k ≤ f k`. -/
theorem spikes_often {f : ℕ → ℕ} (comp : Computable f) (late : ∀ k, k ≤ f k) (m : ℕ) :
    ∃ k ≥ m, (1 / 2 : ℚ) ^ k < spikes (f k) := by
  have shifted : Computable (fun i => f (i + m)) :=
    comp.comp (Primrec.nat_add.to_comp.comp .id (.const m))
  obtain ⟨c, eq⟩ := exists_code.mp (Partrec.nat_iff.mp shifted)
  let k := encode c + 2 + m
  have after : encode c < f k := lt_of_lt_of_le (by dsimp [k]; omega) (late k)
  have high := spikes_at_output (c := c) after (by rw [eq]; simp [k])
  exact ⟨k, Nat.le_add_left .., lt_of_le_of_lt
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right ..)) high⟩

theorem spikes_not_fast : ¬ Fast spikes := by
  rintro ⟨f, comp, inc, low⟩
  obtain ⟨k, _, high⟩ := spikes_often comp inc.id_le 0
  exact high.not_ge ((low k).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))

private theorem mass_prim : Primrec mass := by
  have powers : Primrec fun k : ℕ => (1 / 2 : ℚ) ^ k := by
    refine (Primrec.nat_rec₁ (1 : ℚ)
      (mul_prim.comp₂ Primrec₂.right (Primrec₂.const (1 / 2)))).of_eq ?_
    intro k
    induction k with
    | zero => exact (pow_zero _).symm
    | succ k ih => rw [pow_succ, ← ih]
  exact powers.comp (Primrec.nat_add.comp .id (.const 2))

open Primrec in
private theorem simulate_prim : Primrec₂ simulate :=
  Code.primrec_evaln.comp ((fst.pair ((Primrec.ofNat Code).comp snd)).pair
    (nat_add.comp snd (const 2)))

open Primrec in
theorem spikeStage_prim : Primrec₂ spikeStage := by
  let term (p : ℕ × ℕ) (e : ℕ) := charge (simulate p.2 e) p.1 e
  have ct : Primrec₂ term :=
    Primrec.ite (Primrec.eq.comp (simulate_prim.comp (snd.comp fst) snd)
      (option_some.comp (fst.comp fst))) (mass_prim.comp snd) (const 0)
  let step (p : ℕ × ℕ) (x : ℕ × ℚ) := x.2 + term p x.1
  have cs : Primrec₂ step := add_prim.comp (snd.comp snd) (ct.comp fst (fst.comp snd))
  have total : Primrec₂ fun p i => ∑ e ∈ range i, term p e := by
    refine (Primrec.nat_rec (const (0 : ℚ)) cs).of_eq fun p i => ?_
    induction i with
    | zero => simp
    | succ i ih => rw [sum_range_succ, ← ih]
  exact add_prim.comp (mass_prim.comp fst) (total.comp Primrec.id fst)

theorem spikeStage_mono (n : ℕ) : Monotone (spikeStage n) := by
  intro s t le
  refine add_le_add le_rfl (sum_le_sum fun e _ => ?_)
  by_cases hit : simulate s e = some n
  · have late : simulate t e = some n := evaln_mono le hit
    simp only [charge, hit, late, ↓reduceIte, le_refl]
  · exact (ite_eq_right hit).trans_le (charge_nn ..)

private theorem simulate_stable (e : ℕ) : ∃ S, ∀ s ≥ S, simulate s e = result e := by
  cases out : result e with
  | none =>
    refine ⟨0, fun s _ => ?_⟩
    cases hit : simulate s e with
    | none => rfl
    | some n =>
      have yes := (result_iff e n).mpr (Code.evaln_sound hit)
      rw [out] at yes
      contradiction
  | some n =>
    obtain ⟨S, seen⟩ := evaln_complete.mp ((result_iff e n).mp out)
    exact ⟨S, fun s le => evaln_mono le seen⟩

theorem spikeStage_stable (n : ℕ) : ∃ S, ∀ s ≥ S, spikeStage n s = spikes n := by
  choose T stable using simulate_stable
  refine ⟨(range n).sup T, fun s late => ?_⟩
  apply congrArg (mass n + ·)
  refine sum_congr rfl fun e he => ?_
  rw [stable e s ((le_sup (f := T) he).trans late)]

theorem spikeStage_le (n s : ℕ) : spikeStage n s ≤ spikes n := by
  obtain ⟨S, done⟩ := spikeStage_stable n
  exact ((spikeStage_mono n) (le_max_left s S)).trans_eq (done _ (le_max_right ..))

/-- The strict lower cut is recognizable by waiting for a finite witness. -/
theorem spikes_lower_re : REPred (fun p : ℕ × ℚ => p.2 < spikes p.1) := by
  have above : PrimrecRel (fun a b : ℚ => b < a) := le_prim.not.of_eq fun _ _ => not_le
  refine re_iff_exists_prim.mpr ⟨fun p s => p.2 < spikeStage p.1 s,
    above.comp (spikeStage_prim.comp (Primrec.fst.comp .fst) .snd) (Primrec.snd.comp .fst),
    fun p => ?_⟩
  obtain ⟨S, done⟩ := spikeStage_stable p.1
  exact ⟨fun h => ⟨S, h.trans_eq (done S le_rfl).symm⟩,
    fun ⟨s, h⟩ => h.trans_le (spikeStage_le _ s)⟩

/-- Exact stabilization even allows a successful test at equality. -/
theorem spikes_lower_closed_re : REPred (fun p : ℕ × ℚ => p.2 ≤ spikes p.1) := by
  refine re_iff_exists_prim.mpr ⟨fun p s => p.2 ≤ spikeStage p.1 s,
    le_prim.comp (Primrec.snd.comp .fst) (spikeStage_prim.comp (Primrec.fst.comp .fst) .snd),
    fun p => ?_⟩
  obtain ⟨S, done⟩ := spikeStage_stable p.1
  exact ⟨fun h => ⟨S, h.trans_eq (done S le_rfl).symm⟩,
    fun ⟨s, h⟩ => h.trans (spikeStage_le _ s)⟩

/-- A recognizer for the other strict cut would select a fast subsequence. -/
theorem spikes_upper_not_re : ¬ REPred (fun p : ℕ × ℚ => spikes p.1 < p.2) := by
  intro test
  apply spikes_not_fast
  apply fast_of_small_re test
  intro ε pos m
  obtain ⟨n, late, small⟩ := spikes_cost.small m pos
  exact ⟨n, late, small n le_rfl⟩

theorem spikes_not_computable : ¬ Computable spikes :=
  fun comp => spikes_not_fast (fast_of_computable comp spikes_cost)

/-- A second upper test, allowing equality, would recognize the graph
of the function and compute the value at every date by search. -/
theorem spikes_upper_closed_not_re : ¬ REPred (fun p : ℕ × ℚ => spikes p.1 ≤ p.2) := by
  intro upper
  have graph : REPred (fun p : ℕ × ℚ => p.2 = spikes p.1) :=
    (re_and spikes_lower_closed_re upper).of_eq fun _ => le_antisymm_iff.symm
  obtain ⟨f, comp, eq⟩ := choose_re (p := fun n q => q = spikes n) graph (fun _ => ⟨_, rfl⟩)
  exact spikes_not_computable (comp.of_eq eq)

end Rati.LogicalInduction.Universal.Effective.Diagonal
