/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSignalPublish
import Rati.LogicalInduction.EffectiveSignalTransfer

/-!
# Simultaneous protection with infinitely many possible answers

Two affine transformations of today's quotes can be compiled into
ordinary adaptive policies. The first contraction preserves safety by
a comparison with the fixed reference. A second, history-dependent
contraction can change profits by at most a bounded amount in the
trader's favor on any path with bounded downside.
-/

namespace Rati.LogicalInduction.Universal.Effective.Signal

open Adaptive Reader

variable {σ Φ World : Type*} {signal : ℚ → σ} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {P Q : Market Φ ℚ} {p : Φ → ℚ} {c : ℚ}

namespace Plan

variable (z : Plan σ Φ) {n i : ℕ}

open Reader.Compile

noncomputable def policy (i : ℕ) : Policy Φ where
  day n h :=
    let A := z.view.decode n h
    let hist := fun j : Fin n => A j.val
    Compile.orders z.ref (z.c/2) A n (Compile.orders (z.opposite n)
      (1 - z.weight n hist) A n (z.book n hist i))
  causal _ _ := (orders_rank ..).trans ((orders_rank ..).trans (book_rank ..))

theorem policy_eq (P : Market Φ ℚ) (i n : ℕ) :
    (z.policy i).toTrader P n = (z.book n (z.view.tape P n) i).toPortfolio
      (combine (z.view.output P) (z.before P) n) := by
  let A := z.view.past P n
  let h := z.view.tape P n
  have pre : ∀ j < n, A j = z.view.output P j := fun j hj => z.view.past_eq P hj
  have eq : (fun j : Fin n => A j.val) = h := funext fun j => pre _ j.isLt
  change (Compile.orders z.ref (z.c/2) A n (Compile.orders (z.opposite n)
    (1 - z.weight n (fun j => A j.val)) A n (z.book n (fun j => A j.val) i))).toPortfolio P = _
  rw [eq, orders_eval _ _ P pre, orders_eval _ _ _ pre]
  apply DayStrategy.toPortfolio_causal
  intro j le
  rcases (le.trans (z.book_rank ..)).lt_or_eq with lt | rfl
  · simp [combine, lt]
  funext k
  simp [combine, blend, before, move, first, h]

theorem error (unit : UnitPrices P) (le : i ≤ n)
    {w : World} (hw : ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1) :
    |dayProfit (z.view.output P) eval
        (Moving.execute z.signal z.claim (z.rules i) (z.view.output P)) w n -
      dayProfit (z.before P) eval ((z.policy i).toTrader P) w n| ≤ (1/2 : ℚ)^n := by
  obtain ⟨_, signal, close⟩ := z.output_spec unit n
  rw [dayProfit, dayProfit, z.policy_eq, Moving.execute, Policy.toTrader]
  have same := signal i le
  unfold Reader.View.tape at same
  rw [same]
  exact portfolio_error _ le (book_rank ..) (z.output_unit unit) (z.before_unit unit) close hw

theorem safe (sliding : z.weight = z.toInputs.weight)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (ref : ∀ n, Respects (W.atDay n) eval z.ref)
    {v : ℕ → World} (live : ∀ n, v n ∈ W.atDay n) (witness : ∀ n, z.opposite n = eval (v n))
    (prices : UnitPrices P) (base : ¬ ExploitsStream W eval P ((z.policy i).toTrader P)) :
    ¬ ExploitsStream W eval (z.view.output P)
      (Moving.execute z.signal z.claim (z.rules i) (z.view.output P)) := by
  have blended := Reader.blend_safe (half_pos z.pos) (by linarith [z.le]) ref base
  refine Signal.transfer (Y := z.before P) (a := fun n => z.weight n (z.view.tape P n))
    unit blended ⟨i, fun n le w hw => z.error prices le (unit w (W.anti (Nat.zero_le _) hw))⟩
    ?_ live (fun n => ⟨z.weight_nn _, z.weight_half _⟩)
    ⟨i, fun n le => ?_⟩
  · intro n j
    rw [before, move, witness]
    rfl
  rw [sliding]
  exact ⟨z.toInputs.weight_le _, fun w hw =>
    z.toInputs.affordable (z.output_unit prices) le (unit w (W.anti (Nat.zero_le _) hw))⟩

end Plan

/-- Protection only needs a dense joint choice of expressions for the
orders actually being placed. -/
theorem Rich.exists_market {r : ℕ → σ → Policy Φ} (rich : Rich signal r c)
    (pos : 0 < c) (le : c ≤ 1)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (ref : ∀ n, Respects (W.atDay n) eval p) (bound : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (top : ∀ n, p (claim n) = 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0) :
    ∃ P : Market Φ ℚ, UnitPrices P ∧
      IsLogicalInductorStream W eval ((fun f => execute signal claim f P) '' Set.range r) P := by
  choose v live low using zero
  let u : Inputs σ Φ :=
    ⟨fun _ => signal, claim, r, p, bound, top, fun n => eval (v n),
      fun n => unit _ (W.anti (Nat.zero_le _) (live n)), c, pos, le⟩
  have no (n) : u.opposite n (u.claim n) = 0 := low n
  let z : Plan σ Φ := ⟨u, u.weight, fun {_} h => (u.weight_pos h).le, u.weight_small,
    fun n h => by
      rw [no, sub_zero, mul_one]
      exact rich n h _ (u.weight_pos h) (u.room h)⟩
  obtain ⟨P, prices, safe⟩ := AdaptiveGraded.exists_market z.policy unit
  refine ⟨z.view.output P, z.output_unit prices, ?_⟩
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact z.safe rfl unit ref live (fun _ => rfl) prices (safe _ ⟨i, rfl⟩)

theorem Interior.exists_market (rich : Interior signal)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (ref : ∀ n, Respects (W.atDay n) eval p) (bound : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (top : ∀ n, p (claim n) = 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0) :
    Signal.Protects W eval signal claim := by
  obtain ⟨c, pos, le, dense⟩ := rich
  intro C count
  let r := Set.enumerateCountable count (fun _ => fixedPolicy 0)
  have joint : Rich signal r c := by
    intro n h a ha small
    obtain ⟨b, ans⟩ := dense a ha small
    refine ⟨b, fun l u lo lt hi => ?_⟩
    obtain ⟨d, dl, du, eq⟩ := ans l u lo lt hi
    exact ⟨d, dl, du, congrArg (books r n h) eq⟩
  obtain ⟨P, prices, safe⟩ := joint.exists_market pos le unit ref bound top zero
  have cover : C ⊆ Set.range r := Set.subset_range_enumerate count _
  exact ⟨P, prices, fun T mem => safe T (Set.image_mono cover mem)⟩

end Rati.LogicalInduction.Universal.Effective.Signal
