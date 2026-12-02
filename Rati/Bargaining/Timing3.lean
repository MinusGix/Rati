import Rati.Bargaining.SuffixROSE
import Rati.Bargaining.WeightedROSE

/-!
# 3-Player Endogenous Timing Meta-Game (`Timing3`)

In 2-player games (`WeightedROSE.lean`), adding a symmetric endogenous timing stage
(`commitEarly` vs `wait`) satisfies two remarkable stability theorems:

1. **Reflective Timing Fixed Point (`rose2_timingMetaGame_fixedPoint`)**:
   `rose2 (timingMetaGame G) = rose2 G` for every 2-player game `G`.
2. **One-Round Order-Invariance (`timingMetaGame_commitmentPremium_zero`)**:
   `Λ(timingMetaGame G) = 0` — one round of endogenous timing completely eliminates
   first-mover / second-mover tension.

This module proves that **BOTH theorems break catastrophically at `n = 3`** — under BOTH
linear-extension tie-breaking (`timingMetaGameN`, Chain-ROSE) AND ordered-2-block partition
tie-breaking (`blockTimingMetaGame3`, Suffix-Protected ROSE / `block2Val`)!

## The Counterexample: `bosMpGame = BoS(0, 1) ⊕ MP(1, 2)`

Player `1` plays two decoupled games in parallel:
* **Battle of the Sexes** (`Λ = +10`, commitment-favored) with Player `0`.
* **Matching Pennies** (`Λ = -2`, adaptation-favored) with Player `2`.

Because both Chain-ROSE and Suffix-ROSE are linear under `parallelAdd` and ignore passive
null players, both assign identical base values `(5, 6, 1)` AND induce the **exact same**
8-entry endogenous timing meta-game `T`:
* `(commitEarly, commitEarly, wait)` is a **strict dominant-strategy equilibrium** with
  payoff `(5, 5, 2)` — Player `0` and Player `1` want to commit early for BoS (`+10`
  outweighs `-2`), while Player `2` wants to wait for Matching Pennies.
* **TU Timing Collusion (`timing3_tu_collusion_gap`)**: Despite `commitEarly` being strictly
  dominant for Player `1` individually (`5 > 1`), switching Player `1` from `commitEarly`
  to `wait` moves the profile from `(5, 5, 2)` to `(10, 1, 1)` — **increasing** the joint
  coalitional payoff of `{0, 1}` from `10` to `11 = alphaMaximin T {0, 1}` at Player `2`'s
  expense!
* **Universal Breakdown of Reflective Timing Stability**:
  `roseVal (timingMetaGameN bosMpGame) = suffixRoseVal (blockTimingMetaGame3 bosMpGame) = (11/2, 5, 3/2)`,
  which equals NEITHER the base value `(5, 6, 1)` NOR the strict dominant-strategy
  equilibrium `(5, 5, 2)`.
* **Breakdown of Timing Order-Invariance**:
  - Chain-ROSE: `initVal T (0,1,2) = (6, 5, 1) ≠ (5, 5, 2) = initVal T (0,2,1)`.
  - Suffix-ROSE: `suffixInitVal T (0,1,2) = (5, 5, 2) ≠ (6, 5, 1) = suffixInitVal T (1,0,2)`.

All general definitions and proofs are 100% `ℝ`-free over an arbitrary linearly ordered field `R`,
with exact `ℚ` concrete witnesses.
-/

namespace Rati.Bargaining

open BigOperators Rati.Math

/-! ### §1 General `N`-Player Linear-Extension Timing Meta-Game (`timingMetaGameN`) -/

section GeneralTiming

universe uR uA

variable {R : Type uR} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A permutation `σ ∈ S_n` is **compatible** with timing profile `t : Fin n → TimingAction`
iff every `commitEarly` player appears strictly before every `wait` player in `σ`. -/
def compatiblePerms {n : ℕ} (t : Fin n → TimingAction) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
    ∀ a b : Fin n, t (σ a) = .commitEarly → t (σ b) = .wait → a < b)

/-- Every timing profile `t : Fin n → TimingAction` admits at least one compatible linear
extension `σ ∈ compatiblePerms t` (place all `commitEarly` players first, then `wait`). -/
theorem compatiblePerms_nonempty {n : ℕ} (t : Fin n → TimingAction) :
    (compatiblePerms t).Nonempty := by
  let E : Finset (Fin n) := Finset.univ.filter (fun i => t i = .commitEarly)
  let W : Finset (Fin n) := Finset.univ.filter (fun i => t i = .wait)
  have hdisj : Disjoint E W := by
    rw [Finset.disjoint_left]
    intro i hiE hiW
    have h1 : t i = .commitEarly := (Finset.mem_filter.mp hiE).2
    have h2 : t i = .wait := (Finset.mem_filter.mp hiW).2
    rw [h1] at h2
    exact TimingAction.noConfusion h2
  have hunion : E ∪ W = Finset.univ := by
    ext i
    simp only [E, W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases t i
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcard : E.card + W.card = n := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  let eE : Fin E.card ≃ {i : Fin n // i ∈ E} := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
  let eW : Fin W.card ≃ {i : Fin n // i ∈ W} := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
  let eSum : {i : Fin n // i ∈ E} ⊕ {i : Fin n // i ∈ W} ≃ Fin n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i =>
        if h : t i = .commitEarly then
          Sum.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩⟩
        else
          Sum.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
            cases ht : t i
            · exact absurd ht h
            · rfl⟩⟩
      left_inv := fun s => by
        cases s with
        | inl x =>
          have hx : t x.1 = .commitEarly := (Finset.mem_filter.mp x.2).2
          simp [hx]
        | inr y =>
          have hy : t y.1 = .wait := (Finset.mem_filter.mp y.2).2
          have hne : t y.1 ≠ .commitEarly := by rw [hy]; decide
          simp [hne]
      right_inv := fun i => by
        by_cases h : t i = .commitEarly <;> simp [h] }
  let σ : Equiv.Perm (Fin n) :=
    ((finCongr hcard.symm).trans finSumFinEquiv.symm).trans ((Equiv.sumCongr eE eW).trans eSum)
  refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ?_⟩⟩
  intro a b ha hb
  have ha_lt : a.val < E.card := by
    by_contra hge
    push_neg at hge
    have hσa_W : σ a ∈ W := by
      have hcast : finSumFinEquiv.symm (finCongr hcard.symm a) =
          Sum.inr ⟨a.val - E.card, by omega⟩ := by
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        ext
        simp only [finSumFinEquiv_apply_right, Fin.natAdd_mk, finCongr_apply, Fin.val_cast]
        omega
      change eSum (Equiv.sumCongr eE eW (finSumFinEquiv.symm (finCongr hcard.symm a))) ∈ W
      rw [hcast]
      exact (eW ⟨a.val - E.card, by omega⟩).2
    have hwa : t (σ a) = .wait := (Finset.mem_filter.mp hσa_W).2
    rw [ha] at hwa
    exact TimingAction.noConfusion hwa
  have hb_ge : E.card ≤ b.val := by
    by_contra hlt
    push_neg at hlt
    have hσb_E : σ b ∈ E := by
      have hcast : finSumFinEquiv.symm (finCongr hcard.symm b) =
          Sum.inl ⟨b.val, hlt⟩ := by
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        ext
        simp only [finSumFinEquiv_apply_left, Fin.castAdd_mk, finCongr_apply, Fin.val_cast]
      change eSum (Equiv.sumCongr eE eW (finSumFinEquiv.symm (finCongr hcard.symm b))) ∈ E
      rw [hcast]
      exact (eE ⟨b.val, hlt⟩).2
    have heb : t (σ b) = .commitEarly := (Finset.mem_filter.mp hσb_E).2
    rw [hb] at heb
    exact TimingAction.noConfusion heb
  exact Fin.lt_def.mpr (by omega)

/-- **`N`-Player Linear-Extension Endogenous Timing Meta-Game (`timingMetaGameN`)**:
Each player chooses `commitEarly` or `wait`, and payoffs are the uniform average of Chain-ROSE
(`initVal G σ`) over all permutations `σ ∈ S_n` compatible with `t`. -/
def timingMetaGameN {n : ℕ} (G : NPlayerGame.{uR, uA} n R) : NPlayerGame.{uR, 0} n R where
  A := fun _ => TimingAction
  U := fun t i =>
    (∑ σ ∈ compatiblePerms t, initVal G σ (σ.symm i)) / ((compatiblePerms t).card : R)

/-- `timingMetaGameN G` is constant-sum with total surplus `maxSurplus G`. -/
theorem timingMetaGameN_constant_sum {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (hn : 0 < n)
    (t : Fin n → TimingAction) :
    ∑ i : Fin n, (timingMetaGameN G).U t i =
      finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i) := by
  unfold timingMetaGameN
  dsimp only
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      ∑ i : Fin n, initVal G σ (σ.symm i) =
        finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i) := fun σ => by
    rw [Equiv.sum_comp σ.symm (initVal G σ)]
    exact initVal_pareto G σ hn
  rw [Finset.sum_congr rfl fun σ _ => hinner σ, Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : R) < ((compatiblePerms t).card : R) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (compatiblePerms_nonempty t))
  exact mul_div_cancel_left₀ _ (ne_of_gt hpos)

/-! ### §2 3-Player Ordered-2-Block Timing Meta-Game (`blockTimingMetaGame3`) -/

/-- **3-Player Ordered-2-Block Endogenous Timing Meta-Game (`blockTimingMetaGame3`)**:
Each player chooses `commitEarly` or `wait`, forming the ordered 2-block partition
`(E, univ \ E)` where `E = {i | t i = .commitEarly}`, evaluated via `block2Val G E`
(which guarantees BOTH `E` and `univ \ E` achieve at least their coalitional `α`-maximin). -/
def blockTimingMetaGame3 (G : NPlayerGame.{uR, uA} 3 R) : NPlayerGame.{uR, 0} 3 R where
  A := fun _ => TimingAction
  U := fun t i => block2Val G (Finset.univ.filter (fun j => t j = .commitEarly)) i

/-- `blockTimingMetaGame3 G` is constant-sum with total surplus `maxSurplus G`. -/
theorem blockTimingMetaGame3_constant_sum (G : NPlayerGame.{uR, uA} 3 R)
    (t : Fin 3 → TimingAction) :
    ∑ i : Fin 3, (blockTimingMetaGame3 G).U t i =
      finMax (fun x : ∀ i, G.A i => ∑ i : Fin 3, G.U x i) :=
  block2Val_pareto G (Finset.univ.filter (fun j => t j = .commitEarly))

end GeneralTiming

/-! ### §3 Generic Closed-Form Evaluators for 3-Player 2-Action Games -/

section TwoActEval

private theorem finMax_two_el {ι α : Type*} [Fintype ι] [Nonempty ι] [LinearOrder α]
    (a₀ a₁ : ι) (hcov : ∀ a : ι, a = a₀ ∨ a = a₁) (f : ι → α) :
    finMax f = max (f a₀) (f a₁) := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun a => ?_
    rcases hcov a with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_finMax f a₀) (le_finMax f a₁)

/-- Build the 3-player profile placing `v₀` at `σ 0`, `v₁` at `σ 1`, and `v₂` at `σ 2`. -/
private def permProf {ι : Type*} (σ : Equiv.Perm (Fin 3)) (v₀ v₁ v₂ : ι) : Fin 3 → ι :=
  fun i => ![v₀, v₁, v₂] (σ.symm i)

private theorem update_permProf {ι : Type*} (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ι)
    (v₀ v₁ v₂ : ι) :
    Function.update (Function.update (Function.update x (σ 0) v₀) (σ 1) v₁) (σ 2) v₂ =
      permProf σ v₀ v₁ v₂ := by
  funext i
  have hne20 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have hne21 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have hne10 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; exact absurd this (by decide)
  have h3 : σ.symm i = 0 ∨ σ.symm i = 1 ∨ σ.symm i = 2 := by
    have := (σ.symm i).isLt; omega
  rcases h3 with h | h | h
  · have hi : i = σ 0 := by rw [← h, σ.apply_symm_apply]
    subst hi
    rw [Function.update_of_ne hne20, Function.update_of_ne hne10, Function.update_self]
    simp [permProf]
  · have hi : i = σ 1 := by rw [← h, σ.apply_symm_apply]
    subst hi
    rw [Function.update_of_ne hne21, Function.update_self]
    simp [permProf]
  · have hi : i = σ 2 := by rw [← h, σ.apply_symm_apply]
    subst hi
    rw [Function.update_self]
    simp [permProf]

/-- Exact closed-form evaluator for `initVal G σ` on any 3-player uniform 2-action game
`G = ⟨fun _ => ι, U⟩`. -/
private theorem initVal_fin3_twoAct {ι : Type} [Fintype ι] [Nonempty ι]
    (a₀ a₁ : ι) (hcov : ∀ a : ι, a = a₀ ∨ a = a₁)
    (U : (Fin 3 → ι) → Fin 3 → ℚ) (σ : Equiv.Perm (Fin 3)) :
    let G : NPlayerGame.{0, 0} 3 ℚ := ⟨fun _ => ι, U⟩
    let u : ι → ι → ι → Fin 3 → ℚ := fun v₀ v₁ v₂ j => U (permProf σ v₀ v₁ v₂) (σ j)
    let c0_0 : ι → ι → ℚ := fun v₀ v₁ =>
      max (u v₀ v₁ a₀ 0 + u v₀ v₁ a₀ 1 + u v₀ v₁ a₀ 2)
          (u v₀ v₁ a₁ 0 + u v₀ v₁ a₁ 1 + u v₀ v₁ a₁ 2)
    let c0_1 : ι → ι → ℚ := fun v₀ v₁ =>
      max (u v₀ v₁ a₀ 1 + u v₀ v₁ a₀ 2) (u v₀ v₁ a₁ 1 + u v₀ v₁ a₁ 2)
    let c0_2 : ι → ι → ℚ := fun v₀ v₁ => max (u v₀ v₁ a₀ 2) (u v₀ v₁ a₁ 2)
    let c1_0 : ι → ℚ := fun v₀ => max (c0_0 v₀ a₀ - c0_2 v₀ a₀) (c0_0 v₀ a₁ - c0_2 v₀ a₁)
    let c1_1 : ι → ℚ := fun v₀ => max (c0_1 v₀ a₀ - c0_2 v₀ a₀) (c0_1 v₀ a₁ - c0_2 v₀ a₁)
    let P1 : ℚ := max (c1_0 a₀ - c1_1 a₀) (c1_0 a₁ - c1_1 a₁)
    let P2 : ℚ := max (c1_0 a₀) (c1_0 a₁)
    let P3 : ℚ := max (max (c0_0 a₀ a₀) (c0_0 a₀ a₁)) (max (c0_0 a₁ a₀) (c0_0 a₁ a₁))
    initVal G σ 0 = P1 ∧ initVal G σ 1 = P2 - P1 ∧ initVal G σ 2 = P3 - P2 := by
  set G : NPlayerGame.{0, 0} 3 ℚ := ⟨fun _ => ι, U⟩
  let u : ι → ι → ι → Fin 3 → ℚ := fun v₀ v₁ v₂ j => U (permProf σ v₀ v₁ v₂) (σ j)
  let c0_0 : ι → ι → ℚ := fun v₀ v₁ =>
    max (u v₀ v₁ a₀ 0 + u v₀ v₁ a₀ 1 + u v₀ v₁ a₀ 2)
        (u v₀ v₁ a₁ 0 + u v₀ v₁ a₁ 1 + u v₀ v₁ a₁ 2)
  let c0_1 : ι → ι → ℚ := fun v₀ v₁ =>
    max (u v₀ v₁ a₀ 1 + u v₀ v₁ a₀ 2) (u v₀ v₁ a₁ 1 + u v₀ v₁ a₁ 2)
  let c0_2 : ι → ι → ℚ := fun v₀ v₁ => max (u v₀ v₁ a₀ 2) (u v₀ v₁ a₁ 2)
  let c1_0 : ι → ℚ := fun v₀ => max (c0_0 v₀ a₀ - c0_2 v₀ a₀) (c0_0 v₀ a₁ - c0_2 v₀ a₁)
  let c1_1 : ι → ℚ := fun v₀ => max (c0_1 v₀ a₀ - c0_2 v₀ a₀) (c0_1 v₀ a₁ - c0_2 v₀ a₁)
  have hf0 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = {0, 1, 2} := by decide
  have hf1 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val) = {1, 2} := by decide
  have hf2 : Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val) = {2} := by decide
  have hctx0_0 : ∀ (x : Fin 3 → ι) (v₀ v₁ : ι),
      contextValAux G σ 0 0 (by omega)
        (Function.update (Function.update x (σ 0) v₀) (σ 1) v₁) = c0_0 v₀ v₁ := by
    intro x v₀ v₁
    unfold contextValAux
    change finMax (fun v : ι => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val),
      U (Function.update (Function.update (Function.update x (σ 0) v₀) (σ 1) v₁) (σ 2) v)
        (σ k)) = c0_0 v₀ v₁
    rw [finMax_two_el a₀ a₁ hcov]
    simp only [hf0, Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), update_permProf]
    dsimp [c0_0, u]; ring_nf
  have hctx0_1 : ∀ (x : Fin 3 → ι) (v₀ v₁ : ι),
      contextValAux G σ 1 0 (by omega)
        (Function.update (Function.update x (σ 0) v₀) (σ 1) v₁) = c0_1 v₀ v₁ := by
    intro x v₀ v₁
    unfold contextValAux
    change finMax (fun v : ι => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val),
      U (Function.update (Function.update (Function.update x (σ 0) v₀) (σ 1) v₁) (σ 2) v)
        (σ k)) = c0_1 v₀ v₁
    rw [finMax_two_el a₀ a₁ hcov]
    simp only [hf1, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), update_permProf]
    rfl
  have hctx0_2 : ∀ (x : Fin 3 → ι) (v₀ v₁ : ι),
      contextValAux G σ 2 0 (by omega)
        (Function.update (Function.update x (σ 0) v₀) (σ 1) v₁) = c0_2 v₀ v₁ := by
    intro x v₀ v₁
    unfold contextValAux
    change finMax (fun v : ι => ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val),
      U (Function.update (Function.update (Function.update x (σ 0) v₀) (σ 1) v₁) (σ 2) v)
        (σ k)) = c0_2 v₀ v₁
    rw [finMax_two_el a₀ a₁ hcov]
    simp only [hf2, Finset.sum_singleton, update_permProf]
    rfl
  have hctx1_0 : ∀ (x : Fin 3 → ι) (v₀ : ι),
      contextValAux G σ 0 1 (by omega) (Function.update x (σ 0) v₀) = c1_0 v₀ := by
    intro x v₀
    unfold contextValAux
    change finMax (fun v : ι =>
      contextValAux G σ 0 0 (by omega) (Function.update (Function.update x (σ 0) v₀) (σ 1) v) -
      contextValAux G σ 2 0 (by omega) (Function.update (Function.update x (σ 0) v₀) (σ 1) v)) =
      c1_0 v₀
    rw [finMax_two_el a₀ a₁ hcov]
    simp only [hctx0_0, hctx0_2]; rfl
  have hctx1_1 : ∀ (x : Fin 3 → ι) (v₀ : ι),
      contextValAux G σ 1 1 (by omega) (Function.update x (σ 0) v₀) = c1_1 v₀ := by
    intro x v₀
    unfold contextValAux
    change finMax (fun v : ι =>
      contextValAux G σ 1 0 (by omega) (Function.update (Function.update x (σ 0) v₀) (σ 1) v) -
      contextValAux G σ 2 0 (by omega) (Function.update (Function.update x (σ 0) v₀) (σ 1) v)) =
      c1_1 v₀
    rw [finMax_two_el a₀ a₁ hcov]
    simp only [hctx0_1, hctx0_2]; rfl
  have hctx1_0_gen : ∀ x : Fin 3 → ι, contextValAux G σ 0 1 (by omega) x = c1_0 (x (σ 0)) := by
    intro x
    have h := hctx1_0 x (x (σ 0))
    rw [Function.update_eq_self] at h
    exact h
  have hctx2_0 : ∀ x : Fin 3 → ι,
      contextValAux G σ 0 2 (by omega) x = max (c1_0 a₀ - c1_1 a₀) (c1_0 a₁ - c1_1 a₁) := by
    intro x
    unfold contextValAux
    change finMax (fun v : ι =>
      contextValAux G σ 0 1 (by omega) (Function.update x (σ 0) v) -
      contextValAux G σ 1 1 (by omega) (Function.update x (σ 0) v)) = _
    rw [finMax_two_el a₀ a₁ hcov]
    simp only [hctx1_0, hctx1_1]
  have hP0 : prefixMax G σ 0 = 0 := by unfold prefixMax; simp
  have hP1 : prefixMax G σ 1 = max (c1_0 a₀ - c1_1 a₀) (c1_0 a₁ - c1_1 a₁) := by
    unfold prefixMax
    simp only [show 0 < 1 ∧ 1 ≤ 3 by omega, and_self, ↓reduceDIte, contextVal]
    simp_rw [hctx2_0]
    exact finMax_const _
  have hP2 : prefixMax G σ 2 = max (c1_0 a₀) (c1_0 a₁) := by
    unfold prefixMax
    simp only [show 0 < 2 ∧ 2 ≤ 3 by omega, and_self, ↓reduceDIte, contextVal]
    simp_rw [hctx1_0_gen]
    have hsurj : Function.Surjective (fun x : Fin 3 → ι => x (σ 0)) := fun v => ⟨fun _ => v, rfl⟩
    rw [finMax_comp_surj c1_0 hsurj]
    exact finMax_two_el a₀ a₁ hcov c1_0
  have hP3 : prefixMax G σ 3 =
      max (max (c0_0 a₀ a₀) (c0_0 a₀ a₁)) (max (c0_0 a₁ a₀) (c0_0 a₁ a₁)) := by
    have hpar := initVal_pareto G σ (by omega)
    have hsum : ∑ b : Fin 3, initVal G σ b = prefixMax G σ 3 := by
      rw [Fin.sum_univ_three]; unfold initVal; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [hP0]; ring
    rw [hsum] at hpar
    rw [hpar]
    apply le_antisymm
    · refine finMax_le_iff.mpr fun x => ?_
      have hx : x = permProf σ (x (σ 0)) (x (σ 1)) (x (σ 2)) := by
        funext i
        have h3 : σ.symm i = 0 ∨ σ.symm i = 1 ∨ σ.symm i = 2 := by
          have := (σ.symm i).isLt; omega
        rcases h3 with h | h | h
        · have hi : i = σ 0 := by rw [← h, σ.apply_symm_apply]
          subst hi; simp [permProf]
        · have hi : i = σ 1 := by rw [← h, σ.apply_symm_apply]
          subst hi; simp [permProf]
        · have hi : i = σ 2 := by rw [← h, σ.apply_symm_apply]
          subst hi; simp [permProf]
      rw [← Equiv.sum_comp σ (G.U x), Fin.sum_univ_three, hx]
      rcases hcov (x (σ 0)) with h0 | h0 <;> rcases hcov (x (σ 1)) with h1 | h1 <;>
        rcases hcov (x (σ 2)) with h2 | h2 <;>
        rw [h0, h1, h2] <;>
        dsimp [c0_0, u, G] <;>
        simp only [le_max_iff, le_refl, true_or, or_true]
    · have hle : ∀ v₀ v₁ v₂ : ι,
          u v₀ v₁ v₂ 0 + u v₀ v₁ v₂ 1 + u v₀ v₁ v₂ 2 ≤
            finMax (fun x : Fin 3 → ι => ∑ i : Fin 3, G.U x i) := fun v₀ v₁ v₂ => by
        refine le_trans ?_ (le_finMax (fun x : Fin 3 → ι => ∑ i : Fin 3, G.U x i)
          (permProf σ v₀ v₁ v₂))
        rw [← Equiv.sum_comp σ (G.U (permProf σ v₀ v₁ v₂)), Fin.sum_univ_three]
      dsimp [c0_0]
      exact max_le
        (max_le (max_le (hle a₀ a₀ a₀) (hle a₀ a₀ a₁)) (max_le (hle a₀ a₁ a₀) (hle a₀ a₁ a₁)))
        (max_le (max_le (hle a₁ a₀ a₀) (hle a₁ a₀ a₁)) (max_le (hle a₁ a₁ a₀) (hle a₁ a₁ a₁)))
  refine ⟨?_, ?_, ?_⟩
  · change prefixMax G σ 1 - prefixMax G σ 0 = _; rw [hP0, hP1, sub_zero]
  · change prefixMax G σ 2 - prefixMax G σ 1 = _; rw [hP1, hP2]
  · change prefixMax G σ 3 - prefixMax G σ 2 = _; rw [hP2, hP3]

/-- Exact closed-form evaluator for `suffixInitVal G σ` on any 3-player uniform 2-action game
`G = ⟨fun _ => ι, U⟩`. -/
private theorem suffixInitVal_fin3_twoAct {ι : Type} [Fintype ι] [Nonempty ι]
    (a₀ a₁ : ι) (hcov : ∀ a : ι, a = a₀ ∨ a = a₁)
    (U : (Fin 3 → ι) → Fin 3 → ℚ) (σ : Equiv.Perm (Fin 3)) :
    let G : NPlayerGame.{0, 0} 3 ℚ := ⟨fun _ => ι, U⟩
    let u : ι → ι → ι → Fin 3 → ℚ := fun v₀ v₁ v₂ j => U (permProf σ v₀ v₁ v₂) (σ j)
    let c0_0 : ι → ι → ℚ := fun v₀ v₁ =>
      max (u v₀ v₁ a₀ 0 + u v₀ v₁ a₀ 1 + u v₀ v₁ a₀ 2)
          (u v₀ v₁ a₁ 0 + u v₀ v₁ a₁ 1 + u v₀ v₁ a₁ 2)
    let c0_1 : ι → ι → ℚ := fun v₀ v₁ =>
      max (u v₀ v₁ a₀ 1 + u v₀ v₁ a₀ 2) (u v₀ v₁ a₁ 1 + u v₀ v₁ a₁ 2)
    let c0_2 : ι → ι → ℚ := fun v₀ v₁ => max (u v₀ v₁ a₀ 2) (u v₀ v₁ a₁ 2)
    let M3 : ι → ℚ := fun v₀ => max (c0_0 v₀ a₀) (c0_0 v₀ a₁)
    let M2 : ι → ℚ := fun v₀ => max (c0_1 v₀ a₀) (c0_1 v₀ a₁)
    let s0 : ι → ℚ := fun v₀ => max (c0_1 v₀ a₀ - c0_2 v₀ a₀) (c0_1 v₀ a₁ - c0_2 v₀ a₁)
    let s1 : ι → ℚ := fun v₀ => M2 v₀ - s0 v₀
    let SP1 : ℚ := max (M3 a₀ - M2 a₀) (M3 a₁ - M2 a₁)
    let SP2 : ℚ := max (M3 a₀ - s1 a₀) (M3 a₁ - s1 a₁)
    let SP3 : ℚ := max (M3 a₀) (M3 a₁)
    suffixInitVal G σ 0 = SP1 ∧ suffixInitVal G σ 1 = SP2 - SP1 ∧
      suffixInitVal G σ 2 = SP3 - SP2 := by
  set G : NPlayerGame.{0, 0} 3 ℚ := ⟨fun _ => ι, U⟩
  let u : ι → ι → ι → Fin 3 → ℚ := fun v₀ v₁ v₂ j => U (permProf σ v₀ v₁ v₂) (σ j)
  let c0_0 : ι → ι → ℚ := fun v₀ v₁ =>
    max (u v₀ v₁ a₀ 0 + u v₀ v₁ a₀ 1 + u v₀ v₁ a₀ 2)
        (u v₀ v₁ a₁ 0 + u v₀ v₁ a₁ 1 + u v₀ v₁ a₁ 2)
  let c0_1 : ι → ι → ℚ := fun v₀ v₁ =>
    max (u v₀ v₁ a₀ 1 + u v₀ v₁ a₀ 2) (u v₀ v₁ a₁ 1 + u v₀ v₁ a₁ 2)
  let c0_2 : ι → ι → ℚ := fun v₀ v₁ => max (u v₀ v₁ a₀ 2) (u v₀ v₁ a₁ 2)
  let M3 : ι → ℚ := fun v₀ => max (c0_0 v₀ a₀) (c0_0 v₀ a₁)
  let M2 : ι → ℚ := fun v₀ => max (c0_1 v₀ a₀) (c0_1 v₀ a₁)
  let s0 : ι → ℚ := fun v₀ => max (c0_1 v₀ a₀ - c0_2 v₀ a₀) (c0_1 v₀ a₁ - c0_2 v₀ a₁)
  let s1 : ι → ℚ := fun v₀ => M2 v₀ - s0 v₀
  have hpush : ∀ (v₀ : (G.permute σ).A 0) (x : ∀ j : Fin 2, (G.permute σ).A j.succ),
      pushProfile G σ (Fin.cons v₀ x) = permProf σ v₀ (x 0) (x 1) := by
    intro v₀ x; funext i
    change Fin.cons (α := fun _ : Fin 3 => ι) v₀ x (σ.symm i) = ![v₀, x 0, x 1] (σ.symm i)
    have h3 : σ.symm i = 0 ∨ σ.symm i = 1 ∨ σ.symm i = 2 := by
      have := (σ.symm i).isLt; omega
    rcases h3 with h | h | h <;> rw [h] <;> rfl
  have hM3 : ∀ v₀ : (G.permute σ).A 0, headMaxSurplus (G.permute σ) v₀ = M3 v₀ := by
    intro v₀
    unfold headMaxSurplus
    apply le_antisymm
    · refine finMax_le_iff.mpr fun x => ?_
      rw [Fin.sum_univ_three]
      change U (pushProfile G σ (Fin.cons v₀ x)) (σ 0) +
        U (pushProfile G σ (Fin.cons v₀ x)) (σ 1) +
        U (pushProfile G σ (Fin.cons v₀ x)) (σ 2) ≤ M3 v₀
      rw [hpush v₀ x]
      rcases hcov (x 0) with h1 | h1 <;> rcases hcov (x 1) with h2 | h2
      · rw [h1, h2]; exact le_max_of_le_left (le_max_left _ _)
      · rw [h1, h2]; exact le_max_of_le_left (le_max_right _ _)
      · rw [h1, h2]; exact le_max_of_le_right (le_max_left _ _)
      · rw [h1, h2]; exact le_max_of_le_right (le_max_right _ _)
    · have hle : ∀ v₁ v₂ : ι, u v₀ v₁ v₂ 0 + u v₀ v₁ v₂ 1 + u v₀ v₁ v₂ 2 ≤
          finMax (fun x : ∀ j : Fin 2, (G.permute σ).A j.succ =>
            ∑ i : Fin 3, (G.permute σ).U (Fin.cons v₀ x) i) := by
        intro v₁ v₂
        let y : ∀ j : Fin 2, (G.permute σ).A j.succ := ![v₁, v₂]
        refine le_trans ?_ (le_finMax _ y)
        rw [Fin.sum_univ_three]
        change u v₀ v₁ v₂ 0 + u v₀ v₁ v₂ 1 + u v₀ v₁ v₂ 2 ≤
          U (pushProfile G σ (Fin.cons v₀ y)) (σ 0) +
          U (pushProfile G σ (Fin.cons v₀ y)) (σ 1) +
          U (pushProfile G σ (Fin.cons v₀ y)) (σ 2)
        rw [hpush v₀ y]; rfl
      dsimp [M3, c0_0]
      exact max_le (max_le (hle a₀ a₀) (hle a₀ a₁)) (max_le (hle a₁ a₀) (hle a₁ a₁))
  have hM2 : ∀ v₀ : (G.permute σ).A 0,
      finMax (fun x : ∀ j : Fin 2, ((G.permute σ).subgameHead v₀).A j =>
        ∑ j : Fin 2, ((G.permute σ).subgameHead v₀).U x j) = M2 v₀ := by
    intro v₀
    apply le_antisymm
    · refine finMax_le_iff.mpr fun x => ?_
      rw [Fin.sum_univ_two]
      change U (pushProfile G σ (Fin.cons v₀ x)) (σ 1) +
        U (pushProfile G σ (Fin.cons v₀ x)) (σ 2) ≤ M2 v₀
      rw [hpush v₀ x]
      rcases hcov (x 0) with h1 | h1 <;> rcases hcov (x 1) with h2 | h2
      · rw [h1, h2]; exact le_max_of_le_left (le_max_left _ _)
      · rw [h1, h2]; exact le_max_of_le_left (le_max_right _ _)
      · rw [h1, h2]; exact le_max_of_le_right (le_max_left _ _)
      · rw [h1, h2]; exact le_max_of_le_right (le_max_right _ _)
    · have hle : ∀ v₁ v₂ : ι, u v₀ v₁ v₂ 1 + u v₀ v₁ v₂ 2 ≤
          finMax (fun x : ∀ j : Fin 2, ((G.permute σ).subgameHead v₀).A j =>
            ∑ j : Fin 2, ((G.permute σ).subgameHead v₀).U x j) := by
        intro v₁ v₂
        let y : ∀ j : Fin 2, ((G.permute σ).subgameHead v₀).A j := ![v₁, v₂]
        refine le_trans ?_ (le_finMax _ y)
        rw [Fin.sum_univ_two]
        change u v₀ v₁ v₂ 1 + u v₀ v₁ v₂ 2 ≤
          U (pushProfile G σ (Fin.cons v₀ y)) (σ 1) +
          U (pushProfile G σ (Fin.cons v₀ y)) (σ 2)
        rw [hpush v₀ y]; rfl
      dsimp [M2, c0_1]
      exact max_le (max_le (hle a₀ a₀) (hle a₀ a₁)) (max_le (hle a₁ a₀) (hle a₁ a₁))
  have hs0_eq : ∀ v₀ : (G.permute σ).A 0,
      suffixInitId ((G.permute σ).subgameHead v₀) 0 = s0 v₀ := by
    intro v₀
    rw [suffixInitId]
    have h00 : suffixPrefixId ((G.permute σ).subgameHead v₀) 0 = 0 := by simp [suffixPrefixId]
    simp only [Fin.val_zero, Nat.zero_add, h00, sub_zero]
    rw [suffixPrefixId]
    have hpt : ∀ v₁ : ((G.permute σ).subgameHead v₀).A 0,
        headMaxSurplus ((G.permute σ).subgameHead v₀) v₁ -
          ∑ j ∈ Finset.univ.filter (fun j : Fin 1 => 0 ≤ j.val),
            suffixInitId (((G.permute σ).subgameHead v₀).subgameHead v₁) j =
        c0_1 v₀ v₁ - c0_2 v₀ v₁ := by
      intro v₁
      have hf : Finset.univ.filter (fun j : Fin 1 => 0 ≤ j.val) = {0} := by decide
      rw [hf, Finset.sum_singleton]
      have hsub1 : suffixInitId (((G.permute σ).subgameHead v₀).subgameHead v₁) 0 =
          c0_2 v₀ v₁ := by
        have hp := suffixInitId_pareto (((G.permute σ).subgameHead v₀).subgameHead v₁) (by omega)
        rw [Fin.sum_univ_one] at hp
        rw [hp]
        have hfn : (fun x : ∀ i : Fin 1, (((G.permute σ).subgameHead v₀).subgameHead v₁).A i =>
              ∑ i : Fin 1, (((G.permute σ).subgameHead v₀).subgameHead v₁).U x i) =
            fun x => u v₀ v₁ (x 0) 2 := by
          funext x
          rw [Fin.sum_univ_one]
          let y : ∀ j : Fin 2, (G.permute σ).A j.succ := Fin.cons v₁ x
          change U (pushProfile G σ (Fin.cons v₀ y)) (σ 2) = _
          rw [hpush v₀ y]; rfl
        rw [hfn]
        have hsurj : Function.Surjective
            (fun x : ∀ i : Fin 1, (((G.permute σ).subgameHead v₀).subgameHead v₁).A i => x 0) :=
          fun v => ⟨fun _ => v, rfl⟩
        rw [finMax_comp_surj (fun v₂ => u v₀ v₁ v₂ 2) hsurj]
        exact finMax_two_el a₀ a₁ hcov _
      have hhead : headMaxSurplus ((G.permute σ).subgameHead v₀) v₁ = c0_1 v₀ v₁ := by
        unfold headMaxSurplus
        have hfn : (fun x : ∀ j : Fin 1, ((G.permute σ).subgameHead v₀).A j.succ =>
              ∑ i : Fin 2, ((G.permute σ).subgameHead v₀).U (Fin.cons v₁ x) i) =
            fun x => u v₀ v₁ (x 0) 1 + u v₀ v₁ (x 0) 2 := by
          funext x
          rw [Fin.sum_univ_two]
          let y : ∀ j : Fin 2, (G.permute σ).A j.succ := Fin.cons v₁ x
          change U (pushProfile G σ (Fin.cons v₀ y)) (σ 1) +
            U (pushProfile G σ (Fin.cons v₀ y)) (σ 2) = _
          rw [hpush v₀ y]; rfl
        rw [hfn]
        have hsurj : Function.Surjective
            (fun x : ∀ j : Fin 1, ((G.permute σ).subgameHead v₀).A j.succ => x 0) :=
          fun v => ⟨fun _ => v, rfl⟩
        rw [finMax_comp_surj (fun v₂ => u v₀ v₁ v₂ 1 + u v₀ v₁ v₂ 2) hsurj]
        exact finMax_two_el a₀ a₁ hcov _
      rw [hhead, hsub1]
    simp_rw [hpt]
    exact finMax_two_el a₀ a₁ hcov _
  have hs1_eq : ∀ v₀ : (G.permute σ).A 0,
      suffixInitId ((G.permute σ).subgameHead v₀) 1 = s1 v₀ := by
    intro v₀
    have hp := suffixInitId_pareto ((G.permute σ).subgameHead v₀) (by omega)
    rw [Fin.sum_univ_two, hs0_eq v₀, hM2 v₀] at hp
    dsimp [s1]; linarith
  have hSP0 : suffixPrefixId (G.permute σ) 0 = 0 := by simp [suffixPrefixId]
  have hSP1 : suffixPrefixId (G.permute σ) 1 = max (M3 a₀ - M2 a₀) (M3 a₁ - M2 a₁) := by
    rw [suffixPrefixId]
    have hf : Finset.univ.filter (fun j : Fin 2 => 0 ≤ j.val) = Finset.univ := by decide
    have h2pos : (0 : ℕ) < 2 := by omega
    simp_rw [hf, suffixInitId_pareto _ h2pos, hM3, hM2]
    exact finMax_two_el a₀ a₁ hcov _
  have hSP2 : suffixPrefixId (G.permute σ) 2 = max (M3 a₀ - s1 a₀) (M3 a₁ - s1 a₁) := by
    rw [suffixPrefixId]
    have hf : Finset.univ.filter (fun j : Fin 2 => 1 ≤ j.val) = {1} := by decide
    simp_rw [hf, Finset.sum_singleton, hM3, hs1_eq]
    exact finMax_two_el a₀ a₁ hcov _
  have hSP3 : suffixPrefixId (G.permute σ) 3 = max (M3 a₀) (M3 a₁) := by
    rw [suffixPrefixId]
    have hf : Finset.univ.filter (fun j : Fin 2 => 2 ≤ j.val) = ∅ := by decide
    simp_rw [hf, Finset.sum_empty, sub_zero, hM3]
    exact finMax_two_el a₀ a₁ hcov _
  refine ⟨?_, ?_, ?_⟩
  · unfold suffixInitVal; rw [suffixInitId]
    simp only [Fin.val_zero, Nat.zero_add, hSP0, hSP1, sub_zero]; rfl
  · unfold suffixInitVal; rw [suffixInitId]
    simp only [Fin.val_one, show (1 : ℕ) + 1 = 2 from rfl, hSP1, hSP2]; rfl
  · unfold suffixInitVal; rw [suffixInitId]
    simp only [Fin.val_two, show (2 : ℕ) + 1 = 3 from rfl, hSP2, hSP3]; rfl

/-- Enumerate `S_3` as the 6 explicit permutations. -/
private abbrev perm012 : Equiv.Perm (Fin 3) := 1
private abbrev perm021 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
private abbrev perm102 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private abbrev perm120 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
private abbrev perm201 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
private abbrev perm210 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

private theorem permProf_012 {ι : Type*} (a b c : ι) : permProf perm012 a b c = ![a, b, c] := by
  funext i; fin_cases i <;> rfl
private theorem permProf_021 {ι : Type*} (a b c : ι) : permProf perm021 a b c = ![a, c, b] := by
  funext i; fin_cases i <;> rfl
private theorem permProf_102 {ι : Type*} (a b c : ι) : permProf perm102 a b c = ![b, a, c] := by
  funext i; fin_cases i <;> rfl
private theorem permProf_120 {ι : Type*} (a b c : ι) : permProf perm120 a b c = ![c, a, b] := by
  funext i; fin_cases i <;> rfl
private theorem permProf_201 {ι : Type*} (a b c : ι) : permProf perm201 a b c = ![b, c, a] := by
  funext i; fin_cases i <;> rfl
private theorem permProf_210 {ι : Type*} (a b c : ι) : permProf perm210 a b c = ![c, b, a] := by
  funext i; fin_cases i <;> rfl

private theorem perm012_ev : perm012 0 = 0 ∧ perm012 1 = 1 ∧ perm012 2 = 2 := by decide
private theorem perm021_ev : perm021 0 = 0 ∧ perm021 1 = 2 ∧ perm021 2 = 1 := by decide
private theorem perm102_ev : perm102 0 = 1 ∧ perm102 1 = 0 ∧ perm102 2 = 2 := by decide
private theorem perm120_ev : perm120 0 = 1 ∧ perm120 1 = 2 ∧ perm120 2 = 0 := by decide
private theorem perm201_ev : perm201 0 = 2 ∧ perm201 1 = 0 ∧ perm201 2 = 1 := by decide
private theorem perm210_ev : perm210 0 = 2 ∧ perm210 1 = 1 ∧ perm210 2 = 0 := by decide

private theorem sum_perm_fin3 (f : Equiv.Perm (Fin 3) → ℚ) :
    ∑ σ : Equiv.Perm (Fin 3), f σ =
      f perm012 + f perm021 + f perm102 + f perm120 + f perm201 + f perm210 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {perm012, perm021, perm102, perm120, perm201, perm210} := by decide
  rw [huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
  ring

private theorem forall_perm_fin3 (P : Equiv.Perm (Fin 3) → Prop) :
    (∀ σ : Equiv.Perm (Fin 3), P σ) ↔
      P perm012 ∧ P perm021 ∧ P perm102 ∧ P perm120 ∧ P perm201 ∧ P perm210 := by
  constructor
  · intro h; exact ⟨h _, h _, h _, h _, h _, h _⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ σ
    have hmem : σ ∈ ({perm012, perm021, perm102, perm120, perm201, perm210} :
        Finset (Equiv.Perm (Fin 3))) := by
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
          {perm012, perm021, perm102, perm120, perm201, perm210} := by decide
      rw [← huniv]; exact Finset.mem_univ σ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem bool_cov (b : Bool) : b = false ∨ b = true := by cases b <;> simp

private theorem timing_cov (t : TimingAction) : t = .commitEarly ∨ t = .wait := by
  cases t <;> simp

end TwoActEval

/-! ### §4 The Parallel-Sum Counterexample `bosMpGame = BoS(0, 1) ⊕ MP(1, 2)` -/

section BosMpCounterexample

/-- Payoff function for Battle of the Sexes embedded on players `{0, 1}` (Player `2` null). -/
def bos3U (x : Fin 3 → Bool) (i : Fin 3) : ℚ :=
  match i with
  | ⟨0, _⟩ => if x 0 = false ∧ x 1 = false then 10 else 0
  | ⟨1, _⟩ => if x 0 = true ∧ x 1 = true then 10 else 0
  | ⟨2, _⟩ => 0

/-- Battle of the Sexes embedded on players `{0, 1}` with passive null Player `2`. -/
def bos3Game : NPlayerGame.{0, 0} 3 ℚ := ⟨fun _ => Bool, bos3U⟩

/-- Payoff function for Matching Pennies embedded on players `{1, 2}` (Player `0` null). -/
def mp3U (x : Fin 3 → Bool) (i : Fin 3) : ℚ :=
  match i with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => if x 1 = x 2 then 2 else 0
  | ⟨2, _⟩ => if x 1 = x 2 then 0 else 2

/-- Matching Pennies embedded on players `{1, 2}` with passive null Player `0`. -/
def mp3Game : NPlayerGame.{0, 0} 3 ℚ := ⟨fun _ => Bool, mp3U⟩

/-- **The 3-Player Parallel-Sum Game `BoS(0, 1) ⊕ MP(1, 2)`**:
Player `1` simultaneously faces a commitment-favored game (`Λ = +10`) against Player `0`
and an adaptation-favored game (`Λ = -2`) against Player `2`. -/
def bosMpGame : NPlayerGame.{0, 0} 3 ℚ := bos3Game.parallelAdd mp3Game

/-- Helper: check `initVal` and `suffixInitVal` on `bos3Game` for a single permutation `σ`. -/
private theorem bos3Game_init_perm (σ : Equiv.Perm (Fin 3))
    (h01 : (σ.symm 0 < σ.symm 1 ∧ (∀ i : Fin 3, initVal bos3Game σ (σ.symm i) = ![10, 0, 0] i ∧
      suffixInitVal bos3Game σ (σ.symm i) = ![10, 0, 0] i)) ∨
    (σ.symm 1 < σ.symm 0 ∧ (∀ i : Fin 3, initVal bos3Game σ (σ.symm i) = ![0, 10, 0] i ∧
      suffixInitVal bos3Game σ (σ.symm i) = ![0, 10, 0] i))) :
    ∀ i : Fin 3,
      initVal bos3Game σ (σ.symm i) =
        (match i with
          | ⟨0, _⟩ => if σ.symm 0 < σ.symm 1 then 10 else 0
          | ⟨1, _⟩ => if σ.symm 1 < σ.symm 0 then 10 else 0
          | ⟨2, _⟩ => 0) ∧
      suffixInitVal bos3Game σ (σ.symm i) =
        (match i with
          | ⟨0, _⟩ => if σ.symm 0 < σ.symm 1 then 10 else 0
          | ⟨1, _⟩ => if σ.symm 1 < σ.symm 0 then 10 else 0
          | ⟨2, _⟩ => 0) := by
  intro i
  rcases h01 with ⟨hlt, h⟩ | ⟨hlt, h⟩
  · have hnot : ¬ (σ.symm 1 < σ.symm 0) := not_lt.mpr (le_of_lt hlt)
    rw [(h i).1, (h i).2]; fin_cases i <;> simp [hlt, hnot]
  · have hnot : ¬ (σ.symm 0 < σ.symm 1) := not_lt.mpr (le_of_lt hlt)
    rw [(h i).1, (h i).2]; fin_cases i <;> simp [hlt, hnot]

/-- Exact Chain-ROSE and Suffix-ROSE values of `bos3Game` for every `σ ∈ S_3`. -/
private theorem bos3Game_init_eq (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    initVal bos3Game σ (σ.symm i) =
      (match i with
        | ⟨0, _⟩ => if σ.symm 0 < σ.symm 1 then 10 else 0
        | ⟨1, _⟩ => if σ.symm 1 < σ.symm 0 then 10 else 0
        | ⟨2, _⟩ => 0) ∧
    suffixInitVal bos3Game σ (σ.symm i) =
      (match i with
        | ⟨0, _⟩ => if σ.symm 0 < σ.symm 1 then 10 else 0
        | ⟨1, _⟩ => if σ.symm 1 < σ.symm 0 then 10 else 0
        | ⟨2, _⟩ => 0) := by
  have eval_one : ∀ (π : Equiv.Perm (Fin 3)) (v : Fin 3 → ℚ),
      (initVal bos3Game π 0 = v (π 0) ∧ initVal bos3Game π 1 = v (π 1) ∧
        initVal bos3Game π 2 = v (π 2)) →
      (suffixInitVal bos3Game π 0 = v (π 0) ∧ suffixInitVal bos3Game π 1 = v (π 1) ∧
        suffixInitVal bos3Game π 2 = v (π 2)) →
      ∀ j : Fin 3, initVal bos3Game π (π.symm j) = v j ∧
        suffixInitVal bos3Game π (π.symm j) = v j := by
    intro π v hC hS j
    have h3 : π.symm j = 0 ∨ π.symm j = 1 ∨ π.symm j = 2 := by have := (π.symm j).isLt; omega
    rcases h3 with hk | hk | hk
    · have hj : π 0 = j := by rw [← hk, π.apply_symm_apply]
      rw [hk, hC.1, hS.1, hj]; exact ⟨rfl, rfl⟩
    · have hj : π 1 = j := by rw [← hk, π.apply_symm_apply]
      rw [hk, hC.2.1, hS.2.1, hj]; exact ⟨rfl, rfl⟩
    · have hj : π 2 = j := by rw [← hk, π.apply_symm_apply]
      rw [hk, hC.2.2, hS.2.2, hj]; exact ⟨rfl, rfl⟩
  have hσ : σ = perm012 ∨ σ = perm021 ∨ σ = perm102 ∨ σ = perm120 ∨ σ = perm201 ∨ σ = perm210 := by
    have hall : ∀ π : Equiv.Perm (Fin 3),
        π = perm012 ∨ π = perm021 ∨ π = perm102 ∨ π = perm120 ∨ π = perm201 ∨ π = perm210 := by
      decide
    exact hall σ
  revert i
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · refine bos3Game_init_perm perm012 (Or.inl ⟨by decide, eval_one perm012 ![10, 0, 0] ?_ ?_⟩)
    · have h := initVal_fin3_twoAct false true bool_cov bos3U perm012
      change initVal bos3Game perm012 0 = _ ∧ initVal bos3Game perm012 1 = _ ∧
        initVal bos3Game perm012 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [bos3U, permProf_012, perm012_ev.1, perm012_ev.2.1, perm012_ev.2.2]
    · have h := suffixInitVal_fin3_twoAct false true bool_cov bos3U perm012
      change suffixInitVal bos3Game perm012 0 = _ ∧ suffixInitVal bos3Game perm012 1 = _ ∧
        suffixInitVal bos3Game perm012 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [bos3U, permProf_012, perm012_ev.1, perm012_ev.2.1, perm012_ev.2.2]
  · refine bos3Game_init_perm perm021 (Or.inl ⟨by decide, eval_one perm021 ![10, 0, 0] ?_ ?_⟩)
    · have h := initVal_fin3_twoAct false true bool_cov bos3U perm021
      change initVal bos3Game perm021 0 = _ ∧ initVal bos3Game perm021 1 = _ ∧
        initVal bos3Game perm021 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [bos3U, permProf_021, perm021_ev.1, perm021_ev.2.1, perm021_ev.2.2]
    · have h := suffixInitVal_fin3_twoAct false true bool_cov bos3U perm021
      change suffixInitVal bos3Game perm021 0 = _ ∧ suffixInitVal bos3Game perm021 1 = _ ∧
        suffixInitVal bos3Game perm021 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [bos3U, permProf_021, perm021_ev.1, perm021_ev.2.1, perm021_ev.2.2]
  · refine bos3Game_init_perm perm102 (Or.inr ⟨by decide, eval_one perm102 ![0, 10, 0] ?_ ?_⟩)
    · have h := initVal_fin3_twoAct false true bool_cov bos3U perm102
      change initVal bos3Game perm102 0 = _ ∧ initVal bos3Game perm102 1 = _ ∧
        initVal bos3Game perm102 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [bos3U, permProf_102, perm102_ev.1, perm102_ev.2.1, perm102_ev.2.2]
    · have h := suffixInitVal_fin3_twoAct false true bool_cov bos3U perm102
      change suffixInitVal bos3Game perm102 0 = _ ∧ suffixInitVal bos3Game perm102 1 = _ ∧
        suffixInitVal bos3Game perm102 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [bos3U, permProf_102, perm102_ev.1, perm102_ev.2.1, perm102_ev.2.2]
  · refine bos3Game_init_perm perm120 (Or.inr ⟨by decide, eval_one perm120 ![0, 10, 0] ?_ ?_⟩)
    · have h := initVal_fin3_twoAct false true bool_cov bos3U perm120
      change initVal bos3Game perm120 0 = _ ∧ initVal bos3Game perm120 1 = _ ∧
        initVal bos3Game perm120 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [bos3U, permProf_120, perm120_ev.1, perm120_ev.2.1, perm120_ev.2.2]
    · have h := suffixInitVal_fin3_twoAct false true bool_cov bos3U perm120
      change suffixInitVal bos3Game perm120 0 = _ ∧ suffixInitVal bos3Game perm120 1 = _ ∧
        suffixInitVal bos3Game perm120 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [bos3U, permProf_120, perm120_ev.1, perm120_ev.2.1, perm120_ev.2.2]
  · refine bos3Game_init_perm perm201 (Or.inl ⟨by decide, eval_one perm201 ![10, 0, 0] ?_ ?_⟩)
    · have h := initVal_fin3_twoAct false true bool_cov bos3U perm201
      change initVal bos3Game perm201 0 = _ ∧ initVal bos3Game perm201 1 = _ ∧
        initVal bos3Game perm201 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [bos3U, permProf_201, perm201_ev.1, perm201_ev.2.1, perm201_ev.2.2]
    · have h := suffixInitVal_fin3_twoAct false true bool_cov bos3U perm201
      change suffixInitVal bos3Game perm201 0 = _ ∧ suffixInitVal bos3Game perm201 1 = _ ∧
        suffixInitVal bos3Game perm201 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [bos3U, permProf_201, perm201_ev.1, perm201_ev.2.1, perm201_ev.2.2]
  · refine bos3Game_init_perm perm210 (Or.inr ⟨by decide, eval_one perm210 ![0, 10, 0] ?_ ?_⟩)
    · have h := initVal_fin3_twoAct false true bool_cov bos3U perm210
      change initVal bos3Game perm210 0 = _ ∧ initVal bos3Game perm210 1 = _ ∧
        initVal bos3Game perm210 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [bos3U, permProf_210, perm210_ev.1, perm210_ev.2.1, perm210_ev.2.2]
    · have h := suffixInitVal_fin3_twoAct false true bool_cov bos3U perm210
      change suffixInitVal bos3Game perm210 0 = _ ∧ suffixInitVal bos3Game perm210 1 = _ ∧
        suffixInitVal bos3Game perm210 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [bos3U, permProf_210, perm210_ev.1, perm210_ev.2.1, perm210_ev.2.2]

private theorem mp3Game_init_perm (σ : Equiv.Perm (Fin 3))
    (h12 : (σ.symm 1 < σ.symm 2 ∧ (∀ i : Fin 3, initVal mp3Game σ (σ.symm i) = ![0, 0, 2] i ∧
      suffixInitVal mp3Game σ (σ.symm i) = ![0, 0, 2] i)) ∨
    (σ.symm 2 < σ.symm 1 ∧ (∀ i : Fin 3, initVal mp3Game σ (σ.symm i) = ![0, 2, 0] i ∧
      suffixInitVal mp3Game σ (σ.symm i) = ![0, 2, 0] i))) :
    ∀ i : Fin 3,
      initVal mp3Game σ (σ.symm i) =
        (match i with
          | ⟨0, _⟩ => 0
          | ⟨1, _⟩ => if σ.symm 2 < σ.symm 1 then 2 else 0
          | ⟨2, _⟩ => if σ.symm 1 < σ.symm 2 then 2 else 0) ∧
      suffixInitVal mp3Game σ (σ.symm i) =
        (match i with
          | ⟨0, _⟩ => 0
          | ⟨1, _⟩ => if σ.symm 2 < σ.symm 1 then 2 else 0
          | ⟨2, _⟩ => if σ.symm 1 < σ.symm 2 then 2 else 0) := by
  intro i
  rcases h12 with ⟨hlt, h⟩ | ⟨hlt, h⟩
  · have hnot : ¬ (σ.symm 2 < σ.symm 1) := not_lt.mpr (le_of_lt hlt)
    rw [(h i).1, (h i).2]; fin_cases i <;> simp [hlt, hnot]
  · have hnot : ¬ (σ.symm 1 < σ.symm 2) := not_lt.mpr (le_of_lt hlt)
    rw [(h i).1, (h i).2]; fin_cases i <;> simp [hlt, hnot]

/-- Exact Chain-ROSE and Suffix-ROSE values of `mp3Game` for every `σ ∈ S_3`. -/
private theorem mp3Game_init_eq (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    initVal mp3Game σ (σ.symm i) =
      (match i with
        | ⟨0, _⟩ => 0
        | ⟨1, _⟩ => if σ.symm 2 < σ.symm 1 then 2 else 0
        | ⟨2, _⟩ => if σ.symm 1 < σ.symm 2 then 2 else 0) ∧
    suffixInitVal mp3Game σ (σ.symm i) =
      (match i with
        | ⟨0, _⟩ => 0
        | ⟨1, _⟩ => if σ.symm 2 < σ.symm 1 then 2 else 0
        | ⟨2, _⟩ => if σ.symm 1 < σ.symm 2 then 2 else 0) := by
  have eval_one : ∀ (π : Equiv.Perm (Fin 3)) (v : Fin 3 → ℚ),
      (initVal mp3Game π 0 = v (π 0) ∧ initVal mp3Game π 1 = v (π 1) ∧
        initVal mp3Game π 2 = v (π 2)) →
      (suffixInitVal mp3Game π 0 = v (π 0) ∧ suffixInitVal mp3Game π 1 = v (π 1) ∧
        suffixInitVal mp3Game π 2 = v (π 2)) →
      ∀ j : Fin 3, initVal mp3Game π (π.symm j) = v j ∧
        suffixInitVal mp3Game π (π.symm j) = v j := by
    intro π v hC hS j
    have h3 : π.symm j = 0 ∨ π.symm j = 1 ∨ π.symm j = 2 := by have := (π.symm j).isLt; omega
    rcases h3 with hk | hk | hk
    · have hj : π 0 = j := by rw [← hk, π.apply_symm_apply]
      rw [hk, hC.1, hS.1, hj]; exact ⟨rfl, rfl⟩
    · have hj : π 1 = j := by rw [← hk, π.apply_symm_apply]
      rw [hk, hC.2.1, hS.2.1, hj]; exact ⟨rfl, rfl⟩
    · have hj : π 2 = j := by rw [← hk, π.apply_symm_apply]
      rw [hk, hC.2.2, hS.2.2, hj]; exact ⟨rfl, rfl⟩
  have hσ : σ = perm012 ∨ σ = perm021 ∨ σ = perm102 ∨ σ = perm120 ∨ σ = perm201 ∨ σ = perm210 := by
    have hall : ∀ π : Equiv.Perm (Fin 3),
        π = perm012 ∨ π = perm021 ∨ π = perm102 ∨ π = perm120 ∨ π = perm201 ∨ π = perm210 := by
      decide
    exact hall σ
  revert i
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · refine mp3Game_init_perm perm012 (Or.inl ⟨by decide, eval_one perm012 ![0, 0, 2] ?_ ?_⟩)
    · have h := initVal_fin3_twoAct false true bool_cov mp3U perm012
      change initVal mp3Game perm012 0 = _ ∧ initVal mp3Game perm012 1 = _ ∧
        initVal mp3Game perm012 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [mp3U, permProf_012, perm012_ev.1, perm012_ev.2.1, perm012_ev.2.2]
    · have h := suffixInitVal_fin3_twoAct false true bool_cov mp3U perm012
      change suffixInitVal mp3Game perm012 0 = _ ∧ suffixInitVal mp3Game perm012 1 = _ ∧
        suffixInitVal mp3Game perm012 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [mp3U, permProf_012, perm012_ev.1, perm012_ev.2.1, perm012_ev.2.2]
  · refine mp3Game_init_perm perm021 (Or.inr ⟨by decide, eval_one perm021 ![0, 2, 0] ?_ ?_⟩)
    · have h := initVal_fin3_twoAct false true bool_cov mp3U perm021
      change initVal mp3Game perm021 0 = _ ∧ initVal mp3Game perm021 1 = _ ∧
        initVal mp3Game perm021 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [mp3U, permProf_021, perm021_ev.1, perm021_ev.2.1, perm021_ev.2.2]
    · have h := suffixInitVal_fin3_twoAct false true bool_cov mp3U perm021
      change suffixInitVal mp3Game perm021 0 = _ ∧ suffixInitVal mp3Game perm021 1 = _ ∧
        suffixInitVal mp3Game perm021 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [mp3U, permProf_021, perm021_ev.1, perm021_ev.2.1, perm021_ev.2.2]
  · refine mp3Game_init_perm perm102 (Or.inl ⟨by decide, eval_one perm102 ![0, 0, 2] ?_ ?_⟩)
    · have h := initVal_fin3_twoAct false true bool_cov mp3U perm102
      change initVal mp3Game perm102 0 = _ ∧ initVal mp3Game perm102 1 = _ ∧
        initVal mp3Game perm102 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [mp3U, permProf_102, perm102_ev.1, perm102_ev.2.1, perm102_ev.2.2]
    · have h := suffixInitVal_fin3_twoAct false true bool_cov mp3U perm102
      change suffixInitVal mp3Game perm102 0 = _ ∧ suffixInitVal mp3Game perm102 1 = _ ∧
        suffixInitVal mp3Game perm102 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [mp3U, permProf_102, perm102_ev.1, perm102_ev.2.1, perm102_ev.2.2]
  · refine mp3Game_init_perm perm120 (Or.inl ⟨by decide, eval_one perm120 ![0, 0, 2] ?_ ?_⟩)
    · have h := initVal_fin3_twoAct false true bool_cov mp3U perm120
      change initVal mp3Game perm120 0 = _ ∧ initVal mp3Game perm120 1 = _ ∧
        initVal mp3Game perm120 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [mp3U, permProf_120, perm120_ev.1, perm120_ev.2.1, perm120_ev.2.2]
    · have h := suffixInitVal_fin3_twoAct false true bool_cov mp3U perm120
      change suffixInitVal mp3Game perm120 0 = _ ∧ suffixInitVal mp3Game perm120 1 = _ ∧
        suffixInitVal mp3Game perm120 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [mp3U, permProf_120, perm120_ev.1, perm120_ev.2.1, perm120_ev.2.2]
  · refine mp3Game_init_perm perm201 (Or.inr ⟨by decide, eval_one perm201 ![0, 2, 0] ?_ ?_⟩)
    · have h := initVal_fin3_twoAct false true bool_cov mp3U perm201
      change initVal mp3Game perm201 0 = _ ∧ initVal mp3Game perm201 1 = _ ∧
        initVal mp3Game perm201 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [mp3U, permProf_201, perm201_ev.1, perm201_ev.2.1, perm201_ev.2.2]
    · have h := suffixInitVal_fin3_twoAct false true bool_cov mp3U perm201
      change suffixInitVal mp3Game perm201 0 = _ ∧ suffixInitVal mp3Game perm201 1 = _ ∧
        suffixInitVal mp3Game perm201 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [mp3U, permProf_201, perm201_ev.1, perm201_ev.2.1, perm201_ev.2.2]
  · refine mp3Game_init_perm perm210 (Or.inr ⟨by decide, eval_one perm210 ![0, 2, 0] ?_ ?_⟩)
    · have h := initVal_fin3_twoAct false true bool_cov mp3U perm210
      change initVal mp3Game perm210 0 = _ ∧ initVal mp3Game perm210 1 = _ ∧
        initVal mp3Game perm210 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [mp3U, permProf_210, perm210_ev.1, perm210_ev.2.1, perm210_ev.2.2]
    · have h := suffixInitVal_fin3_twoAct false true bool_cov mp3U perm210
      change suffixInitVal mp3Game perm210 0 = _ ∧ suffixInitVal mp3Game perm210 1 = _ ∧
        suffixInitVal mp3Game perm210 2 = _ at h
      rw [h.1, h.2.1, h.2.2]
      norm_num [mp3U, permProf_210, perm210_ev.1, perm210_ev.2.1, perm210_ev.2.2]

private theorem suffixInitVal_parallelAdd.{u1, u2} {n : ℕ} {R : Type u1} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (G H : NPlayerGame.{u1, u2} n R) (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    suffixInitVal (G.parallelAdd H) σ b = suffixInitVal G σ b + suffixInitVal H σ b := by
  unfold suffixInitVal
  have hperm : (G.parallelAdd H).permute σ = (G.permute σ).parallelAdd (H.permute σ) := by
    rcases G with ⟨AG, UG⟩; rcases H with ⟨AH, UH⟩
    dsimp [NPlayerGame.permute, NPlayerGame.parallelAdd]
    congr 1; funext x i
    change UG _ _ + UH _ _ = UG _ _ + UH _ _
    have hfst : ∀ (k₁ k₂ : Fin n) (h : k₁ = k₂) (p : AG k₁ × AH k₁),
        (cast (congrArg (fun k => AG k × AH k) h) p).1 = cast (congrArg AG h) p.1 := by
      rintro _ _ rfl _; rfl
    have hsnd : ∀ (k₁ k₂ : Fin n) (h : k₁ = k₂) (p : AG k₁ × AH k₁),
        (cast (congrArg (fun k => AG k × AH k) h) p).2 = cast (congrArg AH h) p.2 := by
      rintro _ _ rfl _; rfl
    congr 1
    · congr 1; funext j; exact hfst _ _ (σ.apply_symm_apply j) (x (σ.symm j))
    · congr 1; funext j; exact hsnd _ _ (σ.apply_symm_apply j) (x (σ.symm j))
  rw [hperm, suffixInitId_parallelAdd]

/-- Exact closed-form formula for BOTH `initVal bosMpGame σ` and `suffixInitVal bosMpGame σ`
for every permutation `σ ∈ S_3` (by `parallelAdd` linearity!). -/
theorem bosMpGame_init_eq (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    initVal bosMpGame σ (σ.symm i) =
      (match i with
        | ⟨0, _⟩ => if σ.symm 0 < σ.symm 1 then 10 else 0
        | ⟨1, _⟩ => (if σ.symm 1 < σ.symm 0 then 10 else 0) +
                    (if σ.symm 2 < σ.symm 1 then 2 else 0)
        | ⟨2, _⟩ => if σ.symm 1 < σ.symm 2 then 2 else 0) ∧
    suffixInitVal bosMpGame σ (σ.symm i) = initVal bosMpGame σ (σ.symm i) := by
  have hB := bos3Game_init_eq σ i
  have hM := mp3Game_init_eq σ i
  have hC : initVal bosMpGame σ (σ.symm i) =
      initVal bos3Game σ (σ.symm i) + initVal mp3Game σ (σ.symm i) :=
    initVal_parallelAdd bos3Game mp3Game σ (σ.symm i)
  have hS : suffixInitVal bosMpGame σ (σ.symm i) =
      suffixInitVal bos3Game σ (σ.symm i) + suffixInitVal mp3Game σ (σ.symm i) :=
    suffixInitVal_parallelAdd bos3Game mp3Game σ (σ.symm i)
  rw [hC, hS, hB.1, hB.2, hM.1, hM.2]
  fin_cases i <;> simp

/-- Explicit per-permutation table for `bosMpGame` (for instant arithmetic evaluation). -/
private theorem bosMpGame_perm_vals :
    (∀ i, initVal bosMpGame perm012 (perm012.symm i) = ![10, 0, 2] i) ∧
    (∀ i, initVal bosMpGame perm021 (perm021.symm i) = ![10, 2, 0] i) ∧
    (∀ i, initVal bosMpGame perm102 (perm102.symm i) = ![0, 10, 2] i) ∧
    (∀ i, initVal bosMpGame perm120 (perm120.symm i) = ![0, 10, 2] i) ∧
    (∀ i, initVal bosMpGame perm201 (perm201.symm i) = ![10, 2, 0] i) ∧
    (∀ i, initVal bosMpGame perm210 (perm210.symm i) = ![0, 12, 0] i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [(bosMpGame_init_eq perm012 i).1]; fin_cases i <;> dsimp only
    · rw [if_pos (by decide)]; rfl
    · rw [if_neg (by decide), if_neg (by decide)]; norm_num
    · rw [if_pos (by decide)]; rfl
  · intro i; rw [(bosMpGame_init_eq perm021 i).1]; fin_cases i <;> dsimp only
    · rw [if_pos (by decide)]; rfl
    · rw [if_neg (by decide), if_pos (by decide)]; norm_num
    · rw [if_neg (by decide)]; rfl
  · intro i; rw [(bosMpGame_init_eq perm102 i).1]; fin_cases i <;> dsimp only
    · rw [if_neg (by decide)]; rfl
    · rw [if_pos (by decide), if_neg (by decide)]; norm_num
    · rw [if_pos (by decide)]; rfl
  · intro i; rw [(bosMpGame_init_eq perm120 i).1]; fin_cases i <;> dsimp only
    · rw [if_neg (by decide)]; rfl
    · rw [if_pos (by decide), if_neg (by decide)]; norm_num
    · rw [if_pos (by decide)]; rfl
  · intro i; rw [(bosMpGame_init_eq perm201 i).1]; fin_cases i <;> dsimp only
    · rw [if_pos (by decide)]; rfl
    · rw [if_neg (by decide), if_pos (by decide)]; norm_num
    · rw [if_neg (by decide)]; rfl
  · intro i; rw [(bosMpGame_init_eq perm210 i).1]; fin_cases i <;> dsimp only
    · rw [if_neg (by decide)]; rfl
    · rw [if_pos (by decide), if_pos (by decide)]; norm_num
    · rw [if_neg (by decide)]; rfl

/-- **Base Values of `bosMpGame`**: BOTH Chain-ROSE and Suffix-ROSE assign `![5, 6, 1]`. -/
theorem bosMpGame_base_values :
    roseVal bosMpGame = ![5, 6, 1] ∧ suffixRoseVal bosMpGame = ![5, 6, 1] := by
  have heq : suffixRoseVal bosMpGame = roseVal bosMpGame := by
    funext i
    unfold suffixRoseVal roseVal
    congr 1
    exact Finset.sum_congr rfl fun σ _ => (bosMpGame_init_eq σ i).2
  rw [heq]
  have hR : roseVal bosMpGame = ![5, 6, 1] := by
    have ⟨h0, h1, h2, h3, h4, h5⟩ := bosMpGame_perm_vals
    funext i
    unfold roseVal
    rw [sum_perm_fin3, h0 i, h1 i, h2 i, h3 i, h4 i, h5 i]
    fin_cases i <;> norm_num [Nat.factorial]
  exact ⟨hR, hR⟩

/-- Closed-form 8-entry payoff table for the 3-player timing meta-game on `bosMpGame`. -/
def bosMpTimingPayoff (t : Fin 3 → TimingAction) (i : Fin 3) : ℚ :=
  match t 0, t 1, t 2 with
  | .commitEarly, .commitEarly, .commitEarly => ![5, 6, 1] i
  | .commitEarly, .commitEarly, .wait        => ![5, 5, 2] i
  | .commitEarly, .wait,        .commitEarly => ![10, 2, 0] i
  | .commitEarly, .wait,        .wait        => ![10, 1, 1] i
  | .wait,        .commitEarly, .commitEarly => ![0, 11, 1] i
  | .wait,        .commitEarly, .wait        => ![0, 10, 2] i
  | .wait,        .wait,        .commitEarly => ![5, 7, 0] i
  | .wait,        .wait,        .wait        => ![5, 6, 1] i

/-- Both `timingMetaGameN bosMpGame` AND `blockTimingMetaGame3 bosMpGame` have the **exact same**
8-entry payoff table `bosMpTimingPayoff`! -/
theorem bosMpGame_timing_payoffs (t : Fin 3 → TimingAction) (i : Fin 3) :
    (timingMetaGameN bosMpGame).U t i = bosMpTimingPayoff t i ∧
    (blockTimingMetaGame3 bosMpGame).U t i = bosMpTimingPayoff t i := by
  have ⟨p0, p1, p2, p3, p4, p5⟩ := bosMpGame_perm_vals
  have hE : t = ![t 0, t 1, t 2] := by funext j; fin_cases j <;> rfl
  rw [hE]
  cases h0 : t 0 <;> cases h1 : t 1 <;> cases h2 : t 2
  · -- (e, e, e)
    have hcp : compatiblePerms ![TimingAction.commitEarly, .commitEarly, .commitEarly] =
        Finset.univ := by decide
    have hE3 : (Finset.univ.filter (fun j : Fin 3 =>
        ![TimingAction.commitEarly, .commitEarly, .commitEarly] j = .commitEarly)).card = 3 := by
      decide
    constructor
    · unfold timingMetaGameN bosMpTimingPayoff
      dsimp only
      rw [hcp, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, sum_perm_fin3,
        p0 i, p1 i, p2 i, p3 i, p4 i, p5 i]
      fin_cases i <;> norm_num [Nat.factorial]
    · unfold blockTimingMetaGame3 block2Val bosMpTimingPayoff
      dsimp only
      rw [hE3, if_neg (by decide), if_neg (by decide),
        bosMpGame_base_values.1, bosMpGame_base_values.2]
      fin_cases i <;> norm_num
  · -- (e, e, w)
    have hcp : compatiblePerms ![TimingAction.commitEarly, .commitEarly, .wait] =
        {perm012, perm102} := by decide
    have hEf : Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) =>
        σ 2 ∉ Finset.univ.filter (fun j : Fin 3 =>
          ![TimingAction.commitEarly, .commitEarly, .wait] j = .commitEarly)) =
        {perm012, perm102} := by decide
    have hEc : (Finset.univ.filter (fun j : Fin 3 =>
        ![TimingAction.commitEarly, .commitEarly, .wait] j = .commitEarly)).card = 2 := by decide
    constructor
    · unfold timingMetaGameN bosMpTimingPayoff; dsimp only
      rw [hcp, Finset.card_pair (by decide), Finset.sum_pair (by decide), p0 i, p2 i]
      fin_cases i <;> norm_num
    · unfold blockTimingMetaGame3 block2Val bosMpTimingPayoff; dsimp only
      rw [hEc, if_pos rfl, hEf, Finset.sum_pair (by decide), p0 i, p2 i]
      fin_cases i <;> norm_num
  · -- (e, w, e)
    have hcp : compatiblePerms ![TimingAction.commitEarly, .wait, .commitEarly] =
        {perm021, perm201} := by decide
    have hEf : Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) =>
        σ 2 ∉ Finset.univ.filter (fun j : Fin 3 =>
          ![TimingAction.commitEarly, .wait, .commitEarly] j = .commitEarly)) =
        {perm021, perm201} := by decide
    have hEc : (Finset.univ.filter (fun j : Fin 3 =>
        ![TimingAction.commitEarly, .wait, .commitEarly] j = .commitEarly)).card = 2 := by decide
    constructor
    · unfold timingMetaGameN bosMpTimingPayoff; dsimp only
      rw [hcp, Finset.card_pair (by decide), Finset.sum_pair (by decide), p1 i, p4 i]
      fin_cases i <;> norm_num
    · unfold blockTimingMetaGame3 block2Val bosMpTimingPayoff; dsimp only
      rw [hEc, if_pos rfl, hEf, Finset.sum_pair (by decide), p1 i, p4 i]
      fin_cases i <;> norm_num
  · -- (e, w, w)
    have hcp : compatiblePerms ![TimingAction.commitEarly, .wait, .wait] =
        {perm012, perm021} := by decide
    have hEf : Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) =>
        σ 0 ∈ Finset.univ.filter (fun j : Fin 3 =>
          ![TimingAction.commitEarly, .wait, .wait] j = .commitEarly)) =
        {perm012, perm021} := by decide
    have hEc : (Finset.univ.filter (fun j : Fin 3 =>
        ![TimingAction.commitEarly, .wait, .wait] j = .commitEarly)).card = 1 := by decide
    constructor
    · unfold timingMetaGameN bosMpTimingPayoff; dsimp only
      rw [hcp, Finset.card_pair (by decide), Finset.sum_pair (by decide), p0 i, p1 i]
      fin_cases i <;> norm_num
    · unfold blockTimingMetaGame3 block2Val bosMpTimingPayoff; dsimp only
      rw [hEc, if_neg (by decide), if_pos rfl, hEf, Finset.sum_pair (by decide),
        (bosMpGame_init_eq perm012 i).2, (bosMpGame_init_eq perm021 i).2, p0 i, p1 i]
      fin_cases i <;> norm_num
  · -- (w, e, e)
    have hcp : compatiblePerms ![TimingAction.wait, .commitEarly, .commitEarly] =
        {perm120, perm210} := by decide
    have hEf : Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) =>
        σ 2 ∉ Finset.univ.filter (fun j : Fin 3 =>
          ![TimingAction.wait, .commitEarly, .commitEarly] j = .commitEarly)) =
        {perm120, perm210} := by decide
    have hEc : (Finset.univ.filter (fun j : Fin 3 =>
        ![TimingAction.wait, .commitEarly, .commitEarly] j = .commitEarly)).card = 2 := by decide
    constructor
    · unfold timingMetaGameN bosMpTimingPayoff; dsimp only
      rw [hcp, Finset.card_pair (by decide), Finset.sum_pair (by decide), p3 i, p5 i]
      fin_cases i <;> norm_num
    · unfold blockTimingMetaGame3 block2Val bosMpTimingPayoff; dsimp only
      rw [hEc, if_pos rfl, hEf, Finset.sum_pair (by decide), p3 i, p5 i]
      fin_cases i <;> norm_num
  · -- (w, e, w)
    have hcp : compatiblePerms ![TimingAction.wait, .commitEarly, .wait] =
        {perm102, perm120} := by decide
    have hEf : Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) =>
        σ 0 ∈ Finset.univ.filter (fun j : Fin 3 =>
          ![TimingAction.wait, .commitEarly, .wait] j = .commitEarly)) =
        {perm102, perm120} := by decide
    have hEc : (Finset.univ.filter (fun j : Fin 3 =>
        ![TimingAction.wait, .commitEarly, .wait] j = .commitEarly)).card = 1 := by decide
    constructor
    · unfold timingMetaGameN bosMpTimingPayoff; dsimp only
      rw [hcp, Finset.card_pair (by decide), Finset.sum_pair (by decide), p2 i, p3 i]
      fin_cases i <;> norm_num
    · unfold blockTimingMetaGame3 block2Val bosMpTimingPayoff; dsimp only
      rw [hEc, if_neg (by decide), if_pos rfl, hEf, Finset.sum_pair (by decide),
        (bosMpGame_init_eq perm102 i).2, (bosMpGame_init_eq perm120 i).2, p2 i, p3 i]
      fin_cases i <;> norm_num
  · -- (w, w, e)
    have hcp : compatiblePerms ![TimingAction.wait, .wait, .commitEarly] =
        {perm201, perm210} := by decide
    have hEf : Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) =>
        σ 0 ∈ Finset.univ.filter (fun j : Fin 3 =>
          ![TimingAction.wait, .wait, .commitEarly] j = .commitEarly)) =
        {perm201, perm210} := by decide
    have hEc : (Finset.univ.filter (fun j : Fin 3 =>
        ![TimingAction.wait, .wait, .commitEarly] j = .commitEarly)).card = 1 := by decide
    constructor
    · unfold timingMetaGameN bosMpTimingPayoff; dsimp only
      rw [hcp, Finset.card_pair (by decide), Finset.sum_pair (by decide), p4 i, p5 i]
      fin_cases i <;> norm_num
    · unfold blockTimingMetaGame3 block2Val bosMpTimingPayoff; dsimp only
      rw [hEc, if_neg (by decide), if_pos rfl, hEf, Finset.sum_pair (by decide),
        (bosMpGame_init_eq perm201 i).2, (bosMpGame_init_eq perm210 i).2, p4 i, p5 i]
      fin_cases i <;> norm_num
  · -- (w, w, w)
    have hcp : compatiblePerms ![TimingAction.wait, .wait, .wait] = Finset.univ := by decide
    have hE0 : (Finset.univ.filter (fun j : Fin 3 =>
        ![TimingAction.wait, .wait, .wait] j = .commitEarly)).card = 0 := by decide
    constructor
    · unfold timingMetaGameN bosMpTimingPayoff; dsimp only
      rw [hcp, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, sum_perm_fin3,
        p0 i, p1 i, p2 i, p3 i, p4 i, p5 i]
      fin_cases i <;> norm_num [Nat.factorial]
    · unfold blockTimingMetaGame3 block2Val bosMpTimingPayoff; dsimp only
      rw [hE0, if_neg (by decide), if_neg (by decide),
        bosMpGame_base_values.1, bosMpGame_base_values.2]
      fin_cases i <;> norm_num

/-- The explicit 3-player game built directly from `bosMpTimingPayoff`. -/
private def bosMpTimingGame : NPlayerGame.{0, 0} 3 ℚ := ⟨fun _ => TimingAction, bosMpTimingPayoff⟩

private theorem timingMetaGameN_bosMp_eq : timingMetaGameN bosMpGame = bosMpTimingGame := by
  unfold timingMetaGameN bosMpTimingGame
  congr 1; funext t i
  exact (bosMpGame_timing_payoffs t i).1

private theorem blockTimingMetaGame3_bosMp_eq :
    blockTimingMetaGame3 bosMpGame = bosMpTimingGame := by
  unfold blockTimingMetaGame3 bosMpTimingGame
  congr 1; funext t i
  exact (bosMpGame_timing_payoffs t i).2

/-- **Strict Dominant-Strategy Equilibrium of the 3-Player Timing Meta-Game**:
`commitEarly` strictly dominates `wait` for Players `0` and `1`, while `wait` strictly dominates
`commitEarly` for Player `2`, yielding the unique strict dominant-strategy equilibrium
`![commitEarly, commitEarly, wait]` with payoff `![5, 5, 2]`! -/
theorem bosMpGame_timing_strict_dominant :
    (∀ t : Fin 3 → TimingAction,
      (timingMetaGameN bosMpGame).U (Function.update t 0 .wait) 0 <
      (timingMetaGameN bosMpGame).U (Function.update t 0 .commitEarly) 0) ∧
    (∀ t : Fin 3 → TimingAction,
      (timingMetaGameN bosMpGame).U (Function.update t 1 .wait) 1 <
      (timingMetaGameN bosMpGame).U (Function.update t 1 .commitEarly) 1) ∧
    (∀ t : Fin 3 → TimingAction,
      (timingMetaGameN bosMpGame).U (Function.update t 2 .commitEarly) 2 <
      (timingMetaGameN bosMpGame).U (Function.update t 2 .wait) 2) ∧
    (∀ i : Fin 3,
      (timingMetaGameN bosMpGame).U ![.commitEarly, .commitEarly, .wait] i = ![5, 5, 2] i) := by
  have hU : ∀ (t : Fin 3 → TimingAction) (i : Fin 3),
      (timingMetaGameN bosMpGame).U t i = bosMpTimingPayoff t i :=
    fun t i => (bosMpGame_timing_payoffs t i).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    have h1 := hU (Function.update t 0 .wait) 0
    have h2 := hU (Function.update t 0 .commitEarly) 0
    refine lt_of_eq_of_lt h1 (lt_of_lt_of_eq ?_ h2.symm)
    unfold bosMpTimingPayoff
    simp only [Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    cases t 1 <;> cases t 2 <;> norm_num
  · intro t
    have h1 := hU (Function.update t 1 .wait) 1
    have h2 := hU (Function.update t 1 .commitEarly) 1
    refine lt_of_eq_of_lt h1 (lt_of_lt_of_eq ?_ h2.symm)
    unfold bosMpTimingPayoff
    simp only [Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    cases t 0 <;> cases t 2 <;> norm_num
  · intro t
    have h1 := hU (Function.update t 2 .commitEarly) 2
    have h2 := hU (Function.update t 2 .wait) 2
    refine lt_of_eq_of_lt h1 (lt_of_lt_of_eq ?_ h2.symm)
    unfold bosMpTimingPayoff
    simp only [Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    cases t 0 <;> cases t 1 <;> norm_num
  · intro i
    exact (hU ![.commitEarly, .commitEarly, .wait] i).trans rfl

/-- **TU Timing Collusion Gap (`timing3_tu_collusion_gap`)**:
Although `![commitEarly, commitEarly, wait]` is a strict dominant-strategy equilibrium giving
coalition `{0, 1}` joint payoff `5 + 5 = 10`, coalition `{0, 1}` can **collude with transferable
utility** (Player `1` switches to `wait`, shifting payoff from `(5, 5, 2)` to `(10, 1, 1)`) to
guarantee coalitional `α`-maximin `11 > 10`! -/
theorem timing3_tu_collusion_gap :
    (11 : ℚ) ≤ alphaMaximin (timingMetaGameN bosMpGame) {0, 1} ∧
    (timingMetaGameN bosMpGame).U ![.commitEarly, .commitEarly, .wait] 0 +
      (timingMetaGameN bosMpGame).U ![.commitEarly, .commitEarly, .wait] 1 = 10 := by
  constructor
  · rw [timingMetaGameN_bosMp_eq]
    unfold alphaMaximin
    let s : ∀ i : {i : Fin 3 // i ∈ ({0, 1} : Finset (Fin 3))}, bosMpTimingGame.A i.1 := fun i =>
      if i.1 = 0 then .commitEarly else .wait
    refine le_trans ?_ (le_finMax _ s)
    refine le_finMin_iff.mpr fun t => ?_
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    have h0 : combineProfile bosMpTimingGame {0, 1} s t 0 = .commitEarly := by
      simp [combineProfile, s]; rfl
    have h1 : combineProfile bosMpTimingGame {0, 1} s t 1 = .wait := by
      simp [combineProfile, s]; rfl
    change (11 : ℚ) ≤ bosMpTimingPayoff (combineProfile bosMpTimingGame {0, 1} s t) 0 +
      bosMpTimingPayoff (combineProfile bosMpTimingGame {0, 1} s t) 1
    unfold bosMpTimingPayoff
    rw [h0, h1]
    cases (combineProfile bosMpTimingGame {0, 1} s t 2 : TimingAction) <;> norm_num
  · have h0 := (bosMpGame_timing_payoffs ![.commitEarly, .commitEarly, .wait] 0).1
    have h1 := (bosMpGame_timing_payoffs ![.commitEarly, .commitEarly, .wait] 1).1
    have hsum : bosMpTimingPayoff ![.commitEarly, .commitEarly, .wait] 0 +
        bosMpTimingPayoff ![.commitEarly, .commitEarly, .wait] 1 = 10 := by
      norm_num [bosMpTimingPayoff]
    exact (congrArg₂ (· + ·) h0 h1).trans hsum

/-! ### §5 Universal Breakdown of Reflective Timing Stability & Order-Invariance at `n = 3` -/

/-- Exact Chain-ROSE values of `timingMetaGameN bosMpGame` on all 6 permutations `σ ∈ S_3`. -/
private theorem bosMpTiming_chain_vals :
    (∀ i : Fin 3, initVal (timingMetaGameN bosMpGame) perm012 (perm012.symm i) = ![6, 5, 1] i) ∧
    (∀ i : Fin 3, initVal (timingMetaGameN bosMpGame) perm021 (perm021.symm i) = ![5, 5, 2] i) ∧
    (∀ i : Fin 3, initVal (timingMetaGameN bosMpGame) perm102 (perm102.symm i) = ![6, 5, 1] i) ∧
    (∀ i : Fin 3, initVal (timingMetaGameN bosMpGame) perm120 (perm120.symm i) = ![5, 5, 2] i) ∧
    (∀ i : Fin 3, initVal (timingMetaGameN bosMpGame) perm201 (perm201.symm i) = ![6, 5, 1] i) ∧
    (∀ i : Fin 3, initVal (timingMetaGameN bosMpGame) perm210 (perm210.symm i) = ![5, 5, 2] i) := by
  rw [timingMetaGameN_bosMp_eq]
  have eval_one : ∀ (π : Equiv.Perm (Fin 3)) (v : Fin 3 → ℚ),
      (initVal bosMpTimingGame π 0 = v (π 0) ∧ initVal bosMpTimingGame π 1 = v (π 1) ∧
        initVal bosMpTimingGame π 2 = v (π 2)) →
      ∀ j : Fin 3, initVal bosMpTimingGame π (π.symm j) = v j := by
    intro π v hC j
    have h3 : π.symm j = 0 ∨ π.symm j = 1 ∨ π.symm j = 2 := by have := (π.symm j).isLt; omega
    rcases h3 with hk | hk | hk
    · have hj : π 0 = j := by rw [← hk, π.apply_symm_apply]
      rw [hk, hC.1, hj]
    · have hj : π 1 = j := by rw [← hk, π.apply_symm_apply]
      rw [hk, hC.2.1, hj]
    · have hj : π 2 = j := by rw [← hk, π.apply_symm_apply]
      rw [hk, hC.2.2, hj]
  refine ⟨eval_one perm012 ![6, 5, 1] ?_, eval_one perm021 ![5, 5, 2] ?_,
          eval_one perm102 ![6, 5, 1] ?_, eval_one perm120 ![5, 5, 2] ?_,
          eval_one perm201 ![6, 5, 1] ?_, eval_one perm210 ![5, 5, 2] ?_⟩
  · have h := initVal_fin3_twoAct .commitEarly .wait timing_cov bosMpTimingPayoff perm012
    change initVal bosMpTimingGame perm012 0 = _ ∧ initVal bosMpTimingGame perm012 1 = _ ∧
      initVal bosMpTimingGame perm012 2 = _ at h
    rw [h.1, h.2.1, h.2.2]
    norm_num [bosMpTimingPayoff, permProf_012, perm012_ev.1, perm012_ev.2.1, perm012_ev.2.2]
  · have h := initVal_fin3_twoAct .commitEarly .wait timing_cov bosMpTimingPayoff perm021
    change initVal bosMpTimingGame perm021 0 = _ ∧ initVal bosMpTimingGame perm021 1 = _ ∧
      initVal bosMpTimingGame perm021 2 = _ at h
    rw [h.1, h.2.1, h.2.2]
    norm_num [bosMpTimingPayoff, permProf_021, perm021_ev.1, perm021_ev.2.1, perm021_ev.2.2]
  · have h := initVal_fin3_twoAct .commitEarly .wait timing_cov bosMpTimingPayoff perm102
    change initVal bosMpTimingGame perm102 0 = _ ∧ initVal bosMpTimingGame perm102 1 = _ ∧
      initVal bosMpTimingGame perm102 2 = _ at h
    rw [h.1, h.2.1, h.2.2]
    norm_num [bosMpTimingPayoff, permProf_102, perm102_ev.1, perm102_ev.2.1, perm102_ev.2.2]
  · have h := initVal_fin3_twoAct .commitEarly .wait timing_cov bosMpTimingPayoff perm120
    change initVal bosMpTimingGame perm120 0 = _ ∧ initVal bosMpTimingGame perm120 1 = _ ∧
      initVal bosMpTimingGame perm120 2 = _ at h
    rw [h.1, h.2.1, h.2.2]
    norm_num [bosMpTimingPayoff, permProf_120, perm120_ev.1, perm120_ev.2.1, perm120_ev.2.2]
  · have h := initVal_fin3_twoAct .commitEarly .wait timing_cov bosMpTimingPayoff perm201
    change initVal bosMpTimingGame perm201 0 = _ ∧ initVal bosMpTimingGame perm201 1 = _ ∧
      initVal bosMpTimingGame perm201 2 = _ at h
    rw [h.1, h.2.1, h.2.2]
    norm_num [bosMpTimingPayoff, permProf_201, perm201_ev.1, perm201_ev.2.1, perm201_ev.2.2]
  · have h := initVal_fin3_twoAct .commitEarly .wait timing_cov bosMpTimingPayoff perm210
    change initVal bosMpTimingGame perm210 0 = _ ∧ initVal bosMpTimingGame perm210 1 = _ ∧
      initVal bosMpTimingGame perm210 2 = _ at h
    rw [h.1, h.2.1, h.2.2]
    norm_num [bosMpTimingPayoff, permProf_210, perm210_ev.1, perm210_ev.2.1, perm210_ev.2.2]

/-- Exact Suffix-ROSE values of `blockTimingMetaGame3 bosMpGame` on all 6 permutations `σ ∈ S_3`. -/
private theorem bosMpTiming_suffix_vals :
    (∀ i : Fin 3, suffixInitVal (blockTimingMetaGame3 bosMpGame) perm012 (perm012.symm i) =
      ![5, 5, 2] i) ∧
    (∀ i : Fin 3, suffixInitVal (blockTimingMetaGame3 bosMpGame) perm021 (perm021.symm i) =
      ![5, 5, 2] i) ∧
    (∀ i : Fin 3, suffixInitVal (blockTimingMetaGame3 bosMpGame) perm102 (perm102.symm i) =
      ![6, 5, 1] i) ∧
    (∀ i : Fin 3, suffixInitVal (blockTimingMetaGame3 bosMpGame) perm120 (perm120.symm i) =
      ![5, 5, 2] i) ∧
    (∀ i : Fin 3, suffixInitVal (blockTimingMetaGame3 bosMpGame) perm201 (perm201.symm i) =
      ![6, 5, 1] i) ∧
    (∀ i : Fin 3, suffixInitVal (blockTimingMetaGame3 bosMpGame) perm210 (perm210.symm i) =
      ![6, 5, 1] i) := by
  rw [blockTimingMetaGame3_bosMp_eq]
  have eval_one : ∀ (π : Equiv.Perm (Fin 3)) (v : Fin 3 → ℚ),
      (suffixInitVal bosMpTimingGame π 0 = v (π 0) ∧
        suffixInitVal bosMpTimingGame π 1 = v (π 1) ∧
        suffixInitVal bosMpTimingGame π 2 = v (π 2)) →
      ∀ j : Fin 3, suffixInitVal bosMpTimingGame π (π.symm j) = v j := by
    intro π v hS j
    have h3 : π.symm j = 0 ∨ π.symm j = 1 ∨ π.symm j = 2 := by have := (π.symm j).isLt; omega
    rcases h3 with hk | hk | hk
    · have hj : π 0 = j := by rw [← hk, π.apply_symm_apply]
      rw [hk, hS.1, hj]
    · have hj : π 1 = j := by rw [← hk, π.apply_symm_apply]
      rw [hk, hS.2.1, hj]
    · have hj : π 2 = j := by rw [← hk, π.apply_symm_apply]
      rw [hk, hS.2.2, hj]
  refine ⟨eval_one perm012 ![5, 5, 2] ?_, eval_one perm021 ![5, 5, 2] ?_,
          eval_one perm102 ![6, 5, 1] ?_, eval_one perm120 ![5, 5, 2] ?_,
          eval_one perm201 ![6, 5, 1] ?_, eval_one perm210 ![6, 5, 1] ?_⟩
  · have h := suffixInitVal_fin3_twoAct .commitEarly .wait timing_cov bosMpTimingPayoff perm012
    change suffixInitVal bosMpTimingGame perm012 0 = _ ∧
      suffixInitVal bosMpTimingGame perm012 1 = _ ∧
      suffixInitVal bosMpTimingGame perm012 2 = _ at h
    rw [h.1, h.2.1, h.2.2]
    norm_num [bosMpTimingPayoff, permProf_012, perm012_ev.1, perm012_ev.2.1, perm012_ev.2.2]
  · have h := suffixInitVal_fin3_twoAct .commitEarly .wait timing_cov bosMpTimingPayoff perm021
    change suffixInitVal bosMpTimingGame perm021 0 = _ ∧
      suffixInitVal bosMpTimingGame perm021 1 = _ ∧
      suffixInitVal bosMpTimingGame perm021 2 = _ at h
    rw [h.1, h.2.1, h.2.2]
    norm_num [bosMpTimingPayoff, permProf_021, perm021_ev.1, perm021_ev.2.1, perm021_ev.2.2]
  · have h := suffixInitVal_fin3_twoAct .commitEarly .wait timing_cov bosMpTimingPayoff perm102
    change suffixInitVal bosMpTimingGame perm102 0 = _ ∧
      suffixInitVal bosMpTimingGame perm102 1 = _ ∧
      suffixInitVal bosMpTimingGame perm102 2 = _ at h
    rw [h.1, h.2.1, h.2.2]
    norm_num [bosMpTimingPayoff, permProf_102, perm102_ev.1, perm102_ev.2.1, perm102_ev.2.2]
  · have h := suffixInitVal_fin3_twoAct .commitEarly .wait timing_cov bosMpTimingPayoff perm120
    change suffixInitVal bosMpTimingGame perm120 0 = _ ∧
      suffixInitVal bosMpTimingGame perm120 1 = _ ∧
      suffixInitVal bosMpTimingGame perm120 2 = _ at h
    rw [h.1, h.2.1, h.2.2]
    norm_num [bosMpTimingPayoff, permProf_120, perm120_ev.1, perm120_ev.2.1, perm120_ev.2.2]
  · have h := suffixInitVal_fin3_twoAct .commitEarly .wait timing_cov bosMpTimingPayoff perm201
    change suffixInitVal bosMpTimingGame perm201 0 = _ ∧
      suffixInitVal bosMpTimingGame perm201 1 = _ ∧
      suffixInitVal bosMpTimingGame perm201 2 = _ at h
    rw [h.1, h.2.1, h.2.2]
    norm_num [bosMpTimingPayoff, permProf_201, perm201_ev.1, perm201_ev.2.1, perm201_ev.2.2]
  · have h := suffixInitVal_fin3_twoAct .commitEarly .wait timing_cov bosMpTimingPayoff perm210
    change suffixInitVal bosMpTimingGame perm210 0 = _ ∧
      suffixInitVal bosMpTimingGame perm210 1 = _ ∧
      suffixInitVal bosMpTimingGame perm210 2 = _ at h
    rw [h.1, h.2.1, h.2.2]
    norm_num [bosMpTimingPayoff, permProf_210, perm210_ev.1, perm210_ev.2.1, perm210_ev.2.2]

/-- **Breakdown of Reflective Timing Stability at `n = 3` (Chain-ROSE / Linear Extensions)**:
Unlike `rose2_timingMetaGame_fixedPoint` at `n = 2`, applying Chain-ROSE to the 3-player
endogenous timing meta-game of `bosMpGame` yields `![11/2, 5, 3/2]`, which equals NEITHER the
base value `![5, 6, 1]` NOR the strict dominant-strategy equilibrium `![5, 5, 2]`! -/
theorem timing3_chain_breaks_fixedPoint :
    roseVal (timingMetaGameN bosMpGame) = ![11 / 2, 5, 3 / 2] ∧
    roseVal (timingMetaGameN bosMpGame) ≠ roseVal bosMpGame ∧
    roseVal (timingMetaGameN bosMpGame) ≠ ![5, 5, 2] := by
  have hval : roseVal (timingMetaGameN bosMpGame) = ![11 / 2, 5, 3 / 2] := by
    have ⟨h0, h1, h2, h3, h4, h5⟩ := bosMpTiming_chain_vals
    funext i
    unfold roseVal
    rw [sum_perm_fin3, h0 i, h1 i, h2 i, h3 i, h4 i, h5 i]
    fin_cases i <;> norm_num [Nat.factorial]
  refine ⟨hval, ?_, ?_⟩
  · intro heq
    rw [hval, bosMpGame_base_values.1] at heq
    have h0 := congrFun heq 0
    norm_num at h0
  · intro heq
    rw [hval] at heq
    have h0 := congrFun heq 0
    norm_num at h0

/-- **Breakdown of Reflective Timing Stability at `n = 3` (Suffix-ROSE / Block Partitions)**:
Even replacing linear-extension tie-breaking with ordered-2-block partition evaluation (`block2Val`)
and evaluating via Suffix-Protected ROSE yields the EXACT same drift `![11/2, 5, 3/2]` — proving
the reflective timing fixed point breaks universally at `n = 3`! -/
theorem timing3_suffix_breaks_fixedPoint :
    suffixRoseVal (blockTimingMetaGame3 bosMpGame) = ![11 / 2, 5, 3 / 2] ∧
    suffixRoseVal (blockTimingMetaGame3 bosMpGame) ≠ suffixRoseVal bosMpGame ∧
    suffixRoseVal (blockTimingMetaGame3 bosMpGame) ≠ ![5, 5, 2] := by
  have hval : suffixRoseVal (blockTimingMetaGame3 bosMpGame) = ![11 / 2, 5, 3 / 2] := by
    have ⟨h0, h1, h2, h3, h4, h5⟩ := bosMpTiming_suffix_vals
    funext i
    unfold suffixRoseVal
    rw [sum_perm_fin3, h0 i, h1 i, h2 i, h3 i, h4 i, h5 i]
    fin_cases i <;> norm_num [Nat.factorial]
  refine ⟨hval, ?_, ?_⟩
  · intro heq
    rw [hval, bosMpGame_base_values.2] at heq
    have h0 := congrFun heq 0
    norm_num at h0
  · intro heq
    rw [hval] at heq
    have h0 := congrFun heq 0
    norm_num at h0

/-- **Breakdown of Timing Order-Invariance at `n = 3` (Chain-ROSE & Suffix-ROSE)**:
Unlike `timingMetaGame_commitmentPremium_zero` at `n = 2`, one round of endogenous timing at
`n = 3` does NOT eliminate commitment-order sensitivity:
* Chain-ROSE: `initVal (timingMetaGameN bosMpGame) (0,1,2) 0 = 6 ≠ 5 = initVal ... (0,2,1) 0`.
* Suffix-ROSE: `suffixInitVal (blockTimingMetaGame3 bosMpGame) (0,1,2) 0 = 5 ≠ 6 = ... (1,0,2)`. -/
theorem timing3_not_orderInvariant :
    initVal (timingMetaGameN bosMpGame) perm012 (perm012.symm 0) ≠
      initVal (timingMetaGameN bosMpGame) perm021 (perm021.symm 0) ∧
    suffixInitVal (blockTimingMetaGame3 bosMpGame) perm012 (perm012.symm 0) ≠
      suffixInitVal (blockTimingMetaGame3 bosMpGame) perm102 (perm102.symm 0) := by
  have hC := bosMpTiming_chain_vals
  have hS := bosMpTiming_suffix_vals
  rw [hC.1 0, hC.2.1 0, hS.1 0, hS.2.2.1 0]
  norm_num

end BosMpCounterexample

end Rati.Bargaining
