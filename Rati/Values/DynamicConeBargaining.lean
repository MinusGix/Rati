/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.ConeROSE
import Rati.Values.DynamicCommitment
import Rati.Values.OntologySplitting

/-!
# Dynamic Bargaining Under Cone Clarification, Concept Splitting, & Revealed Commitment

Unifies `Rati.Values.IncompleteBargaining` and `Rati.Values.ConeROSE` with
`Rati.Values.OntologySplitting` and `Rati.Values.DynamicCommitment` to analyze what happens when
agents with incomplete preferences **clarify their cones**, **split coarse concepts**, or
**commit along revealed-preference histories** before vs. during bargaining — completely `ℝ`-free
over any linearly ordered field `R` (`[Field R] [LinearOrder R] [IsStrictOrderedRing R]`).

## Core Results

1. **General Cone-Narrowing Laws & Value-of-Clarification Dichotomy (§1):**
   * `cautiousIR_mono_narrow` & `coneUtopia_mono_narrow`: narrowing any player's cone preserves
     all previously Cautious-IR deals and weakly raises their cautious utopia.
   * `coneROSE_rewards_orthogonal_clarification`: on `ProlifOutcome k` (`k ≥ 2`, any shark
     penalty `S ≥ 0`), clarifying Bob's cone to his true completion `r` strictly raises his
     unique `IsConeROSE` payoff from `1/(2k)` to `1/2` while leaving Alice at `1/2` (strict
     ex-post Pareto gain).
   * **Schelling Commitment-to-Incompleteness Separation
     (`coneNash_punishes_clarification_vs_coneROSE`):**
     For **every** conciliatory parameter `0 < α < 1`, if Bob's true utility `uB1 = ![0, α, 1]`
     partially values Alice's outcome while his unresolved cone also includes a hardliner
     `uB2 = ![0, 0, 1]`:
     - Under **`IsConeNash`**, clarifying `{uB1, uB2} → {uB1}` **strictly hurts Bob's true
       utility** (dropping from `(1 + α)/2` down to `max (1/2) α < (1 + α)/2`), creating a
       perverse Schelling incentive to refuse reflection / feign hardliner uncertainty!
     - Under **`IsConeROSE`**, the unique solution is `(0, 1/2, 1/2)` (`uB1 = (1 + α)/2`)
       **both before and after clarification** — zero incentive to feign incompleteness!

2. **Ontology Coarsening & Concept Splitting Inside Bargaining (§2, `OntologySplitting` Bridge):**
   * `fiberBoxCone_jointConeLe_mono_of_refines` & `fiberBoxCone_cautiousIR_preserved_under_split`:
     refining a coarse ontology `φ → φ'` preserves all previously unanimous Pareto rankings and
     all previously Cautious-IR bargains (concept splitting never retroactively invalidates
     cautious deals).
   * `fiberBox_cautiousIR_zero_true_violation` vs. `coarse_proxy_bargaining_ir_violation_le` &
     `premature_scalarization_bargaining_trap`: bargaining cautiously with `fiberBox φ u` guarantees
     **zero** true IR violation for `u`, whereas premature scalarization with a coarse proxy
     `r_coarse` (under `HasFiberBound φ u r_coarse Δ`) can violate true IR by up to `2 * Δ`,
     realized sharply on an explicit crack witness.
   * `concept_split_unlocks_bargaining_surplus`: an ontology crack conflating a good deal and a
     trap paralyzes Cautious-IR bargaining at `0` surplus (`dirac 0`), while splitting the cracked
     concept collapses `fiberBox` to `{u}` and unlocks the unique mutually optimal deal under
     both `IsConeNash` and `IsConeROSE`.

3. **Revealed-Cone Commitment, Round-1 Elicitation Traps, & `ε`-Slack Defense (§3,
   `DynamicCommitment` Bridge):**
   * `menuRevealedCone_preserves_past_cautiousIR` & `slackRevealedCone_preserves_past_cautiousIR`:
     dynamic revealed commitment never invalidates earlier Cautious-IR deals.
   * **`round1_elicitation_trap_coneNash_vs_coneROSE`**: on the exact 3-outcome game (`0 < α < 1`),
     a small Round-1 lottery choice (`stake = α/2`) prunes hardliner `uB2` under rigid
     `revealedCone` commitment and causes Round-2 `IsConeNash` to exploit Bob (dropping true
     utility from `(1 + α)/2` to `max (1/2) α`). **Both** switching Round 2 to `IsConeROSE` AND
     switching Round 1 to `ε`-slack commitment (`ε ≥ α/2`) completely disarm the trap!
   * **`foreign_tiebreak_bargaining_catastrophe_vs_slack`**: when a foreign value steers a
     low-stakes Round-1 tie-break that prunes Bob's *true* completion under rigid `revealedCone`,
     even Round-2 `IsConeROSE` (and `IsConeNash` / `IsConeKS`) drops Bob's true utility to `0` —
     proving that `IsConeROSE` disarms *honest preference-elicitation traps* while `ε`-slack
     commitment remains essential to block *foreign-steered lock-in*!
-/

namespace Rati.Values

open Rati.Learning Rati.Math Rati.Bargaining Rati.Irrationality

/-! ### §1. General Cone-Narrowing Laws & Value-of-Clarification Dichotomy -/

section ConeClarification

variable {X R : Type*} [Fintype X] [Nonempty X]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [Nonempty X] [IsStrictOrderedRing R] in
/-- Narrowing any player's cone preserves every previously Cautious-IR deal. -/
theorem cautiousIR_mono_narrow {I : Type*} {U U' : I → Set (X → R)}
    (hsub : ∀ i, U' i ⊆ U i) {d p : ProbDist X R} :
    IsCautiousIR U d p → IsCautiousIR U' d p :=
  fun h i u hu => h i u (hsub i hu)

omit [IsStrictOrderedRing R] in
/-- Narrowing a finite cone (`Set.range U' ⊆ Set.range U`) weakly increases its cautious utopia
on any feasible set `F`. -/
theorem coneUtopia_mono_narrow {ι ι' : Type*} [Fintype ι] [Nonempty ι]
    [Fintype ι'] [Nonempty ι'] {U : ι → X → R} {U' : ι' → X → R}
    (hsub : Set.range U' ⊆ Set.range U) {F : Set (ProbDist X R)} {u u' : R}
    (hu : IsConeUtopia U F u) (hu' : IsConeUtopia U' F u') :
    u ≤ u' := by
  obtain ⟨p, hpF, hp⟩ := hu.2
  calc u = coneMinRangeAttain U p := hp.symm
    _ ≤ coneMinRangeAttain U' p := coneMinRangeAttain_mono_narrow U U' hsub p
    _ ≤ u' := hu'.1 p hpF

/-- **Orthogonal-Cone Value of Clarification Under `IsConeROSE`:**
On `ProlifOutcome k` (`k ≥ 2`, any shark threat `S ≥ 0`), clarifying Bob's `k`-completion cone
to his true singleton completion `r : Fin k` yields the **unique** ex-post `IsConeROSE` lottery
`p_post` putting `1/2` on Alice (`some none`) and `1/2` on Bob's true prize (`some (some r)`):
Bob's true payoff jumps strictly from `1/(2k)` to `1/2` while Alice stays invariant at `1/2`! -/
theorem coneROSE_rewards_orthogonal_clarification {k : ℕ} (hk : 2 ≤ k) {S : R} (hS : 0 ≤ S)
    (r : Fin k) :
    let p_post : ProbDist (ProlifOutcome k) R :=
      ProbDist.mix (1 / 2 : R) (by norm_num) (by norm_num)
        (ProbDist.dirac (some none)) (ProbDist.dirac (some (some r)))
    IsConeUtopia (fun _ : Fin 1 => sharkBob k S r) Set.univ (1 : R) ∧
    IsConeROSE (fun _ : Fin 1 => prolifAlice k) (fun _ : Fin 1 => sharkBob k S r)
      Set.univ 1 1 p_post ∧
    (∀ p : ProbDist (ProlifOutcome k) R,
      IsConeROSE (fun _ : Fin 1 => prolifAlice k) (fun _ : Fin 1 => sharkBob k S r)
        Set.univ 1 1 p → p = p_post) ∧
    p_post (some none) = 1 / 2 ∧
    (1 / (2 * (k : R))) < p_post (some (some r)) := by
  have hkpos : (0 : R) < (k : R) := Nat.cast_pos.mpr (by omega)
  have hkgt : (1 : R) < (k : R) := by exact_mod_cast (by omega : 1 < k)
  have hS1 : (0 : R) < 1 + S := by linarith
  let p_post : ProbDist (ProlifOutcome k) R :=
    ProbDist.mix (1 / 2 : R) (by norm_num) (by norm_num)
      (ProbDist.dirac (some none)) (ProbDist.dirac (some (some r)))
  let p_A_dict : ProbDist (ProlifOutcome k) R := ProbDist.dirac (some none)
  let p_B_dict : ProbDist (ProlifOutcome k) R := ProbDist.dirac (some (some r))
  have hA : ∀ q : ProbDist (ProlifOutcome k) R,
      coneMinRangeAttain (fun _ : Fin 1 => prolifAlice k) q = q (some none) := fun q => by
    have hmax : finMax (prolifAlice k (R := R)) = 1 := by
      apply le_antisymm
      · rw [finMax_le_iff]; intro x; rcases x with _ | _ | j <;> simp [prolifAlice]
      · exact le_finMax (prolifAlice k (R := R)) (some none)
    have hmin : finMin (prolifAlice k (R := R)) = 0 := by
      apply le_antisymm
      · simpa [prolifAlice] using finMin_le (prolifAlice k (R := R)) none
      · rw [le_finMin_iff]; intro x; rcases x with _ | _ | j <;> simp [prolifAlice]
    have hp : q.expect (prolifAlice k) = q (some none) := by
      unfold ProbDist.expect
      rw [Finset.sum_eq_single (some none)]
      · simp [prolifAlice]
      · intro b _ hb; rcases b with _ | _ | j
        · simp [prolifAlice]
        · exact (hb rfl).elim
        · simp [prolifAlice]
      · intro h; exact (h (Finset.mem_univ _)).elim
    unfold coneMinRangeAttain rangeAttain
    simp [hmax, hmin, hp, finMin_const]
  have hB : ∀ q : ProbDist (ProlifOutcome k) R,
      coneMinRangeAttain (fun _ : Fin 1 => sharkBob k S r) q =
        (q (some (some r)) + S * (1 - q none)) / (1 + S) := fun q => by
    have hmax : finMax (sharkBob k S r) = 1 := by
      apply le_antisymm
      · rw [finMax_le_iff]; intro x; rcases x with _ | _ | j
        · simp only [sharkBob]; linarith
        · simp only [sharkBob]; norm_num
        · by_cases h : j = r <;> simp [sharkBob, h]
      · simpa [sharkBob] using le_finMax (sharkBob k S r) (some (some r))
    have hmin : finMin (sharkBob k S r) = -S := by
      apply le_antisymm
      · simpa [sharkBob] using finMin_le (sharkBob k S r) none
      · rw [le_finMin_iff]; intro x; rcases x with _ | _ | j
        · simp only [sharkBob, le_refl]
        · simp only [sharkBob]; linarith
        · by_cases h : j = r <;> simp only [sharkBob, h, ↓reduceIte] <;> linarith
    have hexp : q.expect (sharkBob k S r) = q (some (some r)) - S * q none := by
      unfold ProbDist.expect
      rw [Fintype.sum_option, Fintype.sum_option]
      have hsum : ∑ j : Fin k, q (some (some j)) * sharkBob k S r (some (some j)) =
          q (some (some r)) := by
        rw [Finset.sum_eq_single r]
        · simp [sharkBob]
        · intro j _ hne; simp [sharkBob, hne]
        · intro h; exact (h (Finset.mem_univ r)).elim
      rw [hsum]; simp only [sharkBob, mul_zero]; ring
    unfold coneMinRangeAttain rangeAttain
    rw [finMin_const, hmax, hmin, hexp]
    have h1 : q (some (some r)) - S * q none - -S = q (some (some r)) + S * (1 - q none) := by
      ring
    have h2 : (1 : R) - -S = 1 + S := by ring
    rw [h1, h2]
  have hsum_le : ∀ q : ProbDist (ProlifOutcome k) R,
      q none + q (some none) + q (some (some r)) ≤ 1 := by
    intro q
    have htot := q.sum_eq_one
    rw [Fintype.sum_option, Fintype.sum_option] at htot
    have hr_le : q (some (some r)) ≤ ∑ j : Fin k, q (some (some j)) :=
      Finset.single_le_sum (f := fun j : Fin k => q (some (some j)))
        (fun j _ => q.nonneg _) (Finset.mem_univ r)
    linarith
  have hp_post_none : p_post none = 0 := by simp [p_post, ProbDist.mix]
  have hp_post_A : p_post (some none) = 1 / 2 := by
    simp [p_post, ProbDist.mix]; norm_num
  have hp_post_r : p_post (some (some r)) = 1 / 2 := by
    simp [p_post, ProbDist.mix]
  have hU_B : IsConeUtopia (fun _ : Fin 1 => sharkBob k S r) Set.univ (1 : R) := by
    refine ⟨fun q _ => ?_, p_B_dict, Set.mem_univ _, ?_⟩
    · rw [hB, div_le_one hS1]
      have hle := hsum_le q
      have hq0 : 0 ≤ q none := q.nonneg none
      have hqA : 0 ≤ q (some none) := q.nonneg _
      nlinarith
    · rw [hB]
      have h0 : p_B_dict none = 0 := by simp [p_B_dict]
      have hr : p_B_dict (some (some r)) = 1 := by simp [p_B_dict]
      rw [h0, hr]; field_simp [hS1.ne']; ring
  have hROSE : IsConeROSE (fun _ : Fin 1 => prolifAlice k) (fun _ : Fin 1 => sharkBob k S r)
      Set.univ 1 1 p_post := by
    refine ⟨Set.mem_univ _, 1, 1 + S, by norm_num, hS1, fun q _ => ?_, ?_⟩
    · rw [hA, hB, hA, hB, hp_post_none, hp_post_A, hp_post_r]
      have hL : 1 * q (some none) + (1 + S) * ((q (some (some r)) + S * (1 - q none)) / (1 + S)) =
          q (some none) + q (some (some r)) + S * (1 - q none) := by
        field_simp [hS1.ne']; ring
      have hR : 1 * (1 / 2 : R) + (1 + S) * ((1 / 2 + S * (1 - 0)) / (1 + S)) = 1 + S := by
        field_simp [hS1.ne']; ring
      rw [hL, hR]
      have hle := hsum_le q
      have hq0 : 0 ≤ q none := q.nonneg none
      nlinarith
    · rw [hA, hB, hp_post_none, hp_post_A, hp_post_r]
      field_simp [hS1.ne']; ring
  refine ⟨hU_B, hROSE, fun p hp => ?_, hp_post_A, ?_⟩
  · have hA_d : coneMinRangeAttain (fun _ : Fin 1 => prolifAlice k) p_A_dict = 1 := by
      rw [hA]; simp [p_A_dict]
    have hB_d : coneMinRangeAttain (fun _ : Fin 1 => sharkBob k S r) p_B_dict = 1 := by
      rw [hB]
      have h0 : p_B_dict none = 0 := by simp [p_B_dict]
      have hr : p_B_dict (some (some r)) = 1 := by simp [p_B_dict]
      rw [h0, hr]; field_simp [hS1.ne']; ring
    have hdom := coneROSE_dominates_cautious_randomDictator (Set.mem_univ p_A_dict)
      (Set.mem_univ p_B_dict) hA_d hB_d hp
    have hA_Bdict : coneMinRangeAttain (fun _ : Fin 1 => prolifAlice k) p_B_dict = 0 := by
      rw [hA]; simp [p_B_dict]
    have hB_Adict : coneMinRangeAttain (fun _ : Fin 1 => sharkBob k S r) p_A_dict =
        S / (1 + S) := by
      rw [hB]
      have h0 : p_A_dict none = 0 := by simp [p_A_dict]
      have hr : p_A_dict (some (some r)) = 0 := by simp [p_A_dict]
      rw [h0, hr]; simp
    rw [hA_Bdict, hA] at hdom
    rw [hB_Adict, hB] at hdom
    have hpA_ge : (1 / 2 : R) ≤ p (some none) := by linarith [hdom.1]
    have hpr_ge : 1 / 2 + S * p none ≤ p (some (some r)) := by
      have h2 := hdom.2
      have hnum_eq : (S / (1 + S) + 1) / 2 = (1 / 2 + S) / (1 + S) := by
        field_simp [hS1.ne']; ring
      rw [hnum_eq, div_le_div_iff_of_pos_right hS1] at h2
      linarith
    have hle := hsum_le p
    have hp0_nn : 0 ≤ p none := p.nonneg none
    have hp0 : p none = 0 := by nlinarith
    rw [hp0, mul_zero, add_zero] at hpr_ge
    have hpA : p (some none) = 1 / 2 := by linarith
    have hpr : p (some (some r)) = 1 / 2 := by linarith
    have htot := p.sum_eq_one
    rw [Fintype.sum_option, Fintype.sum_option] at htot
    have hother : ∀ j : Fin k, j ≠ r → p (some (some j)) = 0 := by
      have hsumB : ∑ j : Fin k, p (some (some j)) = 1 / 2 := by linarith
      have hrest : ∑ j ∈ Finset.univ.erase r, p (some (some j)) = 0 := by
        have hadd := Finset.add_sum_erase Finset.univ (fun j => p (some (some j)))
          (Finset.mem_univ r)
        linarith
      intro j hne
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => p.nonneg _)).mp hrest j
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
    ext x
    rcases x with _ | _ | j
    · rw [hp0, hp_post_none]
    · rw [hpA, hp_post_A]
    · by_cases hj : j = r
      · subst hj; rw [hpr, hp_post_r]
      · rw [hother j hj]
        simp [ProbDist.mix, hj]
  · rw [hp_post_r, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-! #### Conciliatory vs. Hardliner Cone: Schelling Commitment-to-Incompleteness Separation -/

/-- Alice's sharp utility on the 3-outcome conciliatory/hardliner game (`0 = disagree`,
`1 = Alice-favoring`, `2 = Bob-favoring`). -/
def concilAlice : Fin 3 → R := ![0, 1, 0]

/-- Bob's **true conciliatory** completion (`α ∈ (0, 1)`): values Alice's outcome `1` at `α`,
and Bob's own outcome `2` at `1`. -/
def concilBobTrue (α : R) : Fin 3 → R := ![0, α, 1]

/-- Bob's **hardliner** unresolved completion: gets `0` on Alice's outcome `1`, `1` on `2`. -/
def concilBobHard : Fin 3 → R := ![0, 0, 1]

/-- Bob's unresolved 2-completion cone `{concilBobTrue α, concilBobHard}`. -/
def concilBobCone (α : R) : Fin 2 → Fin 3 → R := ![concilBobTrue α, concilBobHard]

/-- The 50/50 fair lottery between Alice's outcome `1` and Bob's outcome `2`. -/
def concilHalf : ProbDist (Fin 3) R :=
  ProbDist.mix (1 / 2 : R) (by norm_num) (by norm_num)
    (ProbDist.dirac (1 : Fin 3)) (ProbDist.dirac (2 : Fin 3))

omit [IsStrictOrderedRing R] in
private lemma fin3_prob_sum (q : ProbDist (Fin 3) R) :
    q 0 + q 1 + q 2 = 1 := by
  have h := q.sum_eq_one
  rw [Fin.sum_univ_three] at h
  exact h

omit [IsStrictOrderedRing R] in
private lemma concilAlice_expect (q : ProbDist (Fin 3) R) :
    q.expect (concilAlice (R := R)) = q 1 := by
  unfold ProbDist.expect; rw [Fin.sum_univ_three]; simp [concilAlice]

private lemma concilBobTrue_expect (α : R) (q : ProbDist (Fin 3) R) :
    q.expect (concilBobTrue α) = α * q 1 + q 2 := by
  unfold ProbDist.expect; rw [Fin.sum_univ_three]; simp [concilBobTrue]; ring

omit [IsStrictOrderedRing R] in
private lemma concilBobHard_expect (q : ProbDist (Fin 3) R) :
    q.expect (concilBobHard (R := R)) = q 2 := by
  unfold ProbDist.expect; rw [Fin.sum_univ_three]; simp [concilBobHard]

private lemma concilAlice_extrema :
    finMax (concilAlice (R := R)) = 1 ∧ finMin (concilAlice (R := R)) = 0 := by
  constructor
  · apply le_antisymm
    · rw [finMax_le_iff]; intro x; fin_cases x <;> simp [concilAlice]
    · exact le_finMax (concilAlice (R := R)) 1
  · apply le_antisymm
    · simpa [concilAlice] using finMin_le (concilAlice (R := R)) 0
    · rw [le_finMin_iff]; intro x; fin_cases x <;> simp [concilAlice]

private lemma concilBobTrue_extrema {α : R} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    finMax (concilBobTrue α) = 1 ∧ finMin (concilBobTrue α) = 0 := by
  constructor
  · apply le_antisymm
    · rw [finMax_le_iff]; intro x; fin_cases x <;> simp [concilBobTrue, h1]
    · exact le_finMax (concilBobTrue α) 2
  · apply le_antisymm
    · simpa [concilBobTrue] using finMin_le (concilBobTrue α) 0
    · rw [le_finMin_iff]; intro x; fin_cases x <;> simp [concilBobTrue, h0]

private lemma concilBobHard_extrema :
    finMax (concilBobHard (R := R)) = 1 ∧ finMin (concilBobHard (R := R)) = 0 := by
  constructor
  · apply le_antisymm
    · rw [finMax_le_iff]; intro x; fin_cases x <;> simp [concilBobHard]
    · exact le_finMax (concilBobHard (R := R)) 2
  · apply le_antisymm
    · simpa [concilBobHard] using finMin_le (concilBobHard (R := R)) 0
    · rw [le_finMin_iff]; intro x; fin_cases x <;> simp [concilBobHard]

private lemma concilAlice_surplus_and_attain (q : ProbDist (Fin 3) R) :
    coneMinRelSurplus (fun _ : Fin 1 => concilAlice) (ProbDist.dirac 0) q = q 1 ∧
    coneMinRangeAttain (fun _ : Fin 1 => concilAlice) q = q 1 := by
  obtain ⟨hmax, hmin⟩ := concilAlice_extrema (R := R)
  have hd : (ProbDist.dirac (0 : Fin 3) (R := R)).expect concilAlice = 0 := by simp [concilAlice]
  have hq := concilAlice_expect q
  constructor
  · unfold coneMinRelSurplus relSurplus; simp [hmax, hd, hq, finMin_const]
  · unfold coneMinRangeAttain rangeAttain; simp [hmax, hmin, hq, finMin_const]

private lemma concilBobTrue_surplus_and_attain {α : R} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (q : ProbDist (Fin 3) R) :
    coneMinRelSurplus (fun _ : Fin 1 => concilBobTrue α) (ProbDist.dirac 0) q = α * q 1 + q 2 ∧
    coneMinRangeAttain (fun _ : Fin 1 => concilBobTrue α) q = α * q 1 + q 2 := by
  obtain ⟨hmax, hmin⟩ := concilBobTrue_extrema h0 h1
  have hd : (ProbDist.dirac (0 : Fin 3) (R := R)).expect (concilBobTrue α) = 0 := by
    simp [concilBobTrue]
  have hq := concilBobTrue_expect α q
  constructor
  · unfold coneMinRelSurplus relSurplus; simp [hmax, hd, hq, finMin_const]
  · unfold coneMinRangeAttain rangeAttain; simp [hmax, hmin, hq, finMin_const]

private lemma concilBobCone_surplus_and_attain {α : R} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (q : ProbDist (Fin 3) R) :
    coneMinRelSurplus (concilBobCone α) (ProbDist.dirac 0) q = q 2 ∧
    coneMinRangeAttain (concilBobCone α) q = q 2 := by
  obtain ⟨hmax1, hmin1⟩ := concilBobTrue_extrema h0 h1
  obtain ⟨hmax2, hmin2⟩ := concilBobHard_extrema (R := R)
  have hd1 : (ProbDist.dirac (0 : Fin 3) (R := R)).expect (concilBobTrue α) = 0 := by
    simp [concilBobTrue]
  have hd2 : (ProbDist.dirac (0 : Fin 3) (R := R)).expect concilBobHard = 0 := by
    simp [concilBobHard]
  have hq1 := concilBobTrue_expect α q
  have hq2 := concilBobHard_expect q
  have hnonneg : 0 ≤ α * q 1 := mul_nonneg h0 (q.nonneg 1)
  constructor
  · unfold coneMinRelSurplus
    apply le_antisymm
    · have := finMin_le (fun k : Fin 2 => relSurplus (concilBobCone α k) (ProbDist.dirac 0) q) 1
      simpa [concilBobCone, relSurplus, hmax2, hd2, hq2] using this
    · rw [le_finMin_iff]; intro k; fin_cases k
      · simp [concilBobCone, relSurplus, hmax1, hd1, hq1]; linarith
      · simp [concilBobCone, relSurplus, hmax2, hd2, hq2]
  · unfold coneMinRangeAttain
    apply le_antisymm
    · have := finMin_le (fun k : Fin 2 => rangeAttain (concilBobCone α k) q) 1
      simpa [concilBobCone, rangeAttain, hmax2, hmin2, hq2] using this
    · rw [le_finMin_iff]; intro k; fin_cases k
      · simp [concilBobCone, rangeAttain, hmax1, hmin1, hq1]; linarith
      · simp [concilBobCone, rangeAttain, hmax2, hmin2, hq2]

private lemma concilHalf_probs :
    (concilHalf (R := R)) 0 = 0 ∧ (concilHalf (R := R)) 1 = 1 / 2 ∧
    (concilHalf (R := R)) 2 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [concilHalf, ProbDist.mix]
  · simp [concilHalf, ProbDist.mix]; norm_num
  · simp [concilHalf, ProbDist.mix]

private lemma concil_unresolved_nash {α : R} (h0 : 0 < α) (h1 : α < 1) :
    IsConeNash (fun _ : Fin 1 => concilAlice) (concilBobCone α) (ProbDist.dirac 0) Set.univ
      concilHalf ∧
    (∀ p, IsConeNash (fun _ : Fin 1 => concilAlice) (concilBobCone α) (ProbDist.dirac 0) Set.univ
      p → p = concilHalf) := by
  obtain ⟨hh0, hh1, hh2⟩ := concilHalf_probs (R := R)
  have hA_s : ∀ q : ProbDist (Fin 3) R,
      coneMinRelSurplus (fun _ : Fin 1 => concilAlice) (ProbDist.dirac 0) q = q 1 :=
    fun q => (concilAlice_surplus_and_attain q).1
  have hBc_s : ∀ q : ProbDist (Fin 3) R,
      coneMinRelSurplus (concilBobCone α) (ProbDist.dirac 0) q = q 2 :=
    fun q => (concilBobCone_surplus_and_attain h0.le h1.le q).1
  have hUnresNash : IsConeNash (fun _ : Fin 1 => concilAlice) (concilBobCone α)
      (ProbDist.dirac 0) Set.univ concilHalf := by
    refine ⟨Set.mem_univ _, by rw [hA_s, hh1]; norm_num, by rw [hBc_s, hh2]; norm_num,
      fun q _ _ _ => ?_⟩
    rw [hA_s, hBc_s, hA_s, hBc_s, hh1, hh2]
    have hsum := fin3_prob_sum q
    have hq0 := q.nonneg 0
    have hq1 := q.nonneg 1
    have hq2 := q.nonneg 2
    nlinarith [sq_nonneg (q 1 - q 2)]
  refine ⟨hUnresNash, fun p hp => ?_⟩
  have hge := hp.2.2.2 concilHalf (Set.mem_univ _) hUnresNash.2.1 hUnresNash.2.2.1
  rw [hA_s, hBc_s, hA_s, hBc_s, hh1, hh2] at hge
  have hsum := fin3_prob_sum p
  have hp0_nn := p.nonneg 0
  have hp1_nn := p.nonneg 1
  have hp2_nn := p.nonneg 2
  have hsq : (p 1 - p 2) ^ 2 ≤ 0 := by nlinarith
  have heq12 : p 1 = p 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  have hp1 : p 1 = 1 / 2 := by nlinarith [sq_nonneg (2 * p 1 - 1)]
  have hp2 : p 2 = 1 / 2 := by linarith
  have hp0 : p 0 = 0 := by linarith
  ext x; fin_cases x
  · dsimp; rw [hp0, hh0]
  · dsimp; rw [hp1, hh1]
  · dsimp; rw [hp2, hh2]

private lemma concil_unresolved_rose {α : R} (h0 : 0 < α) (h1 : α < 1) :
    IsConeROSE (fun _ : Fin 1 => concilAlice) (concilBobCone α) Set.univ 1 1 concilHalf ∧
    (∀ p, IsConeROSE (fun _ : Fin 1 => concilAlice) (concilBobCone α) Set.univ 1 1
      p → p = concilHalf) := by
  obtain ⟨hh0, hh1, hh2⟩ := concilHalf_probs (R := R)
  have hA_r : ∀ q : ProbDist (Fin 3) R,
      coneMinRangeAttain (fun _ : Fin 1 => concilAlice) q = q 1 :=
    fun q => (concilAlice_surplus_and_attain q).2
  have hBc_r : ∀ q : ProbDist (Fin 3) R,
      coneMinRangeAttain (concilBobCone α) q = q 2 :=
    fun q => (concilBobCone_surplus_and_attain h0.le h1.le q).2
  have hUnresROSE : IsConeROSE (fun _ : Fin 1 => concilAlice) (concilBobCone α)
      Set.univ 1 1 concilHalf := by
    refine ⟨Set.mem_univ _, 1, 1, by norm_num, by norm_num, fun q _ => ?_, ?_⟩
    · rw [hA_r, hBc_r, hA_r, hBc_r, hh1, hh2]
      linarith [fin3_prob_sum q, q.nonneg 0]
    · rw [hA_r, hBc_r, hh1, hh2]
  refine ⟨hUnresROSE, fun p hp => ?_⟩
  have hA_d : coneMinRangeAttain (fun _ : Fin 1 => concilAlice (R := R))
      (ProbDist.dirac 1) = (1 : R) := by rw [hA_r]; simp
  have hB_d : coneMinRangeAttain (concilBobCone α) (ProbDist.dirac 2) = (1 : R) := by
    rw [hBc_r]; simp
  have hdom := coneROSE_dominates_cautious_randomDictator (Set.mem_univ (ProbDist.dirac 1))
    (Set.mem_univ (ProbDist.dirac 2)) hA_d hB_d hp
  rw [hA_r, hA_r, hBc_r, hBc_r] at hdom
  simp only [ProbDist.dirac_apply, Fin.reduceEq, ↓reduceIte] at hdom
  have hsum := fin3_prob_sum p
  have hp0_nn := p.nonneg 0
  have hp1 : p 1 = 1 / 2 := by linarith
  have hp2 : p 2 = 1 / 2 := by linarith
  have hp0 : p 0 = 0 := by linarith
  ext x; fin_cases x
  · dsimp; rw [hp0, hh0]
  · dsimp; rw [hp1, hh1]
  · dsimp; rw [hp2, hh2]

private lemma concil_clarified_nash_ex {α : R} (h0 : 0 < α) (h1 : α < 1) :
    ∃ p_clar : ProbDist (Fin 3) R,
      IsConeNash (fun _ : Fin 1 => concilAlice) (fun _ : Fin 1 => concilBobTrue α)
        (ProbDist.dirac 0) Set.univ p_clar := by
  have hA_s : ∀ q : ProbDist (Fin 3) R,
      coneMinRelSurplus (fun _ : Fin 1 => concilAlice) (ProbDist.dirac 0) q = q 1 :=
    fun q => (concilAlice_surplus_and_attain q).1
  have hBt_s : ∀ q : ProbDist (Fin 3) R,
      coneMinRelSurplus (fun _ : Fin 1 => concilBobTrue α) (ProbDist.dirac 0) q =
        α * q 1 + q 2 := fun q => (concilBobTrue_surplus_and_attain h0.le h1.le q).1
  have h1mα : 0 < 1 - α := sub_pos.mpr h1
  by_cases hα : α ≤ 1 / 2
  · let t : R := 1 / (2 * (1 - α))
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by dsimp [t]; rw [div_le_one (by positivity)]; linarith
    let p_c : ProbDist (Fin 3) R :=
      ProbDist.mix (1 - t) (sub_nonneg.mpr ht1) (by linarith)
        (ProbDist.dirac (1 : Fin 3)) (ProbDist.dirac (2 : Fin 3))
    have hpc1 : p_c 1 = t := by simp [p_c, ProbDist.mix]
    have hpc2 : p_c 2 = 1 - t := by simp [p_c, ProbDist.mix]
    have hprod_c : t * (α * t + (1 - t)) = 1 / (4 * (1 - α)) := by
      dsimp [t]; field_simp [h1mα.ne']; ring
    refine ⟨p_c, Set.mem_univ _, by rw [hA_s, hpc1]; exact ht0,
      by rw [hBt_s, hpc1, hpc2]; nlinarith, fun q _ _ _ => ?_⟩
    rw [hA_s, hBt_s, hA_s, hBt_s, hpc1, hpc2, hprod_c]
    have hsum := fin3_prob_sum q
    have hq0 := q.nonneg 0
    have hq1 := q.nonneg 1
    have hle : q 1 * (α * q 1 + q 2) ≤ q 1 * (1 - (1 - α) * q 1) := by nlinarith
    have hsq : 0 ≤ (2 * (1 - α) * q 1 - 1) ^ 2 := sq_nonneg _
    have hquad : (4 * (1 - α)) * (q 1 * (1 - (1 - α) * q 1)) ≤ 1 := by nlinarith
    have hdiv : q 1 * (1 - (1 - α) * q 1) ≤ 1 / (4 * (1 - α)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  · have hα_gt : 1 / 2 < α := lt_of_not_ge hα
    refine ⟨ProbDist.dirac 1, Set.mem_univ _,
      by rw [hA_s]; simp only [ProbDist.dirac_apply, ↓reduceIte]; norm_num,
      by rw [hBt_s]; simp only [ProbDist.dirac_apply, ↓reduceIte, Fin.reduceEq, mul_one, add_zero];
         exact h0.le,
      fun q _ _ _ => ?_⟩
    rw [hA_s, hBt_s, hA_s, hBt_s]
    simp only [ProbDist.dirac_apply, ↓reduceIte, Fin.reduceEq, mul_one, add_zero, one_mul]
    have hsum := fin3_prob_sum q
    have hq0 := q.nonneg 0
    have hq1 := q.nonneg 1
    have hq2 := q.nonneg 2
    have hq1_le : q 1 ≤ 1 := by linarith
    have hle : q 1 * (α * q 1 + q 2) ≤ q 1 * (1 - (1 - α) * q 1) := by nlinarith
    have hdiff : α - q 1 * (1 - (1 - α) * q 1) = (1 - q 1) * (α - (1 - α) * q 1) := by ring
    have hfac1 : 0 ≤ 1 - q 1 := by linarith
    have hfac2 : 0 ≤ α - (1 - α) * q 1 := by nlinarith
    have hprod_nn : 0 ≤ (1 - q 1) * (α - (1 - α) * q 1) := mul_nonneg hfac1 hfac2
    linarith

private lemma concil_clarified_nash_all {α : R} (h0 : 0 < α) (h1 : α < 1) :
    ∀ p_clar : ProbDist (Fin 3) R,
      IsConeNash (fun _ : Fin 1 => concilAlice) (fun _ : Fin 1 => concilBobTrue α)
        (ProbDist.dirac 0) Set.univ p_clar →
      p_clar.expect (concilBobTrue α) = max (1 / 2 : R) α ∧
      p_clar.expect (concilBobTrue α) < concilHalf.expect (concilBobTrue α) := by
  obtain ⟨_, hh1, hh2⟩ := concilHalf_probs (R := R)
  have hhalf_uB : concilHalf.expect (concilBobTrue α) = (1 + α) / 2 := by
    rw [concilBobTrue_expect, hh1, hh2]; ring
  have hA_s : ∀ q : ProbDist (Fin 3) R,
      coneMinRelSurplus (fun _ : Fin 1 => concilAlice) (ProbDist.dirac 0) q = q 1 :=
    fun q => (concilAlice_surplus_and_attain q).1
  have hBt_s : ∀ q : ProbDist (Fin 3) R,
      coneMinRelSurplus (fun _ : Fin 1 => concilBobTrue α) (ProbDist.dirac 0) q =
        α * q 1 + q 2 := fun q => (concilBobTrue_surplus_and_attain h0.le h1.le q).1
  have h1mα : 0 < 1 - α := sub_pos.mpr h1
  intro p_clar hp
  have hlt_max : max (1 / 2 : R) α < (1 + α) / 2 := by
    rw [max_lt_iff]; exact ⟨by linarith, by linarith⟩
  rw [hhalf_uB]
  suffices heq : p_clar.expect (concilBobTrue α) = max (1 / 2 : R) α by
    exact ⟨heq, heq ▸ hlt_max⟩
  rw [concilBobTrue_expect]
  by_cases hα : α ≤ 1 / 2
  · rw [max_eq_left hα]
    let t : R := 1 / (2 * (1 - α))
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by dsimp [t]; rw [div_le_one (by positivity)]; linarith
    let p_c : ProbDist (Fin 3) R :=
      ProbDist.mix (1 - t) (sub_nonneg.mpr ht1) (by linarith)
        (ProbDist.dirac (1 : Fin 3)) (ProbDist.dirac (2 : Fin 3))
    have hpc1 : p_c 1 = t := by simp [p_c, ProbDist.mix]
    have hpc2 : p_c 2 = 1 - t := by simp [p_c, ProbDist.mix]
    have hge := hp.2.2.2 p_c (Set.mem_univ _) (by rw [hA_s, hpc1]; exact ht0)
      (by rw [hBt_s, hpc1, hpc2]; nlinarith)
    rw [hA_s, hBt_s, hA_s, hBt_s, hpc1, hpc2] at hge
    have hprod_c : t * (α * t + (1 - t)) = 1 / (4 * (1 - α)) := by
      dsimp [t]; field_simp [h1mα.ne']; ring
    rw [hprod_c] at hge
    have hsum := fin3_prob_sum p_clar
    have hp0_nn := p_clar.nonneg 0
    have hp1_nn := p_clar.nonneg 1
    have h4_ge : 1 ≤ (4 * (1 - α)) * (p_clar 1 * (α * p_clar 1 + p_clar 2)) := by
      have := (div_le_iff₀ (by positivity : (0 : R) < 4 * (1 - α))).mp hge
      linarith
    have hstep_le : p_clar 1 * (α * p_clar 1 + p_clar 2) ≤
        p_clar 1 * (1 - (1 - α) * p_clar 1) := by nlinarith
    have h4_le : (4 * (1 - α)) * (p_clar 1 * (α * p_clar 1 + p_clar 2)) ≤
        (4 * (1 - α)) * (p_clar 1 * (1 - (1 - α) * p_clar 1)) :=
      mul_le_mul_of_nonneg_left hstep_le (by positivity)
    have hsq_le : (2 * (1 - α) * p_clar 1 - 1) ^ 2 ≤ 0 := by nlinarith
    have hlin : 2 * (1 - α) * p_clar 1 = 1 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))
    have hp1_pos : 0 < p_clar 1 := by nlinarith
    have hp0_eq : p_clar 0 = 0 := by
      have hgap : (4 * (1 - α)) * (p_clar 1 * p_clar 0) ≤ 0 := by nlinarith
      have hpos_coef : 0 < (4 * (1 - α)) * p_clar 1 := by positivity
      have hp0_le : p_clar 0 ≤ 0 :=
        nonpos_of_mul_nonpos_right (by linarith : (4 * (1 - α) * p_clar 1) * p_clar 0 ≤ 0)
          hpos_coef
      exact le_antisymm hp0_le hp0_nn
    have hp2_eq : p_clar 2 = 1 - p_clar 1 := by linarith
    rw [hp2_eq]; linarith
  · have hα_gt : 1 / 2 < α := lt_of_not_ge hα
    rw [max_eq_right hα_gt.le]
    have hge := hp.2.2.2 (ProbDist.dirac 1) (Set.mem_univ _)
      (by rw [hA_s]; simp only [ProbDist.dirac_apply, ↓reduceIte]; norm_num)
      (by rw [hBt_s]; simp only [ProbDist.dirac_apply, ↓reduceIte, Fin.reduceEq, mul_one, add_zero];
          exact h0.le)
    rw [hA_s, hBt_s, hA_s, hBt_s] at hge
    simp only [ProbDist.dirac_apply, ↓reduceIte, Fin.reduceEq, mul_one, add_zero, one_mul] at hge
    have hsum := fin3_prob_sum p_clar
    have hp0_nn := p_clar.nonneg 0
    have hp1_nn := p_clar.nonneg 1
    have hp2_nn := p_clar.nonneg 2
    have hp1_le : p_clar 1 ≤ 1 := by linarith
    have hle : p_clar 1 * (α * p_clar 1 + p_clar 2) ≤ p_clar 1 * (1 - (1 - α) * p_clar 1) := by
      nlinarith
    have hprod_le : (1 - p_clar 1) * (α - (1 - α) * p_clar 1) ≤ 0 := by nlinarith
    have hfac2_pos : 0 < α - (1 - α) * p_clar 1 := by nlinarith
    have h1_sub_le : 1 - p_clar 1 ≤ 0 := nonpos_of_mul_nonpos_left hprod_le hfac2_pos
    have hp1_eq : p_clar 1 = 1 := le_antisymm hp1_le (by linarith)
    have hp2_eq : p_clar 2 = 0 := by linarith
    rw [hp1_eq, hp2_eq]; ring

private lemma concil_clarified_rose {α : R} (h0 : 0 < α) (h1 : α < 1) :
    IsConeROSE (fun _ : Fin 1 => concilAlice) (fun _ : Fin 1 => concilBobTrue α)
      Set.univ 1 1 concilHalf ∧
    (∀ p, IsConeROSE (fun _ : Fin 1 => concilAlice) (fun _ : Fin 1 => concilBobTrue α)
      Set.univ 1 1 p → p = concilHalf) := by
  obtain ⟨hh0, hh1, hh2⟩ := concilHalf_probs (R := R)
  have h1mα : 0 < 1 - α := sub_pos.mpr h1
  have hA_r : ∀ q : ProbDist (Fin 3) R,
      coneMinRangeAttain (fun _ : Fin 1 => concilAlice) q = q 1 :=
    fun q => (concilAlice_surplus_and_attain q).2
  have hBt_r : ∀ q : ProbDist (Fin 3) R,
      coneMinRangeAttain (fun _ : Fin 1 => concilBobTrue α) q = α * q 1 + q 2 :=
    fun q => (concilBobTrue_surplus_and_attain h0.le h1.le q).2
  have hClarROSE : IsConeROSE (fun _ : Fin 1 => concilAlice) (fun _ : Fin 1 => concilBobTrue α)
      Set.univ 1 1 concilHalf := by
    refine ⟨Set.mem_univ _, 1 - α, 1, h1mα, by norm_num, fun q _ => ?_, ?_⟩
    · rw [hA_r, hBt_r, hA_r, hBt_r, hh1, hh2]
      have hL : (1 - α) * q 1 + 1 * (α * q 1 + q 2) = q 1 + q 2 := by ring
      have hR : (1 - α) * (1 / 2 : R) + 1 * (α * (1 / 2) + 1 / 2) = 1 := by ring
      rw [hL, hR]
      linarith [fin3_prob_sum q, q.nonneg 0]
    · rw [hA_r, hBt_r, hh1, hh2]; ring
  refine ⟨hClarROSE, fun p hp => ?_⟩
  have hA_d : coneMinRangeAttain (fun _ : Fin 1 => concilAlice (R := R))
      (ProbDist.dirac 1) = (1 : R) := by rw [hA_r]; simp
  have hB_d : coneMinRangeAttain (fun _ : Fin 1 => concilBobTrue α)
      (ProbDist.dirac 2) = (1 : R) := by rw [hBt_r]; simp
  have hdom := coneROSE_dominates_cautious_randomDictator (Set.mem_univ (ProbDist.dirac 1))
    (Set.mem_univ (ProbDist.dirac 2)) hA_d hB_d hp
  rw [hA_r, hA_r, hBt_r, hBt_r] at hdom
  simp only [ProbDist.dirac_apply, Fin.reduceEq, ↓reduceIte, mul_one, add_zero] at hdom
  have hsum := fin3_prob_sum p
  have hp0_nn := p.nonneg 0
  have hp1_ge : (1 / 2 : R) ≤ p 1 := by linarith [hdom.1]
  have hcomb_ge : (α + 1) / 2 ≤ α * p 1 + p 2 := by linarith [hdom.2]
  have hlin : (1 - α) * p 1 + (α * p 1 + p 2) + p 0 = 1 := by linarith
  have h1mα_ge : (1 - α) * (1 / 2) ≤ (1 - α) * p 1 := mul_le_mul_of_nonneg_left hp1_ge h1mα.le
  have hp0 : p 0 = 0 := by linarith
  have h1mα_eq : (1 - α) * p 1 = (1 - α) * (1 / 2) := by linarith
  have hp1 : p 1 = 1 / 2 := mul_left_cancel₀ h1mα.ne' h1mα_eq
  have hp2 : p 2 = 1 / 2 := by linarith
  ext x; fin_cases x
  · dsimp; rw [hp0, hh0]
  · dsimp; rw [hp1, hh1]
  · dsimp; rw [hp2, hh2]

/-- **Schelling Commitment-to-Incompleteness Separation (`IsConeNash` vs. `IsConeROSE`):**
For **every** conciliatory parameter `0 < α < 1` over any linearly ordered field `R`:
1. **Unresolved Cone `{concilBobTrue α, concilBobHard}`:** BOTH `IsConeNash` and `IsConeROSE`
   have the **unique** solution `concilHalf = (0, 1/2, 1/2)`, giving Bob's true utility
   `concilBobTrue α` exactly `(1 + α) / 2`.
2. **Clarified Singleton `{concilBobTrue α}` under `IsConeNash`:** EVERY clarified `IsConeNash`
   solution `p_clar` gives Bob's true utility **strictly less**: `p_clar.expect (concilBobTrue α)
   = max (1/2) α < (1 + α) / 2`! Thus `IsConeNash` creates a perverse Schelling incentive to
   refuse reflection and keep hardliner completions in one's cone!
3. **Clarified Singleton `{concilBobTrue α}` under `IsConeROSE`:** `concilHalf` remains the
   **unique** `IsConeROSE` solution after clarification (Bob STILL gets `(1 + α) / 2`) —
   `IsConeROSE` is 100% clarification-neutral with zero incentive to feign hardliner uncertainty! -/
theorem coneNash_punishes_clarification_vs_coneROSE {α : R} (h0 : 0 < α) (h1 : α < 1) :
    -- 1. Unresolved cone: `concilHalf` is unique for BOTH `IsConeNash` and `IsConeROSE`.
    (IsConeNash (fun _ : Fin 1 => concilAlice) (concilBobCone α) (ProbDist.dirac 0) Set.univ
      concilHalf ∧
     (∀ p, IsConeNash (fun _ : Fin 1 => concilAlice) (concilBobCone α) (ProbDist.dirac 0) Set.univ
      p → p = concilHalf)) ∧
    (IsConeROSE (fun _ : Fin 1 => concilAlice) (concilBobCone α) Set.univ 1 1 concilHalf ∧
     (∀ p, IsConeROSE (fun _ : Fin 1 => concilAlice) (concilBobCone α) Set.univ 1 1
      p → p = concilHalf)) ∧
    -- 2. Clarified `{concilBobTrue α}` under `IsConeNash`: EVERY solution strictly hurts Bob!
    (∃ p_clar : ProbDist (Fin 3) R,
      IsConeNash (fun _ : Fin 1 => concilAlice) (fun _ : Fin 1 => concilBobTrue α)
        (ProbDist.dirac 0) Set.univ p_clar) ∧
    (∀ p_clar : ProbDist (Fin 3) R,
      IsConeNash (fun _ : Fin 1 => concilAlice) (fun _ : Fin 1 => concilBobTrue α)
        (ProbDist.dirac 0) Set.univ p_clar →
      p_clar.expect (concilBobTrue α) = max (1 / 2 : R) α ∧
      p_clar.expect (concilBobTrue α) < concilHalf.expect (concilBobTrue α)) ∧
    -- 3. Clarified `{concilBobTrue α}` under `IsConeROSE`: `concilHalf` stays uniquely invariant!
    (IsConeROSE (fun _ : Fin 1 => concilAlice) (fun _ : Fin 1 => concilBobTrue α)
      Set.univ 1 1 concilHalf ∧
     (∀ p, IsConeROSE (fun _ : Fin 1 => concilAlice) (fun _ : Fin 1 => concilBobTrue α)
      Set.univ 1 1 p → p = concilHalf)) :=
  ⟨concil_unresolved_nash h0 h1, concil_unresolved_rose h0 h1,
    concil_clarified_nash_ex h0 h1, concil_clarified_nash_all h0 h1,
    concil_clarified_rose h0 h1⟩

end ConeClarification

/-! ### §2. Ontology Coarsening & Concept Splitting in Bargaining (`OntologySplitting` Bridge) -/

section OntologyBargainingBridge

variable {H C C' R : Type*} [Fintype H] [Nonempty H]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [Nonempty H] [IsStrictOrderedRing R] in
/-- **Concept Splitting Preserves Joint Cone Pareto Rankings:**
If ontology `φ' : H → C'` refines `φ : H → C` (`Function.FactorsThrough φ φ'`), then every
jointly unanimous Pareto improvement under the coarse fiber-box cones `fiberBoxCone φ (U i)`
remains a jointly unanimous Pareto improvement after splitting to `φ'`. -/
theorem fiberBoxCone_jointConeLe_mono_of_refines {I : Type*}
    {φ : H → C} {φ' : H → C'} (href : Function.FactorsThrough φ φ')
    (U : I → Set (H → R)) {p q : ProbDist H R} :
    jointConeLe (fun i => fiberBoxCone φ (U i)) p q →
      jointConeLe (fun i => fiberBoxCone φ' (U i)) p q :=
  fun h i w hw => h i w (fiberBoxCone_anti_of_refines href Set.Subset.rfl hw)

omit [Nonempty H] [IsStrictOrderedRing R] in
/-- **Concept Splitting Never Retroactively Breaks Cautious-IR Bargains:**
Any deal `p` that is Cautious-IR under coarse ontology cones `fiberBoxCone φ (U i)` stays
Cautious-IR under every ontology refinement `φ'` (and reflective narrowing `U' ⊆ U`). -/
theorem fiberBoxCone_cautiousIR_preserved_under_split {I : Type*}
    {φ : H → C} {φ' : H → C'} (href : Function.FactorsThrough φ φ')
    {U U' : I → Set (H → R)} (hU : ∀ i, U' i ⊆ U i) {d p : ProbDist H R} :
    IsCautiousIR (fun i => fiberBoxCone φ (U i)) d p →
      IsCautiousIR (fun i => fiberBoxCone φ' (U' i)) d p :=
  fun h i w hw => h i w (fiberBoxCone_anti_of_refines href (hU i) hw)

omit [Nonempty H] [IsStrictOrderedRing R] in
/-- **Cautious `fiberBox` Bargaining Guarantees ZERO True IR Violation:**
Because `u ∈ fiberBox φ u`, any deal `p` that is Cautious-IR for player `i`'s `fiberBox` cone
guarantees `d.expect u ≤ p.expect u` for the true fine utility `u` — even before the cracked
concepts are split! -/
theorem fiberBox_cautiousIR_zero_true_violation {I : Type*}
    (φ : H → C) (u : I → H → R) {d p : ProbDist H R}
    (hcir : IsCautiousIR (fun i => fiberBox φ (u i)) d p) (i : I) :
    d.expect (u i) ≤ p.expect (u i) :=
  hcir i (u i) (mem_fiberBox_self φ (u i))

omit [Nonempty H] in
/-- **Coarse Proxy IR Violation Bound (`2 * Δ`):**
If an agent prematurely scalarizes using a coarse proxy `r_coarse : C → R` satisfying
`HasFiberBound φ u r_coarse Δ`, then any deal `p` appearing IR under the coarse proxy
(`d.expect (liftReward φ r_coarse) ≤ p.expect (liftReward φ r_coarse)`) can violate true IR
for `u` by at most `2 * Δ` — vanishing identically once `φ` is faithful (`Δ = 0`). -/
theorem coarse_proxy_bargaining_ir_violation_le (φ : H → C) (u : H → R) (r_coarse : C → R)
    {Δ : R} (hb : HasFiberBound φ u r_coarse Δ) {d p : ProbDist H R}
    (hproxy : d.expect (liftReward φ r_coarse) ≤ p.expect (liftReward φ r_coarse)) :
    d.expect u - p.expect u ≤ 2 * Δ := by
  have h1 : ∀ h : H, u h - liftReward φ r_coarse h ≤ Δ := fun h => by
    dsimp only [liftReward]; exact (abs_le.mp (hb h)).2
  have h2 : ∀ h : H, liftReward φ r_coarse h - u h ≤ Δ := fun h => by
    dsimp only [liftReward]; have := (abs_le.mp (hb h)).1; linarith
  have hd_le : d.expect u - d.expect (liftReward φ r_coarse) ≤ Δ := by
    have := d.expect_mono h1
    rw [d.expect_sub, d.expect_const] at this
    exact this
  have hp_le : p.expect (liftReward φ r_coarse) - p.expect u ≤ Δ := by
    have := p.expect_mono h2
    rw [p.expect_sub, p.expect_const] at this
    exact this
  linarith

/-- **Concept Splitting Unlocks Paralyzed Cautious-IR Bargaining:**
On a 3-state world space `H = Fin 3` (`0 = disagree`, `1 = good_deal`, `2 = trap_deal`) with
true utilities `uA = ![0, 1, 1]` and `uB = ![0, 1, -1]`:
1. **Before splitting** (`φ : Fin 3 → Fin 2` conflates `1` and `2` into one cracked concept):
   * **Every** lottery `p` placing positive mass outside disagreement (`p 0 < 1`) FAILS
     Cautious IR under `![{uA}, fiberBox φ uB]` — cautious bargaining is paralyzed at `dirac 0`!
   * Meanwhile, premature scalarization with the optimistic coarse proxy `r_coarse = ![0, 1]`
     endorses `dirac 2` (`trap_deal`), inflicting `-1` true IR loss on Bob!
2. **After splitting** (`φ' = id : Fin 3 → Fin 3`, refining `φ`):
   * `fiberBox φ' uB = {uB}` collapses to the true singleton,
   * `ProbDist.dirac 1` (`good_deal`) is Cautious-IR, strictly Pareto-improving for both players,
     and is the **unique** solution of BOTH `IsConeNash` and `IsConeROSE`! -/
theorem concept_split_unlocks_bargaining_surplus :
    let φ : Fin 3 → Fin 2 := ![0, 1, 1]
    let φ' : Fin 3 → Fin 3 := id
    let uA : Fin 3 → R := ![0, 1, 1]
    let uB : Fin 3 → R := ![0, 1, -1]
    let r_coarse : Fin 2 → R := ![0, 1]
    let d : ProbDist (Fin 3) R := ProbDist.dirac 0
    Function.FactorsThrough φ φ' ∧
    -- 1a. Coarse Cautious IR blocks EVERY non-disagreement lottery (`p ≠ d`)!
    (∀ p : ProbDist (Fin 3) R, IsCautiousIR ![{uA}, fiberBox φ uB] d p → p = d) ∧
    -- 1b. Premature coarse scalarization accepts `dirac 2` while hurting true `uB` by `-1`!
    (d.expect (liftReward φ r_coarse) <
        (ProbDist.dirac (2 : Fin 3)).expect (liftReward φ r_coarse) ∧
     (ProbDist.dirac (2 : Fin 3)).expect uB < d.expect uB) ∧
    -- 2. Splitting to `φ'` collapses `fiberBox` to `{uB}` and unlocks `dirac 1` uniquely!
    fiberBox φ' uB = {uB} ∧
    IsCautiousIR ![{uA}, fiberBox φ' uB] d (ProbDist.dirac 1) ∧
    IsConeNash (fun _ : Fin 1 => uA) (fun _ : Fin 1 => uB) d Set.univ (ProbDist.dirac 1) ∧
    IsConeROSE (fun _ : Fin 1 => uA) (fun _ : Fin 1 => uB) Set.univ 1 1 (ProbDist.dirac 1) := by
  let φ : Fin 3 → Fin 2 := ![0, 1, 1]
  let φ' : Fin 3 → Fin 3 := id
  let uA : Fin 3 → R := ![0, 1, 1]
  let uB : Fin 3 → R := ![0, 1, -1]
  let r_coarse : Fin 2 → R := ![0, 1]
  let d : ProbDist (Fin 3) R := ProbDist.dirac 0
  have hfac : Function.FactorsThrough φ φ' := fun _ _ h => congrArg φ h
  have hparalyze : ∀ p : ProbDist (Fin 3) R, IsCautiousIR ![{uA}, fiberBox φ uB] d p → p = d := by
    intro p hcir
    let w : Fin 3 → R := ![0, -1, -1]
    have hw : w ∈ fiberBox φ uB := by
      intro h; fin_cases h
      · exact ⟨0, 0, rfl, rfl, by simp [w, uB], by simp [w, uB]⟩
      · exact ⟨2, 2, by simp [φ], by simp [φ], by simp [w, uB], by simp [w, uB]⟩
      · exact ⟨2, 2, rfl, rfl, by simp [w, uB], by simp [w, uB]⟩
    have hle := hcir 1 w hw
    have hd_w : d.expect w = 0 := by simp [d, w]
    have hp_w : p.expect w = -(p 1 + p 2) := by
      unfold ProbDist.expect; rw [Fin.sum_univ_three]; simp [w]; ring
    rw [hd_w, hp_w] at hle
    have hp1 : p 1 = 0 := by linarith [p.nonneg 1, p.nonneg 2]
    have hp2 : p 2 = 0 := by linarith [p.nonneg 1, p.nonneg 2]
    have hp0 : p 0 = 1 := by linarith [fin3_prob_sum p]
    ext x; fin_cases x
    · simp [d, hp0]
    · simp [d, hp1]
    · simp [d, hp2]
  have hpremature :
      d.expect (liftReward φ r_coarse) <
        (ProbDist.dirac (2 : Fin 3)).expect (liftReward φ r_coarse) ∧
      (ProbDist.dirac (2 : Fin 3)).expect uB < d.expect uB := by
    simp [d, liftReward, φ, r_coarse, uB]
  have hsing : fiberBox φ' uB = {uB} :=
    (fiberBox_eq_singleton_iff_faithful φ' uB).mpr fun _ _ h => congrArg uB h
  have hcir' : IsCautiousIR ![{uA}, fiberBox φ' uB] d (ProbDist.dirac 1) := by
    intro i w hw
    fin_cases i
    · have : w = uA := by simpa using hw
      subst this; simp [d, uA]
    · have : w = uB := by simpa [hsing] using hw
      subst this; simp [d, uB]
  have hmaxA : finMax uA = 1 := by
    apply le_antisymm
    · rw [finMax_le_iff]; intro x; fin_cases x <;> simp [uA]
    · exact le_finMax uA 1
  have hminA : finMin uA = 0 := by
    apply le_antisymm
    · simpa [uA] using finMin_le uA 0
    · rw [le_finMin_iff]; intro x; fin_cases x <;> simp [uA]
  have hmaxB : finMax uB = 1 := by
    apply le_antisymm
    · rw [finMax_le_iff]; intro x; fin_cases x <;> simp [uB]
    · exact le_finMax uB 1
  have hminB : finMin uB = -1 := by
    apply le_antisymm
    · simpa [uB] using finMin_le uB 2
    · rw [le_finMin_iff]; intro x; fin_cases x <;> simp [uB]
  have hA_surp : ∀ q : ProbDist (Fin 3) R,
      coneMinRelSurplus (fun _ : Fin 1 => uA) d q = q 1 + q 2 := fun q => by
    have hdA : d.expect uA = 0 := by simp [d, uA]
    have hqA : q.expect uA = q 1 + q 2 := by
      unfold ProbDist.expect; rw [Fin.sum_univ_three]; simp [uA]
    unfold coneMinRelSurplus relSurplus; simp [hmaxA, hdA, hqA, finMin_const]
  have hB_surp : ∀ q : ProbDist (Fin 3) R,
      coneMinRelSurplus (fun _ : Fin 1 => uB) d q = q 1 - q 2 := fun q => by
    have hdB : d.expect uB = 0 := by simp [d, uB]
    have hqB : q.expect uB = q 1 - q 2 := by
      unfold ProbDist.expect; rw [Fin.sum_univ_three]; simp [uB]; ring
    unfold coneMinRelSurplus relSurplus; simp [hmaxB, hdB, hqB, finMin_const]
  have hA_att : ∀ q : ProbDist (Fin 3) R,
      coneMinRangeAttain (fun _ : Fin 1 => uA) q = q 1 + q 2 := fun q => by
    have hqA : q.expect uA = q 1 + q 2 := by
      unfold ProbDist.expect; rw [Fin.sum_univ_three]; simp [uA]
    unfold coneMinRangeAttain rangeAttain; simp [hmaxA, hminA, hqA, finMin_const]
  have hB_att : ∀ q : ProbDist (Fin 3) R,
      coneMinRangeAttain (fun _ : Fin 1 => uB) q = (q 1 - q 2 + 1) / 2 := fun q => by
    have hqB : q.expect uB = q 1 - q 2 := by
      unfold ProbDist.expect; rw [Fin.sum_univ_three]; simp [uB]; ring
    unfold coneMinRangeAttain rangeAttain
    rw [finMin_const, hmaxB, hminB, hqB]
    have h1 : q 1 - q 2 - -1 = q 1 - q 2 + 1 := by ring
    have h2 : (1 : R) - -1 = 2 := by norm_num
    rw [h1, h2]
  have hNash : IsConeNash (fun _ : Fin 1 => uA) (fun _ : Fin 1 => uB) d Set.univ
      (ProbDist.dirac 1) := by
    refine ⟨Set.mem_univ _, by rw [hA_surp]; simp, by rw [hB_surp]; simp, fun q _ _ _ => ?_⟩
    rw [hA_surp, hB_surp, hA_surp, hB_surp]
    simp only [ProbDist.dirac_apply, ↓reduceIte, Fin.reduceEq, add_zero, sub_zero, mul_one]
    have hsum := fin3_prob_sum q
    have hq0 := q.nonneg 0
    have hq1 := q.nonneg 1
    have hq2 := q.nonneg 2
    have hle1 : q 1 + q 2 ≤ 1 := by linarith
    have hle2 : q 1 - q 2 ≤ 1 := by linarith
    nlinarith
  have hROSE : IsConeROSE (fun _ : Fin 1 => uA) (fun _ : Fin 1 => uB) Set.univ 1 1
      (ProbDist.dirac 1) := by
    refine ⟨Set.mem_univ _, 1, 1, by norm_num, by norm_num, fun q _ => ?_, ?_⟩
    · rw [hA_att, hB_att, hA_att, hB_att]
      simp only [ProbDist.dirac_apply, ↓reduceIte, Fin.reduceEq, add_zero, sub_zero]
      have hsum := fin3_prob_sum q
      have hq0 := q.nonneg 0
      have hq1 := q.nonneg 1
      have hq2 := q.nonneg 2
      linarith
    · rw [hA_att, hB_att]
      simp only [ProbDist.dirac_apply, ↓reduceIte, Fin.reduceEq, add_zero, sub_zero]
      norm_num
  exact ⟨hfac, hparalyze, hpremature, hsing, hcir', hNash, hROSE⟩

end OntologyBargainingBridge

/-! ### §3. Revealed-Cone Commitment, Round-1 Elicitation Traps, & `ε`-Slack Defense -/

section RevealedCommitmentBargaining

variable {X R : Type*} [Fintype X] [Nonempty X]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [Nonempty X] [IsStrictOrderedRing R] in
/-- **Menu-Level Revealed Commitment Never Retroactively Breaks Past Cautious-IR Deals:**
Any lottery `p` that was Cautious-IR under initial cones `U₀` (evaluated by `ProbDist.expect`)
remains Cautious-IR after arbitrary menu commitment histories `h`. -/
theorem menuRevealedCone_preserves_past_cautiousIR {I : Type*}
    (U₀ : I → Set (X → R)) (h : I → List (Set (ProbDist X R) × ProbDist X R))
    {d p : ProbDist X R} (hcir : IsCautiousIR U₀ d p) :
    IsCautiousIR (fun i => {u ∈ U₀ i | ∀ e ∈ h i, ∀ y ∈ e.1, y.expect u ≤ e.2.expect u}) d p :=
  fun i u hu => hcir i u hu.1

omit [Nonempty X] [IsStrictOrderedRing R] in
/-- **`ε`-Slack Commitment Never Retroactively Breaks Past Cautious-IR Deals:** -/
theorem slackRevealedCone_preserves_past_cautiousIR {I : Type*}
    (U₀ : I → Set (X → R)) (ε : R) (h : I → List (ProbDist X R × ProbDist X R))
    {d p : ProbDist X R} (hcir : IsCautiousIR U₀ d p) :
    IsCautiousIR (fun i => {u ∈ U₀ i | ∀ c ∈ h i, c.2.expect u ≤ c.1.expect u + ε}) d p :=
  fun i u hu => hcir i u hu.1

/-- **Round-1 Preference-Elicitation Trap (`IsConeNash` Exploited; `IsConeROSE` & `ε`-Slack
Both Disarm It):**
Consider Bob with initial cone `U_B = {concilBobTrue α, concilBobHard}` (`0 < α < 1`) on `Fin 3`.
In Round 1, Alice offers a small bait lottery `p_bait = dirac 1` vs. reference
`p_ref = mix (α/2) (dirac 0) (dirac 2)` (adverse stake for `concilBobHard` is only `α / 2`).
1. Under **rigid `revealedCone` commitment**, choosing `p_bait` over `p_ref` permanently prunes
   `concilBobHard` down to `{concilBobTrue α}` — and EVERY Round-2 `IsConeNash` solution then
   strictly hurts Bob's true utility (`max (1/2) α < (1 + α)/2`)!
2. **Fix 1 (Threat-Resistant Bargaining):** under Round-2 **`IsConeROSE`**, even AFTER rigid
   commitment prunes `concilBobHard`, the unique solution stays `concilHalf` (`(1 + α)/2`)!
3. **Fix 2 (Reversible `ε`-Slack Commitment):** under **`slackRevealedCone`** with `ε ≥ α / 2`,
   the Round-1 choice leaves `{concilBobTrue α, concilBobHard}` completely unpruned — so even
   Round-2 `IsConeNash` uniquely awards `concilHalf` (`(1 + α)/2`)! -/
theorem round1_elicitation_trap_coneNash_vs_coneROSE {α ε : R}
    (h0 : 0 < α) (h1 : α < 1) (hε : α / 2 ≤ ε) :
    let U₀ : Set (ProbDist (Fin 3) R → R) :=
      {fun q => q.expect (concilBobTrue α), fun q => q.expect concilBobHard}
    let p_bait : ProbDist (Fin 3) R := ProbDist.dirac 1
    let p_ref : ProbDist (Fin 3) R :=
      ProbDist.mix (α / 2) (by linarith) (by linarith) (ProbDist.dirac 0) (ProbDist.dirac 2)
    -- 1. Rigid commitment prunes hardliner `concilBobHard` down to `{concilBobTrue α}`:
    revealedCone U₀ [(p_bait, p_ref)] = {fun q => q.expect (concilBobTrue α)} ∧
    -- 2. Round-2 `IsConeNash` on the pruned singleton hurts Bob vs. unresolved `concilHalf`:
    (∀ p_clar, IsConeNash (fun _ : Fin 1 => concilAlice) (fun _ : Fin 1 => concilBobTrue α)
      (ProbDist.dirac 0) Set.univ p_clar →
      p_clar.expect (concilBobTrue α) < concilHalf.expect (concilBobTrue α)) ∧
    -- 3. Fix 1: Round-2 `IsConeROSE` on the pruned singleton still uniquely yields `concilHalf`:
    (IsConeROSE (fun _ : Fin 1 => concilAlice) (fun _ : Fin 1 => concilBobTrue α)
      Set.univ 1 1 concilHalf ∧
     ∀ p, IsConeROSE (fun _ : Fin 1 => concilAlice) (fun _ : Fin 1 => concilBobTrue α)
      Set.univ 1 1 p → p = concilHalf) ∧
    -- 4. Fix 2: `ε`-slack commitment (`ε ≥ α/2`) leaves `U₀` unpruned, preserving `concilHalf`!
    slackRevealedCone U₀ ε [(p_bait, p_ref)] = U₀ ∧
    IsConeNash (fun _ : Fin 1 => concilAlice) (concilBobCone α) (ProbDist.dirac 0) Set.univ
      concilHalf := by
  let U₀ : Set (ProbDist (Fin 3) R → R) :=
    {fun q => q.expect (concilBobTrue α), fun q => q.expect concilBobHard}
  let p_bait : ProbDist (Fin 3) R := ProbDist.dirac 1
  let p_ref : ProbDist (Fin 3) R :=
    ProbDist.mix (α / 2) (by linarith) (by linarith) (ProbDist.dirac 0) (ProbDist.dirac 2)
  have hbt_bait : p_bait.expect (concilBobTrue α) = α := by simp [p_bait, concilBobTrue]
  have hbt_ref : p_ref.expect (concilBobTrue α) = α / 2 := by
    simp [p_ref, expect_mix, concilBobTrue]
  have hbh_bait : p_bait.expect (concilBobHard (R := R)) = 0 := by simp [p_bait, concilBobHard]
  have hbh_ref : p_ref.expect (concilBobHard (R := R)) = α / 2 := by
    simp [p_ref, expect_mix, concilBobHard]
  have hrigid : revealedCone U₀ [(p_bait, p_ref)] = {fun q => q.expect (concilBobTrue α)} := by
    ext f
    simp only [revealedCone, U₀, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      List.mem_singleton, forall_eq]
    constructor
    · rintro ⟨rfl | rfl, hle⟩
      · rfl
      · exfalso; dsimp only at hle; rw [hbh_ref, hbh_bait] at hle; linarith
    · rintro rfl
      refine ⟨Or.inl rfl, ?_⟩
      dsimp only; rw [hbt_ref, hbt_bait]; linarith
  have hslack : slackRevealedCone U₀ ε [(p_bait, p_ref)] = U₀ := by
    rw [slackRevealedCone_eq_self_iff]
    rintro f (rfl | rfl)
    · dsimp only; rw [hbt_ref, hbt_bait]; linarith
    · dsimp only; rw [hbh_ref, hbh_bait]; linarith
  have hsep := coneNash_punishes_clarification_vs_coneROSE h0 h1
  exact ⟨hrigid, fun p hp => (hsep.2.2.2.1 p hp).2, hsep.2.2.2.2, hslack, hsep.1.1⟩

/-- **Foreign-Steered Lock-In Defeats Even `IsConeROSE`, While `ε`-Slack Still Saves It:**
Suppose Bob's unresolved cone on `ProlifOutcome 2` contains his true value `u_true = prolifBob 2 0`
and a rival candidate `u_wrong = prolifBob 2 1`. In Round 1, a foreign value steers an
incomparable choice `x_wrong = some (some 1)` over `x_true = some (some 0)` (stakes `= 1`).
1. Under **rigid `revealedCone` commitment**, `u_true` is permanently pruned away, leaving only
   `{u_wrong}` — and in Round-2 bargaining, **even `IsConeROSE`** (as well as `IsConeNash`!)
   uniquely assigns `1/2` to Alice and `1/2` to `some (some 1)`, giving Bob's true value `u_true`
   **ZERO (`0`)**!
2. Under **`ε`-slack commitment (`ε ≥ 1`)**, `u_true` stays in the active cone `{u_true, u_wrong}`,
   and Round-2 `IsConeROSE` uniquely awards Bob's true value `1/4 > 0`! -/
theorem foreign_tiebreak_bargaining_catastrophe_vs_slack {ε : R} (hε : 1 ≤ ε) :
    let U₀ : Set (ProlifOutcome 2 → R) := {prolifBob 2 0, prolifBob 2 1}
    -- 1. Rigid commitment prunes `prolifBob 2 0` to `{prolifBob 2 1}`:
    revealedCone U₀ [(some (some (1 : Fin 2)), some (some (0 : Fin 2)))] = {prolifBob 2 1} ∧
    -- 2. On `{prolifBob 2 1}`, Round-2 `IsConeROSE` gives Bob's true value `0`!
    (∃ p_locked : ProbDist (ProlifOutcome 2) R,
      IsConeROSE (fun _ : Fin 1 => prolifAlice 2) (fun _ : Fin 1 => sharkBob 2 0 1)
        Set.univ 1 1 p_locked ∧
      (∀ p, IsConeROSE (fun _ : Fin 1 => prolifAlice 2) (fun _ : Fin 1 => sharkBob 2 0 1)
        Set.univ 1 1 p → p = p_locked) ∧
      p_locked.expect (prolifBob 2 0) = 0) ∧
    -- 3. `ε`-slack (`ε ≥ 1`) keeps `U₀` intact, preserving `1/4 > 0` for `prolifBob 2 0`!
    slackRevealedCone U₀ ε [(some (some (1 : Fin 2)), some (some (0 : Fin 2)))] = U₀ ∧
    (∃ p_safe : ProbDist (ProlifOutcome 2) R,
      IsConeROSE (fun _ : Fin 1 => prolifAlice 2) (sharkBob 2 0)
        Set.univ 1 (1 / 2) p_safe ∧
      p_safe.expect (prolifBob 2 0) = 1 / 4) := by
  let U₀ : Set (ProlifOutcome 2 → R) := {prolifBob 2 0, prolifBob 2 1}
  have hrigid :
      revealedCone U₀ [(some (some (1 : Fin 2)), some (some (0 : Fin 2)))] = {prolifBob 2 1} := by
    ext f
    simp only [revealedCone, U₀, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      List.mem_singleton, forall_eq]
    constructor
    · rintro ⟨rfl | rfl, hle⟩
      · exfalso; simp [prolifBob] at hle; norm_num at hle
      · rfl
    · rintro rfl
      refine ⟨Or.inr rfl, ?_⟩
      simp [prolifBob]
  have hslack :
      slackRevealedCone U₀ ε [(some (some (1 : Fin 2)), some (some (0 : Fin 2)))] = U₀ := by
    rw [slackRevealedCone_eq_self_iff]
    rintro f (rfl | rfl) <;> simp [prolifBob] <;> linarith
  have hLocked := coneROSE_rewards_orthogonal_clarification (R := R) (k := 2) (by omega)
    (S := 0) le_rfl (1 : Fin 2)
  have hSafe := coneROSE_immune_to_sharks_and_proliferation (R := R) (k := 2) (by omega)
    (S := 0) le_rfl
  refine ⟨hrigid, ?_, hslack, ?_⟩
  · refine ⟨_, hLocked.2.1, hLocked.2.2.1, ?_⟩
    simp [expect_mix, prolifBob]
  · have hu : (1 / ((2 : ℕ) : R) + (0 : R)) / (1 + 0) = (1 / 2 : R) := by norm_num
    rw [hu] at hSafe
    refine ⟨_, hSafe.2.2.1, ?_⟩
    unfold ProbDist.expect
    rw [Finset.sum_eq_single (some (some (0 : Fin 2)))]
    · simp only [prolifBob, ↓reduceIte, mul_one]; norm_num
    · intro b _ hb
      rcases b with _ | _ | j
      · simp [prolifBob]
      · simp [prolifBob]
      · have hne : j ≠ 0 := fun h => hb (by subst h; rfl)
        simp [prolifBob, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim

end RevealedCommitmentBargaining

end Rati.Values
