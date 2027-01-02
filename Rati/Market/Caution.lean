/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Acting Only on What Has Not Been Refuted

Guarantees about averages allow a rare disaster. Here an agent has several hypotheses about the
world and is offered something in every round. It accepts only if every hypothesis that has not
been refuted says that this is fine. A hypothesis is refuted when a trader has become rich by
betting against it at prices that would be fair if it were true.

* **`truth_survives`**: a true hypothesis is ever refuted with probability at most `δ`.
* **`never_very_bad`**: so with probability at least `1 - δ` the agent never accepts anything that
  is not fine, in any round, including the first.
* **`price_of_caution`**: a false hypothesis holds the agent back in only about `log (1 / δ)` rounds
  on average, if the outcomes of these rounds tell it from the truth at least a little.
* **`hidden_danger`**: if they do not, it can hold the agent back for ever.

So caution is cheap where danger shows in what can be seen without acting.

`InfraLIDT` shows that it is safe to act on the lowest value of a range that contains the truth.
Here the range comes from evidence, and the question is how long it takes to become narrow enough.

## What is not covered

One of the hypotheses has to be true. The price is for one false hypothesis at a time, so for many
of them the bounds add up. The outcomes do not depend on whether the agent accepts. `Veto` shows how
much of this a geometric average over hypotheses does by itself.
-/

namespace Rati.Market

open scoped BigOperators

/-! ## §1. Chances and evidence -/

section Chances

variable {O : Type*} [Fintype O]

/-- The chance of each outcome of the next round, given all earlier outcomes. -/
abbrev Chances (O : Type*) := (t : ℕ) → (Fin t → O) → O → ℝ

/-- The numbers are positive and add up to `1`. -/
structure Proper (r : Chances O) : Prop where
  pos : ∀ t h o, 0 < r t h o
  sum_one : ∀ t h, ∑ o, r t h o = 1

/-- The probability of a run of outcomes. -/
def probability (r : Chances O) : (T : ℕ) → (Fin T → O) → ℝ
  | 0, _ => 1
  | T + 1, h => probability r T (Fin.init h) * r T (Fin.init h) (h (Fin.last T))

/-- The first `t` outcomes of a run. -/
def upTo {T t : ℕ} (ht : t ≤ T) (h : Fin T → O) : Fin t → O := fun j => h (Fin.castLE ht j)

omit [Fintype O] in
theorem probability_snoc (r : Chances O) (T : ℕ) (h : Fin T → O) (o : O) :
    probability r (T + 1) (Fin.snoc h o) = probability r T h * r T h o := by
  conv_lhs => unfold probability
  simp only [Fin.init_snoc, Fin.snoc_last]

omit [Fintype O] in
theorem run_pos {r : Chances O} (hr : ∀ t h o, 0 < r t h o) (T : ℕ) (h : Fin T → O) :
    0 < probability r T h := by
  induction T with
  | zero => exact one_pos
  | succ T ih => exact mul_pos (ih _) (hr _ _ _)

theorem probability_pos {r : Chances O} (hr : Proper r) (T : ℕ) (h : Fin T → O) :
    0 < probability r T h := run_pos hr.pos T h

/-- One more outcome changes an expectation by averaging over that outcome. -/
theorem sum_probability_succ (r : Chances O) (T : ℕ) (F : (Fin (T + 1) → O) → ℝ) :
    ∑ h, probability r (T + 1) h * F h =
      ∑ h, probability r T h * ∑ o, r T h o * F (Fin.snoc h o) := by
  rw [← (Fin.snocEquiv fun _ => O).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  change probability r (T + 1) (Fin.snoc h o) * F (Fin.snoc h o) = _
  rw [probability_snoc]
  ring

theorem sum_probability {r : Chances O} (hr : Proper r) (T : ℕ) :
    ∑ h, probability r T h = 1 := by
  induction T with
  | zero => simp [probability]
  | succ T ih =>
    have h := sum_probability_succ r T fun _ => 1
    simp only [mul_one, hr.sum_one, ih] at h
    exact h

/-- **Evidence** against the chances `r`: the capital of a trader that starts with at most `1` and
only makes bets that are fair if `r` is right. -/
structure Evidence (r : Chances O) (K : (t : ℕ) → (Fin t → O) → ℝ) : Prop where
  start : ∀ h, K 0 h ≤ 1
  nonneg : ∀ t h, 0 ≤ K t h
  fair : ∀ t h, ∑ o, r t h o * K (t + 1) (Fin.snoc h o) ≤ K t h

/-- The evidence has reached `1 / δ` at some time so far. -/
def Refuted (K : (t : ℕ) → (Fin t → O) → ℝ) (δ : ℝ) (t : ℕ) (h : Fin t → O) : Prop :=
  ∃ (s : ℕ) (hs : s ≤ t), 1 / δ ≤ K s (upTo hs h)

/-- Capital that is no longer staked once it has reached `1 / δ`. -/
private noncomputable def banked (K : (t : ℕ) → (Fin t → O) → ℝ) (δ : ℝ) :
    (t : ℕ) → (Fin t → O) → ℝ
  | 0, h => K 0 h
  | t + 1, h => if 1 / δ ≤ banked K δ t (Fin.init h) then banked K δ t (Fin.init h) else K (t + 1) h

omit [Fintype O] in
private theorem banked_or (K : (t : ℕ) → (Fin t → O) → ℝ) (δ : ℝ) (t : ℕ) (h : Fin t → O) :
    1 / δ ≤ banked K δ t h ∨ banked K δ t h = K t h := by
  cases t with
  | zero => exact .inr rfl
  | succ t =>
    rw [banked]
    split_ifs with h1
    · exact .inl h1
    · exact .inr rfl

omit [Fintype O] in
private theorem banked_of_refuted {K : (t : ℕ) → (Fin t → O) → ℝ} {δ : ℝ} {t : ℕ} {h : Fin t → O}
    (hR : Refuted K δ t h) : 1 / δ ≤ banked K δ t h := by
  induction t with
  | zero =>
    obtain ⟨s, hs, h1⟩ := hR
    obtain rfl := Nat.le_zero.mp hs
    exact h1
  | succ t ih =>
    rw [banked]
    split_ifs with h2
    · exact h2
    · obtain ⟨s, hs, h1⟩ := hR
      rcases hs.eq_or_lt with rfl | hlt
      · exact h1
      · exact absurd (ih ⟨s, Nat.lt_succ_iff.mp hlt, h1⟩) h2

/-- **The Truth Survives**: if the chances `r` are right, the probability that they are ever refuted
is at most `δ`, however long one waits. -/
theorem truth_survives {r : Chances O} (hr : Proper r) {K : (t : ℕ) → (Fin t → O) → ℝ}
    (hK : Evidence r K) {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    open Classical in
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => Refuted K δ T h), probability r T h ≤ δ := by
  classical
  have hbank : ∀ t h, 0 ≤ banked K δ t h := fun t h => by
    induction t with
    | zero => exact hK.nonneg _ _
    | succ t ih =>
      rw [banked]
      split_ifs
      · exact ih _
      · exact hK.nonneg _ _
  have hmean : ∀ t, ∑ h, probability r t h * banked K δ t h ≤ 1 := fun t => by
    induction t with
    | zero =>
      rw [Fintype.sum_unique]
      simp only [probability, banked, one_mul]
      exact hK.start _
    | succ t ih =>
      rw [sum_probability_succ]
      refine (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_
        (probability_pos hr t h).le).trans ih
      by_cases h1 : 1 / δ ≤ banked K δ t h
      · simp only [banked, Fin.init_snoc, h1, ↓reduceIte]
        rw [← Finset.sum_mul, hr.sum_one, one_mul]
      · simp only [banked, Fin.init_snoc, h1, ↓reduceIte]
        rw [(banked_or K δ t h).resolve_left h1]
        exact hK.fair t h
  have h1 : ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => Refuted K δ T h),
      probability r T h * (1 / δ) ≤ 1 := by
    refine le_trans ?_ (hmean T)
    refine le_trans (Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left
      (banked_of_refuted (Finset.mem_filter.mp hh).2) (probability_pos hr T h).le) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun h _ _ =>
      mul_nonneg (probability_pos hr T h).le (hbank T h)
  rwa [← Finset.sum_mul, mul_one_div, div_le_one hδ] at h1

end Chances

/-! ## §2. Caution -/

section Caution

variable {O Θ : Type*}

/-- **The Cautious Rule**: do what is on offer in the next round only if every hypothesis that has
not been refuted says that it is fine. `fine θ t h` says that according to hypothesis `θ` it is,
after the outcomes `h`. -/
def Dares (K : Θ → (t : ℕ) → (Fin t → O) → ℝ) (δ : ℝ) (fine : Θ → (t : ℕ) → (Fin t → O) → Prop)
    (t : ℕ) (h : Fin t → O) : Prop :=
  ∀ θ, ¬ Refuted (K θ) δ t h → fine θ t h

variable [Fintype O]

/-- **Never Very Bad**: if one of the hypotheses is true, then with probability at least `1 - δ` the
cautious rule never does anything that is not fine, in any round, including the first. There may be
infinitely many hypotheses. This is not a statement about averages: a single bad round counts. -/
theorem never_very_bad {r : Θ → Chances O} {K : Θ → (t : ℕ) → (Fin t → O) → ℝ}
    (fine : Θ → (t : ℕ) → (Fin t → O) → Prop) {truth : Θ} (hr : Proper (r truth))
    (hK : Evidence (r truth) (K truth)) {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    open Classical in
    1 - δ ≤ ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∀ t, ∀ ht : t ≤ T,
      Dares K δ fine t (upTo ht h) → fine truth t (upTo ht h)), probability (r truth) T h := by
  classical
  have h1 := truth_survives hr hK hδ T
  have h2 := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun h : Fin T → O => Refuted (K truth) δ T h) (probability (r truth) T)
  rw [sum_probability hr] at h2
  refine le_trans (by linarith) (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
    fun h _ _ => (probability_pos hr T h).le)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht hd => hd truth fun hR => ?_⟩
  obtain ⟨s, hs, h3⟩ := hR
  exact (Finset.mem_filter.mp hh).2 ⟨s, hs.trans ht, h3⟩

end Caution

/-! ## §3. What caution costs -/

section Price

variable {O Θ : Type*} [Fintype O] [Fintype Θ]

/-- Evidence against `θ` from all hypotheses together: the probability that a mixture of them with
the weights `share` gives to the outcomes so far, compared with the probability that `θ` gives. This
is the wealth, at the prices of `θ`, of a Bayesian who believes the mixture. -/
noncomputable def jointEvidence (r : Θ → Chances O) (share : Θ → ℝ) (θ : Θ) (t : ℕ)
    (h : Fin t → O) : ℝ := (∑ j, share j * probability (r j) t h) / probability (r θ) t h

omit [Fintype O] in
theorem jointEvidence_ge {r : Θ → Chances O} (hr : ∀ θ t h, 0 < probability (r θ) t h)
    {share : Θ → ℝ} (hs : ∀ θ, 0 < share θ) (θ j : Θ) (t : ℕ) (h : Fin t → O) :
    share j * (probability (r j) t h / probability (r θ) t h) ≤ jointEvidence r share θ t h := by
  rw [jointEvidence, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (hr θ t h).le
  exact Finset.single_le_sum (f := fun j => share j * probability (r j) t h)
    (fun j _ => mul_nonneg (hs j).le (hr j t h).le) (Finset.mem_univ j)

theorem jointEvidence_evidence {r : Θ → Chances O} (hr : ∀ θ, Proper (r θ)) {share : Θ → ℝ}
    (hs : ∀ θ, 0 < share θ) (hs1 : ∑ θ, share θ ≤ 1) (θ : Θ) :
    Evidence (r θ) (jointEvidence r share θ) where
  start h := by simpa [jointEvidence, probability] using hs1
  nonneg t h := div_nonneg (Finset.sum_nonneg fun j _ =>
    mul_nonneg (hs j).le (probability_pos (hr j) t h).le) (probability_pos (hr θ) t h).le
  fair t h := by
    have hP := probability_pos (hr θ) t h
    have h1 : ∀ o, r θ t h o * jointEvidence r share θ (t + 1) (Fin.snoc h o) =
        (∑ j, share j * probability (r j) t h * r j t h o) / probability (r θ) t h := fun o => by
      have h2 := (hr θ).pos t h o
      rw [jointEvidence]
      simp only [probability_snoc, ← mul_assoc]
      field_simp
    simp only [h1]
    rw [← Finset.sum_div, Finset.sum_comm, jointEvidence]
    refine le_of_eq (congrArg (· / _) (Finset.sum_congr rfl fun j _ => ?_))
    rw [← Finset.mul_sum, (hr j).sum_one, mul_one]

/-- How alike two hypotheses make the next outcome. It is `1` if they give the same chances and less
otherwise. -/
noncomputable def affinity (r r' : Chances O) (t : ℕ) (h : Fin t → O) : ℝ :=
  ∑ o, √(r t h o * r' t h o)

omit [Fintype Θ] in
theorem affinity_le_one {r r' : Chances O} (hr : Proper r) (hr' : Proper r') (t : ℕ)
    (h : Fin t → O) : affinity r r' t h ≤ 1 := by
  calc _ ≤ ∑ o, (r t h o + r' t h o) / 2 := Finset.sum_le_sum fun o _ => by
        rw [Real.sqrt_le_left (by linarith [hr.pos t h o, hr'.pos t h o])]
        nlinarith [sq_nonneg (r t h o - r' t h o)]
    _ = 1 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hr.sum_one, hr'.sum_one]
        norm_num

/-- How often `B` was the case before round `T`. -/
noncomputable def times (B : (t : ℕ) → (Fin t → O) → Prop) : (T : ℕ) → (Fin T → O) → ℕ
  | 0, _ => 0
  | T + 1, h => times B T (Fin.init h) + open Classical in if B T (Fin.init h) then 1 else 0

/-- Rounds before round `T` in which hypothesis `θ` stood in the way: it was not refuted, and it
said that the round was not fine. -/
noncomputable def held (K : (t : ℕ) → (Fin t → O) → ℝ) (δ : ℝ)
    (fine : (t : ℕ) → (Fin t → O) → Prop) : (T : ℕ) → (Fin T → O) → ℕ :=
  times fun t h => ¬ Refuted K δ t h ∧ ¬ fine t h

/-- **A False Hypothesis Stays Plausible for a Short Time Only**: let `B` be anything that happens
only while the evidence against `θ` is at most `1 / δ`, and only in rounds whose outcome tells `θ`
from the truth at least a little: their affinity is at most `ρ < 1`. Then `B` happens at most
`log (1 + 1 / √(δ * share truth)) / log (2 / (1 + ρ))` times on average. -/
theorem times_plausible_le {r : Θ → Chances O} (hr : ∀ θ, Proper (r θ)) {share : Θ → ℝ}
    (hs : ∀ θ, 0 < share θ) {δ : ℝ} (hδ : 0 < δ) (B : (t : ℕ) → (Fin t → O) → Prop)
    (truth θ : Θ) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ < 1)
    (hweak : ∀ t h, B t h → jointEvidence r share θ t h ≤ 1 / δ)
    (hshow : ∀ t h, B t h → affinity (r truth) (r θ) t h ≤ ρ) (T : ℕ) :
    ∑ h, probability (r truth) T h * times B T h ≤
      Real.log (1 + 1 / √(δ * share truth)) / Real.log (2 / (1 + ρ)) := by
  classical
  set K := jointEvidence r share θ with hK
  set c := √(δ * share truth) with hc
  have hc0 : 0 < c := Real.sqrt_pos.mpr (mul_pos hδ (hs truth))
  have hL : 0 < Real.log (2 / (1 + ρ)) :=
    Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  -- How plausible `θ` still is, compared with the truth.
  let W : (t : ℕ) → (Fin t → O) → ℝ := fun t h =>
    √(probability (r θ) t h / probability (r truth) t h)
  have hW0 : ∀ t h, 0 ≤ W t h := fun t h => Real.sqrt_nonneg _
  have hstep : ∀ t h, ∑ o, r truth t h o * W (t + 1) (Fin.snoc h o) =
      W t h * affinity (r truth) (r θ) t h := fun t h => by
    rw [affinity, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    have h1 := (hr truth).pos t h o
    have h2 := (hr θ).pos t h o
    have h3 := probability_pos (hr truth) t h
    have h4 := probability_pos (hr θ) t h
    simp only [W, probability_snoc]
    rw [mul_div_mul_comm, Real.sqrt_mul (div_nonneg h4.le h3.le), mul_left_comm,
      Real.sqrt_div h2.le, Real.sqrt_mul h1.le]
    congr 1
    have h5 : √(r truth t h o) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
    rw [mul_div_assoc', div_eq_iff h5]
    linear_combination (-√(r θ t h o)) * Real.mul_self_sqrt h1.le
  -- Whenever `B` happens, `θ` is not much less plausible than the truth.
  have hplaus : ∀ t h, B t h → c ≤ W t h := fun t h hB => by
    have h2 := jointEvidence_ge (fun θ t h => probability_pos (hr θ) t h) hs θ truth t h
    have h3 := h2.trans (hweak t h hB)
    have h4 := probability_pos (hr truth) t h
    have h5 := probability_pos (hr θ) t h
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ h4]
    rw [← mul_div_assoc, div_le_div_iff₀ h5 hδ] at h3
    linarith
  -- The logarithm of plausibility pays for every round in which `B` happens.
  let G : (t : ℕ) → (Fin t → O) → ℝ := fun t h =>
    times B t h * Real.log (2 / (1 + ρ)) + Real.log (1 + W t h / c)
  have hjensen : ∀ t h, ∑ o, r truth t h o * Real.log (1 + W (t + 1) (Fin.snoc h o) / c) ≤
      Real.log (1 + W t h * affinity (r truth) (r θ) t h / c) := fun t h => by
    have h1 := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
      (w := r truth t h) (p := fun o => 1 + W (t + 1) (Fin.snoc h o) / c)
      (fun o _ => ((hr truth).pos t h o).le) ((hr truth).sum_one t h)
      (fun o _ => Set.mem_Ioi.mpr (by have := hW0 (t + 1) (Fin.snoc h o); positivity))
    simp only [smul_eq_mul, mul_add, mul_one, Finset.sum_add_distrib, (hr truth).sum_one] at h1
    refine h1.trans (le_of_eq ?_)
    congr 2
    rw [← hstep, Finset.sum_div]
    exact Finset.sum_congr rfl fun o _ => (mul_div_assoc _ _ _).symm
  have hround : ∀ t h, ∑ o, r truth t h o * G (t + 1) (Fin.snoc h o) ≤ G t h := fun t h => by
    have hcount : ∀ o, times B (t + 1) (Fin.snoc h o) = times B t h +
        if B t h then 1 else 0 := fun o => by
      conv_lhs => unfold times
      simp only [Fin.init_snoc]
    have hsplit : ∑ o, r truth t h o * G (t + 1) (Fin.snoc h o) =
        (times B t h + if B t h then 1 else 0 : ℕ) *
          Real.log (2 / (1 + ρ)) +
            ∑ o, r truth t h o * Real.log (1 + W (t + 1) (Fin.snoc h o) / c) := by
      simp only [G, hcount, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hr truth).sum_one,
        one_mul]
    rw [hsplit]
    have hj := hjensen t h
    have hWc : 0 ≤ W t h / c := div_nonneg (hW0 t h) hc0.le
    by_cases hb : B t h
    · have h1 := hplaus t h hb
      have h2 := hshow t h hb
      have h3 : 1 ≤ W t h / c := (one_le_div hc0).mpr h1
      have h4 : Real.log (1 + W t h * affinity (r truth) (r θ) t h / c) +
          Real.log (2 / (1 + ρ)) ≤ Real.log (1 + W t h / c) := by
        have haff : 0 ≤ affinity (r truth) (r θ) t h :=
          Finset.sum_nonneg fun o _ => Real.sqrt_nonneg _
        have h5 : 0 ≤ W t h * affinity (r truth) (r θ) t h / c :=
          div_nonneg (mul_nonneg (hW0 t h) haff) hc0.le
        rw [← Real.log_mul (by linarith) (by have := hρ.1; positivity)]
        refine Real.log_le_log (mul_pos (by linarith) (div_pos two_pos (by linarith [hρ.1]))) ?_
        rw [mul_div_assoc', div_le_iff₀ (by linarith [hρ.1])]
        have h6 : W t h * affinity (r truth) (r θ) t h / c ≤ ρ * (W t h / c) := by
          rw [mul_div_right_comm, mul_comm]
          exact mul_le_mul_of_nonneg_right h2 hWc
        nlinarith [hρ.1, hρ.2]
      rw [ite_eq_left hb]
      push_cast
      simp only [G]
      linarith
    · rw [ite_eq_right hb, add_zero]
      have h1 := affinity_le_one (hr truth) (hr θ) t h
      have h2 : Real.log (1 + W t h * affinity (r truth) (r θ) t h / c) ≤
          Real.log (1 + W t h / c) := by
        have haff : 0 ≤ affinity (r truth) (r θ) t h :=
          Finset.sum_nonneg fun o _ => Real.sqrt_nonneg _
        have h5 : 0 ≤ W t h * affinity (r truth) (r θ) t h / c :=
          div_nonneg (mul_nonneg (hW0 t h) haff) hc0.le
        refine Real.log_le_log (by linarith) (add_le_add_right ?_ _)
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (hW0 t h) h1) hc0.le
      simp only [G]
      linarith
  have hmean : ∀ t, ∑ h, probability (r truth) t h * G t h ≤ Real.log (1 + 1 / c) := fun t => by
    induction t with
    | zero =>
      rw [Fintype.sum_unique]
      simp [G, W, times, probability]
    | succ t ih =>
      rw [sum_probability_succ]
      exact (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hround t h)
        (probability_pos (hr truth) t h).le).trans ih
  rw [le_div_iff₀ hL, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun h _ => ?_) (hmean T)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (probability_pos (hr truth) T h).le
  refine le_add_of_nonneg_right (Real.log_nonneg ?_)
  have := div_nonneg (hW0 T h) hc0.le
  linarith

/-- **Caution Costs a Logarithm**: let `truth` be the true hypothesis and `θ` a false one. Suppose
that whenever `θ` says that a round is not fine, the outcome of the round tells the two apart at
least a little: their affinity is at most `ρ < 1`. Then the expected number of rounds in which `θ`
keeps the cautious rule from acting is at most
`log (1 + 1 / √(δ * share truth)) / log (2 / (1 + ρ))`, however long the run is.

So `never_very_bad` is cheap where danger shows in what can be observed while holding back. By
`hidden_danger` it is not cheap otherwise. -/
theorem price_of_caution {r : Θ → Chances O} (hr : ∀ θ, Proper (r θ)) {share : Θ → ℝ}
    (hs : ∀ θ, 0 < share θ) {δ : ℝ} (hδ : 0 < δ) (fine : (t : ℕ) → (Fin t → O) → Prop)
    (truth θ : Θ) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ < 1)
    (hshow : ∀ t h, ¬ fine t h → affinity (r truth) (r θ) t h ≤ ρ) (T : ℕ) :
    ∑ h, probability (r truth) T h * held (jointEvidence r share θ) δ fine T h ≤
      Real.log (1 + 1 / √(δ * share truth)) / Real.log (2 / (1 + ρ)) :=
  times_plausible_le hr hs hδ _ truth θ hρ (fun t h hB => by
    by_contra hle
    exact hB.1 ⟨t, le_rfl, (not_le.mp hle).le⟩) (fun t h hB => hshow t h hB.2) T

/-- **Hidden Danger Holds Back for Ever**: if a false hypothesis `θ` gives the same chances as the
truth but says that no round is fine, then it keeps the cautious rule from acting in at least
`(1 - δ) * T` of the first `T` rounds on average. Nothing that can be observed speaks against it. -/
theorem hidden_danger {r : Θ → Chances O} (hr : ∀ θ, Proper (r θ)) {share : Θ → ℝ}
    (hs : ∀ θ, 0 < share θ) (hs1 : ∑ θ, share θ ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    {fine : (t : ℕ) → (Fin t → O) → Prop} (truth θ : Θ) (hsame : r θ = r truth)
    (hnever : ∀ t h, ¬ fine t h) (T : ℕ) :
    (1 - δ) * T ≤
      ∑ h, probability (r truth) T h * held (jointEvidence r share θ) δ fine T h := by
  classical
  set K := jointEvidence r share θ with hK
  have hheld : ∀ t (h : Fin t → O), ¬ Refuted K δ t h → held K δ fine t h = t := fun t => by
    induction t with
    | zero => exact fun _ _ => rfl
    | succ t ih =>
      intro h hR
      have h1 : ¬ Refuted K δ t (Fin.init h) := fun ⟨s, hs, h2⟩ =>
        hR ⟨s, hs.trans t.le_succ, h2⟩
      rw [held, times, ← held, ih _ h1, ite_eq_left ⟨h1, hnever _ _⟩]
  have h1 := truth_survives (hr θ) (jointEvidence_evidence hr hs hs1 θ) hδ T
  rw [hsame, ← hK] at h1
  have h2 := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun h : Fin T → O => Refuted K δ T h) (probability (r truth) T)
  rw [sum_probability (hr truth)] at h2
  calc (1 - δ) * T ≤ (∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ¬ Refuted K δ T h),
        probability (r truth) T h) * T :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg T)
    _ = ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ¬ Refuted K δ T h),
        probability (r truth) T h * held K δ fine T h := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun h hh => ?_
        rw [hheld T h (Finset.mem_filter.mp hh).2]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun h _ _ =>
        mul_nonneg (probability_pos (hr truth) T h).le (Nat.cast_nonneg _)

end Price

end Rati.Market
