/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Concepts
import Rati.Values.SharpNoise

/-!
# What a Shock Destroys

A limited mind remembers its past in the terms of its present ideas, and lets go of the rest. Later
it has a better idea, which asks about something that it has let go of. This file is about what is
left then, and about what one should have kept.

* **§1 No fixed rule is safe.** All that a mind keeps is worth little for questions that it does not
  expect (`together_they_keep`, `together_sharp`). If it is to say how often a later idea was right,
  whatever this idea is, then any rule for what to keep has to keep nearly everything
  (`fixed_rule_keeps_everything`).
* **§2 Keep some things for no reason.** A few whole cases that were drawn by chance are enough, and
  their number does not grow with the past (`few_cases_are_enough`, `ideas_from_a_list`). They also
  hold on to what one meant by a word (`what_you_meant`). This is a help against ignorance: whoever
  knew how likely each idea is could do without chance (`chance_is_for_ignorance`). And it does not
  help against somebody who sees what one has kept (`made_to_fit`).
* **§3 When something else begins to matter**, one needs as many more cases as its weight has grown
  (`change_of_values`, `what_did_not_matter`). Keeping half for a reason and half for none serves
  both (`two_reasons`).
* **§4 Anomalies find ideas and cannot test them** (`anomalies_cannot_test`).
* **§5 A mind can draw like this** without knowing how long it will live (`slot_eq`).

## Background

The bounds in §2 are Hoeffding's inequality and Occam's razor in the sense of Blumer and others. §3
is importance sampling, and §5 is reservoir sampling.

## What is not covered

How often an idea was right is not everything that one may ask of the past. What happened on a
given day is gone if it was not kept. `fixed_rule_keeps_everything` says that some idea and some
past fool a fixed rule, and not that the next idea will. The cases are kept whole, and so one has
to be able to write them down before one has the idea. In §2 the later idea must not depend on what
has been drawn, except through a list.
-/

namespace Rati.Market

open Finset Matrix
open scoped BigOperators

/-! ## §1. No rule for what to keep is safe -/

section Rules

variable {X C J I Q : Type*}

/-- **What Several Minds Keep**: let `n` minds each keep one of `m` different things
about the past. Together they keep at most `R (m ^ n - 1)` bits about all later questions. For a
single mind this is `R (m - 1)`. -/
theorem together_they_keep [Fintype X] [Fintype C] [DecidableEq C] [Fintype J] {μ : X → ℝ}
    {s : J → X → ℝ} {R : ℝ} (hs : Questions μ s R) (hR : 0 < R) {n : ℕ} (keep : Fin n → X → C) :
    ∑ j, tells μ (s j) (fun x i => keep i x) ≤
      R * ((Fintype.card C : ℝ) ^ n - 1) * Real.log 2 := by
  have h1 := one_look_tells_little hs hR fun x i => keep i x
  rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h1

/-- **Together They Keep More, if They Differ**: this bound is attained. Let each mind keep a yes/no
answer, and let these be independent. One mind alone keeps one bit about all sums of coins, and `n`
minds keep `2 ^ n - 1` bits. -/
theorem together_sharp {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ} {L : Fin n → F → ZMod 2}
    (hL : LinearIndependent (ZMod 2) L) :
    ∑ v : {v : F → ZMod 2 // v ≠ 0}, tells (coins F) (odd v.1) (fun x i => L i ⬝ᵥ x) =
      (2 ^ n - 1) * Real.log 2 := by
  have h1 := looks_sharp hL univ
  rw [card_univ, Fintype.card_fin] at h1
  rw [← h1]
  refine sum_congr rfl fun v _ => ?_
  have h2 : ∀ x, glance univ (fun i => L i ⬝ᵥ x) = fun i => some (L i ⬝ᵥ x) := fun x => by
    funext i
    simp [glance]
  have h0 := asks_law coins_nonneg coins_sum (odd_bounded v.1)
  have h3 := leftover_mono h0 (fun x i => L i ⬝ᵥ x) fun c i => some (c i)
  have h4 := leftover_mono h0 (fun x i => some (L i ⬝ᵥ x)) fun c i => (c i).getD 0
  simp only [Option.getD_some] at h4
  simp only [tells, h2]
  rw [le_antisymm h3 h4]

variable [Fintype I] [Fintype Q]

/-- On the day `i` of the past `x i` has happened. This is how often a later idea is right about
it. -/
noncomputable def howOften (idea : I → Q → Bool) (x : I → Q) : ℝ :=
  (univ.filter fun i => idea i (x i) = true).card / Fintype.card I

/-- The number of pasts that differ from a given one on at most `r` of `N` days, if `q` things can
happen each day. -/
def similar (N q r : ℕ) : ℕ := ∑ j ∈ range (r + 1), N.choose j * (q - 1) ^ j

open scoped Classical in
private theorem card_similar (a : I → Q) (r : ℕ) :
    (univ.filter fun x : I → Q => (univ.filter fun i => x i ≠ a i).card ≤ r).card ≤
      similar (Fintype.card I) (Fintype.card Q) r := by
  have h1 : (univ.filter fun x : I → Q => (univ.filter fun i => x i ≠ a i).card ≤ r) ⊆
      (range (r + 1)).biUnion fun j => (powersetCard j (univ : Finset I)).biUnion fun D =>
        Fintype.piFinset fun i => if i ∈ D then univ.erase (a i) else {a i} := fun x hx => by
    simp only [mem_biUnion, mem_range, mem_powersetCard, Fintype.mem_piFinset]
    refine ⟨_, Nat.lt_succ_of_le (mem_filter.mp hx).2, _, ⟨subset_univ _, rfl⟩, fun i => ?_⟩
    by_cases h : x i = a i <;> simp [h]
  refine (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun j _ => ?_))
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ ((Fintype.card Q - 1) ^ j)
    fun D hD => ?_).trans_eq ?_)
  · rw [Fintype.card_piFinset]
    have h2 : ∀ i, (if i ∈ D then univ.erase (a i) else {a i} : Finset Q).card =
        if i ∈ D then Fintype.card Q - 1 else 1 := fun i => by
      split_ifs <;> simp [card_erase_of_mem]
    simp only [h2, prod_ite_mem, univ_inter, prod_const, (mem_powersetCard.mp hD).2, le_refl]
  · rw [card_powersetCard, card_univ, smul_eq_mul]

/-- **A Fixed Rule Has to Keep Nearly Everything**: let a mind keep `keep x` of its past `x`, by
any rule. Later somebody has a new idea, and the mind says from memory how often the idea was
right. If it is never off by more than `ε`, whatever the past and the idea are, then it can confuse
a past only with those that are the same on all but a share `2 ε` of the days. -/
theorem fixed_rule_keeps_everything [Fintype C] [Nonempty I] (keep : (I → Q) → C)
    (answer : C → (I → Q → Bool) → ℝ) {ε : ℝ} {r : ℕ} (hr : 2 * ε * Fintype.card I < r + 1)
    (h : ∀ x idea, |answer (keep x) idea - howOften idea x| ≤ ε) :
    Fintype.card Q ^ Fintype.card I ≤
      Fintype.card C * similar (Fintype.card I) (Fintype.card Q) r := by
  classical
  have hI0 : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [← Fintype.card_fun, ← card_univ, card_eq_sum_card_fiberwise (f := keep) (t := univ)
    fun _ _ => mem_coe.mpr (mem_univ _), ← smul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun c _ => ?_
  rcases Finset.eq_empty_or_nonempty (univ.filter fun x => keep x = c) with h1 | ⟨a, ha⟩
  · rw [h1]; simp
  refine (card_le_card fun x hx => ?_).trans (card_similar a r)
  have ha := (mem_filter.mp ha).2
  have hx := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ x, ?_⟩
  have h1 := h a fun i q => decide (q = a i)
  have h2 := h x fun i q => decide (q = a i)
  rw [ha] at h1
  rw [hx] at h2
  have h3 : howOften (fun i q => decide (q = a i)) a = 1 := by simp [howOften, hI0.ne']
  have h4 : howOften (fun i q => decide (q = a i)) x =
      1 - (univ.filter fun i => x i ≠ a i).card / Fintype.card I := by
    have h5 := card_filter_add_card_filter_not (s := (univ : Finset I)) fun i => x i = a i
    rw [card_univ] at h5
    have h6 : ((univ.filter fun i => x i = a i).card : ℝ) =
        Fintype.card I - (univ.filter fun i => x i ≠ a i).card := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast h5
    simp only [howOften, decide_eq_true_eq]
    rw [h6]
    field_simp
  rw [h3] at h1
  rw [h4] at h2
  have h5 : ((univ.filter fun i => x i ≠ a i).card : ℝ) / Fintype.card I ≤ 2 * ε := by
    have h6 := (abs_le.mp h1).1
    have h7 := (abs_le.mp h2).2
    linarith
  rw [div_le_iff₀ hI0] at h5
  exact Nat.lt_succ_iff.mp (by exact_mod_cast h5.trans_lt hr)

end Rules

/-! ## §2. Keep some things for no reason -/

section Draws

variable {I : Type*} [Fintype I]

/-- One keeps `k` cases. Each of them is drawn by itself, the case `i` with the chance `p i`. This
is the chance of the draw `ω`. -/
def drawn (p : I → ℝ) {k : ℕ} (ω : Fin k → I) : ℝ := ∏ j, p (ω j)

/-- The average over the cases that one has kept. -/
noncomputable def inMemory {k : ℕ} (g : I → ℝ) (ω : Fin k → I) : ℝ := (∑ j, g (ω j)) / k

variable {p : I → ℝ}

omit [Fintype I] in
theorem drawn_nonneg (h0 : ∀ i, 0 ≤ p i) {k : ℕ} (ω : Fin k → I) : 0 ≤ drawn p ω :=
  prod_nonneg fun _ _ => h0 _

private theorem sum_draws {k : ℕ} (F : (Fin (k + 1) → I) → ℝ) :
    ∑ ω, F ω = ∑ i, ∑ ω : Fin k → I, F (Fin.cons i ω) := by
  rw [← Fintype.sum_prod_type', ← (Fin.insertNthEquiv (fun _ => I) 0).sum_comp]
  exact sum_congr rfl fun x _ => by simp

omit [Fintype I] in
private theorem drawn_cons {k : ℕ} (i : I) (ω : Fin k → I) :
    drawn p (Fin.cons i ω : Fin (k + 1) → I) = p i * drawn p ω := by
  simp [drawn, Fin.prod_univ_succ]

theorem sum_drawn (F : I → ℝ) : ∀ k : ℕ,
    ∑ ω : Fin k → I, drawn p ω * ∏ j, F (ω j) = (∑ i, p i * F i) ^ k
  | 0 => by simp [drawn]
  | k + 1 => by
    rw [sum_draws, pow_succ', sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_drawn F k, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [drawn_cons, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

theorem drawn_sum_one (h1 : ∑ i, p i = 1) (k : ℕ) : ∑ ω : Fin k → I, drawn p ω = 1 := by
  simpa [h1] using sum_drawn (p := p) (fun _ => 1) k

private theorem too_high (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) {g : I → ℝ}
    (hg0 : ∀ i, 0 ≤ g i) (hg1 : ∀ i, g i ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 0 < k) :
    ∑ ω : Fin k → I with ε ≤ inMemory g ω - ∑ i, p i * g i, drawn p ω ≤
      Real.exp (-(2 * k * ε ^ 2)) := by
  set m := ∑ i, p i * g i
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm0 : 0 ≤ m := sum_nonneg fun i _ => mul_nonneg (h0 i) (hg0 i)
  have hm1 : m ≤ 1 := by
    rw [← h1]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (h0 i) (hg1 i)
  have h2 : ∑ i, p i * Real.exp (4 * ε * (g i - m)) ≤ Real.exp ((4 * ε) ^ 2 / 8) := by
    have h3 : ∀ i, Real.exp (4 * ε * (g i - m)) ≤
        g i * Real.exp (4 * ε * (1 - m)) + (1 - g i) * Real.exp (4 * ε * (0 - m)) := fun i => by
      have h4 := convexOn_exp.2 (Set.mem_univ (4 * ε * (1 - m))) (Set.mem_univ (4 * ε * (0 - m)))
        (hg0 i) (sub_nonneg.mpr (hg1 i)) (by ring)
      simp only [smul_eq_mul] at h4
      convert h4 using 2
      ring
    calc _ ≤ ∑ i, p i * (g i * Real.exp (4 * ε * (1 - m)) +
          (1 - g i) * Real.exp (4 * ε * (0 - m))) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h3 i) (h0 i)
      _ = m * Real.exp (4 * ε * (1 - m)) + (1 - m) * Real.exp (4 * ε * (0 - m)) := by
          have h4 : ∑ i, p i * (1 - g i) = 1 - m := by
            simp only [mul_sub, mul_one, sum_sub_distrib, h1, m]
          simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, h4, m]
      _ ≤ _ := Rati.Values.RareQuestions.yes_no_mgf_le hm0 hm1 (4 * ε)
  have h3 : ∀ ω : Fin k → I, ε ≤ inMemory g ω - m →
      1 ≤ Real.exp (-(4 * ε * (k * ε))) * ∏ j, Real.exp (4 * ε * (g (ω j) - m)) := fun ω hω => by
    rw [← Real.exp_sum, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have h4 : ∑ j : Fin k, 4 * ε * (g (ω j) - m) = 4 * ε * (k * (inMemory g ω - m)) := by
      rw [← mul_sum, sum_sub_distrib, inMemory]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hω hk0.le)
      (by positivity : 0 ≤ 4 * ε)
    linarith
  calc _ ≤ ∑ ω : Fin k → I with ε ≤ inMemory g ω - m,
        drawn p ω * (Real.exp (-(4 * ε * (k * ε))) * ∏ j, Real.exp (4 * ε * (g (ω j) - m))) :=
        sum_le_sum fun ω hω => le_mul_of_one_le_right (drawn_nonneg h0 ω)
          (h3 ω (mem_filter.mp hω).2)
    _ ≤ ∑ ω : Fin k → I,
        drawn p ω * (Real.exp (-(4 * ε * (k * ε))) * ∏ j, Real.exp (4 * ε * (g (ω j) - m))) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ =>
          mul_nonneg (drawn_nonneg h0 ω) (by positivity)
    _ = Real.exp (-(4 * ε * (k * ε))) * (∑ i, p i * Real.exp (4 * ε * (g i - m))) ^ k := by
        rw [← sum_drawn, mul_sum]
        exact sum_congr rfl fun ω _ => by ring
    _ ≤ Real.exp (-(4 * ε * (k * ε))) * Real.exp ((4 * ε) ^ 2 / 8) ^ k := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ h2 k) (Real.exp_pos _).le
        exact sum_nonneg fun i _ => mul_nonneg (h0 i) (Real.exp_pos _).le
    _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring

/-- **A Few Cases Kept by Chance Are Enough**: let `g i` say how well a later idea does in the case
`i`, between `0` and `1`. Then the average over `k` cases that one has drawn and kept whole is off
by `ε` or more with a chance of at most `2 exp (- 2 k ε ^ 2)`. The number of cases that one needs
does not depend on how long the past was, nor on the idea. -/
theorem few_cases_are_enough (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) {g : I → ℝ}
    (hg0 : ∀ i, 0 ≤ g i) (hg1 : ∀ i, g i ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 0 < k) :
    ∑ ω : Fin k → I with ε ≤ |inMemory g ω - ∑ i, p i * g i|, drawn p ω ≤
      2 * Real.exp (-(2 * k * ε ^ 2)) := by
  classical
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h2 := too_high h0 h1 hg0 hg1 hε hk
  have h3 := too_high h0 h1 (g := fun i => 1 - g i) (fun i => sub_nonneg.mpr (hg1 i))
    (fun i => sub_le_self _ (hg0 i)) hε hk
  have h4 : ∀ ω : Fin k → I, inMemory (fun i => 1 - g i) ω - ∑ i, p i * (1 - g i) =
      -(inMemory g ω - ∑ i, p i * g i) := fun ω => by
    simp only [inMemory, mul_sub, mul_one, sum_sub_distrib, h1, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  simp only [h4] at h3
  have h5 : (univ.filter fun ω : Fin k → I => ε ≤ |inMemory g ω - ∑ i, p i * g i|) ⊆
      (univ.filter fun ω => ε ≤ inMemory g ω - ∑ i, p i * g i) ∪
        univ.filter fun ω => ε ≤ -(inMemory g ω - ∑ i, p i * g i) := fun ω hω => by
    simpa [le_abs] using hω
  refine (sum_le_sum_of_subset_of_nonneg h5 fun ω _ _ => drawn_nonneg h0 ω).trans ?_
  have h6 := sum_union_inter (s₁ := univ.filter fun ω : Fin k → I =>
    ε ≤ inMemory g ω - ∑ i, p i * g i) (s₂ := univ.filter fun ω : Fin k → I =>
      ε ≤ -(inMemory g ω - ∑ i, p i * g i)) (f := drawn p)
  have h7 : 0 ≤ ∑ ω ∈ (univ.filter fun ω : Fin k → I => ε ≤ inMemory g ω - ∑ i, p i * g i) ∩
      univ.filter fun ω : Fin k → I => ε ≤ -(inMemory g ω - ∑ i, p i * g i), drawn p ω :=
    sum_nonneg fun ω _ => drawn_nonneg h0 ω
  linarith

/-- **Chance Only Helps Against Ignorance**: if one knew how likely each past and each later idea
`w` is, then some fixed choice of what to keep would be as good on average as drawing it. -/
theorem chance_is_for_ignorance {W Ω : Type*} [Fintype W] [Fintype Ω] {q : Ω → ℝ}
    (h0 : ∀ ω, 0 ≤ q ω) (h1 : ∑ ω, q ω = 1) (belief : W → ℝ) (loss : Ω → W → ℝ) :
    ∃ ω, ∑ w, belief w * loss ω w ≤ ∑ ω, q ω * ∑ w, belief w * loss ω w := by
  by_contra! h
  have h2 : Nonempty Ω := by
    by_contra h2
    rw [not_nonempty_iff] at h2
    simp at h1
  obtain ⟨ω₀, h3⟩ : ∃ ω, 0 < q ω := by
    by_contra! h3
    have h4 := sum_nonpos fun ω (_ : ω ∈ univ) => h3 ω
    linarith
  have h4 : ∑ ω, q ω * ∑ ω, q ω * ∑ w, belief w * loss ω w <
      ∑ ω, q ω * ∑ w, belief w * loss ω w :=
    sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω).le (h0 ω))
      ⟨ω₀, mem_univ _, mul_lt_mul_of_pos_left (h ω₀) h3⟩
  rw [← sum_mul, h1, one_mul] at h4
  exact lt_irrefl _ h4

omit [Fintype I] in
private theorem sum_union_le {M : Type*} [DecidableEq I] (S : Finset M) (t : M → Finset I)
    {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) : ∑ i ∈ S.biUnion t, f i ≤ ∑ m ∈ S, ∑ i ∈ t m, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert m S hm ih =>
    rw [biUnion_insert, sum_insert hm]
    have h1 := sum_union_inter (s₁ := t m) (s₂ := S.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ i ∈ t m ∩ S.biUnion t, f i := sum_nonneg fun i _ => hf i
    linarith

/-- **What You Meant**: you remember some cases, and there is a list of things that you may have
meant by a word. In the case `i` the meaning `m` is `off m i` if it does not fit what you said
then. If you have drawn the `k` cases by chance, then it is unlikely that any meaning on the list
fits all that you remember, and is off in more than `ε` of what you have lived through. -/
theorem what_you_meant {M : Type*} [Fintype M] (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (off : M → I → Prop) [∀ m, DecidablePred (off m)] {ε : ℝ} (hε : ε ≤ 1) (k : ℕ)
    [DecidablePred fun ω : Fin k → I => ∃ m, ε < ∑ i with off m i, p i ∧ ∀ j, ¬off m (ω j)] :
    ∑ ω : Fin k → I with ∃ m, ε < ∑ i with off m i, p i ∧ ∀ j, ¬off m (ω j), drawn p ω ≤
      Fintype.card M * (1 - ε) ^ k := by
  classical
  have h2 : ∀ m, ε < ∑ i with off m i, p i →
      ∑ ω : Fin k → I with ∀ j, ¬off m (ω j), drawn p ω ≤ (1 - ε) ^ k := fun m hm => by
    have h3 := sum_drawn (p := p) (fun i => if off m i then 0 else 1) k
    have h4 : ∀ ω : Fin k → I, (∏ j, if off m (ω j) then (0 : ℝ) else 1) =
        if ∀ j, ¬off m (ω j) then 1 else 0 := fun ω => by
      split_ifs with h5
      · exact prod_eq_one fun j _ => by simp [h5 j]
      · push Not at h5
        obtain ⟨j, hj⟩ := h5
        exact prod_eq_zero (mem_univ j) (by simp [hj])
    simp only [h4, mul_ite, mul_one, mul_zero, ← sum_filter] at h3
    rw [h3]
    have h5 : ∑ i, (if off m i then 0 else p i) = 1 - ∑ i with off m i, p i := by
      rw [eq_sub_iff_add_eq, sum_filter, ← sum_add_distrib, ← h1]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [h5]
    refine pow_le_pow_left₀ ?_ (by linarith) k
    rw [← h5]
    exact sum_nonneg fun i _ => by split_ifs <;> simp [h0]
  have h3 : (univ.filter fun ω : Fin k → I =>
      ∃ m, ε < ∑ i with off m i, p i ∧ ∀ j, ¬off m (ω j)) ⊆
        (univ.filter fun m => ε < ∑ i with off m i, p i).biUnion fun m =>
          univ.filter fun ω => ∀ j, ¬off m (ω j) := fun ω hω => by
    obtain ⟨m, hm, h4⟩ := (mem_filter.mp hω).2
    exact mem_biUnion.mpr ⟨m, by simpa using hm, by simpa using h4⟩
  refine (sum_le_sum_of_subset_of_nonneg h3 fun ω _ _ => drawn_nonneg h0 ω).trans ?_
  refine (sum_union_le _ _ fun ω => drawn_nonneg h0 ω).trans ?_
  refine (sum_le_card_nsmul _ _ _ fun m hm => h2 m (mem_filter.mp hm).2).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) k)
  exact_mod_cast card_filter_le _ _

/-- **Ideas From a List**: this also holds for all ideas on a list at once. So one may take an idea
from what one remembers and test it on the same memory, if it comes from a list of `M` ideas that
was made before. -/
theorem ideas_from_a_list {M : Type*} [Fintype M] (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    {g : M → I → ℝ} (hg0 : ∀ m i, 0 ≤ g m i) (hg1 : ∀ m i, g m i ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    (hk : 0 < k) [DecidablePred fun ω : Fin k → I =>
      ∃ m, ε ≤ |inMemory (g m) ω - ∑ i, p i * g m i|] :
    ∑ ω : Fin k → I with ∃ m, ε ≤ |inMemory (g m) ω - ∑ i, p i * g m i|, drawn p ω ≤
      Fintype.card M * (2 * Real.exp (-(2 * k * ε ^ 2))) := by
  classical
  have h2 : (univ.filter fun ω : Fin k → I => ∃ m, ε ≤ |inMemory (g m) ω - ∑ i, p i * g m i|) ⊆
      (univ : Finset M).biUnion fun m =>
        univ.filter fun ω => ε ≤ |inMemory (g m) ω - ∑ i, p i * g m i| := fun ω hω => by
    simpa using hω
  refine (sum_le_sum_of_subset_of_nonneg h2 fun ω _ _ => drawn_nonneg h0 ω).trans ?_
  refine (sum_union_le _ _ fun ω => drawn_nonneg h0 ω).trans ?_
  refine (sum_le_card_nsmul _ _ _ fun m _ =>
    few_cases_are_enough h0 h1 (hg0 m) (hg1 m) hε hk).trans_eq ?_
  rw [nsmul_eq_mul, card_univ]

/-- **Made to Fit**: whoever sees what you remember can make up an idea that fits all of it, and is
right about nothing else. So the idea has to be there before the draw, or on a short list. -/
theorem made_to_fit [DecidableEq I] {k : ℕ} (hk : 0 < k) (ω : Fin k → I) :
    ∃ g : I → ℝ, (∀ i, g i = 0 ∨ g i = 1) ∧ inMemory g ω = 1 ∧
      ∑ i, p i * g i = ∑ i ∈ univ.image ω, p i := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨fun i => if i ∈ univ.image ω then 1 else 0, fun i => ?_, ?_, ?_⟩
  · by_cases h : i ∈ univ.image ω <;> simp [h]
  · have h1 : ∀ j, ω j ∈ univ.image ω := fun j => mem_image_of_mem ω (mem_univ j)
    simp only [inMemory, h1, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    exact div_self hk0
  · simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_mem, univ_inter]

/-! ## §3. When something else begins to matter -/

private theorem spread (h1 : ∑ i, p i = 1) {z : I → ℝ} (hz : ∑ i, p i * z i = 0) : ∀ k : ℕ,
    ∑ ω : Fin k → I, drawn p ω * ∑ j, z (ω j) = 0 ∧
      ∑ ω : Fin k → I, drawn p ω * (∑ j, z (ω j)) ^ 2 = k * ∑ i, p i * z i ^ 2
  | 0 => by simp
  | k + 1 => by
    obtain ⟨h2, h3⟩ := spread h1 hz k
    have h4 := drawn_sum_one h1 k
    constructor
    · rw [sum_draws]
      have h5 : ∀ i, ∑ ω : Fin k → I, drawn p (Fin.cons i ω : Fin (k + 1) → I) *
          ∑ j, z ((Fin.cons i ω : Fin (k + 1) → I) j) = p i * z i := fun i => by
        calc _ = p i * z i * ∑ ω : Fin k → I, drawn p ω +
              p i * ∑ ω : Fin k → I, drawn p ω * ∑ j, z (ω j) := by
              rw [mul_sum, mul_sum, ← sum_add_distrib]
              refine sum_congr rfl fun ω _ => ?_
              rw [drawn_cons, Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              ring
          _ = _ := by rw [h4, h2]; ring
      simp only [h5, hz]
    · rw [sum_draws]
      have h5 : ∀ i, ∑ ω : Fin k → I, drawn p (Fin.cons i ω : Fin (k + 1) → I) *
          (∑ j, z ((Fin.cons i ω : Fin (k + 1) → I) j)) ^ 2 =
            p i * z i ^ 2 + p i * (k * ∑ i, p i * z i ^ 2) := fun i => by
        calc _ = p i * z i ^ 2 * ∑ ω : Fin k → I, drawn p ω +
              2 * (p i * z i) * ∑ ω : Fin k → I, drawn p ω * ∑ j, z (ω j) +
                p i * ∑ ω : Fin k → I, drawn p ω * (∑ j, z (ω j)) ^ 2 := by
              rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
              refine sum_congr rfl fun ω _ => ?_
              rw [drawn_cons, Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              ring
          _ = _ := by rw [h4, h2, h3]; ring
      simp only [h5, sum_add_distrib, ← sum_mul, h1]
      push_cast
      ring

/-- **A Change of Values Costs Its Size**: you have kept each case with a chance `p i` that fits
what mattered to you then. Now a case counts `w i`, at most `l` times as much as `p i`. Then about
`l / ε ^ 2` cases are enough to say how well an idea does by your new lights. -/
theorem change_of_values (h0 : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) {w g : I → ℝ} {l ε : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hl : ∀ i, w i ≤ l * p i) (hg0 : ∀ i, 0 ≤ g i)
    (hg1 : ∀ i, g i ≤ 1) (hε : 0 < ε) {k : ℕ} (hk : 0 < k) :
    ∑ ω : Fin k → I with ε ≤ |inMemory (fun i => w i / p i * g i) ω - ∑ i, w i * g i|,
      drawn p ω ≤ l / (k * ε ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set m := ∑ i, w i * g i
  let z : I → ℝ := fun i => w i / p i * g i - m
  have h2 : ∀ i, p i * (w i / p i * g i) = w i * g i := fun i => by
    have := (h0 i).ne'
    field_simp
  have hz : ∑ i, p i * z i = 0 := by
    simp only [z, mul_sub, sum_sub_distrib, h2, ← sum_mul, h1, one_mul, m, sub_self]
  have hz2 : ∑ i, p i * z i ^ 2 ≤ l := by
    have h3 : ∑ i, p i * z i ^ 2 = ∑ i, p i * (w i / p i * g i) ^ 2 - m ^ 2 := by
      have h4 : ∀ i, p i * z i ^ 2 = p i * (w i / p i * g i) ^ 2 - 2 * m * (w i * g i) +
          m ^ 2 * p i := fun i => by
        rw [← h2 i]
        simp only [z]
        ring
      simp only [h4, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1]
      change _ - 2 * m * m + _ = _
      ring
    have h4 : ∑ i, p i * (w i / p i * g i) ^ 2 ≤ ∑ i, l * w i := sum_le_sum fun i _ => by
      have h5 : p i * (w i / p i * g i) ^ 2 = w i / p i * (w i * g i ^ 2) := by
        have := (h0 i).ne'
        field_simp
      have h6 : w i / p i ≤ l := (div_le_iff₀ (h0 i)).mpr (hl i)
      have h7 : w i * g i ^ 2 ≤ w i := mul_le_of_le_one_right (hw i)
        (pow_le_one₀ (hg0 i) (hg1 i))
      rw [h5]
      exact mul_le_mul h6 h7 (mul_nonneg (hw i) (sq_nonneg _))
        ((div_nonneg (hw i) (h0 i).le).trans h6)
    rw [← mul_sum, hw1, mul_one] at h4
    linarith [sq_nonneg m]
  have h3 := (spread h1 hz k).2
  have h4 : ∀ ω : Fin k → I, ε ≤ |inMemory (fun i => w i / p i * g i) ω - m| →
      (k * ε) ^ 2 ≤ (∑ j, z (ω j)) ^ 2 := fun ω hω => by
    have h5 : ∑ j, z (ω j) = k * (inMemory (fun i => w i / p i * g i) ω - m) := by
      simp only [z, sum_sub_distrib, inMemory, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [h5, mul_pow, mul_pow, ← sq_abs (_ - m)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hω 2) (sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  have h5 : (∑ ω : Fin k → I with ε ≤ |inMemory (fun i => w i / p i * g i) ω - m|, drawn p ω) *
      (k * ε) ^ 2 ≤ k * l := by
    rw [sum_mul]
    calc _ ≤ ∑ ω : Fin k → I with ε ≤ |inMemory (fun i => w i / p i * g i) ω - m|,
          drawn p ω * (∑ j, z (ω j)) ^ 2 := sum_le_sum fun ω hω =>
            mul_le_mul_of_nonneg_left (h4 ω (mem_filter.mp hω).2)
              (drawn_nonneg (fun i => (h0 i).le) ω)
      _ ≤ ∑ ω : Fin k → I, drawn p ω * (∑ j, z (ω j)) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ =>
            mul_nonneg (drawn_nonneg (fun i => (h0 i).le) ω) (sq_nonneg _)
      _ ≤ _ := by rw [h3]; exact mul_le_mul_of_nonneg_left hz2 hk0.le
  refine le_of_mul_le_mul_left ?_ hk0
  linarith

/-- **What Did Not Matter Is Gone**: if the cases in `S` had a share `s` of what mattered to you,
then with a chance of at least `1 - k s` you remember none of them. So if they are all that matters
now, about `1 / s` cases are also necessary. -/
theorem what_did_not_matter (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (S : Finset I)
    [DecidableEq I] (k : ℕ) :
    1 - k * ∑ i ∈ S, p i ≤ ∑ ω : Fin k → I with ∀ j, ω j ∉ S, drawn p ω := by
  have h3 := sum_drawn (p := p) (fun i => if i ∈ S then 0 else 1) k
  have h4 : ∀ ω : Fin k → I, (∏ j, if ω j ∈ S then (0 : ℝ) else 1) =
      if ∀ j, ω j ∉ S then 1 else 0 := fun ω => by
    split_ifs with h5
    · exact prod_eq_one fun j _ => by simp [h5 j]
    · push Not at h5
      obtain ⟨j, hj⟩ := h5
      exact prod_eq_zero (mem_univ j) (by simp [hj])
  simp only [h4, mul_ite, mul_one, mul_zero, ← sum_filter] at h3
  have h5 : ∑ i, (if i ∈ S then 0 else p i) = 1 - ∑ i ∈ S, p i := by
    have h6 : ∑ i ∈ S, p i = ∑ i, if i ∈ S then p i else 0 := by simp
    rw [eq_sub_iff_add_eq, h6, ← sum_add_distrib, ← h1]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  have h6 : ∑ i ∈ S, p i ≤ 1 := by
    rw [← h1]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => h0 i
  rw [h3, h5]
  have h7 := one_add_mul_le_pow (a := -∑ i ∈ S, p i) (by linarith) k
  rw [← sub_eq_add_neg] at h7
  linarith

omit [Fintype I] in
/-- **Keeping for Two Reasons**: if one keeps half of the cases for what matters to them, and half
for no reason, then each of the two reasons is served as if one had half as many cases. -/
theorem two_reasons {a b w : I → ℝ} {l : ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hl : 0 ≤ l)
    (h : (∀ i, w i ≤ l * a i) ∨ ∀ i, w i ≤ l * b i) (i : I) :
    w i ≤ 2 * l * ((a i + b i) / 2) := by
  have h1 := mul_nonneg hl (ha i)
  have h2 := mul_nonneg hl (hb i)
  rcases h with h | h <;> linarith [h i]

end Draws

/-! ## §4. Anomalies find ideas and cannot test them -/

section Anomalies

variable {X Y S : Type*} [DecidableEq Y]

/-- The cases in which the old idea was wrong. -/
def anomalies (old : X → Y) (past : List (X × Y)) : List (X × Y) :=
  past.filter fun e => decide (e.2 ≠ old e.1)

/-- **Anomalies Cannot Test an Idea**: let a new idea explain all anomalies `A` of the old one, and
let the two differ in the situation `v` but not in `u`, which look the same to the old one. Then
there are two pasts of the same length with the same anomalies. Also the old idea's own summary
`see` of them is the same. In one of them the new idea is always right, and in the other one it is
wrong in all `n` cases that were no anomalies. -/
theorem anomalies_cannot_test {old new : X → Y} {see : X → S} {A : List (X × Y)}
    (hA : ∀ e ∈ A, e.2 ≠ old e.1) (hn : ∀ e ∈ A, e.2 = new e.1) {u v : X} (hu : new u = old u)
    (hv : new v ≠ old v) (huv : see u = see v) (n : ℕ) :
    ∃ past past' : List (X × Y), past.length = past'.length ∧
      anomalies old past = A ∧ anomalies old past' = A ∧
      past.map (fun e => see e.1) = past'.map (fun e => see e.1) ∧
      (anomalies new past).length = 0 ∧ (anomalies new past').length = n := by
  have h1 : anomalies old A = A := List.filter_eq_self.mpr fun e he => by simpa using hA e he
  have h2 : anomalies new A = [] := List.filter_eq_nil_iff.mpr fun e he => by simpa using hn e he
  have h3 : ∀ (f : X → Y) (a b : List (X × Y)), anomalies f (a ++ b) =
      anomalies f a ++ anomalies f b := fun f a b => List.filter_append ..
  refine ⟨A ++ List.replicate n (u, old u), A ++ List.replicate n (v, old v), by simp, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [h3, h1]; simp [anomalies]
  · rw [h3, h1]; simp [anomalies]
  · simp [huv]
  · rw [h3, h2]; simp [anomalies, hu]
  · rw [h3, h2]; simp [anomalies, hv.symm]

end Anomalies

/-! ## §5. A memory that does not know how long it will live -/

section OneSlot

/-- A memory with a single slot. When the case `t` comes, which matters `w t`, it replaces the old
one with the chance `w t / (w 0 + … + w t)`. This is the chance that the slot holds the case `i`
afterwards. -/
noncomputable def slot (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 1 else 0
  | t + 1, i => if i = t + 1 then w (t + 1) / ∑ j ∈ range (t + 2), w j
      else slot w t i * (1 - w (t + 1) / ∑ j ∈ range (t + 2), w j)

/-- **One Can Draw Without Knowing the Future**: at each time the slot holds each case so far with a
chance in proportion to how much it matters. With equal weights it is a case drawn for no reason. So
`k` slots give `k` draws, and one needs to know neither how long one will live nor which ideas will
come. -/
theorem slot_eq {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) : ∀ t i, i ≤ t →
    slot w t i = w i / ∑ j ∈ range (t + 1), w j
  | 0, i, hi => by
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    simp [slot, (hw 0).ne']
  | t + 1, i, hi => by
    rw [slot]
    split_ifs with h
    · rw [h]
    · have h1 : 0 < ∑ j ∈ range (t + 1), w j := sum_pos (fun j _ => hw j) (by simp)
      have h2 : 0 < ∑ j ∈ range (t + 2), w j := sum_pos (fun j _ => hw j) (by simp)
      have h3 := sum_range_succ w (t + 1)
      rw [slot_eq hw t i (by lia)]
      have h4 : 1 - w (t + 1) / ∑ j ∈ range (t + 2), w j =
          (∑ j ∈ range (t + 1), w j) / ∑ j ∈ range (t + 2), w j := by
        rw [eq_div_iff h2.ne', sub_mul, one_mul, div_mul_cancel₀ _ h2.ne']
        linarith
      rw [h4, div_mul_div_cancel₀ h1.ne']

end OneSlot

end Rati.Market
