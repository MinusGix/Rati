/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.ConditionCore
import Rati.Market.FindingConditions
import Rati.Market.Monitor

/-!
# Which Condition Is Missing: the Proof

`ConditionCore.lean` is a program. It gets a list of questions with their answers before each round,
takes some of the questions, and says whether they tell when to believe which idea. Here is the
proof that it is seldom wrong, for the program itself with all its rounding.

* **`matters_le`**: let any explanation be right that does not use the answers. Then the program
  ever says that some questions matter with a chance of at most `2 ^ (-bits)`. One may choose the
  questions in any way, also after looking at everything, and stop when one likes. Some questions
  may be given, such as whether a new job begins. Then the others have to matter beyond them.
* **`left_out_le`**: let the answers to some questions be all there is to know. Then the program
  ever says that something else is missing with the same small chance.
* **`refutesFixed_le`**: let all ideas be right at once, each with its fixed share, whatever the
  shares are. Then the program ever says that it helps to switch with the same small chance. In
  `Monitor.lean` the theorem `explains_le` says this for equal shares only.
* **`sum_cost_le`**: the price `2 ^ (-cost)` of a choice, added up over all choices, is at most `1`.
* **`any_weights_hold`**: a program may find its weights in any way, as long as it does so before
  each round. So nothing has to be shown about how it learns.
* **`le_ceiling`**: one integer score bounds all fixed shares at once, for any table that it is
  given.

The ideas speak of a part `see o` of what happens, and all else may react to it in any way. So the
answers may depend on earlier outcomes, and `RightAbout` asks only that the explanation is right
about what it speaks of.

## What is not covered

The program cannot check whether an answer was known before the round. An answer that leaks the
outcome looks like an excellent condition. An unseen condition without questions is covered as the
learners and the guides expect it, for twelve rates and five first guesses, and not for any course
that it may take. If rounds belong together and nobody says so, then no explanation on the list is
right, and luck that lasts for a whole block may look certain. "It matters" says that these questions
predict, and not that they are the cause.
How `tools/MonitorSearch.lean` finds them is not proved to be good, and how often it finds something
that is there has only been measured.
-/

namespace Rati.Market.Monitor

open scoped BigOperators

/-! ## §1. What it costs to choose -/

section Cost

variable {q : ℕ}

/-- **All Choices Together Are One Bet**: the shares `2 ^ (-cost)` of any conditions add up to at
most `1`. -/
theorem sum_cost_le (F : Finset (Condition q)) : ∑ c ∈ F, (1 / 2 : ℝ) ^ Condition.cost c ≤ 1 := by
  have key : ∀ (L : ℕ) (F : Finset (Condition q)), (∀ c ∈ F, c.length ≤ L) →
      ∑ c ∈ F, (1 / 2 : ℝ) ^ Condition.cost c ≤ 1 := by
    intro L
    induction L with
    | zero =>
      intro F hF
      have h1 : F ⊆ {[]} := fun c hc =>
        Finset.mem_singleton.mpr (List.length_eq_zero_iff.mp (Nat.le_zero.mp (hF c hc)))
      refine (Finset.sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => by positivity).trans ?_
      norm_num [Condition.cost]
    | succ L ih =>
      intro F hF
      rw [← Finset.sum_fiberwise F List.head?, Fintype.sum_option]
      have h1 : ∑ c ∈ F with List.head? c = none, (1 / 2 : ℝ) ^ Condition.cost c ≤ 1 / 2 := by
        have h2 : (F.filter fun c => List.head? c = none) ⊆ {[]} := fun c hc =>
          Finset.mem_singleton.mpr (List.head?_eq_none_iff.mp (Finset.mem_filter.mp hc).2)
        refine (Finset.sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ => by positivity).trans ?_
        norm_num [Condition.cost]
      have h2 : ∀ j : Fin q, ∑ c ∈ F with List.head? c = some j, (1 / 2 : ℝ) ^ Condition.cost c ≤
          (1 / 2) ^ (width q + 1) := fun j => by
        have hcons : ∀ c ∈ F.filter fun c => List.head? c = some j, c = j :: List.tail c :=
          fun c hc => (List.cons_head?_tail (Finset.mem_filter.mp hc).2).symm
        have hinj : Set.InjOn List.tail
            (F.filter fun c => List.head? c = some j : Set (Condition q)) := by
          intro c hc d hd h
          rw [hcons c (Finset.mem_coe.mp hc), hcons d (Finset.mem_coe.mp hd), h]
        have h3 : ∀ c ∈ F.filter fun c => List.head? c = some j, (1 / 2 : ℝ) ^ Condition.cost c =
            (1 / 2) ^ (width q + 1) * (1 / 2) ^ Condition.cost (List.tail c) := fun c hc => by
          rw [hcons c hc, ← pow_add, Condition.cost, Condition.cost, List.length_cons,
            List.tail_cons]
          congr 1
          ring
        rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, ← Finset.sum_image
          (f := fun c => (1 / 2 : ℝ) ^ Condition.cost c) hinj]
        refine mul_le_of_le_one_right (by positivity) (ih _ fun c hc => ?_)
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
        have h4 := hF d (Finset.mem_filter.mp hd).1
        rw [List.length_tail]
        omega
      have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h2 j
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      have h4 : (q : ℝ) * (1 / 2) ^ (width q + 1) ≤ 1 / 2 := by
        have h5 : (q : ℝ) ≤ 2 ^ width q := by exact_mod_cast le_two_pow_width q
        rw [pow_succ, ← mul_assoc]
        refine mul_le_of_le_one_left (by norm_num) ?_
        rw [one_div_pow, mul_one_div]
        exact (div_le_one (by positivity)).mpr h5
      linarith
  exact key (F.sup List.length) F fun c hc => Finset.le_sup (f := List.length) hc

end Cost

/-! ## §2. What the program computes -/

section Program

variable {O : Type*} {n q : ℕ}

/-- The shares that a program gives to the ideas, if `W` are its weights. -/
noncomputable def sharesBy (W : (t : ℕ) → (Fin t → O) → Vector ℕ n) : Shares O (Fin n) :=
  fun t h i => ((W t h)[i] : ℝ) / total (W t h)

theorem sharesBy_proper [NeZero n] {W : (t : ℕ) → (Fin t → O) → Vector ℕ n}
    (hW : ∀ t h (i : Fin n), 0 < (W t h)[i]) : ProperShares (sharesBy W) where
  pos t h i := div_pos (Nat.cast_pos.mpr (hW t h i)) (Nat.cast_pos.mpr (total_pos (hW t h)))
  sum_one t h := by
    simp only [sharesBy]
    rw [← Finset.sum_div, ← cast_total]
    exact div_self (Nat.cast_pos.mpr (total_pos (hW t h))).ne'

/-- **Any Weights Will Do**: a program may pick its weights in any way before each round. If it
multiplies its score as here, the score encloses what its quotes say about everything so far. -/
theorem any_weights_hold [NeZero n] {R : Reports O n} (hd : ∀ t h o, 0 < (R t h o).den)
    {W : (t : ℕ) → (Fin t → O) → Vector ℕ n} (hW : ∀ t h (i : Fin n), 0 < (W t h)[i])
    {S : (t : ℕ) → (Fin t → O) → Score} (h0 : ∀ h, S 0 h = Score.one)
    (hS : ∀ t h o, S (t + 1) (Fin.snoc h o) = (S t h).mul
      (total (Vector.ofFn fun i : Fin n => (W t h)[i] * (R t h o).chance[i]))
      (total (W t h) * (R t h o).den)) (t : ℕ) (h : Fin t → O) :
    (S t h).Holds (probability (weighed R.idea (sharesBy W)) t h) := by
  induction t with
  | zero => rw [h0]; exact Score.one_holds
  | succ t ih =>
    obtain ⟨h, o, rfl⟩ : ∃ (g : Fin t → O) (o : O), h = Fin.snoc g o :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    have h1 : weighed R.idea (sharesBy W) t h o =
        (total (Vector.ofFn fun i : Fin n => (W t h)[i] * (R t h o).chance[i]) : ℝ) /
          ((total (W t h) * (R t h o).den : ℕ) : ℝ) := by
      rw [weighed, cast_total, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [sharesBy, Reports.idea, Fin.getElem_fin, Vector.getElem_ofFn]
      push_cast
      rw [div_mul_div_comm]
    rw [hS, probability_snoc, h1]
    exact (ih h).mul _ (Nat.mul_pos (total_pos (hW t h)) (hd t h o))

/-- The answers that are known before each round. They may depend on everything so far. -/
abbrev Answers (O : Type*) (q : ℕ) := (t : ℕ) → (Fin t → O) → Vector ℕ q

/-- The guide with the questions `c` after a run of outcomes. -/
def guideAfter (rate : ℕ) (c : Condition q) (A : Answers O q) (R : Reports O n) :
    (t : ℕ) → (Fin t → O) → Guide n
  | 0, _ => Guide.start n rate
  | t + 1, h => (guideAfter rate c A R t (Fin.init h)).step (c.look (A t (Fin.init h)))
      (R t (Fin.init h) (h (Fin.last t)))

/-- This is the loop that reads one row after the other. -/
theorem guideAfter_eq_foldl (rate : ℕ) (c : Condition q) (A : Answers O q) (R : Reports O n) (t : ℕ)
    (h : Fin t → O) : guideAfter rate c A R t h = (List.ofFn fun i : Fin t =>
      (c.look (A i (upTo i.is_lt.le h)), R i (upTo i.is_lt.le h) (h i))).foldl
        (fun g x => g.step x.1 x.2) (Guide.start n rate) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [guideAfter, ih, List.ofFn_succ', List.concat_eq_append, List.foldl_append]
    rfl

/-- The weights of the guide before each round. -/
def guideWeights (rate : ℕ) (c : Condition q) (A : Answers O q) (R : Reports O n) (t : ℕ)
    (h : Fin t → O) : Vector ℕ n := (guideAfter rate c A R t h).weights (c.look (A t h))

theorem guideWeights_pos [NeZero n] (rate : ℕ) (c : Condition q) (A : Answers O q) (R : Reports O n)
    (t : ℕ) (h : Fin t → O) (i : Fin n) : 0 < (guideWeights rate c A R t h)[i] := by
  have key : ∀ t (h : Fin t → O), (∀ i : Fin n, 0 < (guideAfter rate c A R t h).belief[i]) ∧
      ∀ (x : List ℕ) (i : Fin n), 0 < ((guideAfter rate c A R t h).habit x).go[i] := by
    intro t
    induction t with
    | zero =>
      intro h
      refine ⟨fun i => ?_, fun x i => ?_⟩
      · simp [guideAfter, Guide.start]
      · simp [guideAfter, Guide.start, Guide.habit, Habit.start]
    | succ t ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih (Fin.init h)
      refine ⟨fun i => ?_, fun x i => ?_⟩
      · simp [guideAfter, Guide.step]
      · rw [guideAfter, Guide.habit, Guide.step]
        simp only [Std.HashMap.getD_insert]
        split_ifs
        · have h3 := h2 (c.look (A t (Fin.init h))) i
          simp only [Habit.grow, Fin.getElem_fin, Vector.getElem_ofFn] at h3 ⊢
          exact Nat.add_pos_left h3 _
        · exact h2 x i
  obtain ⟨h1, h2⟩ := key t h
  simp only [guideWeights, Guide.weights, Fin.getElem_fin, Vector.getElem_ofFn]
  exact Nat.add_pos_right _ (Nat.mul_pos (h2 _ i) (total_pos h1))

/-- What the guide quotes. -/
noncomputable def Reports.guide (R : Reports O n) (rate : ℕ) (c : Condition q) (A : Answers O q) :
    Chances O := weighed R.idea (sharesBy (guideWeights rate c A R))

theorem guide_holds [NeZero n] {R : Reports O n} (hd : ∀ t h o, 0 < (R t h o).den) (rate : ℕ)
    (c : Condition q) (A : Answers O q) (t : ℕ) (h : Fin t → O) :
    (guideAfter rate c A R t h).score.Holds (probability (R.guide rate c A) t h) := by
  refine any_weights_hold hd (guideWeights_pos rate c A R)
    (S := fun t h => (guideAfter rate c A R t h).score) (fun h => rfl) (fun t h o => ?_) t h
  rw [guideAfter]
  simp only [Fin.init_snoc, Fin.snoc_last]
  rfl

end Program

/-! ## §3. All fixed shares at once -/

section Ceiling

variable {n T : ℕ}

theorem le_foldl_max (l : List ℕ) (a : ℕ) :
    a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact ⟨le_rfl, fun x hx => absurd hx List.not_mem_nil⟩
  | cons y l ih =>
    obtain ⟨h1, h2⟩ := ih (max a y)
    refine ⟨(le_max_left a y).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right a x).trans h1
    · exact h2 x hx

theorem Tally.most_pos (x : Tally n) : 0 < x.most := (le_foldl_max _ 1).1

theorem Tally.sums_le_most (x : Tally n) (i : Fin n) : x.sums[i] ≤ x.most :=
  (le_foldl_max _ 1).2 _ (by simp)

/-- The chance that the table gives. -/
noncomputable def given (table : List ℕ → Vector ℕ n) (x : Entry n) : ℝ :=
  (gotBy (sharesIn table x.1) x.2 : ℝ) / (total (sharesIn table x.1) * x.2.den : ℕ)

/-- The counts are right, up to rounding upwards. -/
theorem tallies_hold (table : List ℕ → Vector ℕ n) (e : Fin T → Entry n) (k : List ℕ) :
    ((tallies table (List.ofFn e)).getD k Tally.none).rounds =
        (Finset.univ.filter fun t => (e t).1 = k).card ∧
      ∀ i : Fin n, ∑ t with (e t).1 = k, ((e t).2.chance[i] : ℝ) / (e t).2.den / given table (e t) ≤
        (((tallies table (List.ofFn e)).getD k Tally.none).sums[i] : ℝ) / 2 ^ 40 := by
  induction T with
  | zero => simp [tallies, Tally.none]
  | succ T ih =>
    obtain ⟨h1, h2⟩ := ih fun t => e t.castSucc
    have h3 : tallies table (List.ofFn e) =
        (tallies table (List.ofFn fun t : Fin T => e t.castSucc)).insert (e (Fin.last T)).1
          (((tallies table (List.ofFn fun t : Fin T => e t.castSucc)).getD (e (Fin.last T)).1
            Tally.none).add (sharesIn table (e (Fin.last T)).1) (e (Fin.last T)).2) := by
      rw [List.ofFn_succ', List.concat_eq_append, tallies, List.foldl_append]
      rfl
    rw [h3, Std.HashMap.getD_insert, Finset.card_filter, Fin.sum_univ_castSucc,
      ← Finset.card_filter]
    by_cases hk : (e (Fin.last T)).1 = k
    · subst hk
      simp only [beq_self_eq_true, ite_true, Tally.add, h1, Finset.sum_filter,
        Fin.sum_univ_castSucc]
      refine ⟨trivial, fun i => ?_⟩
      have h4 := h2 i
      rw [Finset.sum_filter] at h4
      simp only [Fin.getElem_fin, Vector.getElem_ofFn] at h4 ⊢
      push_cast
      rw [add_div]
      refine add_le_add h4 ?_
      rw [le_div_iff₀ (by positivity), given]
      set a := (e (Fin.last T)).2.chance[i.val]
      set b := total (sharesIn table (e (Fin.last T)).1)
      set g := gotBy (sharesIn table (e (Fin.last T)).1) (e (Fin.last T)).2
      set d := (e (Fin.last T)).2.den
      rcases Nat.eq_zero_or_pos g with h5 | h5
      · rw [h5]
        simp only [Nat.cast_zero, zero_div, div_zero, zero_mul, Nat.div_zero]
        norm_num
      rcases Nat.eq_zero_or_pos d with h6 | h6
      · rw [h6]
        simp only [Nat.cast_zero, div_zero, zero_div, zero_mul]
        positivity
      have h7 : (a : ℝ) / d / (g / (b * d : ℕ)) * 2 ^ 40 = (a * b * 2 ^ 40 : ℕ) / g := by
        have h8 : (g : ℝ) ≠ 0 := (Nat.cast_pos.mpr h5).ne'
        have h9 : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr h6).ne'
        push_cast
        field_simp
        norm_num
      rw [h7]
      have h8 := Nat.lt_div_mul_add (a := a * b * 2 ^ 40) h5
      rw [div_le_iff₀ (Nat.cast_pos.mpr h5)]
      have h9 : a * b * 2 ^ 40 ≤ (a * b * 2 ^ 40 / g + 1) * g := by
        rw [add_mul, one_mul]
        exact h8.le
      exact_mod_cast h9
    · have h4 : ((e (Fin.last T)).1 == k) = false := by simpa using hk
      simp only [h4, hk, ite_false, add_zero, h1, Finset.sum_filter, Fin.sum_univ_castSucc,
        Bool.false_eq_true]
      refine ⟨trivial, fun i => ?_⟩
      have h5 := h2 i
      rwa [Finset.sum_filter] at h5

/-- **The Bound Is Right**: no table of shares `v` explains the record better than the program says.
-/
theorem le_ceiling [NeZero n] (table : List ℕ → Vector ℕ n) (e : Fin T → Entry n)
    (hden : ∀ t, 0 < (e t).2.den) (hpos : ∀ t (i : Fin n), 0 < (e t).2.chance[i])
    {v : List ℕ → Fin n → ℝ} (hv : ∀ k i, 0 ≤ v k i) (hv1 : ∀ k, ∑ i, v k i = 1) :
    ∏ t, ∑ i, v (e t).1 i * (((e t).2.chance[i] : ℝ) / (e t).2.den) ≤
      ((ceiling table (List.ofFn e)).hi : ℝ) / 2 ^ (ceiling table (List.ofFn e)).scale := by
  have hshares : ∀ k (i : Fin n), 0 < (sharesIn table k)[i] := fun k i => by simp [sharesIn]
  have hgot : ∀ t, 0 < gotBy (sharesIn table (e t).1) (e t).2 := fun t => total_pos fun i => by
    simpa using Nat.mul_pos (hshares (e t).1 i) (hpos t i)
  have hall : ∀ t, 0 < total (sharesIn table (e t).1) := fun t => total_pos (hshares _)
  have hgiven : ∀ t, 0 < given table (e t) := fun t => div_pos (Nat.cast_pos.mpr (hgot t))
    (Nat.cast_pos.mpr (Nat.mul_pos (hall t) (hden t)))
  set all := tallies table (List.ofFn e) with hall'
  have hrounds : ∀ t, 0 < (all.getD (e t).1 Tally.none).rounds := fun t => by
    rw [(tallies_hold table e _).1]
    exact Finset.card_pos.mpr ⟨t, by simp⟩
  refine (fixed_shares_le (fun t => (e t).1) hgiven
    (most := fun k => ((all.getD k Tally.none).most : ℝ) / 2 ^ 40)
    (fun k => div_pos (Nat.cast_pos.mpr (Tally.most_pos _)) (by positivity))
    (fun k i => ((tallies_hold table e k).2 i).trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Tally.sums_le_most _ i)) (by positivity)))
    (fun i t => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hv hv1).trans ?_
  -- The program multiplies the same factors.
  have key : ∀ (m : ℕ) (f : Fin m → Entry n), (∀ t, 0 < (f t).2.den) →
      (∀ t, 0 < (all.getD (f t).1 Tally.none).rounds) →
      ((List.ofFn f).foldl (init := Score.one) fun score x =>
        score.mul (gotBy (sharesIn table x.1) x.2 * (all.getD x.1 Tally.none).most)
          (total (sharesIn table x.1) * x.2.den *
            ((all.getD x.1 Tally.none).rounds * 2 ^ 40))).Holds
        (∏ t, given table (f t) * (((all.getD (f t).1 Tally.none).most : ℝ) / 2 ^ 40 /
          (all.getD (f t).1 Tally.none).rounds)) := by
    intro m
    induction m with
    | zero => exact fun _ _ _ => by simpa using Score.one_holds
    | succ m ih =>
      intro f h1 h2
      rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, Fin.prod_univ_castSucc]
      have h3 := (ih (fun t => f t.castSucc) (fun t => h1 _) fun t => h2 _).mul
        (gotBy (sharesIn table (f (Fin.last m)).1) (f (Fin.last m)).2 *
          (all.getD (f (Fin.last m)).1 Tally.none).most)
        (Nat.mul_pos (Nat.mul_pos (total_pos (hshares (f (Fin.last m)).1)) (h1 (Fin.last m)))
          (Nat.mul_pos (h2 (Fin.last m)) (by positivity : 0 < 2 ^ 40)))
      refine Eq.mp (congrArg _ (congrArg _ ?_)) h3
      unfold given
      push_cast
      rw [div_div, div_mul_div_comm, mul_comm (2 ^ 40 : ℝ)]
      norm_num
  refine le_trans (le_of_eq ?_) (key T e hden hrounds).2
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [(tallies_hold table e (e t).1).1]

end Ceiling

/-! ## §4. A condition is seldom found by luck -/

section World

variable {O Y : Type*} {n m g q : ℕ}

/-- What the ideas say about the next outcome. They speak of `Y`, which is only a part of all that
happens, and what they say may depend on everything so far. -/
abbrev Sayings (O Y : Type*) (n : ℕ) := (t : ℕ) → (Fin t → O) → Y → Row n

/-- The chances that idea `i` gives. -/
noncomputable def Sayings.says (Q : Sayings O Y n) (i : Fin n) (t : ℕ) (h : Fin t → O)
    (y : Y) : ℝ := ((Q t h y).chance[i] : ℝ) / (Q t h y).den

/-- What the program gets to read, where `see o` is the part of `o` that the ideas speak of. -/
def Sayings.heard (Q : Sayings O Y n) (see : O → Y) : Reports O n := fun t h o => Q t h (see o)

/-- The chances of a mix of the ideas with the shares `w`. -/
noncomputable def Sayings.mix (Q : Sayings O Y n) (w : Shares O (Fin n)) (t : ℕ) (h : Fin t → O)
    (y : Y) : ℝ := ∑ i, w t h i * Q.says i t h y

/-- The ideas give chances: they are positive and add up to `1`. -/
structure Sayings.Sound [Fintype Y] (Q : Sayings O Y n) : Prop where
  pos : ∀ i t h y, 0 < Q.says i t h y
  sum_one : ∀ i t h, ∑ y, Q.says i t h y = 1

variable [Fintype O] [Fintype Y] [DecidableEq Y] [NeZero n] {Q : Sayings O Y n}

/-- The chances `r` are right in the world `P` about what they speak of. Everything else in this
world, such as the answers to later questions, may come about in any way. -/
def RightAbout (P : Chances O) (see : O → Y) (r : (t : ℕ) → (Fin t → O) → Y → ℝ) : Prop :=
  ∀ t h y, ∑ o with see o = y, P t h o = r t h y

omit [Fintype O] [DecidableEq Y] in
theorem Sayings.Sound.den_pos (hQ : Q.Sound) (see : O → Y) (t : ℕ) (h : Fin t → O) (o : O) :
    0 < (Q.heard see t h o).den := by
  by_contra h0
  have h1 := hQ.pos 0 t h (see o)
  rw [Sayings.says] at h1
  rw [Sayings.heard, not_lt, Nat.le_zero] at h0
  simp [h0] at h1

omit [Fintype O] [DecidableEq Y] in
theorem Sayings.Sound.mix_pos (hQ : Q.Sound) {w : Shares O (Fin n)} (hw : ProperShares w) (t : ℕ)
    (h : Fin t → O) (y : Y) : 0 < Q.mix w t h y :=
  Finset.sum_pos (fun i _ => mul_pos (hw.pos t h i) (hQ.pos i t h y)) Finset.univ_nonempty

omit [Fintype O] [DecidableEq Y] [NeZero n] in
theorem Sayings.Sound.sum_mix (hQ : Q.Sound) {w : Shares O (Fin n)} (hw : ProperShares w) (t : ℕ)
    (h : Fin t → O) : ∑ y, Q.mix w t h y = 1 := by
  simp only [Sayings.mix]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hQ.sum_one, mul_one, hw.sum_one]

omit [Fintype O] [Fintype Y] [DecidableEq Y] in
theorem probability_says_pos {r : (t : ℕ) → (Fin t → O) → Y → ℝ} (hr : ∀ t h y, 0 < r t h y)
    (see : O → Y) (t : ℕ) (h : Fin t → O) : 0 < probability (fun t h o => r t h (see o)) t h := by
  induction t with
  | zero => exact one_pos
  | succ t ih => exact mul_pos (ih _) (hr _ _ _)

/-- From the program's factors to logarithms. -/
theorem log_le_of_beats {x a b : ℝ} {bits k : ℕ} (hx : 0 < x) (hk : x ≤ 2 ^ k) (ha : 0 < a)
    (h : 2 ^ (bits + k) * a ≤ b) :
    Real.log (1 / (1 / x)) + Real.log (1 / (1 / 2) ^ bits) ≤ Real.log (b / a) := by
  rw [one_div_one_div, one_div_pow, one_div_one_div, ← Real.log_mul hx.ne' (by positivity)]
  refine Real.log_le_log (by positivity) ((le_div_iff₀ ha).mpr (le_trans ?_ h))
  refine mul_le_mul_of_nonneg_right ?_ ha.le
  rw [pow_add, mul_comm]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

/-- The guides with the questions `c`, one for each rate. -/
def guidesAfter (rates : Vector ℕ g) (c : Condition q) (A : Answers O q) (R : Reports O n) (t : ℕ)
    (h : Fin t → O) : Vector (Guide n) g := Vector.ofFn fun j => guideAfter rates[j] c A R t h

open Classical in
/-- **Seldom by Luck**: let some explanation be right, and let `S` be its score. Look at any
questions, choose some of them in any way and at any time, also after seeing everything. The chance
that the program ever says that they explain the past better by `bits` is at most `2 ^ (-bits)`. -/
theorem outdone_le [NeZero g] {P : Chances O} (hP : Proper P) (see : O → Y) (hQ : Q.Sound)
    (A : Answers O q) (rates : Vector ℕ g) {r : (t : ℕ) → (Fin t → O) → Y → ℝ}
    (hr : ∀ t h y, 0 < r t h y) (hright : RightAbout P see r) {S : (t : ℕ) → (Fin t → O) → Score}
    (hS : ∀ t h, probability (fun t h o => r t h (see o)) t h ≤
      ((S t h).hi : ℝ) / 2 ^ (S t h).scale)
    (bits T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T) (c : Condition q),
      outdone bits c (guidesAfter rates c A (Q.heard see) t (upTo ht h)) (S t (upTo ht h)) = true),
      probability P T h ≤ (1 / 2) ^ bits := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.mpr (NeZero.pos g)
  have hd := hQ.den_pos see
  set found : (Fin T → O) → Condition q → Prop := fun h c => ∃ (t : ℕ) (ht : t ≤ T),
    outdone bits c (guidesAfter rates c A (Q.heard see) t (upTo ht h)) (S t (upTo ht h)) = true
    with hfound
  -- Only finitely many conditions can ever be chosen within `T` rounds.
  let F : Finset (Condition q) := Finset.univ.image fun h : Fin T → O =>
    if h0 : ∃ c, found h c then h0.choose else []
  have hshare : ∑ x : F × Fin g, (1 / 2 : ℝ) ^ Condition.cost x.1.1 * (1 / g) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : ∀ x : ℝ, (g : ℝ) * (x * (1 / g)) = x := fun x => by field_simp
    simp only [h1]
    rw [Finset.sum_coe_sort F fun c => (1 / 2 : ℝ) ^ Condition.cost c]
    exact sum_cost_le F
  have hW : ∀ x : F × Fin g, ProperShares (sharesBy (guideWeights rates[x.2] x.1.1 A
      (Q.heard see))) := fun x => sharesBy_proper (guideWeights_pos _ _ _ _)
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
    fun h _ _ => (probability_pos hP T h).le)
    (luck_in_any_world hP see hr hright (e := fun x : F × Fin g =>
        Q.mix (sharesBy (guideWeights rates[x.2] x.1.1 A (Q.heard see))))
      (fun x => hQ.mix_pos (hW x)) (fun x => hQ.sum_mix (hW x))
      (share := fun x => (1 / 2 : ℝ) ^ Condition.cost x.1.1 * (1 / g))
      (fun x => by positivity) hshare (pow_pos one_half_pos bits) T)
  have h0 : ∃ c, found h c := by
    obtain ⟨t, ht, c, h1⟩ := (Finset.mem_filter.mp hh).2
    exact ⟨c, t, ht, h1⟩
  have hF : h0.choose ∈ F := Finset.mem_image.mpr ⟨h, Finset.mem_univ h, dite_eq_left h0⟩
  obtain ⟨t, ht, h1⟩ := h0.choose_spec
  rw [outdone, List.any_eq_true] at h1
  obtain ⟨j, -, h1⟩ := h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨t, ht, (⟨h0.choose, hF⟩, j), ?_⟩
  have h2 := guide_holds hd rates[j] h0.choose A t (upTo ht h)
  rw [guidesAfter] at h1
  simp only [Fin.getElem_fin, Vector.getElem_ofFn] at h1
  have h3 := Score.beats_sound h2 (hS t (upTo ht h)) h1
  have h5 := log_le_of_beats (x := g * 2 ^ Condition.cost h0.choose) (k := width g +
    Condition.cost h0.choose) (by positivity) (by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_two_pow_width g) (by positivity))
    (probability_says_pos hr see t (upTo ht h)) (bits := bits)
    (b := probability ((Q.heard see).guide rates[j] h0.choose A) t (upTo ht h))
    (by rw [← add_assoc]; exact h3)
  have h6 : (1 / 2 : ℝ) ^ Condition.cost h0.choose * (1 / g) =
      1 / (g * 2 ^ Condition.cost h0.choose) := by
    rw [one_div_pow]
    field_simp
  change Real.log (1 / ((1 / 2 : ℝ) ^ Condition.cost h0.choose * (1 / g))) + _ ≤ _
  rw [h6]
  exact h5

/-- What is right if one should always believe the same after the same answers: idea `i` with the
share `v answers i`. Without questions, this is one mix of the ideas with fixed shares. -/
noncomputable def Sayings.fixed (Q : Sayings O Y n) (c : Condition q) (A : Answers O q)
    (v : List ℕ → Fin n → ℝ) : (t : ℕ) → (Fin t → O) → Y → ℝ :=
  Q.mix fun t h => v (c.look (A t h))

/-- Everything so far, with the answers to the questions `c`. -/
def past (c : Condition q) (A : Answers O q) (R : Reports O n) (t : ℕ) (h : Fin t → O) :
    List (Entry n) := List.ofFn fun i : Fin t =>
  (c.look (A i (upTo i.is_lt.le h)), R i (upTo i.is_lt.le h) (h i))

omit [Fintype O] [DecidableEq Y] [NeZero n] in
theorem Sayings.Sound.fixed_pos (hQ : Q.Sound) (c : Condition q) (A : Answers O q)
    {v : List ℕ → Fin n → ℝ} (hv : ∀ k i, 0 ≤ v k i) (hv1 : ∀ k, ∑ i, v k i = 1) (t : ℕ)
    (h : Fin t → O) (y : Y) : 0 < Q.fixed c A v t h y := by
  have h1 : ∀ i ∈ Finset.univ, 0 ≤ v (c.look (A t h)) i * Q.says i t h y := fun i _ =>
    mul_nonneg (hv _ i) (hQ.pos i t h y).le
  refine (Finset.sum_nonneg h1).lt_of_ne fun h2 => ?_
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg h1).mp h2.symm
  have h4 : ∑ i, v (c.look (A t h)) i = 0 := Finset.sum_eq_zero fun i hi =>
    (mul_eq_zero.mp (h3 i hi)).resolve_right (hQ.pos i t h y).ne'
  rw [hv1] at h4
  exact one_ne_zero h4

omit [Fintype O] [DecidableEq Y] in
/-- No fixed shares explain the past better than the program says, whatever table it looks at. -/
theorem fixed_le_ceiling (hQ : Q.Sound) (see : O → Y) (c : Condition q) (A : Answers O q)
    {v : List ℕ → Fin n → ℝ} (hv : ∀ k i, 0 ≤ v k i) (hv1 : ∀ k, ∑ i, v k i = 1)
    (table : List ℕ → Vector ℕ n) (t : ℕ) (h : Fin t → O) :
    probability (fun t h o => Q.fixed c A v t h (see o)) t h ≤
      ((ceiling table (past c A (Q.heard see) t h)).hi : ℝ) /
        2 ^ (ceiling table (past c A (Q.heard see) t h)).scale := by
  have hpos : ∀ t h o (i : Fin n), 0 < (Q.heard see t h o).chance[i] := fun t h o i => by
    have h1 := hQ.pos i t h (see o)
    rw [Sayings.says] at h1
    exact Nat.pos_of_ne_zero fun h2 => by
      rw [Sayings.heard] at h2
      simp [h2] at h1
  refine le_trans (le_of_eq ?_) (le_ceiling table _ (fun i => hQ.den_pos see _ _ _)
    (fun i j => hpos _ _ _ j) hv hv1)
  induction t with
  | zero => simp [probability]
  | succ t ih =>
    rw [probability, ih, Fin.prod_univ_castSucc]
    rfl

open Classical in
/-- **All at Once Is Seldom Refuted**: let some mix of the ideas with fixed shares be right,
whatever these shares are. The chance that the program ever says that it helps to switch is at most
`2 ^ (-bits)`. -/
theorem refutesFixed_le [NeZero m] {P : Chances O} (hP : Proper P) (see : O → Y) (hQ : Q.Sound)
    (rates : Vector ℕ m) {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (hv1 : ∑ i, v i = 1)
    (hright : RightAbout P see (Q.mix fun _ _ => v))
    (table : (t : ℕ) → (Fin t → O) → List ℕ → Vector ℕ n) (bits T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T),
      (after rates (Q.heard see) t (upTo ht h)).refutesFixed bits (ceiling (table t (upTo ht h))
        (past ([] : Condition 0) (fun _ _ => #v[]) (Q.heard see) t (upTo ht h))) = true),
      probability P T h ≤ (1 / 2) ^ bits := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hr := hQ.fixed_pos (q := 0) [] (fun _ _ => #v[]) (v := fun _ => v) (fun _ => hv) fun _ => hv1
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
    fun h _ _ => (probability_pos hP T h).le)
    (luck_in_any_world hP see hr hright
      (e := fun j : Fin m => Q.mix (sharesOf rates (Q.heard see) j))
      (fun j => hQ.mix_pos (sharesOf_proper rates _ j))
      (fun j => hQ.sum_mix (sharesOf_proper rates _ j))
      (share := fun _ : Fin m => 1 / (m : ℝ)) (fun _ => one_div_pos.mpr hm)
      (by simp [hm.ne']) (pow_pos one_half_pos bits) T)
  obtain ⟨t, ht, h1⟩ := (Finset.mem_filter.mp hh).2
  simp only [State.refutesFixed, List.any_eq_true, List.mem_finRange, true_and] at h1
  obtain ⟨j, h1⟩ := h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨t, ht, j, ?_⟩
  have h2 := Score.beats_sound ((scores_hold rates (hQ.den_pos see) t (upTo ht h)).2 j)
    (fixed_le_ceiling hQ see [] _ (v := fun _ => v) (fun _ => hv) (fun _ => hv1) _ t (upTo ht h)) h1
  exact log_le_of_beats hm (by exact_mod_cast le_two_pow_width m)
    (probability_says_pos hr see t _) h2

/-- One way to believe the same in every round: the share of each idea. -/
abbrev FixedShares (n : ℕ) := {v : Fin n → ℝ // (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}

/-- What the explanations say that use no answers but those to the questions `base`, which are
given: the mixes with shares that depend on nothing else, the learners of the monitor, and the
guides with these questions. Nothing has to be given, and then `base` is empty. -/
noncomputable def Sayings.plain (Q : Sayings O Y n) (see : O → Y) (rates : Vector ℕ m)
    (firsts : Vector ℕ g) (A : Answers O q) (base : Condition q) :
    (List ℕ → FixedShares n) ⊕ Fin m ⊕ Fin g → (t : ℕ) → (Fin t → O) → Y → ℝ
  | .inl v => Q.fixed base A fun k => v k
  | .inr (.inl j) => Q.mix (sharesOf rates (Q.heard see) j)
  | .inr (.inr j) => Q.mix (sharesBy (guideWeights firsts[j] base A (Q.heard see)))

open Classical in
/-- **A Condition That Does Not Matter Is Seldom Found**: let any explanation be right that does not
use the answers. One idea may be right throughout, or all of them at once with any fixed shares, or
an unseen condition may come and go by chance as the learners expect it. However one searches, the
chance that the program ever says that some questions matter is at most `2 ^ (-bits)`.

Some questions may be **given**, such as whether a new job begins. All explanations may use the
answers to these, and the others have to matter beyond them. -/
theorem matters_le [NeZero g] {P : Chances O} (hP : Proper P) (see : O → Y) (hQ : Q.Sound)
    (A : Answers O q) (rates : Vector ℕ m) (firsts : Vector ℕ g) (base : Condition q)
    (x : (List ℕ → FixedShares n) ⊕ Fin m ⊕ Fin g)
    (hright : RightAbout P see (Q.plain see rates firsts A base x))
    (table : (t : ℕ) → (Fin t → O) → List ℕ → Vector ℕ n) (bits T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T) (c : Condition q),
      matters bits c (guidesAfter firsts c A (Q.heard see) t (upTo ht h))
        (ceiling (table t (upTo ht h)) (past base A (Q.heard see) t (upTo ht h)))
        (after rates (Q.heard see) t (upTo ht h))
        (guidesAfter firsts base A (Q.heard see) t (upTo ht h)) = true),
      probability P T h ≤ (1 / 2) ^ bits := by
  have hd := hQ.den_pos see
  have key : ∀ {r : (t : ℕ) → (Fin t → O) → Y → ℝ} {S : (t : ℕ) → (Fin t → O) → Score},
      (∀ t h y, 0 < r t h y) → RightAbout P see r →
      (∀ t h, probability (fun t h o => r t h (see o)) t h ≤ ((S t h).hi : ℝ) / 2 ^ (S t h).scale) →
      (∀ t h (c : Condition q), matters bits c (guidesAfter firsts c A (Q.heard see) t h)
        (ceiling (table t h) (past base A (Q.heard see) t h)) (after rates (Q.heard see) t h)
        (guidesAfter firsts base A (Q.heard see) t h) = true →
          outdone bits c (guidesAfter firsts c A (Q.heard see) t h) (S t h) = true) →
      ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T) (c : Condition q),
        matters bits c (guidesAfter firsts c A (Q.heard see) t (upTo ht h))
          (ceiling (table t (upTo ht h)) (past base A (Q.heard see) t (upTo ht h)))
          (after rates (Q.heard see) t (upTo ht h))
          (guidesAfter firsts base A (Q.heard see) t (upTo ht h)) = true),
        probability P T h ≤ (1 / 2) ^ bits := fun {r S} hr hright hS h1 => by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
      fun h _ _ => (probability_pos hP T h).le)
      (outdone_le hP see hQ A firsts hr hright hS bits T)
    obtain ⟨t, ht, c, h2⟩ := (Finset.mem_filter.mp hh).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, t, ht, c, h1 _ _ c h2⟩
  have hall : ∀ t h (c : Condition q), matters bits c (guidesAfter firsts c A (Q.heard see) t h)
      (ceiling (table t h) (past base A (Q.heard see) t h)) (after rates (Q.heard see) t h)
      (guidesAfter firsts base A (Q.heard see) t h) = true →
      outdone bits c (guidesAfter firsts c A (Q.heard see) t h)
        (ceiling (table t h) (past base A (Q.heard see) t h)) = true ∧
      (∀ j : Fin m, outdone bits c (guidesAfter firsts c A (Q.heard see) t h)
        (after rates (Q.heard see) t h).learners[j].score = true) ∧
      ∀ j : Fin g, outdone bits c (guidesAfter firsts c A (Q.heard see) t h)
        (guidesAfter firsts base A (Q.heard see) t h)[j].score = true :=
    fun t h c h1 => by
      simpa only [matters, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
        and_assoc] using h1
  rcases x with v | j | j
  · have hv := fun k => (v k).2.1
    have hv1 := fun k => (v k).2.2
    exact key (r := Q.fixed base A fun k => v k)
      (S := fun t h => ceiling (table t h) (past base A (Q.heard see) t h))
      (hQ.fixed_pos base A hv hv1) hright
      (fun t h => fixed_le_ceiling hQ see base A hv hv1 (table t h) t h)
      fun t h c h1 => (hall t h c h1).1
  · exact key (S := fun t h => (after rates (Q.heard see) t h).learners[j].score)
      (hQ.mix_pos (sharesOf_proper rates _ j)) hright
      (fun t h => ((scores_hold rates hd t h).2 j).2)
      fun t h c h1 => (hall t h c h1).2.1 j
  · refine key (S := fun t h => (guideAfter firsts[j] base A (Q.heard see) t h).score)
      (hQ.mix_pos (sharesBy_proper (guideWeights_pos _ _ _ _))) hright
      (fun t h => (guide_holds hd _ _ A t h).2) fun t h c h1 => ?_
    have h2 := (hall t h c h1).2.2 j
    rwa [show (guidesAfter firsts base A (Q.heard see) t h)[j] =
      guideAfter firsts[j] base A (Q.heard see) t h by simp [guidesAfter]] at h2

open Classical in
/-- **Something Else Is Missing**: let the answers to the questions `c₀` be all there is to know, so
that one should always believe the same after the same answers, whatever this is. Then the chance
that a guide is ever better by `bits` than the bound for these questions is at most `2 ^ (-bits)`.
The guide may remember what was right before, or use any other questions. -/
theorem left_out_le [NeZero g] {P : Chances O} (hP : Proper P) (see : O → Y) (hQ : Q.Sound)
    (A : Answers O q) (firsts : Vector ℕ g) (c₀ : Condition q) {v : List ℕ → Fin n → ℝ}
    (hv : ∀ k i, 0 ≤ v k i) (hv1 : ∀ k, ∑ i, v k i = 1) (hright : RightAbout P see (Q.fixed c₀ A v))
    (table : (t : ℕ) → (Fin t → O) → List ℕ → Vector ℕ n) (bits T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T) (c : Condition q),
      outdone bits c (guidesAfter firsts c A (Q.heard see) t (upTo ht h))
        (ceiling (table t (upTo ht h)) (past c₀ A (Q.heard see) t (upTo ht h))) = true),
      probability P T h ≤ (1 / 2) ^ bits :=
  outdone_le hP see hQ A firsts (hQ.fixed_pos c₀ A hv hv1) hright
    (S := fun t h => ceiling (table t h) (past c₀ A (Q.heard see) t h))
    (fun t h => fixed_le_ceiling hQ see c₀ A hv hv1 (table t h) t h) bits T

end World

end Rati.Market.Monitor
