/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Data.Set.Card
import Rati.LogicalInduction.NonDogmatism
import Rati.LogicalInduction.SilentAlarm

/-!
# One trader beats every market, or one market beats every trader

`SilentAlarm.lean` has one causal trader that exploits every market. Here is exactly when this
happens. Take any stream of possible worlds, with claims closed under "and" and "and not".
Claims may settle at any time, or never.

* If infinitely many possibilities stay open every day, one causal trader exploits every market
  (`insurer_exploits`).
* If on some day only finitely many possibilities are left, one market resists every trader
  (`average_resists`).

Possibilities count as different when some claim tells them apart. So `resists_all_iff` says
that a market resisting all causal traders exists only where uncertainty becomes finite.

For the paper's rule, with countable families of continuous traders, some market always resists.
`resisted_from_any_start` adds that it may start with any prices whatever.
`SilentAlarm.cheap_resisted` shows that such markets are not the generic ones.
-/

namespace Rati.LogicalInduction.Dichotomy

open Rati.LogicalInduction Finset

variable {World Φ : Type*}

open Classical in
/-- The payoff of a claim in the world where exactly the claims of `s` hold. -/
noncomputable def pays (s : Set Φ) (φ : Φ) : ℚ := if φ ∈ s then 1 else 0

theorem pays_mem (s : Set Φ) (φ : Φ) : 0 ≤ pays s φ ∧ pays s φ ≤ 1 := by
  unfold pays; split <;> norm_num

/-- The payoff of a claim in a world, given which claims hold there. -/
noncomputable abbrev truth (holds : World → Set Φ) (w : World) : Φ → ℚ := pays (holds w)

/-- Claims can be combined with "and" and "and not", and some claim is always true. -/
structure Combines (holds : World → Set Φ) : Prop where
  top : ∃ c, ∀ w, c ∈ holds w
  both (a b : Φ) : ∃ c, ∀ w, c ∈ holds w ↔ a ∈ holds w ∧ b ∈ holds w
  but (a b : Φ) : ∃ c, ∀ w, c ∈ holds w ↔ a ∈ holds w ∧ b ∉ holds w

/-- Infinitely many possibilities, told apart by claims, stay open every day. -/
def NeverFinite (W : WorldStream World) (holds : World → Set Φ) : Prop :=
  ∀ n, (holds '' W.atDay n).Infinite

/-- **The paper's setting never becomes finite.** Worlds are sets of true atoms, and there are
infinitely many atoms. If the facts known on each day are consistent and mention only finitely many
atoms, then infinitely many possibilities stay open. -/
theorem neverFinite_of_finite_facts {A : Type*} [Infinite A] {W : WorldStream (Set A)}
    {holds : Set A → Set Φ} {atom : A → Φ} (atoms : ∀ w a, atom a ∈ holds w ↔ a ∈ w)
    (consistent : ∀ n, (W.atDay n).Nonempty)
    (facts : ∀ n, ∃ F : Finset A, ∀ v w, (∀ a ∈ F, a ∈ v ↔ a ∈ w) → v ∈ W.atDay n →
      w ∈ W.atDay n) : NeverFinite W holds := by
  intro n
  obtain ⟨w, hw⟩ := consistent n
  obtain ⟨F, hF⟩ := facts n
  -- Keep `w` on the atoms in use, and make exactly one unused atom true.
  let v (a : A) : Set A := {b | (b ∈ F ∧ b ∈ w) ∨ b = a}
  have live : ∀ a ∈ (F : Set A)ᶜ, holds (v a) ∈ holds '' W.atDay n := fun a ha =>
    ⟨v a, hF w _ (fun b hb => ⟨fun h => .inl ⟨hb, h⟩, fun h => h.elim And.right
      fun e => (ha (e ▸ hb)).elim⟩) hw, rfl⟩
  refine Set.infinite_of_injOn_mapsTo (f := fun a => holds (v a)) (fun a ha b hb e => ?_) live
    F.finite_toSet.infinite_compl
  have : a ∈ v b := (atoms _ _).mp (by
    rw [← show holds (v a) = holds (v b) from e]; exact (atoms _ _).mpr (.inr rfl))
  exact this.elim (fun h => (ha h.1).elim) id

/-! ### Infinitely many possibilities give infinitely many exclusive claims -/

/-- Split off a possible piece and keep infinitely many possibilities. -/
theorem split {holds : World → Set Φ} (com : Combines holds) {A : Set World} {c : Φ}
    (inf : (holds '' (A ∩ {w | c ∈ holds w})).Infinite) :
    ∃ d, (holds '' (A ∩ {w | d ∈ holds w})).Infinite ∧ (∀ w, d ∈ holds w → c ∈ holds w) ∧
      ∃ w ∈ A, c ∈ holds w ∧ d ∉ holds w := by
  obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, ne⟩ := inf.nontrivial
  obtain ⟨φ, x, hx, y, hy, hφ, nφ⟩ : ∃ φ, ∃ x ∈ A ∩ {w | c ∈ holds w},
      ∃ y ∈ A ∩ {w | c ∈ holds w}, φ ∈ holds x ∧ φ ∉ holds y := by
    by_contra! same
    exact ne (Set.Subset.antisymm (fun φ h => same φ u hu v hv h) fun φ h => same φ v hv u hu h)
  obtain ⟨a, ha⟩ := com.both c φ
  obtain ⟨b, hb⟩ := com.but c φ
  have cover : holds '' (A ∩ {w | c ∈ holds w}) ⊆
      holds '' (A ∩ {w | a ∈ holds w}) ∪ holds '' (A ∩ {w | b ∈ holds w}) := by
    rintro _ ⟨w, ⟨hw, hc⟩, rfl⟩
    by_cases h : φ ∈ holds w
    · exact .inl ⟨w, ⟨hw, (ha w).mpr ⟨hc, h⟩⟩, rfl⟩
    · exact .inr ⟨w, ⟨hw, (hb w).mpr ⟨hc, h⟩⟩, rfl⟩
  rcases Set.infinite_union.mp (inf.mono cover) with h | h
  · exact ⟨a, h, fun w hw => ((ha w).mp hw).1, y, hy.1, hy.2, fun h => nφ ((ha y).mp h).2⟩
  · exact ⟨b, h, fun w hw => ((hb w).mp hw).1, x, hx.1, hx.2, fun h => ((hb x).mp h).2 hφ⟩

/-- Infinitely many claims, each of them possible and no two of them true together. -/
theorem exists_exclusive {holds : World → Set Φ} (com : Combines holds) {A : Set World}
    (inf : (holds '' A).Infinite) : ∃ c : ℕ → Φ, (∀ k, ∃ w ∈ A, c k ∈ holds w) ∧
      ∀ w j k, c j ∈ holds w → c k ∈ holds w → j = k := by
  obtain ⟨t, ht⟩ := com.top
  let Big := {c : Φ // (holds '' (A ∩ {w | c ∈ holds w})).Infinite}
  let start : Big := ⟨t, by simpa [ht] using inf⟩
  choose next big sub piece using fun c : Big => split com c.2
  let chain : ℕ → Big := fun n => Nat.rec start (fun _ c => ⟨next c, big c⟩) n
  have down {w : World} {i j : ℕ} (h : i ≤ j) :
      (chain j).1 ∈ holds w → (chain i).1 ∈ holds w := by
    induction h with
    | refl => exact id
    | step _ ih => exact fun k => ih (sub _ w k)
  choose c hc using fun k => com.but (chain k).1 (chain (k + 1)).1
  refine ⟨c, fun k => ?_, fun w j k hj hk => ?_⟩
  · obtain ⟨w, hw, h, n⟩ := piece (chain k)
    exact ⟨w, hw, (hc k w).mpr ⟨h, n⟩⟩
  · have hj := (hc j w).mp hj
    have hk := (hc k w).mp hk
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with h | h
    · exact hj.2 (down h hk.1)
    · exact hk.2 (down h hj.1)

/-! ### The insurer -/

section Insurer

variable (claim : ℕ → ℕ → Φ)

/-- Some of today's exclusive claims costs at most `4 ^ (-c)`. -/
def Cheap (p : Φ → ℚ) (c n : ℕ) : Prop := ∃ k, p (claim n k) ≤ (1 / 4) ^ c

open Classical in
/-- The number of purchases before day `n`. -/
noncomputable def bought (P : Market Φ ℚ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if Cheap claim (P n) (bought P n) n then bought P n + 1 else bought P n

open Classical in
/-- With `c` purchases so far, buy `2 ^ c` units of a cheap claim. If there is none, sell one unit
each of so many claims that they bring in at least two. -/
noncomputable def order (p : Φ → ℚ) (c n : ℕ) : Portfolio Φ ℚ :=
  if h : Cheap claim p c n then Finsupp.single (claim n h.choose) (2 ^ c)
  else ∑ k ∈ range (2 * 4 ^ c), Finsupp.single (claim n k) (-1)

/-- The insurer reads today's prices and the number of its earlier purchases. -/
noncomputable def insurer (P : Market Φ ℚ) : Trader Φ ℚ :=
  fun n => order claim (P n) (bought claim P n) n

theorem bought_causal {P Q : Market Φ ℚ} {n : ℕ} (h : ∀ k < n, P k = Q k) :
    bought claim P n = bought claim Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := ih fun k hk => h k (hk.trans n.lt_succ_self)
    rw [bought, bought, h n n.lt_succ_self, e]

theorem insurer_causal : IsCausal (insurer claim) := by
  intro P Q n h
  simp only [insurer, bought_causal claim fun k hk => h k hk.le, h n le_rfl]

variable {claim} {W : WorldStream World} {holds : World → Set Φ}

theorem profit_sell (P : Market Φ ℚ) (w : World) (n m : ℕ) :
    portfolioProfit P (truth holds) (∑ k ∈ range m, Finsupp.single (claim n k) (-1)) w n =
      ∑ k ∈ range m, P n (claim n k) - ∑ k ∈ range m, truth holds w (claim n k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, portfolioProfit_add, ih, portfolioProfit_single, sum_range_succ,
      sum_range_succ]
    ring

/-- At most one of the exclusive claims has to be paid. -/
theorem payout_le (exclusive : ∀ n w j k, claim n j ∈ holds w → claim n k ∈ holds w → j = k)
    (w : World) (n m : ℕ) : ∑ k ∈ range m, truth holds w (claim n k) ≤ 1 := by
  classical
  by_cases h : ∃ k, claim n k ∈ holds w
  · obtain ⟨k, hk⟩ := h
    have : ∀ j, truth holds w (claim n j) = if j = k then 1 else 0 := fun j => by
      unfold truth pays
      by_cases e : j = k
      · simp [e, hk]
      · simp only [e, ite_false, ite_eq_right_iff]
        exact fun h => (e (exclusive n w j k h hk)).elim
    simp only [this, sum_ite_eq']
    split <;> norm_num
  · push Not at h
    simp [truth, pays, h]

/-- A day with a purchase costs little, and any other day gains at least one. -/
theorem day_ge (exclusive : ∀ n w j k, claim n j ∈ holds w → claim n k ∈ holds w → j = k)
    (P : Market Φ ℚ) (w : World) (c n : ℕ) :
    (Cheap claim (P n) c n →
      -(1 / 2) ^ c ≤ portfolioProfit P (truth holds) (order claim (P n) c n) w n) ∧
    (¬ Cheap claim (P n) c n →
      1 ≤ portfolioProfit P (truth holds) (order claim (P n) c n) w n) := by
  constructor
  · intro h
    rw [order, dite_eq_left h, portfolioProfit_single]
    have r : (2 : ℚ) ^ c * (1 / 4) ^ c = (1 / 2) ^ c := by rw [← mul_pow]; norm_num
    have a := mul_le_mul_of_nonneg_left h.choose_spec (pow_nonneg zero_le_two c)
    have b := mul_nonneg (pow_nonneg zero_le_two c) (pays_mem (holds w) (claim n h.choose)).1
    rw [r] at a
    rw [mul_sub]
    linarith
  · intro h
    rw [order, dite_eq_right h, profit_sell]
    have a : ∑ _k ∈ range (2 * 4 ^ c), (1 / 4 : ℚ) ^ c ≤ _ :=
      sum_le_sum fun k _ => (not_le.mp fun le => h ⟨k, le⟩).le
    have r : (4 : ℚ) ^ c * (1 / 4) ^ c = 1 := by rw [← mul_pow]; norm_num
    rw [sum_const, card_range, nsmul_eq_mul] at a
    push_cast at a
    rw [mul_assoc, r] at a
    linarith [payout_le exclusive w n (2 * 4 ^ c)]

/-- The accounts of the insurer, in every world. -/
theorem wealth_ge (exclusive : ∀ n w j k, claim n j ∈ holds w → claim n k ∈ holds w → j = k)
    (P : Market Φ ℚ) (w : World) (N : ℕ) :
    -2 + 2 * (1 / 2) ^ bought claim P N + ((N : ℚ) - bought claim P N) ≤
      ∑ n ∈ range N, dayProfit P (truth holds) (insurer claim P) w n := by
  induction N with
  | zero => simp [bought]
  | succ N ih =>
    rw [sum_range_succ]
    have day := day_ge exclusive P w (bought claim P N) N
    change _ ≤ _ + portfolioProfit P (truth holds) (order claim (P N) (bought claim P N) N) w N
    by_cases h : Cheap claim (P N) (bought claim P N) N
    · have b : bought claim P (N + 1) = bought claim P N + 1 :=
        ite_eq_left_of_eq_true _ _ (eq_true h)
      rw [b, pow_succ]
      push_cast
      linarith [day.1 h]
    · have b : bought claim P (N + 1) = bought claim P N :=
        ite_eq_right_of_eq_false _ _ (eq_false h)
      rw [b]
      push_cast
      linarith [day.2 h]

theorem bought_le (P : Market Φ ℚ) (N : ℕ) : bought claim P N ≤ N := by
  induction N with
  | zero => exact le_rfl
  | succ N ih => simp only [bought]; split <;> omega

theorem exploits (possible : ∀ n k, ∃ w ∈ W.atDay n, claim n k ∈ holds w)
    (exclusive : ∀ n w j k, claim n j ∈ holds w → claim n k ∈ holds w → j = k)
    (P : Market Φ ℚ) : ExploitsStream W (truth holds) P (insurer claim P) := by
  have floor (w N) : -2 ≤ ∑ n ∈ range N, dayProfit P (truth holds) (insurer claim P) w n := by
    have : (bought claim P N : ℚ) ≤ N := by exact_mod_cast bought_le P N
    have : (0 : ℚ) < (1 / 2) ^ bought claim P N := by positivity
    linarith [wealth_ge exclusive P w N]
  refine ⟨⟨2, fun N w _ => floor w (N + 1)⟩, fun M => ?_⟩
  by_cases many : ∀ c, ∃ n, c ≤ bought claim P n
  · obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (M + 3) (one_lt_two (α := ℚ))
    obtain ⟨n, small, big⟩ : ∃ n, bought claim P n ≤ c ∧ c < bought claim P (n + 1) := by
      obtain ⟨m, hm⟩ := many (c + 1)
      induction m with
      | zero => simp [bought] at hm
      | succ m ih =>
        by_cases h : c + 1 ≤ bought claim P m
        · exact ih h
        · exact ⟨m, by omega, hm⟩
    have buy : Cheap claim (P n) (bought claim P n) n := by
      by_contra h
      simp only [bought, h, ite_false] at big
      omega
    have eq : bought claim P n = c := by
      simp only [bought, buy, ite_true] at big
      omega
    subst eq
    obtain ⟨w, hw, pay⟩ := possible n buy.choose
    refine ⟨n, w, hw, ?_⟩
    have day : dayProfit P (truth holds) (insurer claim P) w n =
        2 ^ bought claim P n * (1 - P n (claim n buy.choose)) := by
      rw [dayProfit, insurer, order, dite_eq_left buy, portfolioProfit_single]
      congr 2
      exact ite_eq_left_of_eq_true _ _ (eq_true pay)
    have r : (2 : ℚ) ^ bought claim P n * (1 / 4) ^ bought claim P n =
        (1 / 2) ^ bought claim P n := by rw [← mul_pow]; norm_num
    have a := mul_le_mul_of_nonneg_left buy.choose_spec (pow_nonneg zero_le_two (bought claim P n))
    rw [r] at a
    have : (1 / 2 : ℚ) ^ bought claim P n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [worldProfit, sum_range_succ, day]
    linarith [floor w n]
  · push Not at many
    obtain ⟨c, hc⟩ := many
    obtain ⟨k, hk⟩ := exists_nat_gt (M + 2)
    obtain ⟨w, hw, -⟩ := possible (k + c) 0
    refine ⟨k + c, w, hw, ?_⟩
    have b : (bought claim P (k + c + 1) : ℚ) ≤ c := by exact_mod_cast (hc _).le
    have : (0 : ℚ) < (1 / 2) ^ bought claim P (k + c + 1) := by positivity
    have g := wealth_ge exclusive P w (k + c + 1)
    push_cast at g
    rw [worldProfit]
    linarith

end Insurer

variable {W : WorldStream World} {holds : World → Set Φ}

/-- **If uncertainty never becomes finite, one causal trader exploits every market.** -/
theorem insurer_exploits (com : Combines holds) (inf : NeverFinite W holds) :
    ∃ S : Market Φ ℚ → Trader Φ ℚ, IsCausal S ∧
      ∀ P, ExploitsStream W (truth holds) P (S P) := by
  choose claim possible exclusive using fun n => exists_exclusive com (inf n)
  exact ⟨insurer claim, insurer_causal claim, exploits possible exclusive⟩

/-! ### Finitely many possibilities -/

/-- The market that always quotes the average over a finite list of possibilities. -/
noncomputable def average (S : Finset (Set Φ)) : Market Φ ℚ :=
  fun _ φ => (∑ s ∈ S, pays s φ) / #S

theorem average_mem (S : Finset (Set Φ)) (n : ℕ) (φ : Φ) :
    0 ≤ average S n φ ∧ average S n φ ≤ 1 := by
  refine ⟨div_nonneg (sum_nonneg fun s _ => (pays_mem s φ).1) (Nat.cast_nonneg _),
    div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
  simpa using sum_le_sum fun s (_ : s ∈ S) => (pays_mem s φ).2

/-- Gains and losses at the average price cancel over the list. -/
theorem average_fair {S : Finset (Set Φ)} (ne : S.Nonempty) (T : Trader Φ ℚ) (N : ℕ) :
    ∑ s ∈ S, worldProfit (average S) pays T s N = 0 := by
  unfold worldProfit
  rw [sum_comm]
  refine sum_eq_zero fun n _ => ?_
  simp only [dayProfit, portfolioProfit, Finsupp.sum]
  rw [sum_comm]
  refine sum_eq_zero fun φ _ => ?_
  have : (#S : ℚ) ≠ 0 := by exact_mod_cast ne.card_pos.ne'
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, average, mul_div_cancel₀ _ this,
    sub_self, mul_zero]

theorem abs_profit_le {P : Market Φ ℚ} (hP : ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1) (T : Trader Φ ℚ)
    (s : Set Φ) (n : ℕ) : |dayProfit P pays T s n| ≤ (T n).sum fun _ q => |q| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun φ _ => ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩) <;>
    linarith [(pays_mem s φ).1, (pays_mem s φ).2, (hP n φ).1, (hP n φ).2]

/-- **If only finitely many possibilities are left on some day, one market resists every
trader.** The trader may even know the truth. -/
theorem average_resists (fin : ¬ NeverFinite W holds) :
    ∃ P : Market Φ ℚ, (∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1) ∧
      ∀ T, ¬ ExploitsStream W (truth holds) P T := by
  classical
  simp only [NeverFinite, not_forall, Set.not_infinite] at fin
  obtain ⟨m, fin⟩ := fin
  -- The finite sets of possibilities shrink, so they stop changing.
  let size n := (holds '' W.atDay (m + n)).ncard
  obtain ⟨a, least⟩ : ∃ a, ∀ b, size a ≤ size b := by
    obtain ⟨_, ⟨a, rfl⟩, h⟩ := WellFounded.has_min (wellFounded_lt (α := ℕ)) (Set.range size)
      ⟨_, 0, rfl⟩
    exact ⟨a, fun b => not_lt.mp (h _ ⟨b, rfl⟩)⟩
  have fina : (holds '' W.atDay (m + a)).Finite :=
    fin.subset (Set.image_mono (W.anti (m.le_add_right a)))
  have stable {N} (h : m + a ≤ N) : holds '' W.atDay N = holds '' W.atDay (m + a) := by
    obtain ⟨b, rfl⟩ : ∃ b, N = m + b := ⟨N - m, by omega⟩
    exact Set.eq_of_subset_of_ncard_le (Set.image_mono (W.anti h)) (least b) fina
  let S := fina.toFinset
  refine ⟨average S, average_mem S, fun T ⟨⟨B, low⟩, high⟩ => ?_⟩
  obtain ⟨N, w, hw, h⟩ := high
    (∑ n ∈ range (m + a), ((T n).sum fun _ q => |q|) + #S * |B|)
  have pre : 0 ≤ ∑ n ∈ range (m + a), (T n).sum fun _ q => |q| :=
    sum_nonneg fun n _ => sum_nonneg fun φ _ => abs_nonneg _
  have post : 0 ≤ (#S : ℚ) * |B| := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  by_cases late : m + a ≤ N
  · have mem : holds w ∈ S := fina.mem_toFinset.mpr (stable late ▸ ⟨w, hw, rfl⟩)
    have total := average_fair ⟨_, mem⟩ T N
    rw [← add_sum_erase _ _ mem] at total
    have others : -(#S * |B|) ≤ ∑ s ∈ S.erase (holds w), worldProfit (average S) pays T s N := by
      have each : ∀ s ∈ S.erase (holds w), -|B| ≤ worldProfit (average S) pays T s N := by
        intro s hs
        obtain ⟨v, hv, rfl⟩ : s ∈ holds '' W.atDay N := by
          rw [stable late]; exact fina.mem_toFinset.mp (mem_of_mem_erase hs)
        exact (neg_le_neg (le_abs_self B)).trans (low N v hv)
      have := card_nsmul_le_sum _ _ _ each
      rw [nsmul_eq_mul, mul_neg] at this
      have c : (#(S.erase (holds w)) : ℚ) ≤ #S := by exact_mod_cast card_le_card (erase_subset _ _)
      linarith [mul_le_mul_of_nonneg_right c (abs_nonneg B)]
    change _ < worldProfit (average S) pays T (holds w) N at h
    linarith
  · have : worldProfit (average S) pays T (holds w) N ≤
        ∑ n ∈ range (m + a), (T n).sum fun _ q => |q| :=
      (sum_le_sum fun n _ =>
        (le_abs_self _).trans (abs_profit_le (average_mem S) T (holds w) n)).trans
        (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
          fun n _ _ => sum_nonneg fun φ _ => abs_nonneg _)
    change _ < worldProfit (average S) pays T (holds w) N at h
    linarith

/-! ### The paper's traders -/

/-- A trader whose orders are fixed in advance. It ignores prices, so it is continuous. -/
noncomputable def blind (T : Trader Φ ℚ) : ExprStrategy Φ ℚ where
  day n := ⟨(T n).support.toList.map fun φ => (φ, .const (T n φ))⟩
  causal n := by
    unfold DayStrategy.rank
    induction (T n).support.toList with
    | nil => simp
    | cons φ l ih => simpa [ExpressibleFeature.rank] using ih

theorem blind_eq (T : Trader Φ ℚ) (P : Market Φ ℚ) : (blind T).toTrader P = T := by
  funext n
  have fold (l : List Φ) : (l.map fun φ => (φ, ExpressibleFeature.const (T n φ))).foldr
      (fun p acc => Finsupp.single p.1 (p.2.eval P) + acc) 0 =
        (l.map fun φ => Finsupp.single φ (T n φ)).sum := by
    induction l with
    | nil => rfl
    | cons φ l ih => simp [ih, ExpressibleFeature.eval]
  change ((T n).support.toList.map _).foldr _ 0 = _
  rw [fold, Finset.sum_map_toList]
  exact Finsupp.sum_single (T n)

/-- **When no market resists everyone.** The three failures are the same: for all continuous
traders, for all causal traders, and for one causal trader against every market. -/
theorem no_market_iff (com : Combines holds) : List.TFAE [
    NeverFinite W holds,
    ∃ S : Market Φ ℚ → Trader Φ ℚ, IsCausal S ∧ ∀ P, ExploitsStream W (truth holds) P (S P),
    ∀ P : Market Φ ℚ, ∃ S : ExprStrategy Φ ℚ, ExploitsStream W (truth holds) P (S.toTrader P)] := by
  tfae_have 1 → 2 := insurer_exploits com
  tfae_have 2 → 3 := fun ⟨S, _, h⟩ P => ⟨blind (S P), by rw [blind_eq]; exact h P⟩
  tfae_have 3 → 1 := fun h => by
    by_contra fin
    obtain ⟨P, -, r⟩ := average_resists fin
    obtain ⟨S, hS⟩ := h P
    exact r _ hS
  tfae_finish

/-- **A market that resists all causal traders exists exactly when, on some day, only finitely
many possibilities are left.** -/
theorem resists_all_iff (com : Combines holds) :
    (∃ P : Market Φ ℚ, ∀ S : Market Φ ℚ → Trader Φ ℚ, IsCausal S →
      ¬ ExploitsStream W (truth holds) P (S P)) ↔ ¬ NeverFinite W holds := by
  constructor
  · rintro ⟨P, h⟩ inf
    obtain ⟨S, c, e⟩ := insurer_exploits com inf
    exact h S c (e P)
  · intro fin
    obtain ⟨P, -, h⟩ := average_resists fin
    exact ⟨P, fun S _ => h (S P)⟩

/-- **The other way to win is too weak.** Suppose a trader must become rich in every world still
possible. Then a market that quotes the truth `w` in advance beats every trader, because nobody
makes or loses anything in `w`. -/
theorem truth_resists {w : World} (live : ∀ n, w ∈ W.atDay n) (T : Trader Φ ℚ) :
    ¬ ∀ M, ∃ N, ∀ v ∈ W.atDay N, M < worldProfit (fun _ => truth holds w) (truth holds) T v N := by
  intro rich
  obtain ⟨N, h⟩ := rich 0
  have := h w (live N)
  simp [worldProfit, dayProfit, portfolioProfit] at this

/-! ### A resisting market may start anywhere -/

/-- Follow `Q` before day `N` and `P` from then on. -/
def splice (Q P : Market Φ ℚ) (N : ℕ) : Market Φ ℚ := fun n => if n < N then Q n else P n

/-- Replace the prices before day `N` by those of `Q`. -/
def fix (Q : Market Φ ℚ) (N : ℕ) : ExpressibleFeature Φ ℚ → ExpressibleFeature Φ ℚ
  | .const c => .const c
  | .price d φ => if d < N then .const (Q d φ) else .price d φ
  | .add f g => .add (fix Q N f) (fix Q N g)
  | .mul f g => .mul (fix Q N f) (fix Q N g)
  | .max f g => .max (fix Q N f) (fix Q N g)
  | .safeInv f => .safeInv (fix Q N f)

theorem eval_fix (Q P : Market Φ ℚ) (N : ℕ) (f : ExpressibleFeature Φ ℚ) :
    (fix Q N f).eval P = f.eval (splice Q P N) := by
  induction f with
  | const c => rfl
  | price d φ => by_cases h : d < N <;> simp [fix, splice, h, ExpressibleFeature.eval]
  | add f g hf hg => simp [fix, ExpressibleFeature.eval, hf, hg]
  | mul f g hf hg => simp [fix, ExpressibleFeature.eval, hf, hg]
  | max f g hf hg => simp [fix, ExpressibleFeature.eval, hf, hg]
  | safeInv f hf => simp [fix, ExpressibleFeature.eval, hf]

theorem rank_fix (Q : Market Φ ℚ) (N : ℕ) (f : ExpressibleFeature Φ ℚ) :
    (fix Q N f).rank ≤ f.rank := by
  induction f with
  | const c => exact le_rfl
  | price d φ => by_cases h : d < N <;> simp [fix, h, ExpressibleFeature.rank]
  | add f g hf hg => exact max_le_max hf hg
  | mul f g hf hg => exact max_le_max hf hg
  | max f g hf hg => exact max_le_max hf hg
  | safeInv f hf => exact hf

/-- The strategy that believes the prices before day `N` were those of `Q`. -/
def fixed (Q : Market Φ ℚ) (N : ℕ) (S : ExprStrategy Φ ℚ) : ExprStrategy Φ ℚ where
  day n := ⟨(S.day n).orders.map fun o => (o.1, fix Q N o.2)⟩
  causal n := by
    refine le_trans ?_ (S.causal n)
    unfold DayStrategy.rank
    induction (S.day n).orders with
    | nil => exact le_rfl
    | cons o l ih => exact max_le_max (rank_fix Q N o.2) ih

theorem fixed_eq (Q P : Market Φ ℚ) (N : ℕ) (S : ExprStrategy Φ ℚ) :
    (fixed Q N S).toTrader P = S.toTrader (splice Q P N) := by
  funext n
  change List.foldr _ 0 (List.map _ _) = List.foldr _ 0 _
  rw [List.foldr_map]
  simp only [eval_fix]

/-- **The beginning of the market is free.** For each countable family of continuous traders and
each `Q`, some market `P` resists the family, and still does if its first `N` days are replaced
by those of `Q`, for every `N`. -/
theorem resisted_from_any_start (S : ℕ → ExprStrategy Φ ℚ) {Q : Market Φ ℚ}
    (hQ : ∀ d φ, 0 ≤ Q d φ ∧ Q d φ ≤ 1) :
    ∃ P : Market Φ ℚ, (∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1) ∧ ∀ N i,
      ¬ ExploitsStream W (truth holds) (splice Q P N) ((S i).toTrader (splice Q P N)) := by
  let S' : ℕ → ExprStrategy Φ ℚ := fun k => fixed Q k.unpair.1 (S k.unpair.2)
  obtain ⟨P, hP, h⟩ := Existence.lia_exists_boolean_worlds (W := W) (eval := truth holds)
    (fun w _ φ => by unfold truth pays; split <;> simp) ⟨Set.range S', S', fun _ h => h⟩
  refine ⟨P, hP, fun N i e => ?_⟩
  have hs : ∀ d φ, 0 ≤ splice Q P N d φ ∧ splice Q P N d φ ≤ 1 := fun d φ => by
    unfold splice; split
    · exact hQ d φ
    · exact hP d φ
  refine h ((S i).toTrader (splice Q P N)) ⟨S' (Nat.pair N i), ⟨_, rfl⟩, ?_⟩ ?_
  · simp only [S', Nat.unpair_pair, fixed_eq]
  let T := (S i).toTrader (splice Q P N)
  have nonneg (n) : 0 ≤ (T n).sum fun _ q => |q| := sum_nonneg fun _ _ => abs_nonneg _
  refine exploitsStream_of_eventually_eq (N₀ := N)
    (C := ∑ n ∈ range N, 2 * (T n).sum fun _ q => |q|)
    (sum_nonneg fun n _ => mul_nonneg zero_le_two (nonneg n))
    (fun n hn => by simp [splice, not_lt.mpr hn]) (fun n hn w _ => ?_) e
  refine le_trans ?_ (single_le_sum (f := fun n => 2 * (T n).sum fun _ q => |q|)
    (fun n _ => mul_nonneg zero_le_two (nonneg n)) (mem_range.mpr hn))
  have a := abs_le.mp (abs_profit_le hs T (holds w) n)
  have b := abs_le.mp (abs_profit_le hP T (holds w) n)
  change dayProfit _ pays T (holds w) n - dayProfit _ pays T (holds w) n ≤ _
  linarith [a.2, b.1]

end Rati.LogicalInduction.Dichotomy

/-! ### On the silent alarm, resisting markets are not generic -/

namespace Rati.LogicalInduction.SilentAlarm

open Rati.LogicalInduction Finset

/-- One seller forces the prices below every fixed level from some day on. A typical sequence of
prices, in the sense of Baire category, never settles like this. -/
theorem eventually_cheap {P : Market ℕ ℚ} (pos : ∀ n, 0 ≤ P n n)
    (h : ¬ ExploitsStream silent rings P ((blind fun _ => -1).toTrader P)) {e : ℚ} (he : 0 < e) :
    ∃ N, ∀ n ≥ N, P n n ≤ e := by
  obtain ⟨B, hB⟩ := total_bounded pos h
  by_contra! dear
  have grow (k : ℕ) : ∃ N, k * e ≤ ∑ n ∈ range N, P n n := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨n, hn, big⟩ := dear N
      refine ⟨n + 1, ?_⟩
      rw [sum_range_succ]
      have := sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hn) fun n _ _ => pos n
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (B / e)
  obtain ⟨N, hN⟩ := grow k
  linarith [(div_lt_iff₀ he).mp hk, hB N]

/-- **Resisting markets can be found where no typical market is.** Every countable family of
continuous traders is resisted by a market whose prices all stay below a level fixed in advance. -/
theorem cheap_resisted (S : ℕ → ExprStrategy ℕ ℚ) {e : ℚ} (he : 0 < e) :
    ∃ P : Market ℕ ℚ, (∀ d k, 0 ≤ P d k ∧ P d k ≤ 1) ∧ (∀ n, P n n ≤ e) ∧
      ∀ i, ¬ ExploitsStream silent rings P ((S i).toTrader P) := by
  let S' : ℕ → ExprStrategy ℕ ℚ := fun k => Nat.casesOn k (blind fun _ => -1) S
  have ev : Dichotomy.truth (fun w : World => {k | w = some k}) = rings := by
    funext w k
    simp [Dichotomy.truth, Dichotomy.pays, rings]
  obtain ⟨P, hP, h⟩ := Dichotomy.resisted_from_any_start (W := silent)
    (holds := fun w : World => {k | w = some k}) S' (Q := fun _ _ => 0) (by simp)
  rw [ev] at h
  have start : Dichotomy.splice (fun _ _ => 0) P 0 = P := by
    funext n; simp [Dichotomy.splice]
  have seller := h 0 0
  rw [start] at seller
  obtain ⟨N, hN⟩ := eventually_cheap (fun n => (hP n n).1) seller he
  refine ⟨_, fun d k => ?_, fun n => ?_, fun i => h N (i + 1)⟩
  · unfold Dichotomy.splice; split
    · simp
    · exact hP d k
  · unfold Dichotomy.splice; split
    · exact he.le
    · exact hN n (by omega)

end Rati.LogicalInduction.SilentAlarm
