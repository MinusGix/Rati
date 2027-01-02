/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.SlowWorlds

/-!
# Worlds That Forget

By `ChangingWorlds.lean` a record shows nothing if the chances may respond to the past in any way,
and everything in the end if they do not respond. What if they respond, but only to what happened
lately? Here a world **forgets** after `k` rounds if its chances depend only on the last `k`
outcomes and on the time. Otherwise it may do what it likes, and change as much and as often as it
likes.

Somebody who does not know the world learns, and what they learned long ago still counts for them.
This is how one can tell them from such a world: show them a sign, let it be forgotten, and ask.

* **`nothing_within_memory`**: a record that is no longer than `k + 1` rounds shows nothing.
* **`forgetful_rate`**: one more round is enough to begin, and after `j * (k + 2)` rounds a record
  shows at least `1 - √(1 / 2) ^ j`. So records have to be longer than the memory of the world, and
  a few times as long is enough, whatever else the world does.
* **`unknown_memory_shows_nothing`**: but one has to know how long the memory is. If one knows only
  that the world forgets at some time, then no record shows anything.

## What was known

Pomatto (*Testable forecasts*, 2021) shows that records without an end can tell who knows, if the
worlds are Markov processes that follow the same rule at all times, or if in each of them the past
matters less and less (mixing), with no common bound. By `unknown_memory_shows_nothing` this takes
records without an end. We have not seen the bounds here stated.
-/

namespace Rati.Market

open scoped BigOperators
open Convexity Set

variable {O : Type*}

/-- The chances depend only on the last `k` outcomes and on the time. -/
def Forgetful (O : Type*) (k : ℕ) : Set (World O) :=
  {W | ∀ g h h' : List O, g.length = k → h.length = h'.length → W (g ++ h) = W (g ++ h')}

theorem notResponding_subset_forgetful (k : ℕ) :
    NotResponding (univ : Set (StdSimplex ℝ O)) ⊆ Forgetful O k := fun _ hW g h h' _ hh =>
  hW.2 _ _ (by rw [List.length_append, List.length_append, hh])

theorem forgetful_nonempty [Nonempty O] (k : ℕ) : (Forgetful O k).Nonempty :=
  ⟨_, notResponding_subset_forgetful k
    (const_mem_notResponding (mem_univ (.single (Classical.arbitrary O))))⟩

theorem remains_mem_forgetful {k : ℕ} {W : World O} (hW : W ∈ Forgetful O k) (h : List O) :
    remains W h ∈ Forgetful O k := fun g h1 h2 hg hh => by
  rw [remains, remains, List.append_assoc, List.append_assoc]
  exact hW g _ _ hg (by rw [List.length_append, List.length_append, hh])

/-- What happens for certain if in round `i` comes `f i`. -/
def trail (f : ℕ → O) : ℕ → List O
  | 0 => []
  | n + 1 => f n :: trail f n

theorem length_trail (f : ℕ → O) : ∀ n, (trail f n).length = n
  | 0 => rfl
  | n + 1 => by rw [trail, List.length_cons, length_trail f n]

theorem trail_succ (f : ℕ → O) : ∀ n, trail f (n + 1) = trail (fun i => f (i + 1)) n ++ [f 0]
  | 0 => rfl
  | n + 1 => by rw [trail, trail_succ f n]; rfl

theorem trail_congr {f g : ℕ → O} : ∀ n, (∀ i < n, f i = g i) → trail f n = trail g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [trail, trail, h n n.lt_succ_self, trail_congr n fun i hi => h i (by omega)]

open Classical in
theorem ite_times_ite (P R : Prop) :
    ((if P then 1 else 0) * if R then 1 else 0 : ℝ) = if P ∧ R then 1 else 0 := by
  by_cases h1 : P <;> by_cases h2 : R <;> simp [h1, h2]

open Classical in
theorem chance_trail (f : ℕ → O) : ∀ h : List O,
    chance (fun h => .single (f h.length)) h = if h = trail f h.length then 1 else 0
  | [] => by simp [chance, trail]
  | o :: h => by
    have h3 : o :: h = trail f (o :: h).length ↔ h = trail f h.length ∧ f h.length = o := by
      rw [List.length_cons, trail, List.cons.injEq, and_comm, eq_comm (a := o)]
    rw [chance, chance_trail f h, single_apply', if_congr h3 rfl rfl]
    convert ite_times_ite (h = trail f h.length) (f h.length = o)

section Finite

variable [Fintype O]

/-- **Nothing Shows Within Memory**: if the chances may depend in any way on the last `k` outcomes,
then `k + 1` rounds show nothing. This also holds if still more worlds are possible. -/
theorem nothing_within_memory [Nonempty O] {k n : ℕ} (hn : n ≤ k + 1) {𝒵 : Set (World O)}
    (hs : Forgetful O k ⊆ 𝒵) : canShow 𝒵 n = 0 := by
  have hne := (forgetful_nonempty (O := O) k).mono hs
  have := hne.to_subtype
  refine le_antisymm (margin_le fun m => ?_) (canShow_nonneg hne n)
  rw [← run_learner]
  set B := learner (fun W : 𝒵 => W.1) m
  let Q : World O := fun h => if h.length < k + 1 then B h else B []
  have hQ : Q ∈ Forgetful O k := fun g h h' hg hh => by
    by_cases h0 : h = []
    · subst h0
      rw [List.length_eq_zero_iff.mp (hh.symm.trans List.length_nil)]
    · have h1 : 0 < h.length := List.length_pos_iff.mpr h0
      simp only [Q, List.length_append]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨⟨Q, hs hQ⟩, le_of_eq ?_⟩
  have h1 : run B n = run Q n := StdSimplex.ext (Finsupp.ext fun v =>
    chance_congr (n := k + 1) (fun h hh => (ite_eq_left hh).symm) v.1 (by rw [v.2]; exact hn))
  rw [h1, apart_self]

/-- **The Memory Has to Be Known**: if one knows only that the world forgets after some time, then
no record shows anything, however long it is. -/
theorem unknown_memory_shows_nothing [Nonempty O] (n : ℕ) :
    canShow (⋃ k, Forgetful O k) n = 0 :=
  nothing_within_memory n.le_succ (subset_iUnion (Forgetful O) n)

/-- **Records Longer Than Memory**: if the chances depend only on the last `k` outcomes and on the
time, then `j * (k + 2)` rounds show at least `1 - √(1 / 2) ^ j`. The blend with which one tests is
this: a sign comes, then nothing happens until it is forgotten, and then it comes again. -/
theorem forgetful_rate {a b : O} (hab : a ≠ b) {k j n : ℕ} {𝒵 : Set (World O)}
    (hd : NotResponding univ ⊆ 𝒵) (hs : 𝒵 ⊆ Forgetful O k) (hn : j * (k + 2) ≤ n) :
    1 - √(1 / 2) ^ j ≤ canShow 𝒵 n := by
  classical
  -- The sign `x` in the first and in the last of `k + 2` rounds.
  let f : O → ℕ → O := fun x i => if i = 0 ∨ i = k + 1 then x else a
  let w : O → NotResponding (univ : Set (StdSimplex ℝ O)) := fun x =>
    ⟨fun h => .single (f x h.length), fun _ => mem_univ _, fun h h' hh =>
      congrArg (fun i => StdSimplex.single (f x i)) hh⟩
  obtain ⟨g, hg, hgk⟩ : ∃ g : List O, (∀ x, trail (f x) (k + 2) = x :: (g ++ [x])) ∧
      g.length = k := by
    refine ⟨trail (fun _ => a) k, fun x => ?_, length_trail _ _⟩
    rw [trail, trail_succ, trail_congr (g := fun _ => a) k fun i hi => by
      simp only [f]
      rw [ite_eq_right (by omega)]]
    simp [f]
  obtain ⟨m, hm⟩ := exists_mix (.single (w a)) (.single (w b)) (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hchance : ∀ h : List O, h.length = k + 2 →
      chance (learner (fun V : NotResponding (univ : Set (StdSimplex ℝ O)) => V.1) m) h =
        1 / 2 * (if h = a :: (g ++ [a]) then 1 else 0) +
          1 / 2 * if h = b :: (g ++ [b]) then 1 else 0 := fun h hh => by
    rw [chance_learner, believed, hm, expected_single, expected_single]
    simp only [w, chance_trail, hh, hg]
  refine blocks_canShow (𝒲 := Forgetful O k) (𝒱 := NotResponding univ) (r := 0) (L := k + 2)
    ⟨_, (w a).2⟩ (fun W hW h => remains_mem_forgetful hW h)
    (fun W hW n => ⟨W, fun _ _ => rfl, fun V hV => glue_mem_notResponding hW hV _⟩) m
    (Real.sqrt_nonneg _) (fun Q hQ => ?_) hd hs (by simpa using hn)
  have hne : a :: (g ++ [a]) ≠ b :: (g ++ [b]) := fun h => hab (List.cons.inj h).1
  have hlen : ∀ x : O, (x :: (g ++ [x])).length = k + 2 := fun x => by simp [hgk]
  rw [alike_run, overall_eq_sum (k + 2) _ {a :: (g ++ [a]), b :: (g ++ [b])}]
  · rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton, hchance _ (hlen a),
      hchance _ (hlen b)]
    simp only [hne, hne.symm, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]
    rw [← mul_add]
    refine mul_le_of_le_one_right (Real.sqrt_nonneg _) (le_trans ?_
      (sqrt_pair_le hab (Q []) (Q (g ++ [a]))))
    have h1 : ∀ x, Q (g ++ [x]) = Q (g ++ [a]) → √(chance Q (x :: (g ++ [x]))) ≤
        √((Q []).weights x) * √((Q (g ++ [a])).weights x) := fun x hx => by
      rw [← Real.sqrt_mul ((Q []).weights_nonneg x), chance, hx, chance_append]
      refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ ((Q _).weights_nonneg x))
      rw [chance, chance, one_mul]
      exact mul_le_of_le_one_right ((Q []).weights_nonneg x) (chance_le_one _ _)
    exact add_le_add (h1 a rfl) (h1 b (hQ g [b] [a] hgk rfl))
  · intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> exact hlen _
  · intro h hh h1
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
    rw [hchance h hh, ite_eq_right h1.1, ite_eq_right h1.2]
    simp

open Filter Topology in
/-- **Every Memory Shows in the End**, as long as it is bounded. -/
theorem forgetful_shows [Nontrivial O] (k : ℕ) :
    Tendsto (canShow (Forgetful O k)) atTop (𝓝 1) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne O
  have hr : √(1 / 2) < 1 := by rw [Real.sqrt_lt' one_pos]; norm_num
  have h1 : Tendsto (fun n : ℕ => 1 - √(1 / 2) ^ (n / (k + 2))) atTop (𝓝 (1 - 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hr).comp
      (Nat.tendsto_div_const_atTop (by omega))).const_sub 1
  rw [sub_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
    (fun n => forgetful_rate hab (notResponding_subset_forgetful k) subset_rfl
      (Nat.div_mul_le_self n (k + 2)))
    fun n => canShow_le_one (forgetful_nonempty k) n

end Finite

end Rati.Market
