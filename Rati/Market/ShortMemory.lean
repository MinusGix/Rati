/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.RoundByRound
import Rati.Market.SlowWorlds

/-!
# Worlds That Forget

By `ChangingWorlds.lean` a record shows nothing if the chances may respond to the past in any way,
and everything in the end if they do not respond. What if they respond, but what happened long ago
counts less? Here a world **fades** if everything that happened more than `k` rounds ago can change
the next chances by at most `δ`. It **forgets** if `δ = 0`. Otherwise it may do what it likes, and
change as much and as often as it likes.

Somebody who does not know the world learns, and what they learned long ago still counts for them.
This is how one can tell them from such a world: show them signs, let them be forgotten, and ask.

* **`fading_at_most`**: a record of `k + 1 + n` rounds shows at most `1 - δ ^ n`. So nothing shows
  within `k + 1` rounds (`nothing_within_memory`).
* **`fading_at_least`**: a record of `k + 2 * m` rounds shows at least `1 - √((1 + δ) / 2) ^ m`. So
  a long memory does not multiply the time that one needs. It is only added to it.
* **`fading_shows`**: everything shows in the end as soon as `δ < 1`, however close to one. Any
  forgetting at all is enough.
* **`unknown_memory_shows_nothing`**: but one has to know how long the memory is. If one knows only
  that the world forgets at some time, then no record shows anything.
* **`twenty_six_days_more`**: daily forecasts are enough for this. Let the chances depend only on
  the last `k` days and on the date. Then after `k + 26` days one test accuses those who know the
  world with a chance of less than 5 %, and those who do not with a chance of at least 95 %, on
  average over some of these worlds.

## What was known

Pomatto (*Testable forecasts*, 2021) shows that records without an end can tell who knows, if the
worlds are Markov processes that follow the same rule at all times, or if in each of them the past
matters less and less (mixing), with no common bound. By `unknown_memory_shows_nothing` this takes
records without an end. We have not seen the bounds here stated.
-/

namespace Rati.Market

open scoped BigOperators
open Convexity Set

variable {O : Type*} [Fintype O]

/-- What happened more than `k` rounds ago changes the next chances by at most `δ`. -/
def Fades (O : Type*) [Fintype O] (k : ℕ) (δ : ℝ) : Set (World O) :=
  {W | ∀ g h h' : List O, g.length = k → h.length = h'.length →
    apart (W (g ++ h)) (W (g ++ h')) ≤ δ}

/-- The chances depend only on the last `k` outcomes and on the time. -/
abbrev Forgetful (O : Type*) [Fintype O] (k : ℕ) : Set (World O) := Fades O k 0

theorem mem_forgetful {k : ℕ} {W : World O} : W ∈ Forgetful O k ↔
    ∀ g h h' : List O, g.length = k → h.length = h'.length → W (g ++ h) = W (g ++ h') :=
  ⟨fun hW g h h' hg hh => apart_eq_zero ((hW g h h' hg hh).antisymm (apart_nonneg _ _)),
    fun hW g h h' hg hh => by rw [hW g h h' hg hh, apart_self]⟩

theorem fades_mono {k k' : ℕ} {δ δ' : ℝ} (hk : k ≤ k') (hδ : δ ≤ δ') :
    Fades O k δ ⊆ Fades O k' δ' := fun W hW g h h' hg hh => by
  have h1 := hW (g.take k) (g.drop k ++ h) (g.drop k ++ h')
    (by rw [List.length_take]; omega) (by rw [List.length_append, List.length_append, hh])
  rw [← List.append_assoc, ← List.append_assoc, List.take_append_drop] at h1
  exact h1.trans hδ

theorem notResponding_subset_fades (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    NotResponding (univ : Set (StdSimplex ℝ O)) ⊆ Fades O k δ := fun _ hW g h h' _ hh => by
  rw [hW.2 (g ++ h) (g ++ h') (by rw [List.length_append, List.length_append, hh]), apart_self]
  exact hδ

theorem fades_nonempty [Nonempty O] (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : (Fades O k δ).Nonempty :=
  ⟨_, notResponding_subset_fades k hδ
    (const_mem_notResponding (mem_univ (.single (Classical.arbitrary O))))⟩

/-! ## §1. Short records -/

section Short

/-- **How Much Shows Soon**: if what happened more than `k` rounds ago may change the chances by
`δ`, then `k + 1 + n` rounds show at most `1 - δ ^ n`. This also holds if still more worlds are
possible. Somebody who does not know the world may do as they like for `k + 1` rounds, and then hold
back a little. -/
theorem fading_at_most [Nonempty O] {k : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (n : ℕ)
    {𝒵 : Set (World O)} (hs : Fades O k δ ⊆ 𝒵) : canShow 𝒵 (k + 1 + n) ≤ 1 - δ ^ n := by
  have hne := (fades_nonempty (O := O) k h0).mono hs
  have := hne.to_subtype
  refine margin_le fun m => ?_
  rw [← run_learner]
  set B := learner (fun W : 𝒵 => W.1) m
  have hcut : cut (1 - δ) = 1 - δ := cut_of_mem (by linarith) (by linarith)
  let Q : World O := fun h => if h.length < k + 1 then B h else mix (1 - δ) (B h) (B [])
  have hmix : ∀ P R : StdSimplex ℝ O, apart (mix (1 - δ) P (B [])) (mix (1 - δ) R (B [])) ≤ δ :=
    fun P R => by
      have h2 : apart (mix (1 - δ) P (B [])) (mix (1 - δ) R (B [])) = δ * apart P R := by
        rw [apart, apart, Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [mix_apply, mix_apply, hcut, mul_max_of_nonneg _ _ h0, mul_zero]
        congr 1
        ring
      rw [h2]
      exact mul_le_of_le_one_right h0 (apart_le_one _ _)
  have hQ : Q ∈ Fades O k δ := fun g h h' hg hh => by
    by_cases h2 : h = []
    · subst h2
      rw [List.length_eq_zero_iff.mp (hh.symm.trans List.length_nil), apart_self]
      exact h0
    · have h3 : 0 < h.length := List.length_pos_iff.mpr h2
      simp only [Q, List.length_append]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hmix _ _
  refine ⟨⟨Q, hs hQ⟩, ?_⟩
  have h2 : ∀ h : List O, h.length ≤ k + 1 → chance Q h = chance B h := fun h hh =>
    chance_congr (n := k + 1) (fun h hh => ite_eq_left hh) h hh
  have h3 : ∀ g h : List O, h.length = k + 1 →
      δ ^ g.length * chance B (g ++ h) ≤ chance Q (g ++ h) := fun g h hh => by
    induction g with
    | nil => rw [List.nil_append, h2 h hh.le, List.length_nil, pow_zero, one_mul]
    | cons o g ih =>
      have h4 : δ * (B (g ++ h)).weights o ≤ (Q (g ++ h)).weights o := by
        simp only [Q]
        rw [ite_eq_right (by rw [List.length_append]; omega), mix_apply, hcut]
        have h5 := mul_nonneg (sub_nonneg.mpr h1) ((B []).weights_nonneg o)
        linarith
      rw [List.cons_append, chance, chance, List.length_cons, pow_succ]
      calc _ = δ ^ g.length * chance B (g ++ h) * (δ * (B (g ++ h)).weights o) := by ring
        _ ≤ _ := mul_le_mul ih h4 (mul_nonneg h0 ((B _).weights_nonneg o)) (chance_nonneg _ _)
  have h4 : 0 ≤ 1 - δ ^ n := sub_nonneg.mpr (pow_le_one₀ h0 h1)
  calc _ = overall (n + (k + 1)) fun h => max (chance B h - chance Q h) 0 := by
        rw [Nat.add_comm (k + 1) n, apart_run]
    _ ≤ overall (n + (k + 1)) fun h => (1 - δ ^ n) * chance B h := overall_mono fun h hh => by
        refine max_le ?_ (mul_nonneg h4 (chance_nonneg _ _))
        have h5 := h3 (h.take n) (h.drop n) (by rw [List.length_drop]; omega)
        rw [List.take_append_drop, List.length_take, hh, min_eq_left (by omega)] at h5
        linarith
    _ = _ := by rw [overall_mul_left, overall_chance, mul_one]

/-- **Nothing Shows Within Memory**: if the chances may depend in any way on the last `k` outcomes,
then `k + 1` rounds show nothing. This also holds if still more worlds are possible. -/
theorem nothing_within_memory [Nonempty O] {k n : ℕ} (hn : n ≤ k + 1) {𝒵 : Set (World O)}
    (hs : Forgetful O k ⊆ 𝒵) : canShow 𝒵 n = 0 := by
  have hne := (fades_nonempty (O := O) k le_rfl).mono hs
  have h1 := fading_at_most le_rfl zero_le_one 0 hs
  rw [pow_zero, sub_self, Nat.add_zero] at h1
  exact ((canShow_mono hne hn).trans h1).antisymm (canShow_nonneg hne n)

/-- **The Memory Has to Be Known**: if one knows only that the world forgets after some time, then
no record shows anything, however long it is. -/
theorem unknown_memory_shows_nothing [Nonempty O] (n : ℕ) :
    canShow (⋃ k, Forgetful O k) n = 0 :=
  nothing_within_memory n.le_succ (subset_iUnion (Forgetful O) n)

end Short

/-! ## §2. Signs that come twice -/

section Echo

/-- Suppose that some worlds always differ by at most `δ` in what comes next. Somebody may choose
one of them for each row of `m` signs, of two kinds. Still the chances that these worlds give to the
rows for which they were chosen sum to at most `(1 + δ) ^ m`. -/
theorem overall_chosen_le {ι : Type*} [Nonempty ι] (U : ι → World O) {c : Bool → O}
    (hc : Function.Injective c) {δ : ℝ} (hδ : 0 ≤ δ) (hU : ∀ i j g, apart (U i g) (U j g) ≤ δ)
    (pick : List Bool → ι) (m : ℕ) :
    (overall m fun x => chance (U (pick x)) (x.map c)) ≤ (1 + δ) ^ m := by
  classical
  let s : List Bool → Bool → ℝ := fun x o => ⨆ i, (U i (x.map c)).weights (c o)
  have hbdd : ∀ (x : List Bool) o,
      BddAbove (range fun i => (U i (x.map c)).weights (c o)) := fun x o =>
    ⟨1, by rintro _ ⟨i, rfl⟩; exact (U i _).weights_apply_le_one _⟩
  have hs : ∀ (x : List Bool) o i, (U i (x.map c)).weights (c o) ≤ s x o := fun x o i =>
    le_ciSup (hbdd x o) i
  have hs0 : ∀ x o, 0 ≤ s x o := fun x o =>
    ((U (Classical.arbitrary ι) _).weights_nonneg _).trans (hs x o (Classical.arbitrary ι))
  have hsum : ∀ x, s x true + s x false ≤ 1 + δ := fun x => by
    have h1 : ∀ i j, (U i (x.map c)).weights (c true) + (U j (x.map c)).weights (c false) ≤ 1 + δ :=
      fun i j => by
        have h2 := (sub_le_apart (U i (x.map c)) (U j (x.map c)) (c true)).trans (hU i j _)
        have h3 : (U j (x.map c)).weights (c true) + (U j (x.map c)).weights (c false) ≤ 1 := by
          rw [← (U j (x.map c)).total_of_fintype,
            ← Finset.sum_pair (f := (U j (x.map c)).weights) (hc.ne (by decide : true ≠ false))]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun o _ _ => (U j _).weights_nonneg o
        linarith
    have h2 : ∀ j, s x true ≤ 1 + δ - (U j (x.map c)).weights (c false) := fun j =>
      ciSup_le fun i => by linarith [h1 i j]
    have h3 : s x false ≤ 1 + δ - s x true := ciSup_le fun j => by linarith [h2 j]
    linarith
  obtain ⟨S, hS1, hS2⟩ : ∃ S : List Bool → ℝ, S [] = 1 ∧ ∀ o x, S (o :: x) = S x * s x o :=
    ⟨fun x : List Bool => List.rec (motive := fun _ => ℝ) 1 (fun o x y => y * s x o) x, rfl,
      fun _ _ => rfl⟩
  have hS0 : ∀ x, 0 ≤ S x := fun x => by
    induction x with
    | nil => exact hS1.symm ▸ zero_le_one
    | cons o x ih => exact hS2 o x ▸ mul_nonneg ih (hs0 x o)
  have hS : ∀ i x, chance (U i) (x.map c) ≤ S x := fun i x => by
    induction x with
    | nil => exact hS1.ge
    | cons o x ih =>
      rw [hS2]
      exact mul_le_mul ih (hs x o i) ((U i _).weights_nonneg _) (hS0 x)
  refine (overall_mono fun x _ => hS (pick x) x).trans ?_
  induction m with
  | zero => exact hS1.le
  | succ m ih =>
    calc overall (m + 1) S = overall m fun x => S x * (s x true + s x false) :=
          (overall_congr fun x _ => by rw [Fintype.sum_bool, hS2, hS2, mul_add] :
            (overall m fun x => ∑ o, S (o :: x)) = _)
      _ ≤ overall m fun x => S x * (1 + δ) := overall_mono fun x _ =>
          mul_le_mul_of_nonneg_left (hsum x) (hS0 x)
      _ ≤ _ := by
          rw [overall_mul_right, pow_succ]
          exact mul_le_mul_of_nonneg_right ih (by linarith)

theorem sqrt_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) : ∀ m : ℕ, √(x ^ m) = √x ^ m
  | 0 => by rw [pow_zero, pow_zero, Real.sqrt_one]
  | m + 1 => by rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx m), sqrt_pow_of_nonneg hx m]

/-- A row of signs comes, then for `k` rounds nothing, and then the same row again. The latest is
written first. -/
def echo (c : Bool → O) (k : ℕ) (x : List Bool) : List O :=
  x.map c ++ (List.replicate k (c false) ++ x.map c)

/-- **Echoes**: a row of `m` signs is drawn by lot. It comes, then for `k` rounds nothing happens,
and then the same row comes again. This blend of worlds is far from every world that fades within
these `k` rounds. -/
theorem exists_echo [Nontrivial O] (k m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {𝒵 : Set (World O)}
    (hd : NotResponding univ ⊆ 𝒵) : ∃ M : StdSimplex ℝ 𝒵, ∀ Q ∈ Fades O k δ, ∀ n, k + 2 * m ≤ n →
      alike (run (learner (fun W : 𝒵 => W.1) M) n) (run Q n) ≤ √((1 + δ) / 2) ^ m := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne O
  let c : Bool → O := fun t => if t then b else a
  have hc : Function.Injective c := by
    intro s t h
    cases s <;> cases t <;> simp_all [c, hab.symm]
  have hlen : ∀ x : List.Vector Bool m, (echo c k x.1).length = k + 2 * m := fun x => by
    simp only [echo, List.length_append, List.length_map, List.length_replicate]
    rw [show x.1.length = m from x.2]
    omega
  have : Nonempty O := ⟨a⟩
  choose f hf using exists_trail (O := O)
  let w : List.Vector Bool m → 𝒵 := fun x => ⟨certain (f (echo c k x.1)),
    hd ⟨fun _ => mem_univ _, fun h h' hh => by rw [certain, certain, hh]⟩⟩
  have hw : ∀ (x : List.Vector Bool m) (h : List O), h.length = k + 2 * m →
      chance (w x).1 h = if echo c k x.1 = h then 1 else 0 := fun x h hh => by
    have h1 := hf (echo c k x.1)
    rw [hlen] at h1
    change chance (certain _) h = _
    rw [chance_certain, hh, h1]
    exact if_congr eq_comm rfl rfl
  have hinj : ∀ x y : List.Vector Bool m, echo c k x.1 = echo c k y.1 → x = y := fun x y h => by
    have h1 := (List.append_inj h (by
      rw [List.length_map, List.length_map]; exact x.2.trans y.2.symm)).1
    exact Subtype.ext (hc.list_map h1)
  let M : StdSimplex ℝ 𝒵 := (evenly Finset.univ Finset.univ_nonempty).map w
  have hcard : ((Finset.univ : Finset (List.Vector Bool m)).card : ℝ) = 2 ^ m := by
    rw [Finset.card_univ, card_vector, Fintype.card_bool]
    norm_num
  have hB : ∀ h : List O, h.length = k + 2 * m → chance (learner (fun W : 𝒵 => W.1) M) h =
      ∑ x : List.Vector Bool m, if echo c k x.1 = h then 1 / 2 ^ m else 0 := fun h hh => by
    rw [chance_learner, believed, expected_map, expected_evenly]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hw x h hh, hcard, mul_ite, mul_one, mul_zero]
  refine ⟨M, fun Q hQ n hn => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine (alike_mono _ Q _ j).trans ?_
  -- Only the echoes count.
  have h1 : alike (run (learner (fun W : 𝒵 => W.1) M) (k + 2 * m)) (run Q (k + 2 * m)) =
      √(1 / 2 ^ m) * overall m fun x => √(chance Q (echo c k x)) := by
    rw [alike_run, overall_eq_sum (k + 2 * m) _
      (Finset.univ.image fun x : List.Vector Bool m => echo c k x.1), Finset.sum_image,
      ← sum_vector m fun x => √(chance Q (echo c k x)), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [hB _ (hlen x), Finset.sum_eq_single x, ite_eq_left rfl]
      · exact fun y _ hy => ite_eq_right fun h => hy (hinj _ _ h)
      · exact fun h => absurd (Finset.mem_univ x) h
    · exact fun x _ y _ h => hinj x y h
    · intro h hh
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hh
      exact hlen x
    · intro h hh h2
      rw [hB h hh, Finset.sum_eq_zero, Real.sqrt_zero, zero_mul]
      exact fun x _ => ite_eq_right fun h3 =>
        h2 (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, h3⟩)
  -- What comes again was a surprise once, and a surprise again.
  let U : List.Vector Bool m → World O := fun x =>
    remains Q (List.replicate k (c false) ++ x.1.map c)
  have hU : ∀ x y g, apart (U x g) (U y g) ≤ δ := fun x y g => by
    have h2 : ∀ z : List.Vector Bool m, U z g =
        Q ((g ++ List.replicate k (c false)).take k ++
          ((g ++ List.replicate k (c false)).drop k ++ z.1.map c)) := fun z => by
      rw [← List.append_assoc, List.take_append_drop, List.append_assoc]
      rfl
    rw [h2 x, h2 y]
    refine hQ _ _ _ ?_ ?_
    · rw [List.length_take, List.length_append, List.length_replicate]
      omega
    · rw [List.length_append, List.length_append, List.length_map, List.length_map]
      exact congrArg _ (x.2.trans y.2.symm)
  have hsplit : ∀ x : List.Vector Bool m, √(chance Q (echo c k x.1)) ≤
      √(chance Q (x.1.map c)) * √(chance (U x) (x.1.map c)) := fun x => by
    rw [← Real.sqrt_mul (chance_nonneg _ _), echo, chance_append]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ (chance_nonneg _ _))
    rw [chance_append]
    exact mul_le_of_le_one_right (chance_nonneg _ _) (chance_le_one _ _)
  have hfirst : ∑ x : List.Vector Bool m, chance Q (x.1.map c) ≤ 1 := by
    rw [sum_vector m fun x => chance Q (x.map c)]
    refine (overall_chosen_le (fun _ : Unit => Q) hc le_rfl (fun _ _ _ => (apart_self _).le)
      (fun _ => ()) m).trans_eq ?_
    rw [add_zero, one_pow]
  have hsecond : ∑ x : List.Vector Bool m, chance (U x) (x.1.map c) ≤ (1 + δ) ^ m := by
    let pick : List Bool → List.Vector Bool m := fun x =>
      if h : x.length = m then ⟨x, h⟩ else Classical.arbitrary _
    refine le_trans (le_of_eq ?_) (overall_chosen_le U hc hδ hU pick m)
    rw [← sum_vector m fun x => chance (U (pick x)) (x.map c)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : pick x.1 = x := dite_eq_left x.2
    rw [h2]
  rw [h1, ← sum_vector m fun x => √(chance Q (echo c k x))]
  calc _ ≤ √(1 / 2 ^ m) * √((1 + δ) ^ m) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        calc _ ≤ ∑ x : List.Vector Bool m, √(chance Q (x.1.map c)) * √(chance (U x) (x.1.map c)) :=
              Finset.sum_le_sum fun x _ => hsplit x
          _ ≤ √(∑ x : List.Vector Bool m, chance Q (x.1.map c)) *
              √(∑ x : List.Vector Bool m, chance (U x) (x.1.map c)) :=
              Real.sum_sqrt_mul_sqrt_le _ (fun _ => chance_nonneg _ _) fun _ => chance_nonneg _ _
          _ ≤ √1 * √((1 + δ) ^ m) := mul_le_mul (Real.sqrt_le_sqrt hfirst)
              (Real.sqrt_le_sqrt hsecond) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = _ := by rw [Real.sqrt_one, one_mul]
    _ = _ := by
        have h2 : (0 : ℝ) ≤ (1 + δ) / 2 := by linarith
        rw [← Real.sqrt_mul (by positivity), one_div, ← inv_pow, ← mul_pow,
          show (2 : ℝ)⁻¹ * (1 + δ) = (1 + δ) / 2 by ring, sqrt_pow_of_nonneg h2]

/-- **How Much Shows After the Memory**: if what happened more than `k` rounds ago changes the
chances by at most `δ`, then `k + 2 * m` rounds show at least `1 - √((1 + δ) / 2) ^ m`. -/
theorem fading_at_least [Nontrivial O] {k m n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) {𝒵 : Set (World O)}
    (hd : NotResponding univ ⊆ 𝒵) (hs : 𝒵 ⊆ Fades O k δ) (hn : k + 2 * m ≤ n) :
    1 - √((1 + δ) / 2) ^ m ≤ canShow 𝒵 n := by
  obtain ⟨M, hM⟩ := exists_echo k m hδ hd
  have hne : 𝒵.Nonempty :=
    ⟨_, hd (const_mem_notResponding (mem_univ (.single (Classical.arbitrary O))))⟩
  exact le_canShow subset_rfl hne le_rfl M fun Q hQ =>
    (sub_le_sub_left (hM Q (hs hQ) n hn) 1).trans (one_sub_alike_le _ _)

open Filter Topology in
/-- **Any Forgetting Is Enough**: if what happened more than `k` rounds ago changes the chances by
at most some `δ < 1`, then everything shows in the end. -/
theorem fading_shows [Nontrivial O] (k : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    Tendsto (canShow (Fades O k δ)) atTop (𝓝 1) := by
  have hr : √((1 + δ) / 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have h2 : Tendsto (fun n : ℕ => 1 - √((1 + δ) / 2) ^ ((n - k) / 2)) atTop (𝓝 (1 - 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hr).comp
      ((Nat.tendsto_div_const_atTop two_ne_zero).comp (tendsto_sub_atTop_nat k))).const_sub 1
  rw [sub_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_
    (Eventually.of_forall fun n => canShow_le_one (fades_nonempty k h0) n)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact fading_at_least h0 (notResponding_subset_fades k h0) subset_rfl (by omega)

end Echo

/-! ## §3. Daily forecasts -/

section Daily

/-- **The Memory and Twenty-Six Days More**: let the chances depend only on the last `k` days and on
the date, and let every world be possible in which they depend only on the date. An outsider blends
some of these worlds. Whoever claims to know the world says each day the chances for the next one,
and has to be ahead of the outsider by a factor of `20` at some time. From `k + 26` days on, those
who know the world fail with a chance below 5 %. Those who do not know it, whatever they say and
however they use what has happened so far, fail with a chance of at least 95 %, on average over the
worlds of the blend. -/
theorem twenty_six_days_more [Nontrivial O] (k : ℕ) {𝒵 : Set (World O)}
    (hd : NotResponding univ ⊆ 𝒵) (hs : 𝒵 ⊆ Forgetful O k) :
    ∃ M : StdSimplex ℝ 𝒵, ∀ n, k + 26 ≤ n →
      (∀ W ∈ 𝒵, honest W (unproven 20 (learner (fun W : 𝒵 => W.1) M)) n [] < 5 / 100) ∧
      ∀ say, 95 / 100 ≤
        expected M fun W => met W.1 say (unproven 20 (learner (fun W : 𝒵 => W.1) M)) n [] := by
  obtain ⟨M, hM⟩ := exists_echo (δ := 0) k 13 le_rfl hd
  refine ⟨M, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := round_by_round M (n := n) (l := 20) (by norm_num) fun W hW =>
    hM W (hs hW) n (by omega)
  refine ⟨fun W hW => (h1 W hW).trans_lt ?_, fun say => le_trans (by norm_num) (h2 say)⟩
  rw [add_zero, ← sqrt_pow_of_nonneg (by norm_num), ← Real.sqrt_mul (by norm_num),
    Real.sqrt_lt' (by norm_num)]
  norm_num

/-- And `k + 1` days are not enough, whatever the test. -/
theorem no_day_within_memory [Nonempty O] {k n : ℕ} (hn : n ≤ k + 1) {𝒵 : Set (World O)}
    (hs : Forgetful O k ⊆ 𝒵) {F : Record O → ℝ} (hF : ∀ r, 0 ≤ F r ∧ F r ≤ 1) {α : ℝ}
    (hα : ∀ W ∈ 𝒵, honest W F n [] ≤ α) {ε : ℝ} (hε : 0 < ε) :
    ∃ say, ∀ W ∈ 𝒵, met W say F n [] ≤ α + ε := by
  have h1 := daily_at_most ((fades_nonempty (O := O) k le_rfl).mono hs) hF hα hε
  simpa only [nothing_within_memory hn hs, add_zero] using h1

end Daily

end Rati.Market
