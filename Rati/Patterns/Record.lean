/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Patterns.World
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-!
# Records

When does one thing in the world carry information about another? The definition needs no reader. It
does need a set of possible starts, and that turns out to be the important part. A record can still
be a coincidence, so an observation asks for more: the note must also follow the thing.
-/

@[expose] public section

namespace Rati.Patterns

/-- Among the starts in `X`, what the note says `after` some time settles the fact about the
start. -/
def Records {S N A : Type*} (X : Set S) (after : S → S) (note : S → N) (fact : S → A) :
    Prop :=
  ∀ x ∈ X, ∀ y ∈ X, note (after x) = note (after y) → fact x = fact y

/-- Two notes that could say anything together cannot both be records of a fact that varies.
Otherwise they could contradict each other. -/
theorem no_second_record {S N M A : Type*} {X : Set S} {after : S → S} {note : S → N}
    {other : S → M} {fact : S → A}
    (free : ∀ x ∈ X, ∀ y ∈ X, ∃ z ∈ X, note (after z) = note (after x) ∧
      other (after z) = other (after y))
    (one : Records X after note fact) (two : Records X after other fact) :
    ∀ x ∈ X, ∀ y ∈ X, fact x = fact y := by
  intro x hx y hy
  obtain ⟨z, hz, a, b⟩ := free x hx y hy
  exact (one z hz x hx a).symm.trans (two z hz y hy b)

variable {P C : Type*}

/-- A record of what was at `p` must be somewhere `p` can reach. This assumes that `p` could have
been different while all else was the same. -/
theorem Records.reaches [DecidableEq P] [Nontrivial C] {near : P → Set P} {L : Law P C}
    (hL : L.Local near) {X : Set (P → C)} (some : X.Nonempty) {p n : P} {t : ℕ}
    (vary : ∀ x ∈ X, ∀ c, Function.update x p c ∈ X)
    (h : Records X (L.run t) (· n) (· p)) : p ∈ reach near t n := by
  by_contra far
  obtain ⟨x, hx⟩ := some
  obtain ⟨a, b, ne⟩ := exists_pair_ne C
  apply ne
  have := h _ (vary x hx a) _ (vary x hx b) (run_eq_of_reach hL fun q hq => by
    have : q ≠ p := fun e => far (e ▸ hq)
    simp [Function.update_of_ne this])
  simpa using this

/-- In a world where every state can come about, with nothing excluded at the start, no fact that
varies has records in two places. -/
theorem no_copies {A : Type*} {after : (P → C) → P → C}
    (all : Function.Surjective after) {p q : P} (ne : p ≠ q) {fact : (P → C) → A}
    (one : Records Set.univ after (· p) fact) (two : Records Set.univ after (· q) fact)
    (x y : P → C) : fact x = fact y := by
  classical
  refine no_second_record (fun x _ y _ => ?_) one two x trivial y trivial
  obtain ⟨z, hz⟩ := all (Function.update (after x) q (after y q))
  exact ⟨z, trivial, by simp [hz, Function.update_of_ne ne], by simp [hz]⟩

variable [Fintype P] [Fintype C]

/-- Nor is there even slight evidence. If the world is reversible and all starts count
equally, then at every later time what is at `p` is exactly independent of what is at `q`. -/
theorem no_evidence [DecidableEq P] [DecidableEq C] (after : Equiv.Perm (P → C)) {p q : P}
    (ne : p ≠ q) (G H : Finset C) :
    (Finset.univ.filter fun x => after x p ∈ G ∧ after x q ∈ H).card * Fintype.card (P → C) =
      (Finset.univ.filter fun x => after x p ∈ G).card *
      (Finset.univ.filter fun x => after x q ∈ H).card := by
  have move (T : (P → C) → Prop) [DecidablePred T] :
      (Finset.univ.filter fun x => T (after x)).card = (Finset.univ.filter T).card :=
    Finset.card_equiv after (by simp)
  rw [move fun y => y p ∈ G ∧ y q ∈ H, move fun y => y p ∈ G, move fun y => y q ∈ H]
  let U : P → Finset C := fun i => if i = p then G else Finset.univ
  let V : P → Finset C := fun i => if i = q then H else Finset.univ
  let B : P → Finset C := fun i => if i = p then G else V i
  have hU : (Finset.univ.filter fun y : P → C => y p ∈ G) = Fintype.piFinset U := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, U]
    exact ⟨fun h i => by split_ifs with e <;> simp_all, fun h => by simpa using h p⟩
  have hV : (Finset.univ.filter fun y : P → C => y q ∈ H) = Fintype.piFinset V := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, V]
    exact ⟨fun h i => by split_ifs with e <;> simp_all, fun h => by simpa using h q⟩
  have hB : (Finset.univ.filter fun y : P → C => y p ∈ G ∧ y q ∈ H) = Fintype.piFinset B := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, B, V]
    refine ⟨fun h i => ?_, fun h => ⟨by simpa using h p, by simpa [ne.symm] using h q⟩⟩
    split_ifs with e e'
    · exact e ▸ h.1
    · exact e' ▸ h.2
    · simp
  rw [hU, hV, hB, Fintype.card_piFinset, Fintype.card_piFinset, Fintype.card_piFinset,
    Fintype.card_pi, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases e : i = p
  · subst e; simp [U, V, B, ne]
  · simp [U, V, B, e, mul_comm]

/-- **Copies cost blanks.** In a reversible world, if at some time the places in `K` surely all
hold the same thing, then the starts were already restricted by one full place for each copy
beyond the first. -/
theorem copies_cost (X : Finset (P → C)) {after : (P → C) → P → C}
    (reversible : Set.InjOn after X) {K : Finset P} (some : K.Nonempty)
    (same : ∀ x ∈ X, ∀ p ∈ K, ∀ q ∈ K, after x p = after x q) :
    X.card * Fintype.card C ^ (K.card - 1) ≤ Fintype.card C ^ Fintype.card P := by
  classical
  obtain ⟨k, hk⟩ := some
  let fill : X × ({i // i ∈ K.erase k} → C) → P → C :=
    fun s i => if h : i ∈ K.erase k then s.2 ⟨i, h⟩ else after s.1 i
  have inj : Function.Injective fill := by
    rintro ⟨x, u⟩ ⟨y, v⟩ e
    have out (i) (h : i ∉ K.erase k) : after x i = after y i := by
      simpa only [fill, h, dite_false] using congrFun e i
    have all : after x = after y := by
      funext i
      by_cases h : i ∈ K.erase k
      · have hi := Finset.mem_of_mem_erase h
        rw [same x x.2 i hi k hk, same y y.2 i hi k hk]
        exact out k (by simp)
      · exact out i h
    have xy : x = y := Subtype.ext (reversible x.2 y.2 all)
    have uv : u = v := by
      funext ⟨i, h⟩
      simpa only [fill, h, dite_true] using congrFun e i
    rw [xy, uv]
  have := Fintype.card_le_of_injective fill inj
  rwa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
    Finset.card_erase_of_mem hk] at this

omit [Fintype P] [Fintype C]

variable [DecidableEq P]

/-- A reversible stamp. It flips each place in `N` when `p` holds `true`. -/
def stamp (p : P) (N : Finset P) (x : P → Bool) : P → Bool :=
  fun i => if i ∈ N then xor (x i) (x p) else x i

theorem stamp_stamp {p : P} {N : Finset P} (h : p ∉ N) (x : P → Bool) :
    stamp p N (stamp p N x) = x := by
  funext i
  by_cases hi : i ∈ N <;> simp [stamp, h, hi]

/-- On blank places the stamp makes a copy at each of them, and keeps the original. So the price
in `copies_cost` is also enough. -/
theorem stamp_blank {p : P} {N : Finset P} (h : p ∉ N) {x : P → Bool}
    (blank : ∀ i ∈ N, x i = false) : ∀ i ∈ insert p N, stamp p N x i = x p := by
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · simp [stamp, h]
  · simp [stamp, hi, blank i hi]

/-- If things can be overwritten, copies can be made from any start at all. Overwriting is not
reversible: it forgets what was there. -/
def overwrite (p : P) (N : Finset P) (x : P → C) : P → C := fun i => if i ∈ N then x p else x i

theorem overwrite_records {p : P} {N : Finset P} (h : p ∉ N) :
    ∀ i ∈ insert p N, Records Set.univ (overwrite p N) (· i) (fun x : P → C => x p) := by
  intro i hi x _ y _ e
  rcases Finset.mem_insert.mp hi with rfl | hi
  · simpa [overwrite, h] using e
  · simpa [overwrite, hi] using e

/-! ## Observation is more than coincidence -/

/-- The place `n` follows `p`: had `p` alone been different, `n` would have been different. -/
def Follows (X : Set (P → C)) (after : (P → C) → P → C) (n p : P) : Prop :=
  ∀ x ∈ X, ∀ c d, after (Function.update x p c) n = after (Function.update x p d) n → c = d

/-- An observation carries information about `p`, and does so because it follows `p`. -/
def Observes (X : Set (P → C)) (after : (P → C) → P → C) (n p : P) : Prop :=
  Records X after (· n) (· p) ∧ Follows X after n p

/-- If `p` could have been different while all else was the same, every record is an observation. -/
theorem Records.observes {X : Set (P → C)} {after : (P → C) → P → C} {n p : P}
    (vary : ∀ x ∈ X, ∀ c, Function.update x p c ∈ X) (h : Records X after (· n) (· p)) :
    Observes X after n p :=
  ⟨h, fun x hx c d e => by simpa using h _ (vary x hx c) _ (vary x hx d) e⟩

/-- Two places that merely start out alike are records of each other, and neither follows the
other. Nothing even has to happen. -/
theorem coincidence [Nontrivial C] {p q : P} (ne : p ≠ q) :
    Records {x : P → C | x p = x q} id (· q) (· p) ∧
      ¬ Follows {x : P → C | x p = x q} id q p := by
  refine ⟨fun x hx y hy e => hx.trans (e.trans hy.symm), fun h => ?_⟩
  obtain ⟨a, b, ab⟩ := exists_pair_ne C
  exact ab (h (fun _ => a) rfl a b (by simp [Function.update_of_ne ne.symm]))

/-- The reverse also happens. A stamp on a page whose earlier contents are unknown follows the
original and says nothing about it. -/
theorem unknown_page {p q : P} (ne : p ≠ q) :
    Follows Set.univ (stamp p {q}) q p ∧ ¬ Records Set.univ (stamp p {q}) (· q) (· p) := by
  refine ⟨fun x _ c d e => ?_, fun h => ?_⟩
  · simpa [stamp, Function.update_of_ne ne.symm] using e
  · have := h (fun _ => false) trivial (fun _ => true) trivial (by simp [stamp])
    exact Bool.false_ne_true this

/-- A common cause. If `r` writes both `p` and `q`, then `q` tells us what `p` now says, but it is
an observation of `r` alone. Changing `p` does nothing to `q`. -/
theorem common_cause [Nontrivial C] {p q r : P} (rp : r ≠ p) (rq : r ≠ q) :
    Records Set.univ (overwrite r {p, q}) (· q) (fun x : P → C => overwrite r {p, q} x p) ∧
    Observes (Set.univ : Set (P → C)) (overwrite r {p, q}) q r ∧
    ¬ Follows (Set.univ : Set (P → C)) (overwrite r {p, q}) q p := by
  refine ⟨fun x _ y _ e => by simpa [overwrite] using e, Records.observes (fun _ _ _ => trivial)
    (overwrite_records (by simp [rp, rq]) q (by simp)), fun h => ?_⟩
  obtain ⟨a, b, ab⟩ := exists_pair_ne C
  exact ab (h (fun _ => a) trivial a b (by simp [overwrite, Function.update_of_ne rp]))

/-! ## The twins again -/

/-- The starts in which the writer wrote "cooperate". -/
def cooperative : Set (Bool × Bool × Bool × (Bool → Bool)) := {s | s.2.2.1 = true}

/-- The note is a record of the wiring at every later time. -/
theorem note_records (t : ℕ) : Records cooperative noted^[t + 1] (·.2.1) (·.1) := by
  rintro ⟨a, m, _, x⟩ rfl ⟨b, n, _, y⟩ rfl h
  simpa only [note_tells] using h

/-- What the twins do is not. -/
theorem play_does_not (t : ℕ) : ¬ Records cooperative noted^[t + 1] (·.2.2.2) (·.1) := by
  intro h
  have := h (true, true, true, fun _ => true) rfl (false, true, true, fun _ => true) rfl
    (by simp only [note_tells])
  exact absurd this (by decide)

end Rati.Patterns
