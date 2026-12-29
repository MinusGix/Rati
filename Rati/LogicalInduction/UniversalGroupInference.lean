/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupRates
import Rati.LogicalInduction.UniversalGroupWait

/-!
# Extracting a publication schedule from finite waiting times

Take a function that pays for all waits on lists of bounded length
and entries. Grow intervals so that a list drawn from the earlier
intervals has finished its test before the next but one begins.
A support crossing many intervals would allow repeated extensions,
each charging at least a quarter-signal to the same variation cap.
-/

namespace Rati.LogicalInduction.Universal.Groups.Trial

open Finset
open Nat.Partrec (Code)
open Encodable (encode)

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Set (Finset ℕ)} {D : (ℕ → R) → Market ℕ R} {a : Trial}
  {i j n k t : ℕ} {F G : Finset ℕ} {xs : List ℕ}

/-- One bound for all finite experiments of bounded size. -/
def Rate (a : Trial) (D : (ℕ → R) → Market ℕ R) (S : Set (Finset ℕ)) (g : ℕ → ℕ) :=
  ∀ m (xs : List ℕ), xs.length ≤ m → (∀ j ∈ xs, j < m) → Allowed S xs.toFinset →
    ∃ n ≤ g m, ∃ i, a.Ready D xs i n

variable {g : ℕ → ℕ} {A : Finset ℕ} {r : ℕ}

private abbrev grow (g : ℕ → ℕ) (i : ℕ) := g (i + 1)

private abbrev cell (g : ℕ → ℕ) := intervalIndex (releaseCuts_strict (grow g))

private theorem length_le (f : ℕ → ℕ) (n : ℕ) : n + 1 ≤ releaseCuts f n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans_lt (releaseCuts_strict f (Nat.lt_succ_self _))

private theorem wait_gap (g : ℕ → ℕ) {b : ℕ} (late : 2 ≤ b) (inside : cell g j = b) :
    g (releaseCuts (grow g) (b - 2)) ≤ j := by
  let m := releaseCuts (grow g) (b - 2)
  have pos : 0 < m := lt_of_lt_of_le (by omega : 0 < b - 2 + 1) (length_le ..)
  have step : grow g (m - 1) < releaseCuts (grow g) (b - 2 + 1) :=
    releaseCuts_wait (grow g) (Nat.sub_lt pos one_pos)
  have previous : releaseCuts (grow g) (b - 2 + 1) ≤ j := by
    apply le_of_not_gt
    intro lt
    have le : cell g j ≤ b - 2 + 1 :=
      (intervalIndex_le (releaseCuts_strict _) j _).mpr lt
    omega
  change g m ≤ j
  unfold grow at step
  rw [Nat.sub_add_cancel pos] at step
  exact step.le.trans previous

/-- Pick one coordinate per occupied interval of a given parity.
The list is built in increasing order, newest member first. -/
private theorem collect (rate : a.Rate D S g) (mem : F ∈ S) (sub : A ⊆ F.image (cell g))
    (pattern : ∀ b ∈ A, 2 ≤ b ∧ b % 2 = r) :
    ∃ xs : List ℕ, xs.toFinset ⊆ F ∧ xs.length = A.card ∧
      (∀ j ∈ xs, cell g j ∈ A) ∧ a.Charged D xs := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases nonempty : A.Nonempty
    · let b := A.max' nonempty
      have hb : b ∈ A := max'_mem ..
      obtain ⟨late, parity⟩ := pattern b hb
      obtain ⟨j, hj, eq⟩ := mem_image.mp (sub hb)
      obtain ⟨xs, part, size, inside, paid⟩ := ih _ (erase_ssubset hb)
        ((erase_subset ..).trans sub) (fun t ht => pattern t (mem_erase.mp ht).2)
      let m := releaseCuts (grow g) (b - 2)
      have cut : A.erase b ⊆ range (b - 2 + 1) := by
        intro t ht
        obtain ⟨ne, inA⟩ := mem_erase.mp ht
        have prior : t ≤ b := le_max' _ t inA
        have mod := (pattern t inA).2
        exact mem_range.mpr (by omega)
      have small : xs.length ≤ m :=
        size.le.trans ((card_le_card cut).trans ((card_range _).le.trans (length_le ..)))
      have below (t) (ht : t ∈ xs) : t < m :=
        (intervalIndex_le (releaseCuts_strict _) t _).mp
          (Nat.le_of_lt_succ (mem_range.mp (cut (inside t ht))))
      obtain ⟨n, le, _, ready⟩ := rate m xs small below ⟨F, mem, part⟩
      refine ⟨j :: xs, ?_, by rw [List.length_cons, size, card_erase_add_one hb], ?_,
        paid.extend ready (le.trans (wait_gap g late eq))⟩
      · rw [List.toFinset_cons]
        exact insert_subset hj part
      intro t ht
      rcases List.mem_cons.mp ht with rfl | tail
      · exact eq ▸ hb
      exact (mem_erase.mp (inside t tail)).2
    rw [not_nonempty_iff_eq_empty.mp nonempty]
    exact ⟨[], by simp, by simp, by simp, charged_nil _ _⟩

/-- A successful experiment with bounded waiting times determines a single
schedule, including an explicit bound on the number of publications. -/
theorem Rate.overlap [Archimedean R] (rate : a.Rate D S g)
    (pass : ∀ F, Allowed S F → a.Pass D F) :
    ∃ K : ℕ, ∀ F ∈ S, (F.image (release (fun j => g (j + 1)))).card ≤ K := by
  have pos := div_pos (Coding.mass_pos R a.steps) (by norm_num : (0 : R) < 4)
  obtain ⟨N, high⟩ := Archimedean.arch ((a.cap : R) + 1) pos
  rw [nsmul_eq_mul] at high
  refine ⟨2 + (N + N), fun F mem => ?_⟩
  let A (r : ℕ) := (F.image (cell g)).filter fun b => 2 ≤ b ∧ b % 2 = r
  have bound (r : ℕ) : (A r).card ≤ N := by
    obtain ⟨xs, part, size, _, G, sub, forced⟩ :=
      collect (r := r) rate mem (show A r ⊆ _ from filter_subset ..)
        (fun _ hb => (mem_filter.mp hb).2)
    let m := max xs.length (xs.toFinset.sup Nat.succ)
    have small (j) (hj : j ∈ xs) : j < m :=
      (le_sup (f := Nat.succ) (List.mem_toFinset.mpr hj)).trans (le_max_right ..)
    obtain ⟨n, _, i, ready⟩ := rate m xs (le_max_left ..) small ⟨F, mem, part⟩
    obtain ⟨f, low⟩ := forced i n ready
    have top := low.trans ((pass G ⟨F, mem, sub.trans part⟩).2 i ready.started f)
    rw [size] at top
    refine le_of_not_gt fun gt => (lt_add_one _).not_ge (high.trans ?_)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr gt.le) pos.le).trans top
  have cover : F.image (cell g) ⊆ range 2 ∪ (A 0 ∪ A 1) := by
    intro b hb
    simp only [A, mem_union, mem_range, mem_filter, hb, true_and]
    omega
  change (F.image ((fun k => releaseCuts (grow g) (k + 1)) ∘ cell g)).card ≤ _
  rw [← image_image]
  apply card_image_le.trans ((card_le_card cover).trans ?_)
  apply (card_union_le _ _).trans
  rw [card_range]
  exact Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add (bound 0) (bound 1))) _

end Rati.LogicalInduction.Universal.Groups.Trial
