/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountLikelihood

/-!
# The smallest record that restores a whole coin sample

Testing two distinct interior biases suffices. The count must
be readable from the record, and shuffling from this count
works simultaneously at every bias, including both endpoints.
-/

noncomputable section
namespace Rati.Learning.CountSimulation
open ProbDist

variable {Y : Type*} [Fintype Y] {n : ℕ} {P Q : ProbDist Bool ℝ}
  {K : Channel (Word n) Y ℝ}

theorem Retains.read (h : Retains K) :
    ∃ f : Y → Fin (n+1), ∀ w y, 0 < K w y → f y = tally w := by
  classical
  let f (y : Y) := if e : ∃ w, 0 < K w y then tally e.choose else 0
  refine ⟨f,fun w y hw => ?_⟩
  have e : ∃ w, 0 < K w y := ⟨w,hw⟩
  exact (dite_eq_left e).trans (h e.choose_spec hw)

theorem Retains.card (h : Retains K) : n+1 ≤ Fintype.card Y := by
  obtain ⟨f,hf⟩ := h.read
  have hs : Function.Surjective f := by
    intro k
    obtain ⟨w,hw⟩ := all_tallies n k
    obtain ⟨y,hy⟩ : ∃ y, 0 < K w y := by
      by_contra! h
      have e := Finset.sum_nonpos (s:=Finset.univ) (fun y _ => h y)
      rw [(K w).sum_eq_one] at e
      exact not_le.mpr zero_lt_one e
    exact ⟨y,(hf w y hy).trans hw⟩
  simpa using Fintype.card_le_of_surjective f hs

theorem Retains.restore (h : Retains K) :
    ∃ D : Channel Y (Word n) ℝ, ∀ R, Restores K D R := by
  obtain ⟨f,hf⟩ := h.read
  let D : Channel Y (Word n) ℝ := ⟨fun y => shuffle n (f y).val⟩
  have hd (w : Word n) : (K w).bind D.kernel = shuffle n (ones w) := by
    ext v
    have he (y : Y) : K w y * D y v = K w y * shuffle n (ones w) v := by
      rcases ((K w).nonneg y).eq_or_lt with hh|hh
      · rw [← hh,zero_mul,zero_mul]
      change _ * shuffle n (f y).val v = _
      rw [hf w y hh]
      rfl
    rw [bind_apply]
    simp_rw [he]
    rw [← Finset.sum_mul,sum_eq_one,one_mul]
  refine ⟨D,fun R => ?_⟩
  rw [Restores,ProbDist.bind_assoc]
  simp_rw [hd,shuffle_exact]

/-- A two-point test for the existence of a common decoder. -/
theorem two_tests (K : Channel (Word n) Y ℝ)
    (hp : 0 < P true) (hq : 0 < Q false) (hlt : P true < Q true) :
    (∃ D, Restores K D P ∧ Restores K D Q) ↔ ∃ D, ∀ R, Restores K D R := by
  constructor
  · rintro ⟨D,hP,hQ⟩
    exact ⟨D,same_decoder hp hq hlt hP hQ⟩
  rintro ⟨D,h⟩
  exact ⟨D,h P,h Q⟩

def counter (n : ℕ) : Channel (Word n) (Fin (n+1)) ℝ := Channel.ofDet tally

theorem counter_retains (n : ℕ) : Retains (counter n) := by
  intro w v y hw hv
  have g (x : Word n) (hx : 0 < counter n x y) : y = tally x := by
    by_contra ne
    simp [counter,ne] at hx
  exact (g w hw).symm.trans (g v hv)

/-- Sharp alphabet size, allowing randomization at both stages. -/
theorem archive_size (n : ℕ) (hp : 0 < P true) (hq : 0 < Q false) (hlt : P true < Q true) :
    IsLeast {m : ℕ | ∃ (C : Channel (Word n) (Fin m) ℝ), ∃ D,
      Restores C D P ∧ Restores C D Q} (n+1) := by
  obtain ⟨D,hD⟩ := (counter_retains n).restore
  refine ⟨⟨counter n,D,hD P,hD Q⟩,?_⟩
  rintro m ⟨C,G,hP,hQ⟩
  simpa using (retains_of_two hp hq hlt C G hP hQ).card

end Rati.Learning.CountSimulation
