/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalScalar

/-!
# Matching finitely many exact readings

Successively correct the price of one observed book while preserving all
previous equalities. Either a bounded displacement exists which changes
that book alone among the corrected entries, or every feasible pair with
the earlier equalities already agrees on the new book. The correction
can be arbitrarily small because the uncorrected prices can be sampled
at an arbitrarily late date. Each step realizes two new safe markets
following the original comparison systems.

The number of readings checked on a given date is finite. There is no
bound on how fast it can grow.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}
  {C E : QuoteCone Φ R}
  {books : ℕ → Portfolio Φ R}

theorem Tracks.relax (h : Tracks C s eval d p) (le : d ≤ e) : Tracks C s eval e p :=
  fun _ _ mem _ nn width =>
    (h _ _ mem _ nn width).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right le nn))

/-- The change of tolerance exactly pays for a small movement of prices. -/
theorem Tracks.move (h : Tracks C s eval d p) (offset : Within s eval p p' e) :
    Tracks C s eval (d + e) p' := by
  intro q b mem t nn width
  rw [add_mul]
  linarith [h q b mem t nn width, (abs_le.mp (offset q t nn width)).2]

namespace Dictionary

/-- The prices of the indicated entries agree exactly. -/
def matchesOn (books : ℕ → Portfolio Φ R) (F : Finset ℕ) (p p' : Φ → R) : Prop :=
  ∀ j ∈ F, value p (books j) = value p' (books j)

variable {F : Finset ℕ} {x : ℕ}

private theorem adjust (z : Φ → R) (hd : 0 ≤ d) (size : Within s eval 0 z d)
    (off : ∀ j ∈ F, value z (books j) = 0) (nz : value z (books x) ≠ 0)
    (same : matchesOn books F p p')
    (near : |value p (books x) - value p' (books x)| ≤
      ε * |value z (books x)| / (d + 1)) :
    ∃ r, Within s eval p' r ε ∧ matchesOn books (insert x F) p r := by
  let c := (value p (books x) - value p' (books x)) / value z (books x)
  have le : |c| * d ≤ ε := by
    have h := (le_div_iff₀ (by positivity : 0 < d + 1)).mp near
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (abs_nonneg c)).trans ?_
    rw [show |c| = _ from abs_div _ _, div_mul_eq_mul_div, div_le_iff₀ (abs_pos.mpr nz)]
    exact h
  refine ⟨_, (size.tilt p' c).mono le, fun j hj => ?_⟩
  rw [value_add_left, value_smul_left]
  rcases Finset.mem_insert.mp hj with rfl | mem
  · unfold c
    rw [div_mul_cancel₀ _ nz]
    ring
  rw [off j mem, mul_zero, add_zero]
  exact same _ mem

variable [Archimedean R]

private theorem extend_match (live : ∀ i, (W.atDay i).Nonempty)
    (psafe : IsLogicalInductorStream W eval Set.univ P)
    (qsafe : IsLogicalInductorStream W eval Set.univ Q)
    (h : Follows W eval P C) (k : Follows W eval Q E)
    (same : ∀ i, matchesOn books F (P i) (Q i))
    (near : ∀ ε : R, 0 < ε → ∃ m, ∀ n ≥ m, |value (P n) (books x) - value (Q n) (books x)| ≤ ε) :
    JointFits W eval C E (fun _ => matchesOn books (insert x F)) := by
  intro i ε pos
  have half := half_pos pos
  obtain ⟨j, first⟩ := h _ half
  obtain ⟨l, second⟩ := k _ half
  have quotes (n : ℕ) (hn : i + j + l ≤ n) :
      Tracks C (W.atDay i) eval ε (P n) ∧ Tracks E (W.atDay i) eval (ε / 2) (Q n) :=
    ⟨((first _ (by omega) (live n)).earlier (by omega)).relax (by linarith),
      (second _ (by omega) (live n)).earlier (by omega)⟩
  by_cases room : ∃ z d, 0 ≤ d ∧ Within (W.atDay i) eval 0 z d ∧
      (∀ j ∈ F, value z (books j) = 0) ∧ value z (books x) ≠ 0
  · obtain ⟨z, d, hd, size, off, nz⟩ := room
    obtain ⟨t, close⟩ := near _ (div_pos (mul_pos half (abs_pos.mpr nz))
      (by positivity : 0 < d + 1))
    let n := i + j + l + t
    obtain ⟨lp, lq⟩ := quotes n (by unfold n; omega)
    obtain ⟨r, cost, exactness⟩ :=
      adjust z hd size off nz (same n) (close n (by unfold n; omega))
    exact ⟨_, r, lp, by simpa only [add_halves] using lq.move cost, exactness⟩
  obtain ⟨a, fp⟩ := (daily_of_safe psafe).feasible
  obtain ⟨b, fq⟩ := (daily_of_safe qsafe).feasible
  let n := i + j + l + a + b
  obtain ⟨lp, lq⟩ := quotes n (by unfold n; omega)
  refine ⟨_, _, lp, lq.relax (by linarith), fun j hj => ?_⟩
  rcases Finset.mem_insert.mp hj with rfl | mem
  · by_contra ne
    have gap := (fq n (by unfold n; omega)).within_one (fp n (by unfold n; omega)) (live n)
    refine room ⟨P n - Q n, 1, zero_le_one, within_sub_iff.mpr
      (gap.earlier (by unfold n; omega)), ?_, ?_⟩
    · intro y hy
      rw [value_sub_left, same _ _ hy, sub_self]
    rw [value_sub_left]
    exact sub_ne_zero.mpr ne
  exact same _ _ mem

/-- Approximate agreement on the books can be made exact on every
finite list without changing either system of limiting prices. -/
theorem jointFits_finset (live : ∀ i, (W.atDay i).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ)
    (bounded : ∀ j, BoundedPayoff W eval (books j))
    (a : Attainable W eval C) (b : Attainable W eval E)
    (agree : Compatible W (payoff eval books) (pull C books) (pull E books)) (F : Finset ℕ) :
    JointFits W eval C E (fun _ => matchesOn books F) := by
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨P, _, h⟩ := a.market cap
    obtain ⟨Q, _, k⟩ := b.market cap
    exact h.jointFits k live fun _ j => ⟨j, le_rfl, by simp [matchesOn]⟩
  | @insert x F _ ih =>
    obtain ⟨P, Q, psafe, qsafe, h, k, same⟩ := ih.markets a b cap
    have near := ((follows_read h books).approaches_iff (follows_read k books)
      (pull_decides a.2.1 books) (pull_decides b.2.1 books) live).mpr agree
    obtain ⟨t, d, nn, width⟩ := bounded x
    obtain ⟨w, hw⟩ := live t
    apply extend_match live psafe qsafe h k same
    apply near.claim x (n := t) (b := d + |value (eval w) (books x)|)
    intro v hv
    unfold payoff
    rw [abs_le]
    constructor <;> linarith [width w hw v hv, width v hv w hw,
      le_abs_self (value (eval w) (books x)), neg_le_abs (value (eval w) (books x))]

/-- A non-determining list is defeated even with exact observations
on any prescribed finite batch of its entries per date. Batches can
grow arbitrarily fast. The reference market is held fixed. -/
theorem finite_challenge (live : ∀ i, (W.atDay i).Nonempty)
    (bounded : ∀ j, BoundedPayoff W eval (books j))
    (safe : IsLogicalInductorStream W eval Set.univ P)
    (missing : ¬ Determines W eval books) (batches : ℕ → Finset ℕ) :
    ∃ Q, IsLogicalInductorStream W eval Set.univ Q ∧ ¬ Approaches W eval P Q ∧
      ∀ i, matchesOn books (batches i) (P i) (Q i) := by
  have cap := (unrestricted_iff.mp safe).1
  rw [determines_iff_compatible live cap] at missing
  push Not at missing
  obtain ⟨C, E, a, b, agree, apart⟩ := missing
  have joint : JointFits W eval C E (fun i => matchesOn books (batches i)) :=
    fun i => jointFits_finset live cap bounded a b agree (batches i) i
  obtain ⟨A, B, sa, sb, ha, hb, pass⟩ := joint.markets a b cap
  obtain ⟨c, hc, tilt⟩ := (direction_of_safe live sa sb).tilt safe
  refine ⟨_, tilt, ?_, fun i j hj => ?_⟩
  · intro same
    have near := approaches_sub_iff.mp ((approaches_tilt_iff hc.ne').mp same)
    exact apart (ha.compatible hb live near)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, value_add_left, value_smul_left,
    value_sub_left, pass i j hj, sub_self, mul_zero, add_zero]

end Dictionary
end Rati.LogicalInduction.Universal
