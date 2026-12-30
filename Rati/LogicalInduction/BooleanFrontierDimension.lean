/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BooleanFrontierDual

/-!
# The sharp affine dimension bound

The depth of the best market on a finite set of rational payoff profiles
is at most their affine dimension. This can be strictly smaller than the
number of profiles minus one. Equality holds exactly when the convex hull
of the profiles is a simplex, allowing redundant and interior profiles.

We work with a determining set of worlds. Such a set fixes every affine
payoff by its values there. Its minimum size is the affine dimension plus
one. The proof sparsifies dual packings by eliminating linear dependences
without decreasing their diagonal payoff. It needs no spectral theory.
-/

namespace Rati.LogicalInduction.BooleanFrontier.Dual

open Finset
open Universal (Centered)

variable {H Φ : Type} (v : H → Φ → ℚ)

/-- Cash is included when testing the dimension of the payoff space. -/
def Determines (s : Finset H) : Prop :=
  ∀ g : Gamble Φ ℚ, (∀ i ∈ s, value g (v i) = 0) → ∀ i, value g (v i) = 0

/-- Rank r here counts the cash direction. -/
def Rank (r : ℕ) : Prop :=
  (∃ s, Determines v s ∧ s.card = r) ∧ ∀ s, Determines v s → r ≤ s.card

/-- With finitely many claims, at most one world per claim plus one
for cash is needed to determine all affine payoffs. -/
theorem small_test [Fintype Φ] :
    ∃ s, Determines v s ∧ s.card ≤ Fintype.card Φ + 1 := by
  let d := fun i : H => fun a : Option Φ => a.elim (1 : ℚ) (v i)
  obtain ⟨s, hs, test⟩ := Rati.Math.Stiemke.finite_test univ d
  refine ⟨s, fun g hg i => ?_, by simpa using hs⟩
  let c := fun a : Option Φ => a.elim g.1 g.2
  have eq (j) : ∑ a, c a * d j a = value g (v j) := by
    rw [Fintype.sum_option, value, Finsupp.sum_fintype _ _ (by simp)]
    simp [d, c]
  exact (eq i).symm.trans (test c (fun j hj => (eq j).trans (hg j hj)) i)

/-- A homogeneous system with fewer equations than unknowns. -/
private theorem dependence {I J : Type} (t : Finset I) (s : Finset J)
    (a : I → J → ℚ) (lt : s.card < t.card) :
    ∃ c : I → ℚ, (∃ i ∈ t, c i ≠ 0) ∧ ∀ j ∈ s, ∑ i ∈ t, c i * a i j = 0 := by
  classical
  induction s using Finset.induction_on generalizing t a with
  | empty =>
    obtain ⟨i, hi⟩ := card_pos.mp ((Nat.zero_le _).trans_lt lt)
    exact ⟨fun _ => 1, ⟨i, hi, one_ne_zero⟩, by simp⟩
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj] at lt
    by_cases pivot : ∃ i ∈ t, a i j ≠ 0
    · obtain ⟨b, hb, nz⟩ := pivot
      let u := t.erase b
      let k := fun i => a i j / a b j
      let e := fun i l => a i l - k i * a b l
      have lt' : s.card < u.card := by unfold u; rw [card_erase_of_mem hb]; omega
      obtain ⟨c, ⟨i, hi, ne⟩, zero⟩ := ih u e lt'
      let d := fun i => if i = b then -(∑ r ∈ u, c r * k r) else c i
      have same (i) (hi : i ∈ u) : d i = c i := ite_eq_right (ne_of_mem_erase hi)
      refine ⟨d, ⟨i, mem_of_mem_erase hi, by rwa [same i hi]⟩, fun l hl => ?_⟩
      calc
        _ = ∑ i ∈ u, c i * e i l := by
          rw [← add_sum_erase _ _ hb, show d b = _ from ite_eq_left rfl]
          rw [sum_congr (s₂ := u) rfl (f := fun r => d r * a r l) (g := fun r => c r * a r l)
            (fun r hr => by rw [same r hr])]
          simp only [e, mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul]
          ring
        _ = 0 := by
          rcases mem_insert.mp hl with rfl | hm
          · simp [e, k, div_mul_cancel₀ _ nz]
          exact zero l hm
    · push Not at pivot
      obtain ⟨c, nonzero, zero⟩ := ih t a (by omega)
      refine ⟨c, nonzero, fun l hl => ?_⟩
      rcases mem_insert.mp hl with rfl | hm
      · exact sum_eq_zero fun i hi => by rw [pivot i hi, mul_zero]
      exact zero l hm


/-- A partial packing may omit some of the worlds as winners, but
its budget and nonnegativity constraints hold everywhere. -/
structure On (t : Finset H) (f : H → Gamble Φ ℚ) : Prop where
  nn : ∀ i ∈ t, ∀ j, 0 ≤ value (f i) (v j)
  cap : ∀ j, ∑ i ∈ t, value (f i) (v j) ≤ 1

variable {v} {s t : Finset H} {f : H → Gamble Φ ℚ}

theorem On.le (h : On v t f) (i) (hi : i ∈ t) (j) : value (f i) (v j) ≤ 1 :=
  (single_le_sum (f := fun k => value (f k) (v j)) (fun k hk => h.nn k hk j) hi).trans (h.cap j)

theorem On.erase [DecidableEq H] (h : On v t f) (a : H) : On v (t.erase a) f :=
  ⟨fun i hi => h.nn i (mem_of_mem_erase hi), fun j =>
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun i hi _ => h.nn i hi j)).trans (h.cap j)⟩

theorem On.diagonal_le (h : On v t f) :
    ∑ i ∈ t, value (f i) (v i) ≤ (t.card : ℚ) := by
  simpa using sum_le_sum (s := t) (fun i hi => h.le i hi i)

private theorem direction (test : Determines v s) (h : On v t f)
    (big : s.card < t.card) (pos : ∀ i ∈ t, 0 < value (f i) (v i)) :
    ∃ c : H → ℚ, (∃ i ∈ t, 0 < c i) ∧
      (∀ j, ∑ i ∈ t, c i * value (f i) (v j) = 0) ∧
      ∑ i ∈ t, c i * value (f i) (v i) ≤ 0 := by
  obtain ⟨c, ne, kill⟩ := dependence t s (fun i j => value (f i) (v j)) big
  have van : ∀ j, ∑ i ∈ t, c i * value (f i) (v j) = 0 := by
    simpa only [value_sum, value_scale] using test (∑ i ∈ t, c i • f i)
      (by simpa only [value_sum, value_scale] using kill)
  have nontrivial (d : H → ℚ) (ne : ∃ i ∈ t, d i ≠ 0)
      (zero : ∀ j, ∑ i ∈ t, d i * value (f i) (v j) = 0) : ∃ i ∈ t, 0 < d i := by
    by_contra! neg
    obtain ⟨i, hi, nz⟩ := ne
    have lt := sum_lt_sum (s := t) (f := fun j => d j * value (f j) (v i)) (g := fun _ => 0)
      (fun j hj => mul_nonpos_of_nonpos_of_nonneg (neg j hj) (h.nn j hj i))
      ⟨i, hi, mul_neg_of_neg_of_pos (lt_of_le_of_ne (neg i hi) nz) (pos i hi)⟩
    simp [zero] at lt
  rcases le_total (∑ i ∈ t, c i * value (f i) (v i)) 0 with lo | hi
  · exact ⟨c, nontrivial c ne van, van, lo⟩
  have opp (j) : ∑ i ∈ t, -c i * value (f i) (v j) = 0 := by
    simp only [neg_mul, sum_neg_distrib, van, neg_zero]
  refine ⟨fun i => -c i, nontrivial _ (by simpa using ne) opp, opp, ?_⟩
  simpa only [neg_mul, sum_neg_distrib, neg_nonpos] using hi

/-- Compress a packing to at most one winner per determining world.
The new total assigned payoff can only increase. -/
theorem compress (test : Determines v s) (h : On v t f) :
    ∃ u : Finset H, ∃ g : H → Gamble Φ ℚ, u ⊆ t ∧ u.card ≤ s.card ∧ On v u g ∧
      ∑ i ∈ t, value (f i) (v i) ≤ ∑ i ∈ u, value (g i) (v i) := by
  classical
  induction t using Finset.strongInductionOn generalizing f with
  | _ t ih =>
    rcases le_or_gt t.card s.card with small | big
    · exact ⟨t, f, Subset.rfl, small, h, le_rfl⟩
    have reduce (g : H → Gamble Φ ℚ) (hg : On v t g) (a : H) (ha : a ∈ t)
        (zero : value (g a) (v a) = 0)
        (le : ∑ i ∈ t, value (f i) (v i) ≤ ∑ i ∈ t, value (g i) (v i)) :
        ∃ u : Finset H, ∃ g : H → Gamble Φ ℚ, u ⊆ t ∧ u.card ≤ s.card ∧ On v u g ∧
          ∑ i ∈ t, value (f i) (v i) ≤ ∑ i ∈ u, value (g i) (v i) := by
      obtain ⟨u, r, sub, sz, pack, diag⟩ := ih _ (erase_ssubset ha) (hg.erase a)
      rw [← add_sum_erase t (fun i => value (g i) (v i)) ha, zero, zero_add] at le
      exact ⟨u, r, sub.trans (erase_subset ..), sz, pack, le.trans diag⟩
    by_cases pos : ∀ i ∈ t, 0 < value (f i) (v i)
    · obtain ⟨c, ⟨b, hb, pos⟩, kill, lo⟩ := direction test h big pos
      obtain ⟨a, ha, high⟩ := exists_max_image t c ⟨b, hb⟩
      have pa := pos.trans_le (high b hb)
      let g := fun i => (1 - (c a)⁻¹ * c i) • f i
      have hg (i j) : value (g i) (v j) =
          value (f i) (v j) - (c a)⁻¹ * (c i * value (f i) (v j)) := by
        simp only [g, value_scale, sub_mul, one_mul, mul_assoc]
      refine reduce g ⟨?_, ?_⟩ a ha ?_ ?_
      · intro i hi j
        simp only [g, value_scale]
        exact mul_nonneg (sub_nonneg.mpr ((inv_mul_le_iff₀ pa).mpr
          (by simpa using high i hi))) (h.nn i hi j)
      · intro j
        simp only [hg, sum_sub_distrib, ← mul_sum, kill, mul_zero, sub_zero]
        exact h.cap j
      · simp [g, inv_mul_cancel₀ pa.ne', value]
      · simp only [hg, sum_sub_distrib, ← mul_sum]
        linarith only [mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr pa).le lo]
    push Not at pos
    obtain ⟨a, ha, na⟩ := pos
    exact reduce f h a ha (le_antisymm na (h.nn a ha a)) le_rfl


/-- An optimal center exists at or below the dimension bound. The quote
uses the original claim language, even when there are infinitely many claims. -/
theorem dimension_bound [Finite H] [Nonempty H] (test : Determines v s) :
    ∃ p, Centered Set.univ v p ((s.card : ℚ) - 1) := by
  let _ := Fintype.ofFinite H
  rw [depth_iff, sub_add_cancel]
  intro f pack
  have h : On v univ f := ⟨fun i _ => pack.1 i, pack.2⟩
  obtain ⟨u, g, _, sz, hg, le⟩ := compress test h
  exact le.trans (hg.diagonal_le.trans (by exact_mod_cast sz))

theorem claim_bound [Finite H] [Nonempty H] [Fintype Φ] (v : H → Φ → ℚ) :
    ∃ p, Centered Set.univ v p (Fintype.card Φ : ℚ) := by
  obtain ⟨s, test, sz⟩ := small_test v
  obtain ⟨p, c⟩ := dimension_bound test
  refine ⟨p, fun g risk w hw => (c g risk w hw).trans ?_⟩
  exact sub_le_iff_le_add.mpr (by exact_mod_cast sz)

/-- All profiles are convex combinations of the profiles indexed by t. -/
def HullBy (v : H → Φ → ℚ) (t : Finset H) : Prop :=
  ∀ j, ∃ q : H → ℚ, (∀ i ∈ t, 0 ≤ q i) ∧ ∑ i ∈ t, q i = 1 ∧
    ∀ a, v j a = ∑ i ∈ t, q i * v i a

theorem HullBy.affine (h : HullBy v t) (j) :
    ∃ q : H → ℚ, (∀ i ∈ t, 0 ≤ q i) ∧ ∑ i ∈ t, q i = 1 ∧
      ∀ g, value g (v j) = ∑ i ∈ t, q i * value g (v i) := by
  obtain ⟨q, nn, one, coord⟩ := h j
  refine ⟨q, nn, one, fun g => ?_⟩
  simp only [value, Finsupp.sum, coord, mul_add, sum_add_distrib, ← sum_mul, one, one_mul]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem HullBy.determines (h : HullBy v t) : Determines v t := by
  intro g vanish j
  obtain ⟨q, _, _, e⟩ := h.affine j
  rw [e]
  exact sum_eq_zero fun i hi => by rw [vanish i hi, mul_zero]

private theorem full_of_peaks (test : Determines v s) (sz : s.card = t.card)
    (hit : ∀ i ∈ t, value (f i) (v i) = 1)
    (miss : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → value (f i) (v j) = 0) :
    Determines v t := by
  classical
  intro g vanish b
  by_cases hb : b ∈ t
  · exact vanish b hb
  let a := fun i => if i = b then g else f i
  have big : s.card < (insert b t).card := by rw [card_insert_of_notMem hb, sz]; omega
  obtain ⟨c, ⟨i, hi, nz⟩, eq⟩ :=
    dependence (insert b t) s (fun i j => value (a i) (v j)) big
  have zero (j) : ∑ i ∈ insert b t, c i * value (a i) (v j) = 0 := by
    simpa only [value_sum, value_scale] using test (∑ i ∈ insert b t, c i • a i)
      (by simpa only [value_sum, value_scale] using eq) j
  have at_b : a b = g := ite_eq_left rfl
  have rest (i) (hi : i ∈ t) : a i = f i := ite_eq_right (ne_of_mem_of_not_mem hi hb)
  have vanish_c (j) (hj : j ∈ t) : c j = 0 := by
    have z := zero j
    rw [sum_insert hb, at_b, vanish j hj, mul_zero, zero_add, sum_eq_single_of_mem j hj,
      rest j hj, hit j hj, mul_one] at z
    · exact z
    · intro k hk ne
      rw [rest k hk, miss k hk j hj ne, mul_zero]
  rcases mem_insert.mp hi with rfl | ht
  · have z := zero i
    rw [sum_insert hb, at_b, sum_eq_zero (fun k hk => by rw [vanish_c k hk, zero_mul]),
      add_zero] at z
    exact (mul_eq_zero.mp z).resolve_left nz
  exact (nz (vanish_c i ht)).elim

/-- At saturation the packing payoffs are barycentric coordinates. -/
private theorem hull_of_saturation (test : Determines v s) (sz : s.card = t.card)
    (h : On v t f) (full : (t.card : ℚ) ≤ ∑ i ∈ t, value (f i) (v i)) : HullBy v t := by
  classical
  have hit (i) (hi : i ∈ t) : value (f i) (v i) = 1 := by
    apply (sum_eq_sum_iff_of_le (fun i hi => h.le i hi i)).mp _ i hi
    simpa using le_antisymm h.diagonal_le full
  have miss (i) (hi : i ∈ t) (j) (hj : j ∈ t) (ne : i ≠ j) :
      value (f i) (v j) = 0 := by
    have cap := h.cap j
    rw [← add_sum_erase _ _ hj, hit j hj] at cap
    refine le_antisymm ?_ (h.nn i hi j)
    exact (single_le_sum (f := fun k => value (f k) (v j))
      (fun k hk => h.nn k (mem_of_mem_erase hk) j)
      (mem_erase.mpr ⟨ne, hi⟩)).trans (by linarith)
  have det := full_of_peaks test sz hit miss
  intro j
  have interp (g : Gamble Φ ℚ) :
      value g (v j) = ∑ i ∈ t, value (f i) (v j) * value g (v i) := by
    let y := g + (-1 : ℚ) • (∑ i ∈ t, value g (v i) • f i)
    have e (k) : value y (v k) =
        value g (v k) - ∑ i ∈ t, value (f i) (v k) * value g (v i) := by
      simp only [y, value_add, value_scale, value_sum, neg_one_mul, sub_eq_add_neg]
      exact congrArg (fun a => value g (v k) + -a) (sum_congr rfl (fun _ _ => mul_comm ..))
    apply sub_eq_zero.mp
    rw [← e]
    apply det y _ j
    intro k hk
    rw [e, sum_eq_single_of_mem k hk, hit k hk, one_mul, sub_self]
    intro i hi ne
    rw [miss i hi k hk ne, zero_mul]
  refine ⟨fun i => value (f i) (v j), fun i hi => h.nn i hi j, ?_, fun a => ?_⟩
  · simpa using (interp (1, 0)).symm
  · simpa [value] using interp (0, Finsupp.single a 1)


/-- Every minimum determining set permits independent unit payouts at
its own points. Additional points can be outside its convex hull. -/
theorem Rank.indicators {r : ℕ} (rank : Rank v r) (test : Determines v t) (sz : t.card = r) :
    ∃ f : H → Gamble Φ ℚ, ∀ i ∈ t, value (f i) (v i) = 1 ∧
      ∀ j ∈ t, j ≠ i → value (f i) (v j) = 0 := by
  classical
  have each (i) (hi : i ∈ t) : ∃ g : Gamble Φ ℚ, value g (v i) = 1 ∧
      ∀ j ∈ t, j ≠ i → value g (v j) = 0 := by
    have miss : ¬ Determines v (t.erase i) := by
      intro det
      have le := rank.2 _ det
      have lt := card_lt_card (erase_ssubset hi)
      omega
    unfold Determines at miss
    push Not at miss
    obtain ⟨g, zero, j, nz⟩ := miss
    have ne : value g (v i) ≠ 0 := by
      intro eq
      apply nz
      apply test g _ j
      intro k hk
      by_cases same : k = i
      · rwa [same]
      exact zero k (mem_erase.mpr ⟨same, hk⟩)
    refine ⟨(value g (v i))⁻¹ • g, by rw [value_scale, inv_mul_cancel₀ ne], ?_⟩
    intro k hk diff
    rw [value_scale, zero k (mem_erase.mpr ⟨diff, hk⟩), mul_zero]
  choose! f hit miss using each
  exact ⟨f, fun i hi => ⟨hit i hi, miss i hi⟩⟩

/-- Equality in the dimension bound characterizes simplex hulls.
Interior points and differently named copies of a profile do not matter. -/
theorem simplex_iff [Finite H] [Nonempty H] {r : ℕ} (rank : Rank v r) :
    (∀ p K, Centered Set.univ v p K → (r : ℚ) ≤ K + 1) ↔
      ∃ t : Finset H, t.card = r ∧ HullBy v t := by
  classical
  let _ := Fintype.ofFinite H
  constructor
  · intro lb
    obtain ⟨s, test, sz⟩ := rank.1
    obtain ⟨q, f, _, pack, center⟩ := strong v
    have h : On v univ f := ⟨fun i _ => pack.1 i, pack.2⟩
    obtain ⟨t, g, _, le, hg, high⟩ := compress test h
    have l : (r : ℚ) ≤ ∑ i ∈ t, value (g i) (v i) := by
      exact le_trans (by simpa [diagonal] using lb _ _ center) high
    have eq : t.card = r := le_antisymm (le.trans_eq sz)
      (by exact_mod_cast l.trans hg.diagonal_le)
    exact ⟨t, eq, hull_of_saturation test (sz.trans eq.symm) hg (by rwa [eq])⟩
  rintro ⟨t, sz, hull⟩ p K c
  obtain ⟨f, peak⟩ := rank.indicators hull.determines sz
  have eq (j) : ∃ q : H → ℚ, (∀ i ∈ t, 0 ≤ q i) ∧ ∑ i ∈ t, q i = 1 ∧
      ∀ i ∈ t, value (f i) (v j) = q i := by
    obtain ⟨q, nn, one, aff⟩ := hull.affine j
    refine ⟨q, nn, one, fun i hi => ?_⟩
    rw [aff, sum_eq_single_of_mem i hi, (peak i hi).1, mul_one]
    intro k hk ne
    rw [(peak i hi).2 k hk ne, mul_zero]
  choose q nn one vals using eq
  have hK := centered_nonneg c Set.univ_nonempty
  have le := peak_bound c t f v (fun i _ => ⟨i, trivial, rfl⟩)
    (fun i hi j _ => (vals j i hi).symm ▸ nn j i hi)
    (d := 1) (by positivity)
    (fun j _ => (sum_congr rfl (fun i hi => vals j i hi)).trans_le (one j).le)
  rw [sum_congr rfl (g := fun _ => (1 : ℚ)) (fun i hi => (peak i hi).1)] at le
  simpa [sz] using le

end Rati.LogicalInduction.BooleanFrontier.Dual
