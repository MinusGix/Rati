/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Quotes

/-!
# What to Believe after the Impossible Has Happened

`Surprises` shows that the prices of one day do not say what to believe if something with the price
`0` happens. But quotes for every claim given every other claim do say it, before it happens. Here
we ask what such plans look like, and how little a shock has to change.

* **`plan_iff_ladder`**: for finitely many worlds, a plan for every surprise is a ladder of beliefs.
  The second one counts only if the first fails entirely, the third only if the second fails, too.
* **`Joint.certain_stays`**: so a certainty falls only if something happens that had the price `0`,
  and **`shocks_lt`**: this can happen only a limited number of times.
* **`Joint.same_until_shock`**: nothing that happens before shows which plan somebody has.
* **`Joint.small_reserve`**: the same with small prices instead of `0`. A small share for other
  beliefs is not noticed in ordinary times and takes over after a shock. A ladder is what remains if
  each reserve is infinitely smaller than the one before.
* **`blame`**: let worlds differ in which assumptions they break, and let a plan never break more
  than it has to. What all such plans still believe after a shock is exactly what is true in every
  least explanation of it. In particular, an assumption that no least explanation breaks stays
  certain (`innocent`).

The shock may change everything else at once, since worlds that break a single assumption can differ
from the others in every way.

## Background

That conditional probabilities on finite spaces are such ladders is known; see Halpern,
*Lexicographic Probability, Conditional Probability, and Nonstandard Probability*. Least
explanations are the minimal diagnoses of Reiter's *A Theory of Diagnosis from First Principles*.

## What is not covered

The ladder, the number of shocks and blame are for finitely many worlds. With infinitely many, there
may be no first level and no end of shocks. Which least explanation to believe stays open, and so
does the list of assumptions. Finding least explanations can take long.
-/

namespace Rati.Market

open scoped BigOperators Topology
open Set Filter

/-! ## §1. What a surprise can take away -/

section Certain

variable {World Φ : Type*} {eval : World → Φ → ℝ} {both : Φ → Φ → Φ} {sure : Φ} {W : Set World}

/-- **A Belief Yields Only to Something Less Likely than Its Falsehood**: observing `C` raises the
doubt about `A` at most by the factor `1 / (price of C)`. -/
theorem Joint.doubt_le (hJ : Joint eval both sure) {x : Quotes Φ} (hx : x ∈ fitting eval both W)
    {B : Φ} (hB : (given eval W B).Nonempty) (A C : Φ) :
    (1 - x (both C B) A) * x B C ≤ 1 - x B A := by
  have h1 := price_le_of_worlds (c := .proj C - .proj (both A C) + .proj A) (r := 1)
    (fun w _ => ?_) (hJ.fitting_outlook hx hB)
  · change x B C - x B (both A C) + x B A ≤ 1 at h1
    rw [hJ.fitting_chain hx] at h1
    linarith
  · change eval w C - eval w (both A C) + eval w A ≤ 1
    rw [hJ.both]
    have h2 := mul_nonneg (sub_nonneg.mpr (hJ.mem w A).2) (sub_nonneg.mpr (hJ.mem w C).2)
    linarith

/-- **A Certainty Falls Only to the Impossible**: what is certain given `B` stays certain when `C`
is observed as well, unless `C` had the price `0`. -/
theorem Joint.certain_stays (hJ : Joint eval both sure) {x : Quotes Φ}
    (hx : x ∈ fitting eval both W) {B : Φ} (hB : (given eval W B).Nonempty) {A C : Φ}
    (hA : x B A = 1) (hC : x B C ≠ 0) : x (both C B) A = 1 := by
  have h1 := hJ.doubt_le hx hB A C
  rw [hA, sub_self] at h1
  have h2 : 0 < x B C := (hJ.fitting_mem hx B C).1.lt_of_ne' hC
  have h3 := (hJ.fitting_mem hx (both C B) A).2
  by_contra h
  exact absurd h1 (not_le.mpr (mul_pos (sub_pos.mpr (lt_of_le_of_ne h3 h)) h2))

/-- **Nothing before the Shock Shows What Comes after It**: if two systems of quotes agree on what
is believed now, they agree given everything that has a positive price now. -/
theorem Joint.same_until_shock (hJ : Joint eval both sure) {x y : Quotes Φ}
    (hx : x ∈ fitting eval both W) (hy : y ∈ fitting eval both W) (hxy : x sure = y sure) {B : Φ}
    (hB : x sure B ≠ 0) : x B = y B := by
  have hs : ∀ (w : World) (A : Φ), eval w (both B sure) = eval w B := fun w _ => by
    rw [hJ.both, hJ.sure, mul_one]
  funext A
  have h1 := hJ.fitting_chain hx sure A B
  have h2 := hJ.fitting_chain hy sure A B
  rw [hJ.fitting_congr hx fun w _ => hs w A] at h1
  rw [hJ.fitting_congr hy fun w _ => hs w A, ← hxy, h1] at h2
  exact mul_right_cancel₀ hB h2

/-- The ordinary prices `p` with a share `ε` kept in reserve for other prices `r`. -/
def reserve (ε : ℝ) (p r : Φ → ℝ) : Φ → ℝ := (1 - ε) • p + ε • r

/-- **A Small Reserve**: as long as what happens had an ordinary price well above `ε`, the reserve
is not noticed. If something happens whose ordinary price is far below `ε` times its price in the
reserve, the reserve takes over. -/
theorem Joint.small_reserve (hJ : Joint eval both sure) {p r : Φ → ℝ} (hp : p ∈ outlook eval W)
    (hr : r ∈ outlook eval W) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (E A : Φ) :
    (0 < p E → |ratio both (reserve ε p r) E A - ratio both p E A| ≤ ε / ((1 - ε) * p E)) ∧
    (0 < r E → |ratio both (reserve ε p r) E A - ratio both r E A| ≤ p E / (ε * r E)) := by
  have hmem : ∀ {q : Φ → ℝ}, q ∈ outlook eval W → 0 ≤ q (both A E) ∧ q (both A E) ≤ q E ∧
      q E ≤ 1 := fun {q} hq => ⟨(outlook_mem hJ.mem hq _).1, price_mono (fun w _ => by
        rw [hJ.both]
        exact mul_le_of_le_one_left (hJ.mem w E).1 (hJ.mem w A).2) hq, (outlook_mem hJ.mem hq _).2⟩
  obtain ⟨p0, pE, p1⟩ := hmem hp
  obtain ⟨r0, rE, r1⟩ := hmem hr
  have h2 : 0 < 1 - ε := sub_pos.mpr h1
  simp only [ratio, reserve, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro hE
    have hD : 0 < (1 - ε) * p E + ε * r E :=
      add_pos_of_pos_of_nonneg (mul_pos h2 hE) (mul_nonneg h0.le (r0.trans rE))
    have h3 : ((1 - ε) * p (both A E) + ε * r (both A E)) / ((1 - ε) * p E + ε * r E) -
        p (both A E) / p E = ε * (r (both A E) * p E - p (both A E) * r E) /
          (((1 - ε) * p E + ε * r E) * p E) := by
      field_simp
      ring
    rw [h3, abs_div, abs_of_pos (mul_pos hD hE), div_le_div_iff₀ (mul_pos hD hE) (mul_pos h2 hE),
      abs_mul, abs_of_pos h0]
    have h4 : |r (both A E) * p E - p (both A E) * r E| ≤ p E := abs_le.mpr
      ⟨by nlinarith, by nlinarith⟩
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg h0.le (mul_pos h2 hE).le)
    have h6 := mul_nonneg h0.le (mul_nonneg (mul_nonneg h0.le (r0.trans rE)) hE.le)
    nlinarith
  · intro hE
    have hD : 0 < (1 - ε) * p E + ε * r E :=
      add_pos_of_nonneg_of_pos (mul_nonneg h2.le (p0.trans pE)) (mul_pos h0 hE)
    have h3 : ((1 - ε) * p (both A E) + ε * r (both A E)) / ((1 - ε) * p E + ε * r E) -
        r (both A E) / r E = (1 - ε) * (p (both A E) * r E - r (both A E) * p E) /
          (((1 - ε) * p E + ε * r E) * r E) := by
      field_simp
      ring
    rw [h3, abs_div, abs_of_pos (mul_pos hD hE), div_le_div_iff₀ (mul_pos hD hE) (mul_pos h0 hE),
      abs_mul, abs_of_pos h2]
    have h7 := p0.trans pE
    have h4 : |p (both A E) * r E - r (both A E) * p E| ≤ p E * r E := abs_le.mpr
      ⟨by nlinarith, by nlinarith⟩
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg h2.le (mul_pos h0 hE).le)
    have h6 : 0 ≤ (1 - ε) * (p E * p E * r E) := by positivity
    have h8 : 0 ≤ ε * ε * (p E * r E * r E) := by positivity
    nlinarith

end Certain

/-! ## §2. Ladders -/

section Ladder

variable {World : Type*}

/-- The worlds of `B` with the lowest level. -/
def front (level : World → ℕ) (B : Finset World) : Finset World :=
  B.filter fun w => ∀ v ∈ B, level w ≤ level v

theorem mem_front {level : World → ℕ} {B : Finset World} {w : World} :
    w ∈ front level B ↔ w ∈ B ∧ ∀ v ∈ B, level w ≤ level v := Finset.mem_filter

theorem front_subset (level : World → ℕ) (B : Finset World) : front level B ⊆ B :=
  Finset.filter_subset _ _

theorem front_nonempty (level : World → ℕ) {B : Finset World} (hB : B.Nonempty) :
    (front level B).Nonempty := by
  obtain ⟨w, hw, h⟩ := B.exists_min_image level hB
  exact ⟨w, Finset.mem_filter.mpr ⟨hw, h⟩⟩

variable [DecidableEq World]

/-- Each world has a level and a weight. Given `B`, only the worlds in `B` with the lowest level
count, in proportion to their weights. -/
noncomputable def ladder (level : World → ℕ) (mass : World → ℝ) : Quotes (Finset World) :=
  fun B A => (∑ w ∈ front level B ∩ A, mass w) / ∑ w ∈ front level B, mass w

/-- Given `B`, a claim has the price `0` exactly if it is false in the lowest worlds of `B`. -/
theorem ladder_eq_zero (level : World → ℕ) {mass : World → ℝ} (hmass : ∀ w, 0 < mass w)
    {B : Finset World} (hB : B.Nonempty) (A : Finset World) :
    ladder level mass B A = 0 ↔ ∀ w ∈ front level B, w ∉ A := by
  have h1 := Finset.sum_pos (fun w _ => hmass w) (front_nonempty level hB)
  rw [ladder, div_eq_zero_iff, or_iff_left h1.ne', Finset.sum_eq_zero_iff_of_nonneg
    fun w _ => (hmass w).le]
  simp only [Finset.mem_inter, (hmass _).ne', imp_false, not_and]

/-- For finitely many worlds, a claim is the set of worlds in which it is true. -/
def truth (w : World) (A : Finset World) : ℝ := if w ∈ A then 1 else 0

theorem given_truth {B : Finset World} (hB : B.Nonempty) :
    (given truth (univ : Set World) B).Nonempty := by
  obtain ⟨w, hw⟩ := hB
  exact ⟨w, mem_univ w, by simp [truth, hw]⟩

variable [Fintype World]

theorem truth_joint : Joint (truth : World → Finset World → ℝ) (· ∩ ·) Finset.univ where
  mem w A := by
    unfold truth
    split_ifs <;> simp
  both w A B := by
    simp only [truth, Finset.mem_inter, ite_and]
    split_ifs <;> simp
  sure w := by simp [truth]

/-- All quotes that fit if no world has been ruled out. They contain a plan for every surprise. -/
noncomputable def plans (World : Type*) [Fintype World] [DecidableEq World] :
    Set (Quotes (Finset World)) := fitting truth (· ∩ ·) univ

/-- Every ladder is a plan: it is what remains if each level is infinitely less likely than the
one before. -/
theorem ladder_mem [Nonempty World] (level : World → ℕ) {mass : World → ℝ}
    (hmass : ∀ w, 0 < mass w) : ladder level mass ∈ plans World := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let Z : ℕ → ℝ := fun n => ∑ w, ε n ^ level w * mass w
  have hpos : ∀ n w, 0 < ε n ^ level w * mass w := fun n w =>
    mul_pos (pow_pos (hε n) _) (hmass w)
  have hZ : ∀ n, 0 < Z n := fun n => Finset.sum_pos (fun w _ => hpos n w) Finset.univ_nonempty
  let p : ℕ → Finset World → ℝ := fun n => ∑ w, (ε n ^ level w * mass w / Z n) • truth w
  have hp : ∀ n A, p n A = (∑ w ∈ A, ε n ^ level w * mass w) / Z n := fun n A => by
    simp only [p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, truth, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_div]
  have hmem : ∀ n, p n ∈ outlook truth (univ : Set World) ∩ alive truth univ := fun n => by
    refine ⟨outlook_convex.sum_mem (fun w _ => (div_pos (hpos n w) (hZ n)).le) ?_ fun w _ =>
      subset_closedConvexHull ⟨w, mem_univ w, rfl⟩, ?_⟩
    · rw [← Finset.sum_div, div_self (hZ n).ne']
    · rintro A ⟨w, -, hw⟩
      rw [hp]
      refine div_pos (Finset.sum_pos (fun v _ => hpos n v) ⟨w, ?_⟩) (hZ n)
      by_contra h
      simp [truth, h] at hw
  refine mem_closure_of_tendsto (f := fun n => ratio (· ∩ ·) (p n)) (b := atTop)
    (tendsto_pi_nhds.mpr fun B => tendsto_pi_nhds.mpr fun A => ?_)
    (.of_forall fun n => ⟨p n, hmem n, rfl⟩)
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [ladder, front, ratio, hp]
  obtain ⟨b, hb⟩ := front_nonempty level hB
  obtain ⟨hbB, hmin⟩ := mem_front.mp hb
  -- Divide by the largest power of `ε` that is left.
  let f : Finset World → ℝ → ℝ := fun C e => ∑ w ∈ C, e ^ (level w - level b) * mass w
  have hf : ∀ C, C ⊆ B → ∀ n, ∑ w ∈ C, ε n ^ level w * mass w = ε n ^ level b * f C (ε n) :=
    fun C hC n => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (hmin w (hC hw))]
  have hf0 : ∀ C, C ⊆ B → f C 0 = ∑ w ∈ front level B ∩ C, mass w := fun C hC => by
    have h1 : front level B ∩ C = C.filter fun w => level w = level b := by
      ext w
      simp only [mem_front, Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun h => ⟨h.2, le_antisymm (h.1.2 b hbB) (hmin w h.1.1)⟩, fun h =>
        ⟨⟨hC h.1, fun v hv => h.2 ▸ hmin v hv⟩, h.1⟩⟩
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w hw => ?_
    have h2 := hmin w (hC hw)
    split_ifs with h
    · rw [h, Nat.sub_self, pow_zero, one_mul]
    · rw [zero_pow (by omega), zero_mul]
  have hcont : ∀ C, Continuous (f C) := fun C => by fun_prop
  have hratio : ∀ n, ratio (· ∩ ·) (p n) B A = f (A ∩ B) (ε n) / f B (ε n) := fun n => by
    rw [ratio, hp, hp, div_div_div_cancel_right₀ (hZ n).ne', hf _ Finset.inter_subset_right,
      hf B subset_rfl, mul_div_mul_left _ _ (pow_pos (hε n) _).ne']
  have hB0 : f B 0 = ∑ w ∈ front level B, mass w := by
    rw [hf0 B subset_rfl, Finset.inter_eq_left.mpr (front_subset level B)]
  have hA0 : f (A ∩ B) 0 = ∑ w ∈ front level B ∩ A, mass w := by
    rw [hf0 _ Finset.inter_subset_right]
    congr 1
    ext w
    simp only [mem_front, Finset.mem_inter]
    tauto
  simp only [hratio]
  have h0 : f B 0 ≠ 0 := by
    rw [hB0]
    exact (Finset.sum_pos (fun w _ => hmass w) (front_nonempty level hB)).ne'
  have hlim := (((hcont (A ∩ B)).tendsto 0).comp hε0).div (((hcont B).tendsto 0).comp hε0) h0
  rw [hA0, hB0] at hlim
  exact hlim

/-! ### Every plan is a ladder -/

variable {x : Quotes (Finset World)}

theorem plan_sum (hx : x ∈ plans World) (B A : Finset World) : x B A = ∑ w ∈ A, x B {w} := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · have h : ∀ C, x ∅ C = 0 := truth_joint.fitting_eq_zero hx (by
      rintro ⟨w, -, hw⟩
      simp [truth] at hw)
    simp only [h, Finset.sum_const_zero]
  have h1 := price_eq_of_worlds (c := .proj A - ∑ w ∈ A, .proj {w}) (r := 0) (fun v _ => ?_)
    (truth_joint.fitting_outlook hx (given_truth hB))
  · simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply] at h1
    exact sub_eq_zero.mp h1
  · simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply, truth,
      Finset.mem_singleton, Finset.sum_ite_eq, sub_self]

theorem plan_self (hx : x ∈ plans World) {B : Finset World} (hB : B.Nonempty) : x B B = 1 :=
  price_eq_of_worlds (c := .proj B) (W := given truth univ B) (fun w hw => by
    by_contra h
    have h1 : w ∉ B := fun h2 => h (by simp [truth, h2])
    exact absurd hw.2 (by simp [truth, h1])) (truth_joint.fitting_outlook hx (given_truth hB))

open Classical in
/-- What is left when all worlds that have a positive price are taken away, `k` times. -/
noncomputable def rest (x : Quotes (Finset World)) : ℕ → Finset World
  | 0 => Finset.univ
  | k + 1 => (rest x k).filter fun w => x (rest x k) {w} = 0

omit [DecidableEq World] in
theorem rest_anti (x : Quotes (Finset World)) : Antitone (rest x) :=
  antitone_nat_of_succ_le fun _ => Finset.filter_subset _ _

theorem rest_card (hx : x ∈ plans World) (k : ℕ) :
    rest x k = ∅ ∨ (rest x k).card + k ≤ Fintype.card World := by
  induction k with
  | zero => exact .inr (Finset.card_le_univ _)
  | succ k ih =>
    rcases (rest x k).eq_empty_or_nonempty with h | h
    · exact .inl (Finset.subset_empty.mp (h ▸ rest_anti x k.le_succ))
    have h1 : rest x (k + 1) ⊂ rest x k := by
      refine Finset.filter_ssubset.mpr ?_
      by_contra hall
      push Not at hall
      have h2 := plan_self hx h
      rw [plan_sum hx, Finset.sum_eq_zero hall] at h2
      exact zero_ne_one h2
    have h2 := Finset.card_lt_card h1
    have h3 := ih.resolve_left h.ne_empty
    exact .inr (by omega)

theorem rest_last (hx : x ∈ plans World) : rest x (Fintype.card World) = ∅ :=
  (rest_card hx _).elim id fun h => Finset.card_eq_zero.mp (by omega)

/-- **Every Plan Is a Ladder**: quotes for finitely many worlds fit if and only if each world has a
level and a weight, and given `B` only the lowest worlds in `B` count. So behind what one believes
there is a second belief that says what to think if the first fails entirely, then a third, and so
on, and nothing else. -/
theorem plan_iff_ladder [Nonempty World] : x ∈ plans World ↔ ∃ (level : World → ℕ)
    (mass : World → ℝ), (∀ w, level w < Fintype.card World) ∧ (∀ w, 0 < mass w) ∧
      x = ladder level mass := by
  refine ⟨fun hx => ?_, fun ⟨level, mass, _, hmass, h⟩ => h ▸ ladder_mem level hmass⟩
  classical
  have hcard : 0 < Fintype.card World := Fintype.card_pos
  have hex : ∀ w, ∃ k, w ∉ rest x (k + 1) := fun w => ⟨Fintype.card World - 1, by
    rw [Nat.sub_add_cancel hcard, rest_last hx]
    exact Finset.notMem_empty w⟩
  let level : World → ℕ := fun w => Nat.find (hex w)
  have hout : ∀ w, w ∉ rest x (level w + 1) := fun w => Nat.find_spec (hex w)
  have hin : ∀ w k, k ≤ level w → w ∈ rest x k := fun w k hk => by
    cases k with
    | zero => exact Finset.mem_univ w
    | succ k => exact not_not.mp (Nat.find_min (hex w) hk)
  have hzero : ∀ w k, k < level w → x (rest x k) {w} = 0 := fun w k hk =>
    (Finset.mem_filter.mp (hin w (k + 1) hk)).2
  let mass : World → ℝ := fun w => x (rest x (level w)) {w}
  have hmass : ∀ w, 0 < mass w := fun w =>
    (truth_joint.fitting_mem hx _ _).1.lt_of_ne' fun h =>
      hout w (Finset.mem_filter.mpr ⟨hin w _ le_rfl, h⟩)
  refine ⟨level, mass, fun w => ?_, hmass, funext fun B => funext fun A => ?_⟩
  · have h1 : level w ≤ Fintype.card World - 1 := Nat.find_min' (hex w) (by
      rw [Nat.sub_add_cancel hcard, rest_last hx]
      exact Finset.notMem_empty w)
    omega
  rcases B.eq_empty_or_nonempty with rfl | hB
  · rw [truth_joint.fitting_eq_zero hx (by rintro ⟨w, -, hw⟩; simp [truth] at hw)]
    simp [ladder, front]
  obtain ⟨b, hb⟩ := front_nonempty level hB
  obtain ⟨hbB, hmin⟩ := mem_front.mp hb
  have hBk : B ∩ rest x (level b) = B := Finset.inter_eq_left.mpr fun w hw =>
    hin w _ (hmin w hw)
  have hsum : ∀ C, C ⊆ B → x (rest x (level b)) C = ∑ w ∈ front level B ∩ C, mass w :=
    fun C hC => by
      rw [plan_sum hx]
      refine (Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right (fun w hw => ?_)
        fun w hw => ?_).symm
      · obtain ⟨hwC, hw'⟩ := Finset.mem_sdiff.mp hw
        refine hzero w _ (lt_of_le_of_ne (hmin w (hC hwC)) fun h => hw' (Finset.mem_inter.mpr
          ⟨mem_front.mpr ⟨hC hwC, fun v hv => h ▸ hmin v hv⟩, hwC⟩))
      · have h1 : level w = level b := by
          obtain ⟨h2, h3⟩ := mem_front.mp (Finset.mem_inter.mp hw).1
          exact le_antisymm (h3 b hbB) (hmin w h2)
        simp only [mass, h1]
  have h1 := truth_joint.fitting_chain hx (rest x (level b)) A B
  simp only [hBk] at h1
  have h2 : x (rest x (level b)) B = ∑ w ∈ front level B, mass w := by
    rw [hsum B subset_rfl, Finset.inter_eq_left.mpr (front_subset level B)]
  have h3 : x (rest x (level b)) (A ∩ B) = ∑ w ∈ front level B ∩ A, mass w := by
    rw [hsum _ Finset.inter_subset_right]
    congr 1
    ext w
    simp only [mem_front, Finset.mem_inter]
    tauto
  have h4 : 0 < ∑ w ∈ front level B, mass w :=
    Finset.sum_pos (fun w _ => hmass w) (front_nonempty level hB)
  rw [ladder, eq_div_iff h4.ne', ← h2, ← h1, h3]

/-! ## §3. Shocks -/

open Classical in
/-- **Shocks Run Out**: along any course of observations, something with the price `0` happens fewer
times than there are worlds. Each time a whole level of certainties falls, for good. -/
theorem shocks_lt [Nonempty World] (hx : x ∈ plans World) {B : ℕ → Finset World}
    (hanti : Antitone B) (hB : ∀ n, (B n).Nonempty) (n : ℕ) :
    ((Finset.range n).filter fun i => x (B i) (B (i + 1)) = 0).card < Fintype.card World := by
  obtain ⟨level, mass, hlt, hmass, rfl⟩ := plan_iff_ladder.mp hx
  have h1 : ∀ w ∈ B n, ((Finset.range n).filter fun i =>
      ladder level mass (B i) (B (i + 1)) = 0).card ≤ level w := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro w hw
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h0
      · rw [Finset.card_insert_of_notMem (by simp)]
        obtain ⟨v, hv⟩ := front_nonempty level (hB n)
        obtain ⟨hvB, hmin⟩ := mem_front.mp hv
        refine (Nat.succ_le_succ (ih v hvB)).trans (Nat.succ_le_of_lt ?_)
        refine lt_of_le_of_ne (hmin w (hanti n.le_succ hw)) fun h => ?_
        exact (ladder_eq_zero level hmass (hB n) _).mp h0 w (mem_front.mpr
          ⟨hanti n.le_succ hw, fun u hu => h ▸ hmin u hu⟩) hw
      · exact ih w (hanti n.le_succ hw)
  obtain ⟨w, hw⟩ := hB n
  exact (h1 w hw).trans_lt (hlt w)

/-! ## §4. Blame -/

section Blame

variable {S : Type*} (broken : World → Finset S)

/-- A plan is **careful** if it never gives up more than necessary: a world that breaks some
assumptions has the price `0` as long as a world that breaks only some of these is possible. -/
def Careful (x : Quotes (Finset World)) : Prop :=
  x ∈ plans World ∧ ∀ (B : Finset World), ∀ v ∈ B, ∀ w ∈ B, broken v ⊂ broken w → x B {w} = 0

/-- `w` is a **least explanation** of `B`: no world in `B` breaks only some of what `w` breaks. -/
def Least (B : Finset World) (w : World) : Prop := w ∈ B ∧ ∀ v ∈ B, ¬broken v ⊂ broken w

/-- **Blame**: after a shock, a claim is certain in every careful plan if and only if it is true in
every least explanation. -/
theorem blame [Nonempty World] {B : Finset World} (hB : B.Nonempty)
    (A : Finset World) :
    (∀ x, Careful broken x → x B A = 1) ↔ ∀ w, Least broken B w → w ∈ A := by
  classical
  refine ⟨fun h w hw => ?_, fun h x hx => ?_⟩
  · by_contra hwA
    let level : World → ℕ := fun v =>
      (broken v).card + if broken v ⊆ broken w then 0 else (broken w).card + 1
    have hone : ∀ _ : World, (0 : ℝ) < 1 := fun _ => one_pos
    have hlevel : ∀ u v, broken u ⊂ broken v → level u < level v := fun u v huv => by
      have h1 := Finset.card_lt_card huv
      simp only [level]
      split_ifs with h2 h3 h3
      · omega
      · omega
      · exact absurd (huv.subset.trans h3) h2
      · omega
    have hw1 : w ∈ front level B := mem_front.mpr ⟨hw.1, fun v hv => by
      simp only [level, subset_rfl, ite_true]
      split_ifs with h2
      · rw [(h2.eq_or_ssubset).resolve_right (hw.2 v hv)]
      · omega⟩
    have h1 := h (ladder level fun _ => 1) ⟨ladder_mem level hone, fun C u hu v hv huv =>
      (ladder_eq_zero level hone ⟨u, hu⟩ _).mpr fun z hz hzv => by
        rw [Finset.mem_singleton.mp hzv] at hz
        exact absurd ((mem_front.mp hz).2 u hu) (not_le.mpr (hlevel u v huv))⟩
    have h2 : (∑ v ∈ front level B ∩ A, (1 : ℝ)) < ∑ v ∈ front level B, (1 : ℝ) :=
      Finset.sum_lt_sum_of_subset Finset.inter_subset_left hw1
        (fun h3 => hwA (Finset.mem_inter.mp h3).2) one_pos fun _ _ _ => zero_le_one
    rw [ladder, div_eq_one_iff_eq (by positivity [Finset.card_pos.mpr ⟨w, hw1⟩])] at h1
    exact h2.ne h1
  · have h1 : ∀ w ∉ A, x B {w} = 0 := fun w hw => by
      by_cases hwB : w ∈ B
      · by_contra h2
        exact hw (h w ⟨hwB, fun v hv hvw => h2 (hx.2 B v hv w hwB hvw)⟩)
      · exact price_eq_of_worlds (c := .proj {w}) (W := given truth univ B) (r := 0) (fun u hu => by
          have h2 : u ∈ B := by
            by_contra h3
            exact absurd hu.2 (by simp [truth, h3])
          have h3 : u ≠ w := fun h3 => hwB (h3 ▸ h2)
          simp [truth, h3]) (truth_joint.fitting_outlook hx.1 (given_truth hB))
    have h2 : x B Finset.univ = 1 := price_eq_of_worlds (c := .proj Finset.univ)
      (W := given truth univ B) (fun u _ => by simp [truth])
      (truth_joint.fitting_outlook hx.1 (given_truth hB))
    rw [← h2, plan_sum hx.1, plan_sum hx.1 B Finset.univ]
    exact Finset.sum_subset (Finset.subset_univ A) fun w _ => h1 w

/-- An assumption that no least explanation breaks stays certain, whatever careful plan one has. -/
theorem innocent [DecidableEq S] [Nonempty World] {B : Finset World}
    (hB : B.Nonempty) {s : S} (hs : ∀ w, Least broken B w → s ∉ broken w)
    {x : Quotes (Finset World)} (hx : Careful broken x) :
    x B (Finset.univ.filter fun w => s ∉ broken w) = 1 :=
  (blame broken hB _).mpr (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, hs w hw⟩) x hx

end Blame

end Ladder

end Rati.Market
