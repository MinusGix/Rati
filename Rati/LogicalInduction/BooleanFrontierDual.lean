/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BooleanFrontier
import Rati.Math.RationalStiemke

/-!
# Exact duality for one-day depth

Take finitely many plausible worlds, arbitrarily many rational claims, and
all portfolios. Choose quotes to minimize the largest possible gain at risk
one. The optimal bound plus one equals a packing maximum. Assign one affine
gamble to each world, nonnegative in every world, with total payoff at most
one everywhere. Maximize the sum of the payoffs in the assigned worlds.
Both a price and a packing attain equality. Products need not replicate.

The proof constructs nonnegative weights q of total mass at most D, and a
nonnegative residual vector xᵢ for each world i, so that
  ∑ⱼ (qⱼ − xᵢⱼ) f(j) = f(i)
for every affine payoff f. Normalizing q gives a price of depth D − 1.
Finite elimination gives a fixed finite set of packings whose diagonal
values test feasibility for every D at once.
-/

namespace Rati.LogicalInduction.BooleanFrontier.Dual

open Finset
open Universal (Centered)

variable {H Φ : Type} [Fintype H] (v : H → Φ → ℚ)

/-- All gambles may be paid together out of one unit, whatever happens. -/
def Packing (f : H → Gamble Φ ℚ) : Prop :=
  (∀ i j, 0 ≤ value (f i) (v j)) ∧ ∀ j, ∑ i, value (f i) (v j) ≤ 1

/-- Payoff of each gamble in the world assigned to it. -/
def diagonal (f : H → Gamble Φ ℚ) : ℚ := ∑ i, value (f i) (v i)

/-- Price at the mean of the selected profiles. -/
def quote (q : H → ℚ) : Φ → ℚ := fun a => ∑ i, q i * v i a

private theorem barycentric (q : H → ℚ) (one : ∑ i, q i = 1)
    (g : Gamble Φ ℚ) : value g (quote v q) = ∑ i, q i * value g (v i) := by
  simp only [value, Finsupp.sum, quote, mul_add, sum_add_distrib, ← sum_mul, one, one_mul]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [Nonempty H]

theorem weak {K : ℚ} {p : Φ → ℚ} (c : Centered Set.univ v p K)
    {f : H → Gamble Φ ℚ} (feasible : Packing v f) : diagonal v f ≤ K + 1 := by
  have hK := centered_nonneg c Set.univ_nonempty
  simpa [diagonal] using peak_bound c univ f v (fun i _ => ⟨i, trivial, rfl⟩)
    (fun i _ w _ => feasible.1 i w) (d := 1) (by positivity) (fun w _ => feasible.2 w)

/-- Weights and one excess mass vector per world give a uniform bound. -/
private theorem of_weights (D : ℚ) (q : H → ℚ) (x : H → H → ℚ)
    (hq : ∀ i, 0 ≤ q i) (hx : ∀ i j, 0 ≤ x i j) (budget : ∑ j, q j ≤ D)
    (eq : ∀ i g, (∑ j, q j * value g (v j)) = value g (v i) + ∑ j, x i j * value g (v j)) :
    ∃ p, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ Centered Set.univ v (quote v p) (D - 1) := by
  let S := ∑ j, q j
  have pos : 0 < S := by
    let i := Classical.arbitrary H
    have e := eq i (1, 0)
    simp only [value_cash, mul_one] at e
    dsimp only [S]
    rw [e]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun j _ => hx i j)
  let p := fun i => q i / S
  have one : ∑ i, p i = 1 := by
    simp only [p, ← sum_div]
    exact div_self pos.ne'
  refine ⟨p, fun i => div_nonneg (hq i) pos.le, one, centered_iff.mpr ?_⟩
  intro g hn i _
  have nn (j) := hn j trivial
  rw [sub_add_cancel, barycentric v p one]
  have ep : ∑ j, p j * value g (v j) = (∑ j, q j * value g (v j)) / S := by
    simp only [p, div_mul_eq_mul_div, sum_div]
  calc
    value g (v i) ≤ ∑ j, q j * value g (v j) := by
      rw [eq i g]
      exact le_add_of_nonneg_right (sum_nonneg fun j _ => mul_nonneg (hx i j) (nn j))
    _ = S * ∑ j, p j * value g (v j) := by rw [ep, mul_div_cancel₀ _ pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right budget
      (sum_nonneg fun j _ => mul_nonneg (div_nonneg (hq j) pos.le) (nn j))

section Program

variable {J : Type} [Fintype J] (b : J → Gamble Φ ℚ)

/-- Variables are indexed by (none,j) for qⱼ and (some i,j) for xᵢⱼ.
One extra inequality bounds the total mass of q. -/
private noncomputable def matrix : Option H × H → Option (H × J) → ℚ
  | (none, _), none => -1
  | (some _, _), none => 0
  | (none, j), some (_, a) => value (b a) (v j)
  | (some i, j), some (u, a) => by
    classical
    exact if u = i then -(value (b a) (v j)) else 0

private def rhs (D : ℚ) : Option (H × J) → ℚ
  | none => -D
  | some (i, a) => value (b a) (v i)

omit [Nonempty H] [Fintype J] in
private theorem extract_primal (D : ℚ) (z : Option H × H → ℚ)
    (ok : ∀ k, rhs v b D k ≤ ∑ a, z a * matrix v b a k) :
    (∑ j, z (none,j)) ≤ D ∧ ∀ i a,
      value (b a) (v i) ≤ (∑ j, z (none,j) * value (b a) (v j)) -
        ∑ j, z (some i,j) * value (b a) (v j) := by
  classical
  constructor
  · simpa [Fintype.sum_prod_type, Fintype.sum_option, matrix, rhs] using ok none
  · intro i a
    simpa [Fintype.sum_prod_type_right, Fintype.sum_option, matrix, rhs, mul_ite,
      sum_add_distrib, sub_eq_add_neg] using ok (some (i,a))

omit [Nonempty H] in
private theorem extract_dual (y : Option (H × J) → ℚ) (hy : ∀ k, 0 ≤ y k)
    (col : ∀ a, ∑ k, y k * matrix v b a k ≤ 0) :
    ∃ f : H → Gamble Φ ℚ, Packing v f ∧
      ∀ D, diagonal v f ≤ D → ∑ k, y k * rhs v b D k ≤ 0 := by
  classical
  let g := fun i => ∑ a, y (some (i,a)) • b a
  have nn (i j) : 0 ≤ value (g i) (v j) := by
    simpa [g, value_sum, value_scale, Fintype.sum_option, Fintype.sum_prod_type_right,
      matrix, mul_ite] using col (some i,j)
  have cap (j) : ∑ i, value (g i) (v j) ≤ y none := by
    have h := col (none,j)
    rw [Fintype.sum_option, Fintype.sum_prod_type] at h
    simpa [g, value_sum, value_scale, matrix, neg_add_le_iff_le_add] using h
  let f := fun i => (y none)⁻¹ • g i
  have hn := hy none
  have val (i j) : value (f i) (v j) = (y none)⁻¹ * value (g i) (v j) := value_scale ..
  have rem (i) : y none * value (f i) (v i) = value (g i) (v i) := by
    rw [val]
    rcases hn.eq_or_lt with z | pos
    · have le : value (g i) (v i) ≤ y none :=
        (single_le_sum (f := fun j => value (g j) (v i)) (fun j _ => nn j i) (mem_univ i)).trans
          (cap i)
      rw [← z, zero_mul]
      exact le_antisymm (nn i i) (le.trans z.ge)
    · exact mul_inv_cancel_left₀ pos.ne' _
  refine ⟨f, ⟨fun i j => by rw [val]; exact mul_nonneg (inv_nonneg.mpr hn) (nn i j),
    fun j => ?_⟩, fun D enough => ?_⟩
  · simp only [val, ← mul_sum]
    rcases hn.eq_or_lt with z | pos
    · simp [← z]
    · simpa using (inv_mul_le_iff₀ pos).mpr
        (show (∑ i, value (g i) (v j)) ≤ y none * 1 by simpa using cap j)
  · have le := mul_le_mul_of_nonneg_left enough hn
    simp only [diagonal, mul_sum, rem, g, value_sum, value_scale] at le
    simp only [Fintype.sum_option, Fintype.sum_prod_type, rhs, mul_neg]
    linarith

end Program

/-- All candidate depth bounds can be tested against the same finite
collection of rational packings, even for an infinite claim language. -/
theorem finite_tests :
    ∃ t : Finset (H → Gamble Φ ℚ), t.Nonempty ∧ (∀ f ∈ t, Packing v f) ∧
      ∀ D, (∀ f ∈ t, diagonal v f ≤ D) →
        ∃ p, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ Centered Set.univ v (quote v p) (D - 1) := by
  classical
  obtain ⟨t, _, test⟩ := Rati.Math.Stiemke.finite_test (univ : Finset H)
    (fun g : Gamble Φ ℚ => fun i => value g (v i))
  let b : (↥t × Bool) → Gamble Φ ℚ :=
    fun c => if c.2 then c.1.val else (-1 : ℚ) • c.1.val
  obtain ⟨y, nn, col, eliminate⟩ := Rati.Math.rational_farkas_bank (matrix v b)
  choose f feas cert using fun i => extract_dual v b (y i) (nn i) (col i)
  let blank := fun _ : H => ((0, 0) : Gamble Φ ℚ)
  refine ⟨insert blank (univ.image f), insert_nonempty .., fun g hg => ?_, fun D hD => ?_⟩
  · rcases mem_insert.mp hg with rfl | hole
    · simp [blank, Packing]
    obtain ⟨i, _, rfl⟩ := mem_image.mp hole
    exact feas i
  obtain ⟨z, hz, hfit⟩ := eliminate (rhs v b D) fun i =>
    cert i D (hD _ (mem_insert_of_mem (mem_image_of_mem f (mem_univ i))))
  obtain ⟨cap, rows⟩ := extract_primal v b D z hfit
  refine of_weights v D (fun j => z (none, j)) (fun i j => z (some i, j))
    (fun j => hz _) (fun i j => hz _) cap ?_
  intro i
  let μ := fun j => z (none,j) - z (some i,j) - if j = i then 1 else 0
  have eq (g) : ∑ j, μ j * value g (v j) =
      (∑ j, z (none,j) * value g (v j)) -
        (∑ j, z (some i,j) * value g (v j)) - value g (v i) := by
    simp [μ, sub_mul, ite_mul, sum_sub_distrib]
  have all : ∀ g, ∑ j, μ j * value g (v j) = 0 := by
    apply test μ
    intro g hg
    have pos := rows i (⟨g, hg⟩, true)
    have neg := rows i (⟨g, hg⟩, false)
    simp only [b, Bool.false_eq_true, ↓reduceIte, value_scale, neg_one_mul, mul_neg,
      sum_neg_distrib] at pos neg
    rw [eq]
    linarith
  intro g
  linarith [all g, eq g]

/-- Both sides attain equality at rational values. Testing all portfolios
at the certified quote and testing all packings at a price are dual. -/
theorem strong :
    ∃ (q : H → ℚ) (f : H → Gamble Φ ℚ),
      ((∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1) ∧ Packing v f ∧
      Centered Set.univ v (quote v q) (diagonal v f - 1) := by
  obtain ⟨t, ht, pack, solve⟩ := finite_tests v
  obtain ⟨f, hf, high⟩ := exists_max_image t (diagonal v) ht
  obtain ⟨p, hp, one, c⟩ := solve _ high
  exact ⟨p, f, ⟨hp, one⟩, pack f hf, c⟩

theorem depth_iff (K : ℚ) :
    (∃ p, Centered Set.univ v p K) ↔
      ∀ f, Packing v f → diagonal v f ≤ K + 1 := by
  constructor
  · rintro ⟨_, c⟩ _ feasible
    exact weak v c feasible
  intro h
  obtain ⟨p, f, _, pack, c⟩ := strong v
  exact ⟨_, fun a risk i hi => (c a risk i hi).trans (by linarith [h f pack])⟩


/-- Each state-contingent unit payoff can be replicated. -/
def Atoms : Prop :=
  ∀ i, ∃ g : Gamble Φ ℚ, value g (v i) = 1 ∧ ∀ j, i ≠ j → value g (v j) = 0

omit [Nonempty H] [Fintype H] in
theorem atoms_iff_replication [Finite H] :
    Atoms v ↔ ∀ a : H → ℚ, ∃ g : Gamble Φ ℚ, ∀ i, value g (v i) = a i := by
  classical
  let _ := Fintype.ofFinite H
  constructor
  · intro h a
    choose f hit miss using h
    refine ⟨∑ j, a j • f j, fun i => ?_⟩
    rw [value_sum, sum_eq_single i]
    · rw [value_scale, hit i, mul_one]
    · intro j _ ne
      rw [value_scale, miss j i ne, mul_zero]
    · simp
  · intro h i
    obtain ⟨g, hg⟩ := h (fun j => if i = j then 1 else 0)
    exact ⟨g, by simp [hg], fun j ne => by simp [hg, ne]⟩

/-- The maximal optimal depth, number of states minus one, occurs
exactly for markets that can replicate every state-contingent payoff. -/
theorem maximal_iff :
    (∀ p K, Centered Set.univ v p K → (Fintype.card H : ℚ) ≤ K + 1) ↔ Atoms v := by
  classical
  constructor
  · intro h
    obtain ⟨q, f, _, pack, center⟩ := strong v
    have le (i) (_ : i ∈ (univ : Finset H)) : value (f i) (v i) ≤ 1 :=
      (single_le_sum (f := fun j => value (f j) (v i))
        (fun j _ => pack.1 j i) (mem_univ i)).trans (pack.2 i)
    have eq : ∑ i, value (f i) (v i) = ∑ _ : H, (1 : ℚ) := by
      apply le_antisymm (sum_le_sum le)
      simpa [diagonal] using h _ _ center
    have hit i := (sum_eq_sum_iff_of_le le).mp eq i (mem_univ i)
    intro i
    refine ⟨f i, hit i, fun j ne => le_antisymm ?_ (pack.1 i j)⟩
    have cap := pack.2 j
    rw [← add_sum_erase _ _ (mem_univ j), hit] at cap
    exact (single_le_sum (f := fun k => value (f k) (v j))
      (fun k _ => pack.1 k j) (mem_erase.mpr ⟨ne, mem_univ i⟩)).trans (by linarith)
  · intro h p K c
    choose f hit miss using h
    have kr (i j) : value (f i) (v j) = if i = j then 1 else 0 := by
      by_cases e : i = j
      · simp [e, hit]
      · simp [e, miss i j e]
    have pack : Packing v f := by
      constructor
      · intro i j
        rw [kr]
        split <;> norm_num
      · intro j
        simp [kr]
    simpa [diagonal, hit] using weak v c pack

omit [Fintype H] in
private theorem price_eq {K : ℚ} {p : Φ → ℚ} (c : Centered Set.univ v p K)
    (a b : Gamble Φ ℚ) (e : ∀ i, value a (v i) = value b (v i)) :
    value a p = value b p := by
  have hK := centered_nonneg c Set.univ_nonempty
  have pos : 0 < K + 1 := by positivity
  have transfer (x y : Gamble Φ ℚ) (e : ∀ i, value x (v i) = value y (v i)) :
      value y p ≤ value x p := by
    let g := x + (-1 : ℚ) • y
    have zero (i) : value g (v i) = 0 := by
      simp only [g, value_add, value_scale, neg_one_mul, e, add_neg_cancel]
    let i := Classical.arbitrary H
    have le := centered_iff.mp c g (fun j _ => (zero j).ge) i trivial
    rw [zero] at le
    have nn := nonneg_of_mul_nonneg_right le pos
    simp only [g, value_add, value_scale, neg_one_mul] at nn
    linarith
  exact le_antisymm (transfer _ _ (fun i => (e i).symm)) (transfer a b e)

/-- In a complete market each plausible state must have probability
at least 1/(K+1). This lower bound alone is also sufficient. -/
theorem centered_iff_weights (atoms : Atoms v) (p : Φ → ℚ) (K : ℚ) :
    Centered Set.univ v p K ↔
    ∃ q : H → ℚ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ quote v q = p ∧
      ∀ i, 1 ≤ (K + 1) * q i := by
  classical
  constructor
  · intro c
    choose f hit miss using atoms
    let q := fun i => value (f i) p
    have hK := centered_nonneg c Set.univ_nonempty
    have floor (i) : 1 ≤ (K + 1) * q i := by
      rw (occs := .pos [1]) [← hit i]
      change value (f i) (v i) ≤ (K + 1) * value (f i) p
      apply centered_iff.mp c _ _ i trivial
      intro j _
      by_cases e : i = j
      · simp [e, hit]
      · simp [miss i j e]
    have price (g : Gamble Φ ℚ) : ∑ i, q i * value g (v i) = value g p := by
      let h := fun i => value g (v i) • f i
      have e (i) : value (∑ j, h j) (v i) = value g (v i) := by
        rw [value_sum, sum_eq_single i]
        · simp [h, value_scale, hit]
        · intro j _ ne
          simp [h, value_scale, miss j i ne]
        · simp
      rw [← price_eq v c _ _ e, value_sum]
      exact sum_congr rfl fun i _ => by
        simp only [h, q, value_scale]
        exact mul_comm ..
    refine ⟨q, fun i => nonneg_of_mul_nonneg_right (zero_le_one.trans (floor i))
      (by positivity), ?_, ?_, floor⟩
    · simpa using price (1, 0)
    · exact funext fun i => by simpa [value, quote] using price (0, Finsupp.single i 1)
  · rintro ⟨q, nn, one, rfl, floor⟩
    rw [centered_iff]
    intro g hg i _
    have hK : 0 < K + 1 := pos_of_mul_pos_left (zero_lt_one.trans_le (floor i)) (nn i)
    rw [barycentric v q one, mul_sum]
    refine (le_mul_of_one_le_left (hg i trivial) (floor i)).trans ?_
    rw [mul_assoc]
    exact single_le_sum (fun j _ => mul_nonneg hK.le (mul_nonneg (nn j) (hg j trivial)))
      (mem_univ i)

/-- Thus only the uniform price attains the extremal optimum. -/
theorem unique_optimum (atoms : Atoms v) (p : Φ → ℚ)
    (c : Centered Set.univ v p ((Fintype.card H : ℚ) - 1)) :
    p = quote v (fun _ => (Fintype.card H : ℚ)⁻¹) := by
  obtain ⟨q, _, one, e, floor⟩ := (centered_iff_weights v atoms p _).mp c
  simp only [sub_add_cancel] at floor
  have eq : ∑ _ : H, (1 : ℚ) = ∑ i, (Fintype.card H : ℚ) * q i := by
    rw [← mul_sum, one]
    simp
  rw [← e]
  apply congrArg (quote v)
  funext i
  have hi := (sum_eq_sum_iff_of_le (fun i _ => floor i)).mp eq i (mem_univ i)
  exact eq_inv_of_mul_eq_one_right hi.symm

end Rati.LogicalInduction.BooleanFrontier.Dual
