/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Prescribing logarithmic transition scales

A chain of n+1 competing terms loses Taylor degrees and gains
inverse-log powers at each step. The ratio of these integer
increments specifies the exponent at which two successive terms
balance. Strict increase of the ratios is exactly what is needed
to expose the successive pairs on the lower envelope.

Assign each term a nested set of coordinates of cardinality equal
to its Taylor degree. Multiplying a positive amplitude by the
product over these coordinates allows the n pairwise roots to be
prescribed independently. This gives deterministic witnesses for
simultaneous strict decisions in the Gaussian support test.
-/

@[expose] public section

noncomputable section
namespace Rati.SLT.Phase

open Set Function

/-- Positive rational scales presented by arbitrary positive
numerator and denominator increments. -/
structure ScaleChain (n : ℕ) where
  scale : Fin n → ℝ
  rise : Fin n → ℕ
  fall : Fin n → ℕ
  positive : ∀ k, 0 < rise k
  decrease : ∀ k, 0 < fall k
  ratio : ∀ k, scale k * fall k = rise k
  increasing : StrictMono scale

namespace ScaleChain

variable {n : ℕ} (C : ScaleChain n) {k : Fin n} {i j : Fin (n + 1)} {a : ℝ}

theorem scale_pos (k : Fin n) : 0 < C.scale k :=
  pos_of_mul_pos_left ((C.ratio k).trans_gt (Nat.cast_pos.mpr (C.positive k))) (by positivity)

def tail (f : Fin n → ℕ) (i : Fin (n + 1)) :=
  ∑ k : Fin n, if i.val ≤ k.val then f k else 0

theorem step (f : Fin n → ℕ) (k : Fin n) :
    tail f k.castSucc = f k + tail f k.succ := by
  unfold tail
  have he : f k = ∑ l : Fin n, if l = k then f l else 0 := by simp
  conv_rhs => lhs; rw [he]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
  split_ifs <;> omega

theorem antitone (f : Fin n → ℕ) (hf : ∀ k, 0 < f k) : StrictAnti (tail f) :=
  Fin.strictAnti_iff_succ_lt.mpr fun k => by
    rw [step]
    exact lt_add_of_pos_left _ (hf k)

theorem tail_zero (f : Fin n → ℕ) : tail f 0 = ∑ k, f k := by simp [tail]

theorem tail_last (f : Fin n → ℕ) : tail f (Fin.last n) = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right (not_le.mpr i.isLt)

def degree := tail C.fall

def height := tail C.rise

def delay (i : Fin (n + 1)) := C.height 0 - C.height i

def multiplicity (i : Fin (n + 1)) := C.height i + 1

def line (a : ℝ) (i : Fin (n + 1)) := a * C.degree i + C.delay i

theorem degree_strict : StrictAnti C.degree := antitone _ C.decrease

theorem height_strict : StrictAnti C.height := antitone _ C.positive

theorem height_le (i : Fin (n + 1)) : C.height i ≤ C.height 0 :=
  C.height_strict.antitone (Fin.zero_le _)

theorem delay_strict : StrictMono C.delay := by
  intro i j hij
  have h := C.height_strict hij
  have h' := C.height_le i
  unfold delay
  omega

theorem height_sum : C.multiplicity 0 = (∑ i, C.rise i) + 1 := by
  rw [multiplicity, height, tail_zero]

theorem delay_eq (i : Fin (n + 1)) :
    C.multiplicity 0 - C.multiplicity i = C.delay i := by simp [multiplicity, delay]

theorem degree_step (k : Fin n) : C.degree k.castSucc = C.fall k + C.degree k.succ :=
  step _ k

theorem delay_step (k : Fin n) : C.delay k.succ = C.delay k.castSucc + C.rise k := by
  have h := C.height_le k.castSucc
  unfold height at h
  rw [step] at h
  unfold delay height
  rw [step]
  omega

theorem difference (a : ℝ) (k : Fin n) :
    C.line a k.succ - C.line a k.castSucc = (C.scale k - a) * C.fall k := by
  rw [line, line, C.delay_step, C.degree_step, sub_mul, C.ratio]
  push_cast
  ring

theorem balance (k : Fin n) : C.line (C.scale k) k.succ = C.line (C.scale k) k.castSucc :=
  sub_eq_zero.mp (by rw [C.difference, sub_self, zero_mul])

theorem left_drop (hk : C.scale k < a) : C.line a k.succ < C.line a k.castSucc :=
  sub_neg.mp (by
    rw [C.difference]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hk) (Nat.cast_pos.mpr (C.decrease k)))

theorem right_rise (hk : a < C.scale k) : C.line a k.castSucc < C.line a k.succ :=
  sub_pos.mp (by
    rw [C.difference]
    exact mul_pos (sub_pos.mpr hk) (Nat.cast_pos.mpr (C.decrease k)))

/-- Strict decrease on the entire left side of a corner. -/
theorem before (hk : C.scale k ≤ a) (hi : i < k.castSucc) :
    C.line a k.castSucc < C.line a i := by
  induction i using Fin.reverseInduction with
  | last => exact (Fin.le_last _ |>.not_gt hi).elim
  | cast t ih =>
    have ht : t < k := hi
    have hd := C.left_drop ((C.increasing ht).trans_le hk)
    rcases (show t.succ ≤ k.castSucc from ht).eq_or_lt with he | he
    · rwa [← he]
    exact (ih he).trans hd

theorem after (hk : a ≤ C.scale k) (hi : k.succ < i) :
    C.line a k.succ < C.line a i := by
  induction i using Fin.induction with
  | zero => exact (Fin.zero_le _ |>.not_gt hi).elim
  | succ t ih =>
    have ht : k < t := Fin.succ_lt_succ_iff.mp hi
    have hd := C.right_rise (hk.trans_lt (C.increasing ht))
    rcases (show k.succ ≤ t.castSucc from ht).eq_or_lt with he | he
    · rwa [he]
    exact (ih he).trans hd

def winner (a : ℝ) (i : Fin (n + 1)) : Prop := ∀ j, C.line a i ≤ C.line a j

/-- At the prescribed scale exactly two terms minimize. -/
theorem pair (k : Fin n) (i : Fin (n + 1)) :
    C.winner (C.scale k) i ↔ i = k.castSucc ∨ i = k.succ := by
  have he : C.winner (C.scale k) k.castSucc := by
    intro j
    rcases lt_trichotomy j k.castSucc with h | rfl | h
    · exact (C.before le_rfl h).le
    · exact le_rfl
    rw [← C.balance]
    rcases (show k.succ ≤ j from h).eq_or_lt with hv | hv
    · exact (congrArg (C.line _) hv).le
    exact (C.after le_rfl hv).le
  constructor
  · intro hh
    by_contra! hn
    rcases (show i < k.castSucc ∨ k.succ < i by
      simp only [Ne, Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hn ⊢
      omega) with h | h
    · exact (C.before le_rfl h).not_ge (hh _)
    exact (C.after le_rfl h).not_ge (hh _)
  rintro (rfl | rfl)
  · exact he
  intro j
  rw [C.balance]
  exact he j

/-- Two distinct winners imply that the scale is one of the list. -/
theorem necessary (hi : C.winner a i) (hj : C.winner a j) (hij : i < j) :
    ∃ k, a = C.scale k := by
  let k : Fin n := ⟨i.val, by omega⟩
  have he : k.castSucc = i := rfl
  refine ⟨k, le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)⟩
  · rw [← he] at hi
    exact (C.left_drop h).not_ge (hi _)
  have ht := C.right_rise h
  rcases (show k.succ ≤ j from hij).eq_or_lt with h' | h'
  · rw [← h'] at hj
    exact ht.not_ge (hj _)
  exact (C.after h.le h').not_ge (hj _)

/-- Number of coordinates, allowing also the empty chain. -/
def size := C.degree 0 + 1

instance : NeZero C.size := ⟨Nat.succ_ne_zero _⟩

def cut (i : Fin (n + 1)) : Fin C.size :=
  ⟨C.degree i, Nat.lt_succ_of_le (C.degree_strict.antitone (Fin.zero_le _))⟩

def block (i : Fin (n + 1)) := Finset.Iio (C.cut i)

theorem block_card (i : Fin (n + 1)) : (C.block i).card = C.degree i := Fin.card_Iio _

theorem independent (i j : Fin (n + 1)) (hd : (C.block j).card ≤ (C.block i).card)
    (hg : C.delay j ≤ C.delay i) : j = i := by
  rw [block_card, block_card] at hd
  exact le_antisymm (C.delay_strict.le_iff_le.mp hg) (C.degree_strict.le_iff_ge.mp hd)

theorem site (i : Fin (n + 1)) (t : Fin n) :
    C.cut t.succ ∈ C.block i ↔ i.val ≤ t.val := by
  rw [block, Finset.mem_Iio]
  change C.degree t.succ < C.degree i ↔ _
  rw [C.degree_strict.lt_iff_gt, ← Fin.le_castSucc_iff]
  rfl

/-- Only one coordinate between consecutive cuts needs to change. -/
def assign (d : Fin n → ℝ) (l : Fin C.size) :=
  ∏ t : Fin n, if l = C.cut t.succ then d t else 1

theorem assign_pos {d : Fin n → ℝ} (hd : ∀ t, 0 < d t) (l : Fin C.size) :
    0 < C.assign d l :=
  Finset.prod_pos fun t _ => by split_ifs <;> first | exact hd t | exact one_pos

theorem product (d : Fin n → ℝ) (i : Fin (n + 1)) :
    ∏ l ∈ C.block i, C.assign d l = ∏ t, if i.val ≤ t.val then d t else 1 := by
  unfold assign
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [Finset.prod_ite_eq', C.site]

theorem ratio_product (d : Fin n → ℝ) (t : Fin n) :
    ∏ l ∈ C.block t.castSucc, C.assign d l =
      d t * ∏ l ∈ C.block t.succ, C.assign d l := by
  rw [product, product]
  have he : d t = ∏ i : Fin n, if i = t then d i else 1 := by simp
  conv_rhs => lhs; rw [he]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
  split_ifs <;> first | omega | simp

def magnitude (b : Fin (n + 1) → ℝ) (v : Fin C.size → ℝ) (i : Fin (n + 1)) :=
  b i * ∏ l ∈ C.block i, v l

theorem magnitude_pos {b : Fin (n + 1) → ℝ} (hb : ∀ i, 0 < b i)
    {v : Fin C.size → ℝ} (hv : ∀ l, 0 < v l) (i : Fin (n + 1)) :
    0 < C.magnitude b v i := mul_pos (hb i) (Finset.prod_pos fun l _ => hv l)

variable {b : Fin (n + 1) → ℝ} {w : Fin n → ℝ}

/-- Simultaneous prescription of the ratios, for arbitrary
amplitudes and arbitrary positive roots. -/
theorem tune (hb : ∀ i, 0 < b i) (hw : ∀ t, 0 < w t) :
    ∃ v : Fin C.size → ℝ, (∀ l, 0 < v l) ∧ ∀ t : Fin n,
      (w t)^(C.fall t) * C.magnitude b v t.castSucc = C.magnitude b v t.succ := by
  let d (t : Fin n) := b t.succ / ((w t)^(C.fall t) * b t.castSucc)
  have hd (t : Fin n) : 0 < d t :=
    div_pos (hb _) (mul_pos (pow_pos (hw _) _) (hb _))
  refine ⟨C.assign d, C.assign_pos hd, fun t => ?_⟩
  rw [magnitude, C.ratio_product, magnitude, ← mul_assoc, ← mul_assoc,
    show (w t)^(C.fall t) * b t.castSucc * d t = b t.succ from
      mul_div_cancel₀ _ (mul_pos (pow_pos (hw _) _) (hb _)).ne']

/-- A binary orientation for each of the consecutive groups. -/
def label (i : Fin (n + 1)) : ℝ := (-1) ^ i.val

theorem label_sq (i : Fin (n + 1)) : label i * label i = 1 := by
  rw [label, ← mul_pow]
  norm_num

theorem label_succ (t : Fin n) : label t.succ = -label t.castSucc := by
  simp [label, pow_succ]

def term (b : Fin (n + 1) → ℝ) (v : Fin C.size → ℝ) (i : Fin (n + 1)) (s : ℝ) :=
  s^(C.degree i) * (label i * C.magnitude b v i)

/-- The signed polynomial exposed at the k-th exponent. -/
def pairValue (b : Fin (n + 1) → ℝ) (v : Fin C.size → ℝ) (k : Fin n) (s : ℝ) :=
  C.term b v k.castSucc s + C.term b v k.succ s

theorem factor {v : Fin C.size → ℝ}
    (he : (w k) ^ (C.fall k) * C.magnitude b v k.castSucc = C.magnitude b v k.succ) (s : ℝ) :
    label k.castSucc * C.pairValue b v k s =
      s^(C.degree k.succ) * (s^(C.fall k) - (w k) ^ (C.fall k)) * C.magnitude b v k.castSucc := by
  rw [pairValue, term, term, label_succ, ← he, C.degree_step, pow_add]
  have h : label k.castSucc ^ 2 = 1 := (sq _).trans (label_sq _)
  linear_combination (s ^ (C.degree k.succ) * (s ^ (C.fall k) - (w k) ^ (C.fall k)) *
    C.magnitude b v k.castSucc) * h

/-- A single direction realizes every requested bracket. No ordering
between the different multiplier intervals is required. -/
theorem brackets (hb : ∀ i, 0 < b i) {l r : Fin n → ℝ}
    (hl : ∀ k, 0 < l k) (hr : ∀ k, l k < r k) :
    ∃ v : Fin C.size → ℝ, ∀ k : Fin n,
      0 < label k.succ * C.pairValue b v k (l k) ∧
      0 < label k.castSucc * C.pairValue b v k (r k) := by
  choose w hw hr' using fun k => exists_between (hr k)
  obtain ⟨v,hv,he⟩ := C.tune hb (fun k => (hl k).trans (hw k))
  refine ⟨v, fun k => ?_⟩
  have hd := (C.decrease k).ne'
  have hm := C.magnitude_pos hb hv k.castSucc
  have hk := (hl k).trans (hw k)
  rw [label_succ, neg_mul, C.factor (he k), C.factor (he k), neg_pos]
  exact ⟨mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos (hl k) _)
    (sub_neg.mpr (pow_lt_pow_left₀ (hw k) (hl k).le hd))) hm,
    mul_pos (mul_pos (pow_pos (hk.trans (hr' k)) _)
      (sub_pos.mpr (pow_lt_pow_left₀ (hr' k) hk.le hd))) hm⟩

/-- The canonical chain for an arbitrary increasing list of positive
rational exponents. -/
def ofRat (α : Fin n → ℚ) (ha : ∀ k, 0 < α k) (hs : StrictMono α) : ScaleChain n where
  scale k := (α k : ℝ)
  rise k := (α k).num.toNat
  fall k := (α k).den
  positive k := by have := Rat.num_pos.mpr (ha k); omega
  decrease k := (α k).den_pos
  ratio k := by
    have hd : ((α k).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (α k).den_ne_zero
    rw [Rat.cast_def, div_mul_cancel₀ _ hd, ← Int.cast_natCast,
      Int.toNat_of_nonneg (Rat.num_nonneg.mpr (ha k).le)]
  increasing := fun _ _ hij => Rat.cast_lt.mpr (hs hij)

/-- Unit log steps spend exactly one multiplicity per switch. -/
def unit (n : ℕ) : ScaleChain n where
  scale k := 1 / ((n-k.val : ℕ) : ℝ)
  rise _ := 1
  fall k := n-k.val
  positive _ := one_pos
  decrease k := Nat.sub_pos_of_lt k.isLt
  ratio k := by
    rw [Nat.cast_one, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt k.isLt).ne')]
  increasing := by
    intro i j hij
    have he : n - j.val < n - i.val := by omega
    exact one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (Nat.sub_pos_of_lt j.isLt))
      (Nat.cast_lt.mpr he)

theorem unit_height (n : ℕ) : (unit n).multiplicity 0 = n+1 := by
  rw [height_sum]
  simp [unit]

/-- For sufficiently large log sample size the temperature intervals
at the different scales are actually disjoint. -/
theorem separate {l r : Fin n → ℝ} (hl : ∀ k, 0 < l k) (hr : ∀ k, l k ≤ r k) :
    ∀ᶠ t : ℝ in Filter.atTop, ∀ i j : Fin n, i < j →
      (r j / t^(C.scale j))^2 < (l i / t^(C.scale i))^2 := by
  refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
  by_cases hij : i < j
  · have he := (tendsto_rpow_atTop (sub_pos.mpr (C.increasing hij))).eventually_gt_atTop
      (r j / l i)
    filter_upwards [he, Filter.eventually_gt_atTop 0] with t ht ht' _
    have hj := (hl j).trans_le (hr j)
    refine pow_lt_pow_left₀ ?_ (by positivity) (by decide)
    rw [Real.rpow_sub ht', div_lt_div_iff₀ (hl i) (by positivity)] at ht
    rwa [div_lt_div_iff₀ (by positivity) (by positivity), mul_comm (l i)]
  exact .of_forall fun _ h => (hij h).elim

end ScaleChain
end Rati.SLT.Phase
