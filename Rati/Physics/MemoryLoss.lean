/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.BranchMemory

/-!
# The cost of forgetting an unrealized reply

In the three-state regime the two adjacent gaps in conditional value are
s and L(p)d - s. A one-bit encoder can sacrifice the smaller gap while
retaining every physical payoff constraint. No binary code can do better.
-/

namespace Rati.Physics.BranchMemory

open SelfLocation Reconsideration PartialUpdate Reliability

variable {M : Type} (d : Prize) (s p k : ℚ)

/-- Worst-case regret relative to the best permitted revision. All replies
must still pass the original tests, even with an approximate decoder. -/
def Within (store : Row → M) (read : M → Bool → Reply → Reply) (ε : ℚ) : Prop :=
  ∀ r y, let a := read (store r) y (r y)
         permits d s k (r y) (r (!y)) a = true ∧
         localValue d s p (revise d s p k (r y) (r (!y))) ≤ localValue d s p a + ε

theorem exact_zero {store : Row → M} {read : M → Bool → Reply → Reply}
    (h : Exact (revise d s p k) store read) : Within d s p k store read 0 := by
  intro r y
  simp only [h r y, add_zero, le_refl, and_true]
  exact (revise_spec d s p k _ _).1

def implement (store : Row → M) (read : M → Bool → Reply → Reply) (P : Policy) : Policy :=
  ⟨P.start, fun z y => read (store (P.reply z)) y (P.reply z y)⟩

/-- The approximation error is local. It does not subtract from the
reference plan's certified deployment guarantee. -/
theorem within_preserves {store : Row → M} {read : M → Bool → Reply → Reply} {ε : ℚ}
    (h : Within d s p k store read ε) (hk : 0 ≤ k) (P : Policy)
    {w : Profile} (hw : Global p w) :
    (reserve d s P k).guarantee p ≤ value d s (implement store read P) w := by
  apply preserve d s P (implement store read P) k hk hw rfl
  intro z hz y
  have test := (h (P.reply z) y).1
  have eq := targets_eq d s k P z y hz
  simp only [permits, ← eq, decide_eq_true_eq] at test
  exact test

/-- Closer than both gaps forces an exact answer, since the three
conditional payoffs are strictly ordered. -/
theorem exact_of_small_loss (hs : 0 < s) (hp : s < lower p * d.val)
    {store : Row → M} {read : M → Bool → Reply → Reply} {ε : ℚ}
    (h : Within d s p k store read ε) (he : ε < min s (lower p * d.val - s)) :
    Exact (revise d s p k) store read := by
  intro r y
  obtain ⟨ha, hb⟩ := h r y
  have hc := (revise_spec d s p k (r y) (r (!y))).2 _ ha
  obtain ⟨he₁, he₂⟩ := lt_min_iff.mp he
  generalize read (store r) y (r y) = a at hb hc ⊢
  generalize revise d s p k (r y) (r (!y)) = b at hb hc ⊢
  cases a <;> cases b <;> simp only [localValue] at hb hc <;> first | rfl | exfalso; linarith

/-- Parameters for which the unseen reply can force all three answers. -/
structure ThreeWay : Prop where
  positive : 0 < s
  below : s < d.val
  prefers : s < lower p * d.val
  price : 0 ≤ k
  small : k < s
  gap : s + k < d.val

theorem binary_lower (H : ThreeWay d s p k) [Fintype M] (hm : Fintype.card M ≤ 2)
    {store : Row → M} {read : M → Bool → Reply → Reply} {ε : ℚ}
    (h : Within d s p k store read ε) : min s (lower p * d.val - s) ≤ ε := by
  by_contra! he
  have h₃ := (lowPrice d s p k H.positive H.below H.prefers H.price H.small H.gap).minimal
    (exact_of_small_loss d s p k H.positive H.prefers h he)
  omega

/-- Which extreme should be distinguished from the other two replies? -/
def distinguish (cheap : Bool) (a : Reply) : Bool :=
  if cheap then a == .reverse else a == .follow

/-- One parity bit serves either echo. -/
def bit (cheap : Bool) (r : Row) : Bool :=
  distinguish cheap (r false) != distinguish cheap (r true)

def approximate (cheap : Bool) (old : Reply) (flag : Bool) : Reply :=
  if cheap then
    if flag then .follow else old
  else
    if flag then old else if old = .reverse then .abstain else old

def readBit (cheap : Bool) (m : Bool) (_ : Bool) (old : Reply) : Reply :=
  approximate cheap old (m != distinguish cheap old)

theorem readBit_eq (cheap : Bool) (r : Row) (y : Bool) :
    readBit cheap (bit cheap r) y (r y) =
      approximate cheap (r y) (distinguish cheap (r (!y))) := by
  cases y <;> simp only [readBit, bit, Bool.not_true, Bool.not_false] <;>
    cases distinguish cheap (r false) <;> cases distinguish cheap (r true) <;> rfl

private theorem approximate_bound (H : ThreeWay d s p k) (cheap : Bool) (old other : Reply) :
    let a := approximate cheap old (distinguish cheap other)
    permits d s k old other a = true ∧
      localValue d s p (revise d s p k old other) ≤
        localValue d s p a + (if cheap then s else lower p * d.val - s) := by
  rw [revise_band d s p k H.positive H.below H.prefers]
  have hn := H.positive
  have hk := H.price
  have hv := H.prefers
  have hd := H.below
  have hkd := (H.small.trans hd).not_ge
  constructor <;> cases cheap <;> cases old <;> cases other <;>
    simp [approximate, distinguish, decodeBand, band, permits, targets, late, localValue,
      H.small.not_ge, H.gap.not_ge, hkd, hk, hn.le, hd.le, add_nonneg hn.le hk] <;> linarith

/-- Choose the less costly pair of replies to merge. -/
def cheapAbstention : Bool := decide (s ≤ lower p * d.val - s)

theorem binary_upper (H : ThreeWay d s p k) :
    Within d s p k (bit (cheapAbstention d s p)) (readBit (cheapAbstention d s p))
      (min s (lower p * d.val - s)) := by
  intro r y
  rw [readBit_eq, min_def]
  simpa only [cheapAbstention, decide_eq_true_eq] using
    approximate_bound d s p k H (cheapAbstention d s p) (r y) (r (!y))

/-- With no message, leaving the reply alone is safe. -/
theorem no_message_upper (H : ThreeWay d s p k) :
    Within d s p k (fun _ => ()) (fun _ _ old => old) (lower p * d.val) := by
  intro r y
  constructor
  · simp [permits, targets]
  · have hs := H.positive
    have hp := H.prefers
    cases revise d s p k (r y) (r (!y)) <;> cases r y <;> simp [localValue] <;> linarith

/-- In one row the reverse report is forced. Without a message it is also
issued on a different row where following the echo was safe and optimal. -/
theorem no_message_lower (H : ThreeWay d s p k) [Subsingleton M]
    {store : Row → M} {read : M → Bool → Reply → Reply} {ε : ℚ}
    (h : Within d s p k store read ε) : lower p * d.val ≤ ε := by
  let r : Row := fun y => if y then .follow else .reverse
  let t : Row := fun _ => .reverse
  have ha : permits d s k .reverse .follow (read (store r) false .reverse) = true :=
    (h r false).1
  have forced : read (store r) false .reverse = .reverse := by
    have hn : d ≠ 0 := by
      have hd := H.positive.trans H.below
      intro h₀
      simp [h₀] at hd
    cases he : read (store r) false .reverse <;> rw [he] at ha <;>
      simp [permits, targets, late, hn, H.below.not_ge, H.gap.not_ge,
        (H.small.trans H.below).not_ge] at ha
  have hb : localValue d s p (revise d s p k .reverse .reverse) ≤
      localValue d s p (read (store t) false .reverse) + ε := (h t false).2
  rw [Subsingleton.elim (store t) (store r), forced,
    revise_band d s p k H.positive H.below H.prefers] at hb
  simpa [decodeBand, band, late, localValue, H.price] using hb

end Rati.Physics.BranchMemory
