/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.PartialUpdate

/-!
# How much of an unseen branch must survive?

The updater has the old reply for the observed record. A message about
the reference plan must be written before the echo. The decoder has to
work for every reference table and either echo. We count message states
separately from the baseline register and the visible reply.
-/

namespace Rati.Physics.BranchMemory

open SelfLocation Reconsideration PartialUpdate

variable (d : Prize) (s p k : ℚ)

/-- A row is the pair of replies at one probing baseline. -/
abbrev Row := Bool → Reply

/-- The two obligations in the order in which the local test uses them.
Only the other reply at this baseline can matter. -/
def targets (old other : Reply) : ℚ × ℚ :=
  (min (late d s true old) (late d s false other + k),
   min (late d s true other) (late d s false old + k))

theorem targets_eq (P : Policy) (z y : Bool) (hz : P.start z = .probe) :
    let R := reserve d s P k
    (R.target z (inferLink z y), R.target z (!inferLink z y)) =
      targets d s k (P.reply z y) (P.reply z (!y)) := by
  cases z <;> cases y <;>
    simp [targets, reserve, pay, hz, Reliability.probes, Reliability.transmit, predict,
      inferLink, selectBest]

/-- The same two-entry test, without a physical location or a full policy. -/
def permits (old other a : Reply) : Bool :=
  let t := targets d s k old other
  decide (t.1 ≤ late d s true a ∧ t.2 ≤ late d s false a + k)

def revise (old other : Reply) : Reply :=
  selectBest (localValue d s p) old
    ([Reply.follow, .reverse, .abstain].filter (permits d s k old other))

/-- Exact reduction of the existing updater, including its tie convention. -/
theorem update_eq (P : Policy) (z y : Bool) (hz : P.start z = .probe) :
    (update d s p P k).reply z y = revise d s p k (P.reply z y) (P.reply z (!y)) := by
  have he := targets_eq d s k P z y hz
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  dsimp only at h₁ h₂
  simp only [update, choose, revise, Fits, h₁, h₂]
  rfl

theorem revise_spec (old other : Reply) :
    let a := revise d s p k old other
    permits d s k old other a = true ∧
      ∀ b, permits d s k old other b = true → localValue d s p b ≤ localValue d s p a := by
  let menu := [Reply.follow, .reverse, .abstain].filter (permits d s k old other)
  have ho : permits d s k old other old = true := by
    simp [permits, targets]
  have mem (b : Reply) : b ∈ old :: menu ↔ permits d s k old other b = true := by
    simp only [menu, List.mem_cons, List.mem_filter]
    constructor
    · rintro (rfl | ⟨_, h⟩)
      · exact ho
      · exact h
    · intro h
      exact Or.inr ⟨by cases b <;> simp, h⟩
  obtain ⟨hm, hb⟩ := selectBest_spec (localValue d s p) old menu
  exact ⟨(mem _).mp hm, fun b h => hb b ((mem b).mpr h)⟩

/-! ## When the ordinary report has the best local guarantee -/

/-- Classify the unseen reply by what it earns on an accurate return. -/
def band (other : Reply) : Reply :=
  let v := late d s true other
  if v ≤ k then .follow else if v ≤ s + k then .abstain else .reverse

def decodeBand (old label : Reply) : Reply :=
  match old with
  | .follow => .follow
  | .reverse => label
  | .abstain => if label = .follow then .follow else .abstain

private theorem prefers_follow (hs : 0 < s) (hp : s < lower p * d.val)
    (old other : Reply) :
    revise d s p k old other =
      if permits d s k old other .follow then .follow
      else if permits d s k old other .abstain then .abstain else .reverse := by
  obtain ⟨ha, hb⟩ := revise_spec d s p k old other
  split
  · rename_i hf
    have best := hb .follow hf
    cases he : revise d s p k old other <;> rw [he] at best <;>
      simp only [localValue] at best <;> linarith
  · rename_i hf
    split
    · rename_i ha'
      have best := hb .abstain ha'
      cases he : revise d s p k old other <;> rw [he] at best ha <;>
        simp only [localValue] at best <;> first | contradiction | linarith
    · cases he : revise d s p k old other <;> rw [he] at ha <;> contradiction

theorem revise_band (hs : 0 < s) (hd : s < d.val) (hp : s < lower p * d.val)
    (old other : Reply) :
    revise d s p k old other = decodeBand old (band d s k other) := by
  rw [prefers_follow d s p k hs hp]
  have hd₀ : d ≠ 0 := by
    intro h
    rw [h] at hd
    norm_num at hd
    exact hs.not_ge hd.le
  have nd : ¬ (d.val : ℚ) ≤ s := not_le.mpr hd
  by_cases h : late d s true other ≤ k <;>
    by_cases h' : late d s true other ≤ s + k <;>
    simp only [late, ↓reduceIte] at h h' <;> cases old <;>
    simp [decodeBand, band, permits, targets, late, min_le_iff, hs.le, hs.not_ge,
      h, h', hd₀, nd, hd.le]

/-- Equality of these labels is exactly indistinguishability across all
visible old replies. In particular the reverse row separates all labels. -/
theorem response_iff (hs : 0 < s) (hd : s < d.val) (hp : s < lower p * d.val)
    (b c : Reply) :
    (∀ a, revise d s p k a b = revise d s p k a c) ↔ band d s k b = band d s k c := by
  simp only [revise_band d s p k hs hd hp]
  exact ⟨fun h => h .reverse, fun h a => congrArg (decodeBand a) h⟩

/-! ## A message shared by both possible echoes -/

abbrev Rule := Reply → Reply → Reply

/-- An exact summary of the unseen branch, and one visible reply witnessing
that all its labels are needed. -/
structure Classes (rule : Rule) (n : ℕ) where
  label : Reply → Fin n
  rep : Fin n → Reply
  exact : ∀ a b, rule a (rep (label b)) = rule a b
  witness : Reply
  separates : Function.Injective (fun i => rule witness (rep i))

variable {rule : Rule} {n : ℕ} {M : Type}

/-- The encoder knows the row but does not know which echo will arrive.
The decoder also gets the echo and the old reply for that echo. -/
def Exact (rule : Rule) (store : Row → M) (read : M → Bool → Reply → Reply) : Prop :=
  ∀ r y, read (store r) y (r y) = rule (r y) (r (!y))

/-- Add the two labels modulo n. Either old reply unlocks the other label. -/
def Classes.store (C : Classes rule n) (r : Row) : Fin n :=
  C.label (r false) + C.label (r true)

def Classes.read (C : Classes rule n) (m : Fin n) (_ : Bool) (old : Reply) : Reply :=
  rule old (C.rep (m - C.label old))

theorem Classes.exact_row [NeZero n] (C : Classes rule n) :
    Exact rule C.store C.read := by
  intro r y
  have cancel (a b : Fin n) : a + b - a = b := by
    apply Fin.ext
    rw [Fin.val_sub, Fin.val_add, Nat.add_mod_mod, ← Nat.add_assoc,
      Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.add_mod_left, Nat.mod_eq_of_lt b.isLt]
  have comm (a b : Fin n) : a + b = b + a := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_add, Nat.add_comm]
  cases y
  · simp [store, read, cancel, C.exact]
  · simp only [store, read, Bool.not_true]
    rw [comm, cancel, C.exact]

/-- Any encoder, including ones which encode the two replies jointly, must
separate the rows that keep the visible reply fixed at the witness. -/
theorem Classes.minimal [Fintype M] (C : Classes rule n)
    {store : Row → M} {read : M → Bool → Reply → Reply} (h : Exact rule store read) :
    n ≤ Fintype.card M := by
  let r := fun (i : Fin n) (y : Bool) => if y then C.rep i else C.witness
  have hi : Function.Injective (fun i => store (r i)) := by
    intro i j he
    dsimp only at he
    apply C.separates
    change rule ((r i) false) ((r i) (!false)) = rule ((r j) false) ((r j) (!false))
    rw [← h (r i) false, ← h (r j) false, he]
    rfl
  simpa using Fintype.card_le_of_injective _ hi

/-- A single message written even before the baseline must support two
independently chosen rows. The current baseline is supplied at decoding. -/
def ExactTable (rule : Rule) (store : (Bool → Row) → M)
    (read : M → Bool → Bool → Reply → Reply) : Prop :=
  ∀ t z y, read (store t) z y (t z y) = rule (t z y) (t z (!y))

theorem Classes.exact_table [NeZero n] (C : Classes rule n) :
    ExactTable rule (fun t => (C.store (t false), C.store (t true)))
      (fun m z => C.read (if z then m.2 else m.1)) := by
  intro t z y
  cases z <;> exact C.exact_row _ _

theorem Classes.minimal_table [Fintype M] (C : Classes rule n)
    {store : (Bool → Row) → M} {read : M → Bool → Bool → Reply → Reply}
    (h : ExactTable rule store read) : n * n ≤ Fintype.card M := by
  let t := fun (i : Fin n × Fin n) (z y : Bool) =>
    if y then C.rep (if z then i.2 else i.1) else C.witness
  have hi : Function.Injective (fun i => store (t i)) := by
    intro i j he
    dsimp only at he
    have same (z : Bool) : (if z then i.2 else i.1) = (if z then j.2 else j.1) := by
      apply C.separates
      change rule (t i z false) (t i z (!false)) = rule (t j z false) (t j z (!false))
      rw [← h (t i) z false, ← h (t j) z false, he]
      rfl
    exact Prod.ext (same false) (same true)
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective _ hi

/-- The compressed implementation agrees with the physical updater at
every reachable probe record, for any table of old replies. -/
theorem compressed_eq [NeZero n] (C : Classes (revise d s p k) n)
    (P : Policy) (z y : Bool) (hz : P.start z = .probe) :
    C.read (C.store (P.reply z)) y (P.reply z y) = (update d s p P k).reply z y := by
  rw [update_eq d s p k P z y hz]
  exact C.exact_row _ _

/-! ## Sharp thresholds for the message size -/

/-- The full alphabet of replies, encoded as residues modulo three. -/
def index : Reply → Fin 3
  | .follow => 0
  | .abstain => 1
  | .reverse => 2

def symbol (i : Fin 3) : Reply :=
  if i = 0 then .follow else if i = 1 then .abstain else .reverse

def three (a : Reply) (h : Function.Injective (rule a)) : Classes rule 3 where
  label := index
  rep := symbol
  exact _ b := by cases b <;> rfl
  witness := a
  separates := h.comp (show Function.Injective symbol from by
    intro i j he
    have left (x : Fin 3) : index (symbol x) = x := by revert x; decide
    exact (left i).symm.trans ((congrArg index he).trans (left j)))

def two (a b c : Reply) (test : Reply → Bool)
    (h : ∀ x y, rule x (if test y then c else b) = rule x y)
    (sep : rule a b ≠ rule a c) : Classes rule 2 where
  label y := if test y then 1 else 0
  rep i := if i = 0 then b else c
  exact x y := by
    have he := h x y
    cases hy : test y <;> rw [hy] at he <;> exact he
  witness := a
  separates := by
    intro i j he
    have cases₂ (x : Fin 2) : x = 0 ∨ x = 1 := by omega
    rcases cases₂ i with rfl | rfl <;> rcases cases₂ j with rfl | rfl
    · rfl
    · exact (sep he).elim
    · exact (sep he.symm).elim
    · rfl

def one (h : ∀ a b, rule a .follow = rule a b) : Classes rule 1 where
  label _ := 0
  rep _ := .follow
  exact := h
  witness := .follow
  separates := fun i j _ => Subsingleton.elim i j

/-- Below both payoff gaps, changing the other reply can force each of the
three different outcomes while the observed old reply stays reversed. -/
def lowPrice (hs : 0 < s) (hd : s < d.val) (hp : s < lower p * d.val)
    (hk : 0 ≤ k) (hks : k < s) (hkd : s + k < d.val) :
    Classes (revise d s p k) 3 := by
  apply three .reverse
  have he (b : Reply) : revise d s p k .reverse b =
      match b with
      | .follow => .reverse
      | .abstain => .abstain
      | .reverse => .follow := by
    rw [revise_band d s p k hs hd hp]
    cases b <;> simp [decodeBand, band, late, hk, hks.not_ge, hkd.not_ge, (hks.trans hd).not_ge]
  intro i j hij
  rw [he, he] at hij
  cases i <;> cases j <;> simp_all

/-- The intermediate price range has two classes. The abstention reply
joins whichever extreme gives the same response to all old replies. -/
def middlePrice (hs : 0 < s) (hd : s < d.val) (hp : s < lower p * d.val)
    (hk : 0 ≤ k) (hkd : k < d.val) (hm : s ≤ k ∨ d.val ≤ s + k) :
    Classes (revise d s p k) 2 := by
  apply two .reverse .follow .reverse (fun b => decide (late d s true b ≤ k))
  · intro x y
    rw [revise_band d s p k hs hd hp, revise_band d s p k hs hd hp]
    apply congrArg (decodeBand x)
    cases y with
    | follow => simp [late, hkd.not_ge]
    | reverse => simp [late, hk]
    | abstain =>
      by_cases h : s ≤ k
      · simp [band, late, h, hk]
      · simp [band, late, h, hk, hkd.not_ge, hm.resolve_left h]
  · rw [revise_band d s p k hs hd hp, revise_band d s p k hs hd hp]
    simp [decodeBand, band, late, hk, hkd.not_ge]
    split <;> simp

def highPrice (hs : 0 < s) (hd : s < d.val) (hp : s < lower p * d.val)
    (hk : (d.val : ℚ) ≤ k) : Classes (revise d s p k) 1 := by
  apply one
  intro a b
  have hb : late d s true b ≤ k := by
    cases b <;> simp [late, hk, hd.le.trans hk, (hs.trans hd).le.trans hk]
  rw [revise_band d s p k hs hd hp, revise_band d s p k hs hd hp]
  simp only [band, hb, ↓reduceIte]
  simp [late, hk]

/-! ## The original example where abstention is preferred -/

/-- In the worked example, the only distinction needed is whether the
other branch follows its reading. -/
def abstentionExample : Classes (revise 4 (5 / 2) (1 / 2) (5 / 2)) 2 := by
  apply two .follow .abstain .follow (fun b => b == .follow)
  · intro x y
    cases x <;> cases y <;>
      norm_num [revise, permits, targets, late, localValue, lower, selectBest]
  · norm_num [revise, permits, targets, late, localValue, lower, selectBest]

end Rati.Physics.BranchMemory
