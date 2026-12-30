/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadConstraints
import Rati.LogicalInduction.EffectiveSpreadQuery

/-!
# A market for adaptive questions about both prices

Pin one price inside an interval for the other. The pinned tape is
truthful. On the moving side a single permitted tape will do if every
finite request for entries is compatible with a dense set of prices.
Only a finite part of each tape is needed on any one day.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread.Query

open Adaptive

variable {ι κ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {f : ι → ℚ → Bool} {g : κ → ℚ → Bool} {A : Set (ι → Bool)} {B : Set (κ → Bool)}
  {claim : ℕ → Φ} {v : World}

open Reader

/-- Every finite request can be met by some spread inside any
specified subinterval. The same leg stays pinned throughout. -/
theorem line (subA : Dialogue.truthful f ⊆ A) (subB : Dialogue.truthful g ⊆ B)
    (room : Room f A ∨ Room g B) :
    ∃ z c : ℚ, 0 ≤ z ∧ z ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧
      ∃ pin : Bool, ∃ a ∈ A, ∃ b ∈ B, ∀ (S : Finset ι) (T : Finset κ) (i j : ℚ),
        0 < i → i < j → j < c / 8 → ∃ d, i < d ∧ d < j ∧
          Reader.Match S (answers f (pair (refPrice z c) pin d).1) a ∧
          Reader.Match T (answers g (pair (refPrice z c) pin d).2) b := by
  obtain ⟨l, u, lo, lt, hi, hit⟩ : ∃ l u : ℚ, 0 ≤ l ∧ l < u ∧ u ≤ 1 ∧
      ((∃ a ∈ A, Center f l u a) ∨ (∃ b ∈ B, Center g l u b)) := by
    rcases room with ⟨l, u, lo, lt, hi, hit⟩ | ⟨l, u, lo, lt, hi, hit⟩
    · exact ⟨l, u, lo, lt, hi, .inl hit⟩
    exact ⟨l, u, lo, lt, hi, .inr hit⟩
  let z := (l + u) / 2
  let c := (u - l) / 4
  let x := refPrice z c
  have low : 0 ≤ z := by unfold z; linarith
  have high : z ≤ 1 := by unfold z; linarith
  have pos : 0 < c := by unfold c; linarith
  have le : c ≤ 1 := by unfold c; linarith
  have left : l < x - c / 8 := by
    unfold x refPrice
    linarith only [show z - l = 2 * c by unfold z c; ring, pos, mul_le_of_le_one_right pos.le high]
  have right : x + c / 8 < u := by
    unfold x refPrice
    linarith only [show u - z = 2 * c by unfold z c; ring, pos, mul_nonneg pos.le low]
  have nn : 0 ≤ x := by linarith
  have small : x ≤ 1 := by linarith
  refine ⟨z, c, low, high, pos, le, ?_⟩
  rcases hit with ⟨a, ha, center⟩ | ⟨b, hb, center⟩
  · refine ⟨true, a, ha, answers g x, subB (Dialogue.truthful_mem nn small),
      fun S T i j ip ij cap => ?_⟩
    obtain ⟨y, ly, yu, ok⟩ := center S (x + i) (x + j)
      (by linarith) (by linarith) (by linarith)
    refine ⟨y - x, by linarith, by linarith, ?_, Dialogue.matches_self⟩
    change Reader.Match S (answers f (x + (y - x))) a
    rwa [add_sub_cancel]
  refine ⟨false, answers f x, subA (Dialogue.truthful_mem nn small), b, hb,
    fun S T i j ip ij cap => ?_⟩
  obtain ⟨y, ly, yu, ok⟩ := center T (x - j) (x - i)
    (by linarith) (by linarith) (by linarith)
  refine ⟨x - y, by linarith, by linarith, Dialogue.matches_self, ?_⟩
  change Reader.Match T (answers g (x - (x - y))) b
  rwa [sub_sub_cancel]

private theorem tail {Y : Market (Option Φ) ℚ} {T U : Trader (Option Φ) ℚ}
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (i : ℕ) (same : ∀ n ≥ i, T n = U n)
    (high : ExploitsStream (worlds W) (pay eval) Y T) :
    ExploitsStream (worlds W) (pay eval) Y U := by
  have bounded (j : Option Φ) :
      ∃ b : ℚ, ∀ w ∈ (worlds W).atDay 0, |pay eval w j| ≤ b := by
    refine ⟨1, ?_⟩
    rintro (_ | w) hw
    · simp [pay]
    cases j with
    | none => simp [pay]
    | some j =>
      obtain ⟨lo, hi⟩ := unit w (some_mem.mp hw) j
      simpa [pay, abs_of_nonneg lo] using hi
  have cost : FiniteCost (fun _ => (0 : ℚ)) := ⟨fun _ => le_rfl, 0, by simp⟩
  have eq (n : ℕ) (le : i ≤ n) (w : Option World) (_ : w ∈ (worlds W).atDay n) :
      |dayProfit Y (pay eval) T w n - dayProfit Y (pay eval) U w n| ≤ 0 := by
    simp [dayProfit, same n le]
  obtain ⟨M, _, gap⟩ := close_of_tail bounded cost ⟨i, eq⟩
  exact exploits_of_gap (M := M) high (fun n w hw => (le_abs_self _).trans (gap n w hw))

/-- Local termination is needed only at one common answer pair. -/
theorem protects_of_room (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : v ∈ W.limit) (top : ∀ j, eval v j = 1)
    (subA : Dialogue.truthful f ⊆ A) (subB : Dialogue.truthful g ⊆ B)
    (room : Room f A ∨ Room g B) : Protects W eval f g claim A B := by
  classical
  intro C count done
  let silent := fun _ : (ι → Bool) × (κ → Bool) => fixedPolicy (0 : Trader (Option Φ) ℚ)
  let r := Set.enumerateCountable count silent
  have all : C ⊆ Set.range r := Set.subset_range_enumerate count _
  have stops (i : ℕ) : Finishes A B (r i) := by
    have mem := Set.range_enumerateCountable_subset count silent (Set.mem_range_self i)
    rcases mem with eq | h
    · change r i = silent at eq
      rw [eq]
      exact fun _ _ _ _ _ _ => ⟨∅, ∅, fun _ _ _ _ _ _ => rfl⟩
    exact done _ h
  obtain ⟨z, c, lo, hi, pos, le, pin, a, ha, b, hb, meet⟩ := line subA subB room
  let R (n : ℕ) (h : Fin n → Option Φ → ℚ) (d : ℚ) :=
    let q := pair (refPrice z c) pin d
    ∀ i ≤ n, (r i (answers f q.1, answers g q.2)).day n h = (r i (a,b)).day n h
  have hit (n) (h) (l u : ℚ) (low : 0 < l) (lt : l < u) (high : u < c / 8) :
      ∃ d, l < d ∧ d < u ∧ R n h d := by
    choose S T agree using fun i => stops i n h a ha b hb
    let I := Finset.range (n+1)
    obtain ⟨d, ld, du, xs, ys⟩ := meet (I.biUnion S) (I.biUnion T) l u low lt high
    have ok : 0 ≤ refPrice z c - d ∧ refPrice z c + d ≤ 1 := by
      unfold refPrice
      constructor <;> linarith only [low, ld, du, high, pos, mul_nonneg (sub_nonneg.mpr le) lo,
        mul_le_of_le_one_right (sub_nonneg.mpr le) hi]
    let q := pair (refPrice z c) pin d
    have range : (0 ≤ q.1 ∧ q.1 ≤ 1) ∧ (0 ≤ q.2 ∧ q.2 ≤ 1) := by
      unfold q pair
      split <;> simp only <;> constructor <;> constructor <;> linarith
    refine ⟨d, ld, du, fun i hi => ?_⟩
    have mem : i ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    exact agree i _ (subA (Dialogue.truthful_mem range.1.1 range.1.2))
      _ (subB (Dialogue.truthful_mem range.2.1 range.2.2))
      (xs.mono fun _ h => Finset.mem_biUnion.mpr ⟨i, mem, h⟩)
      (ys.mono fun _ h => Finset.mem_biUnion.mpr ⟨i, mem, h⟩)
  obtain ⟨Y, prices, onLine, safe⟩ := pin_at cap unit live top (fun _ => pin) lo hi pos le R hit
    (Set.countable_range fun i => r i (a,b))
  refine ⟨Y, prices, ?_⟩
  rintro _ ⟨s, mem, rfl⟩ high
  obtain ⟨i, rfl⟩ := all mem
  apply safe _ ⟨_, ⟨i, rfl⟩, rfl⟩
  refine tail unit i (fun n hn => ?_) high
  obtain ⟨d, _, _, agree, eq⟩ := onLine n
  have same := agree i hn
  rw [← eq] at same
  simp only [joint, Policy.toTrader, same]

end Rati.LogicalInduction.Universal.Effective.Spread.Query
