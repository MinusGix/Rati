/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.AdaptiveBounds

/-!
# A delayed adaptive test with no permanently plausible world

World w makes precisely claim w false. The surviving worlds on day n
are all w ≥ n. Every dated claim is finally certified true, but no world
survives forever. The critic may revisit yesterday's underpriced claim.
-/

namespace AdaptiveDelayExamples

open Rati.LogicalInduction Adaptive AdaptiveTests MovingClaims

def W : WorldStream ℕ where
  atDay n := {w | n ≤ w}
  anti := by
    intro i j hij w hw
    exact Nat.le_trans hij hw

theorem no_limit : ¬ W.limit.Nonempty := by
  rintro ⟨w, hw⟩
  exact Nat.not_succ_le_self w (Set.mem_iInter.mp hw (w+1))

def pay (w i : ℕ) : ℚ := if i = w then 0 else 1

theorem unit : ∀ w ∈ W.atDay 0, ∀ i, 0 ≤ pay w i ∧ pay w i ≤ 1 := by
  intro _ _ _
  unfold pay
  split <;> norm_num

private def key : ℕ ↪ (ℕ → ℚ) where
  toFun := pay
  inj' := by
    intro a b h
    by_contra ne
    have := congrFun h a
    simp [pay, ne] at this

/-- Include each possible active exception and one representative
with no exception among the queried claims. -/
def table : Existence.FiniteProjectionStream W pay where
  proj n S := (insert (S.sup id + n + 1) (S.filter (n ≤ ·))).map key
  proj_sound n S _ hv := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    refine ⟨w, ?_, fun _ _ => rfl⟩
    change n ≤ w
    rcases Finset.mem_insert.mp hw with h | h
    · omega
    · exact (Finset.mem_filter.mp h).2
  proj_complete n S w hw := by
    by_cases h : w ∈ S
    · exact ⟨key w, Finset.mem_map.mpr ⟨w, Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨h, hw⟩), rfl⟩, fun _ _ => rfl⟩
    · let other := S.sup id + n + 1
      refine ⟨key other, Finset.mem_map.mpr ⟨other, Finset.mem_insert_self .., rfl⟩, ?_⟩
      intro i hi
      have hm : i ≤ S.sup id := Finset.le_sup (f := id) hi
      have h1 : i ≠ w := fun he => h (he ▸ hi)
      have h2 : i ≠ other := by unfold other; omega
      change pay w i = pay other i
      simp [pay, h1, h2]

def pick : (n : ℕ) → (Fin n → ℕ → ℚ) → ℕ
  | 0, _ => 0
  | n+1, h => if h ⟨n, Nat.lt_succ_self _⟩ n < 1/2 then n else n+1

theorem pick_le (n : ℕ) (h : Fin n → ℕ → ℚ) : pick n h ≤ n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if h ⟨n, Nat.lt_succ_self _⟩ n < 1/2 then n else n+1) ≤ n+1
    split <;> omega

def audit : Audit ℕ := fun n h => ⟨[(pick n h, -1)], -1, 1, zero_le_one⟩

def idle (_ : ℕ) : Policy ℕ :=
  ⟨fun _ _ => ⟨[]⟩, fun n _ => Nat.zero_le n⟩

def policies := bank idle (fun _ => audit)

def model (_ : ℕ) (_ : Market ℕ ℚ) (_ : ℕ) : ℚ := 0

def P := market table unit policies model

def query (n : ℕ) := pick n (fun i => P i.val)

def tests := selected audit P

theorem quote (n : ℕ) (v : ℕ → ℚ) : (tests n).quote v = -v (query n) := by
  simp [Test.quote, tests, selected, audit, query]

theorem settled (n w : ℕ) (hw : w ∈ W.atDay (n + 1)) :
    (tests n).quote (pay w) ≤ (tests n).upper := by
  have ne : query n ≠ w := ne_of_lt ((pick_le n _).trans_lt hw)
  rw [quote]
  change -pay w (query n) ≤ (-1 : ℚ)
  simp [pay, ne]

theorem open_risk (m : ℕ) :
    Test.exposure tests P Nat.succ (fun _ => 1) m ≤ 1 := by
  unfold Test.exposure
  rw [Finset.sum_range_succ]
  have nothing : (∑ n ∈ Finset.range m, (tests n).weight * (tests n).excess (P n) *
      (if n.succ ≤ m then 0 else 1)) = 0 :=
    Finset.sum_eq_zero fun n hn => by simp [Nat.succ_le_of_lt (Finset.mem_range.mp hn)]
  rw [nothing, zero_add, ite_eq_right (Nat.not_succ_le_self m), mul_one, Test.excess, quote]
  change 1 * max 0 (-P m (query m) - -1) ≤ 1
  rw [one_mul]
  have h : 0 ≤ P m (query m) := (market_unit table unit policies model m (query m)).1
  exact max_le zero_le_one (by linarith)

/-- Every prefix, including the current unsettled position, has loss below 25. -/
theorem loss (N : ℕ) : (∑ n ∈ Finset.range (N+1), (tests n).loss (P n)) < 25 := by
  have early : ∀ n ≤ N, ∀ w ∈ W.atDay n, (tests n).quote (pay w) ≤ (tests n).upper + 1 := by
    intro n _ w _
    rw [quote]
    change -pay w (query n) ≤ -1 + (1 : ℚ)
    unfold pay
    split <;> norm_num
  have h := checked_delayed idle (fun _ => audit) (market_checked table unit policies model N)
    ⟨N, Nat.le_refl N⟩ 0 1 Nat.succ (fun _ => 1) (by simp) early
    (fun n _ => settled n) (fun m _ => by rw [Nat.cast_one]; exact open_risk m)
  change activeLoss (2*0) tests P N < _ at h
  norm_num [activeLoss] at h
  exact h

def rule : Rule ℕ := fun n h => checked table unit policies model n h

example : Rule.market rule = P := rfl

def play :=
  let h := (Rule.history rule 2).val
  (List.range 2).map fun n =>
    let i := pick n (fun d => h d.val)
    (i, h n i)

#guard play = [(0,0), (0,1/2)]
#eval play

end AdaptiveDelayExamples
