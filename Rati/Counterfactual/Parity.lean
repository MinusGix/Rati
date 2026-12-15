/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Counterfactual.PaidObservation

/-!
# One bit before a price change

After storage, any wire in J can become expensive. Its identity is revealed
and its value requested. The optimal one-bit code is unique up to negation.
-/

namespace Rati.Counterfactual.SharedPremise

open Physics Experiment

variable {I : Type} [Fintype I]

section
variable [DecidableEq I]

/-- The requested wire costs more than reading all the others together. -/
def spike (i j : I) : ℕ := if j = i then Fintype.card I + 1 else 1

/-- The budget applies separately to every actual path. -/
def Handles (J : Finset I) (store : Finset I → Bool)
    (read : Bool → I → Test I Bool Bool) (budget : ℕ) : Prop :=
  ∀ S i, i ∈ J →
    (repaired I).conduct S (read (store S) i) = (repaired I).run i S ∧
    (repaired I).spent (spike i) S (read (store S) i) ≤ budget

def parityOn (J S : Finset I) : Bool := decide ((S ∩ J).card % 2 = 1)

def toggle (i : I) (S : Finset I) : Finset I :=
  if i ∈ S then S.erase i else insert i S

omit [Fintype I] in
@[simp] theorem toggle_toggle (i : I) (S : Finset I) : toggle i (toggle i S) = S := by
  by_cases hi : i ∈ S
  · simp [toggle, hi, Finset.insert_erase hi]
  · simp [toggle, hi]

private theorem toggle_ne (i : I) (S : Finset I) :
    (repaired I).run i (toggle i S) ≠ (repaired I).run i S := by
  intro h
  have he := iff_of_eq (congrArg (· = true) h)
  by_cases hi : i ∈ S <;> simp [toggle, repaired_iff, hi] at he

private theorem toggle_other {i j : I} (ne : j ≠ i) (S : Finset I) :
    (repaired I).run j (toggle i S) = (repaired I).run j S := by
  apply Bool.eq_iff_iff.mpr
  unfold toggle
  split <;> simp [repaired_iff, ne]

def sensitive (store : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun i => store (toggle i S) ≠ store S

variable {J : Finset I} {store : Finset I → Bool} {read : Bool → I → Test I Bool Bool}
  {budget : ℕ}

/-- A cheap answer on the path from S forces sensitivity there. Other
contexts need only be decoded correctly, with no price guarantee. -/
theorem sensitive_of_cheap {i : I} {S : Finset I} (decode : Bool → Test I Bool Bool)
    (ok : ∀ T, (repaired I).conduct T (decode (store T)) = (repaired I).run i T)
    (cheap : (repaired I).spent (spike i) S (decode (store S)) ≤ Fintype.card I) :
    i ∈ sensitive store S := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun same => ?_⟩
  obtain ⟨k, ne, cost⟩ := (repaired I).different_cost (spike i)
    (x := S) (y := toggle i S) (decode (store S)) (by
      rw [ok, ← same, ok]
      exact (toggle_ne i S).symm)
  by_cases hk : k = i
  · have bound := cost.trans cheap
    simp [spike, hk] at bound
  · exact ne (toggle_other hk S).symm

private theorem sensitive_lower (h : Handles J store read budget)
    (cheap : budget ≤ Fintype.card I) (S : Finset I) : J ⊆ sensitive store S :=
  fun i hi => sensitive_of_cheap (fun m => read m i) (fun T => (h T i hi).1)
    ((h S i hi).2.trans cheap)

/-- Every additional sensitive direction j costs a reading. Toggling i or
toggling j gives the same Boolean message and opposite required answers.
On the path from the i-neighbor we must distinguish all those alternatives. -/
theorem sensitive_cost {S : Finset I} {i : I} (si : i ∈ sensitive store S)
    (decode : Bool → Test I Bool Bool)
    (ok : ∀ T, (repaired I).conduct T (decode (store T)) = (repaired I).run i T) :
    (sensitive store S).card - 1 ≤
      (repaired I).spent (spike i) (toggle i S) (decode (store (toggle i S))) := by
  let D := (sensitive store S).erase i
  let fee := fun j k => if k = i ∨ k = j then 1 else 0
  have fits (k : I) : (∑ j ∈ D, fee j k) ≤ spike i k := by
    by_cases hk : k = i
    · simpa [fee, spike, hk] using (Finset.card_le_univ D).trans (Nat.le_succ _)
    · by_cases mem : k ∈ D <;> simp [fee, spike, hk, mem]
  rw [← Finset.card_erase_of_mem si]
  apply le_trans _ ((repaired I).spent_sum_le (spike i) D fee fits _ _)
  rw [show ((sensitive store S).erase i).card = ∑ _j ∈ D, 1 by simp [D]]
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨ne, sj⟩ := Finset.mem_erase.mp hj
  have same : store (toggle i S) = store (toggle j S) := by
    have a := (Finset.mem_filter.mp si).2
    have b := (Finset.mem_filter.mp sj).2
    exact (by decide : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b) _ _ _ a b
  obtain ⟨k, diff, cost⟩ := (repaired I).different_cost (fee j)
    (x := toggle i S) (y := toggle j S) (decode (store (toggle i S))) (by
      rw [ok, same, ok, toggle_other ne.symm]
      exact toggle_ne i S)
  have hk : k = i ∨ k = j := by
    by_contra! bad
    exact diff ((toggle_other bad.1 S).trans (toggle_other bad.2 S).symm)
  simpa [fee, hk] using cost

private theorem sensitive_upper (h : Handles J store read budget)
    (cheap : budget ≤ Fintype.card I) (nonempty : J.Nonempty) (S : Finset I) :
    (sensitive store S).card - 1 ≤ budget := by
  obtain ⟨i, hi⟩ := nonempty
  exact (sensitive_cost (sensitive_lower h cheap S hi) (fun m => read m i)
    (fun T => (h T i hi).1)).trans (h (toggle i S) i hi).2

theorem spike_lower (h : Handles J store read budget) : J.card - 1 ≤ budget := by
  have size := Finset.card_le_univ J
  by_cases cheap : budget ≤ Fintype.card I
  · by_cases ne : J.Nonempty
    · exact (Nat.sub_le_sub_right (Finset.card_le_card (sensitive_lower h cheap ∅)) 1).trans
        (sensitive_upper h cheap ne ∅)
    · simp [Finset.not_nonempty_iff_eq_empty.mp ne]
  · omega

omit [Fintype I] in
private theorem parity_insert (J : Finset I) {S : Finset I} {i : I} (hi : i ∉ S) :
    parityOn J (insert i S) = (parityOn J S != decide (i ∈ J)) := by
  unfold parityOn
  by_cases h : i ∈ J
  · have eq : insert i S ∩ J = insert i (S ∩ J) := by
      ext j
      by_cases hj : j = i <;> simp [hj, h]
    rw [eq, Finset.card_insert_of_notMem (by simp [hi])]
    apply Bool.eq_iff_iff.mpr
    simp [h]
    omega
  · have eq : insert i S ∩ J = S ∩ J := by
      ext j
      by_cases hj : j = i <;> simp [hj, h]
    simp [eq, h]

/-- At the optimal budget the sensitive directions are exactly J.
Thus even an unrelated bit cannot be mixed into the optimal code. -/
theorem spike_unique (ne : J.Nonempty) (h : Handles J store read (J.card - 1))
    (S : Finset I) : store S = (store ∅ != parityOn J S) := by
  have cheap : J.card - 1 ≤ Fintype.card I := (Nat.sub_le _ _).trans (Finset.card_le_univ J)
  have exact_set (T : Finset I) : J = sensitive store T := by
    apply Finset.eq_of_subset_of_card_le (sensitive_lower h cheap T)
    have := sensitive_upper h cheap ne T
    have := Finset.card_pos.mpr ne
    omega
  induction S using Finset.induction_on with
  | empty => simp [parityOn]
  | @insert i S hi ih =>
    have diff : store (insert i S) ≠ store S ↔ i ∈ J := by
      rw [exact_set S]
      rw [sensitive, Finset.mem_filter, toggle, ite_eq_right hi]
      simp
    rw [parity_insert J hi]
    have bit : store (insert i S) = (store S != decide (i ∈ J)) := by
      by_cases hmem : i ∈ J
      · rw [decide_eq_true hmem]
        exact (by decide : ∀ a b : Bool, a ≠ b → a = (b != true)) _ _ (diff.mpr hmem)
      · simp [hmem, of_not_not (mt diff.mp hmem)]
    rw [bit, ih]
    exact (by decide : ∀ a b c : Bool, ((a != b) != c) = (a != (b != c))) _ _ _

end

section
variable [LinearOrder I]

/-- Inspect only the other possible targets. The polarity selects which
of the two message symbols represents even parity. -/
def parityRead (J : Finset I) (polarity m : Bool) (i : I) : Test I Bool Bool :=
  scan (J.erase i) fun U => (polarity != m) != parityOn J U

theorem spike_attained (J : Finset I) (polarity : Bool) :
    Handles J (fun S => polarity != parityOn J S) (parityRead J polarity) (J.card - 1) := by
  intro S i hi
  constructor
  · rw [parityRead, conduct_scan]
    have eq : parityOn J ((J.erase i).filter fun j => (repaired I).run j S = true) =
        parityOn J (S.erase i) := by
      unfold parityOn
      have sets : ((J.erase i).filter fun j => (repaired I).run j S = true) ∩ J =
          S.erase i ∩ J := by
        ext j
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_erase, repaired_iff]
        tauto
      rw [sets]
    rw [eq]
    dsimp only
    by_cases hm : i ∈ S
    · have hp := parity_insert J (Finset.notMem_erase i S)
      rw [Finset.insert_erase hm] at hp
      rw [(repaired_iff i S).mpr hm, hp]
      simp [hi]
    · rw [Finset.erase_eq_of_notMem hm, Bool.eq_false_iff.mpr (mt (repaired_iff i S).mp hm)]
      simp
  · rw [parityRead, spent_scan]
    calc
      _ = ∑ _j ∈ J.erase i, 1 := Finset.sum_congr rfl fun j hj => by
        simp [spike, (Finset.mem_erase.mp hj).1]
      _ ≤ _ := by simp [Finset.card_erase_of_mem hi]

/-- If any wire can be requested, read cheap targets directly. -/
def answer (J : Finset I) (polarity m : Bool) (expensive query : I) : Test I Bool Bool :=
  if query = expensive then parityRead J polarity m expensive else .ask query Test.done

/-- With at least two possible price spikes, allowing every query leaves
the sharp cost and optimal partition unchanged. The converse follows by
specializing any such decoder to the expensive query. -/
theorem all_queries_iff (J : Finset I) (two : 2 ≤ J.card) (store : Finset I → Bool) :
    (∃ read : Bool → I → I → Test I Bool Bool, ∀ S i, i ∈ J → ∀ q,
      (repaired I).conduct S (read (store S) i q) = (repaired I).run q S ∧
      (repaired I).spent (spike i) S (read (store S) i q) ≤ J.card - 1) ↔
    ∃ polarity, ∀ S, store S = (polarity != parityOn J S) := by
  constructor
  · rintro ⟨read, ok⟩
    have h : Handles J store (fun m i => read m i i) (J.card - 1) :=
      fun S i hi => ok S i hi i
    exact ⟨store ∅, spike_unique (Finset.card_pos.mp (by omega)) h⟩
  · rintro ⟨p, hp⟩
    refine ⟨answer J p, fun S i hi q => ?_⟩
    by_cases h : q = i
    · subst q
      rw [hp S, answer, ite_eq_left rfl]
      exact spike_attained J p S i hi
    · have one : 1 ≤ J.card - 1 := by omega
      simp [answer, h, conduct, spent, spike, one]

end

end Rati.Counterfactual.SharedPremise
