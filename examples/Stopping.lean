import Rati.Bridge.Stopping

/-!
Two records with the same observed count (`2`). The first replay of
`Order/Cofinal:39` and `Data/Set/Insert:56` had the following median raw
heartbeat counts. The proof below takes these measurements as inputs.
-/

namespace StoppingExamples

open Rati.Bridge.Stopping Rati.Bridge.LemmaReuse

def exampleSearch : Bool → Search
  | false => ⟨⟨false, 21865⟩, ⟨false, 14292⟩⟩
  | true => ⟨⟨true, 140614⟩, ⟨false, 39992⟩⟩

def count (_ : Bool) := 2

/-- Keeping the second proof means we cannot save on the first goal. -/
theorem collision : ¬ Separates exampleSearch count := by
  intro sep
  have impossible := sep true false rfl (Or.inl rfl) (by decide)
  norm_num [exampleSearch, Search.delta] at impossible

theorem loses_rescue : ¬ Retains (play exampleSearch count (fun n => decide (n ≤ 1))) := by
  rw [retains_iff]
  intro keep
  have impossible := keep true rfl
  contradiction

#guard best exampleSearch count 2
#guard saved exampleSearch count (best exampleSearch count) = 0
#guard saved exampleSearch id (best exampleSearch id) = 7573

/-- Any extra cost of distinguishing these goals must be recovered. -/
theorem price (bill : ℚ) :
    (∃ go : Bool → Bool, ∀ prize : Bool → ℚ, (∀ g, 0 ≤ prize g) →
      0 ≤ weighted (play exampleSearch id go) prize 0 bill) ↔ bill ≤ 7573 := by
  rw [affordable_iff]
  have eq : saved exampleSearch id (best exampleSearch id) = 7573 := by
    norm_num [saved, best, required, balance, Finset.sum_filter, exampleSearch,
      Search.delta, Search.rescue]
  rw [eq]

end StoppingExamples
