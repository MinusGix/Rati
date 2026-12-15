import Rati.Counterfactual.LayoutMemory

/-! Run with `lake env lean examples/Protection.lean` after building the library. -/

open Rati.Physics Rati.Counterfactual.SharedPremise

namespace Protection

abbrev Wire := Fin 4

-- Three investments. The same world will be encoded differently as the
-- weight of the reading bill changes.
def options : Menu Wire (Fin 3) where
  protect l := if l = 0 then ∅ else if l = 1 then {0} else {0, 1}
  cost l := if l = 0 then 0 else if l = 1 then 2 else 6

def bills (w : ℕ) := (options.bill w 0, options.bill w 1, options.bill w 2)

#eval [1, 2, 3, 4, 5].map bills
#guard bills 1 = (3, 4, 7)
#guard bills 3 = (9, 8, 9)
#guard bills 5 = (15, 12, 11)

-- Hidden state-dependent investment cannot get below eight at weight three.
example : ¬ ∃ install : Finset Wire → Fin 3, ∃ store : Finset Wire → Bool, ∃ read,
    options.Meets 3 7 install store read := by
  rw [options.hidden_iff (by decide)]
  decide

example : options.Meets 3 8 (fun _ => 1) (parityOn (options.protect 1)ᶜ) (options.decode 1) :=
  options.fixed_attained 3 1

-- At weight two, two layouts tie at the minimum. They require incompatible
-- partitions even when we allow different decoders for the two layouts.
#guard bills 2 = (6, 6, 8)
example (store : Finset Wire → Bool) (r s : Bool → Wire → Wire → Experiment.Test Wire Bool Bool)
    (a : options.Meets 2 6 (fun _ => 0) store r)
    (b : options.Meets 2 6 (fun _ => 1) store s) : False := by
  have first := options.protected_iff (l := 0) (w := 2) (by decide) (by decide) a 0
  have second := options.protected_iff (l := 1) (w := 2) (by decide) (by decide) b 0
  exact (by decide : 0 ∉ options.protect 0) (first.mpr (second.mp (by decide)))

-- Two stored bits suffice for four exposed wires with one reading.
example : ∃ record : Finset Wire → (Fin 2 → Bool), ∃ read,
    options.Recovers 1 (fun _ => 0) record read :=
  (options.fixed_capacity_iff 0 2 1 (by decide) (by decide)).mpr (by decide)

-- The next menu has two equal-price layouts, each protecting one sensor.
def switch : Menu Wire Bool where
  protect side := if side then {1} else {0}
  cost _ := 2

-- With a hidden switch, cost eight is attained and seven is impossible.
example : switch.Meets 3 8 (fun _ => false) (parityOn (switch.protect false)ᶜ)
    (switch.decode false) := switch.fixed_attained 3 false

example : ¬ ∃ install : Finset Wire → Bool, ∃ store : Finset Wire → Bool, ∃ read,
    switch.Meets 3 7 install store read := by
  rw [switch.hidden_iff (by decide)]
  decide

-- The visible switch itself stores the parity of the first pair.
def left : Finset Wire := {0, 1}
def right : Finset Wire := {2, 3}
def record (S : Finset Wire) := (parityOn left S, parityOn right S)

def read (m : Bool × Bool) (i q : Wire) :=
  if i ∈ left then switch.blockRead m.1 left m.1 i q
  else switch.blockRead m.1 right m.2 i q

theorem visible : switch.Recovers 1 Prod.fst record read := by
  intro S i q
  by_cases hi : i ∈ left
  · rw [read, ite_eq_left hi]
    exact switch.block_correct (by decide) _ S i q left _ (fun _ => ⟨hi, by decide, rfl⟩)
  · rw [read, ite_eq_right hi]
    have hr := (by decide : ∀ j : Wire, j ∉ left → j ∈ right) i hi
    exact switch.block_correct (by decide) _ S i q right _ (fun _ => ⟨hr, by decide, rfl⟩)

example : switch.Meets 3 5 (Prod.fst ∘ record) record read :=
  visible.meets 3 5 (fun _ => le_rfl)

-- Even two visible bits cannot recover all four wires without any readings.
example (place : Finset Wire → Bool) (msg : Finset Wire → Bool × Bool)
    (reader : Bool × Bool → Wire → Wire → Experiment.Test Wire Bool Bool)
    (budget : ℕ) (h : switch.Meets 3 budget place msg reader) : 5 ≤ budget := by
  obtain ⟨_, cost⟩ := switch.record_lower (by decide) h
  exact cost

def trial (S : Finset Wire) (i q : Wire) :=
  let t := read (record S) i q
  ((repaired Wire).conduct S t, (repaired Wire).spent (switch.price (record S).1 i) S t)

#eval (record {0, 2}, trial {0, 2} 1 1, trial {0, 2} 2 2)
#guard ∀ S, ∀ i q, trial S i q = (decide (q ∈ S), 1)

end Protection
