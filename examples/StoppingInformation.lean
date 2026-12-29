import Rati.Bridge.StoppingInformation

/-!
Two groups of two goals each. In the first group a rescue forces the cheap
rule to continue on both goals. In the second group one goal is cheaper
with the full script, but the cheap rule saves work by stopping on both.
-/

namespace StoppingInformationExamples

open Rati.Bridge.Stopping Rati.Bridge.Stopping.Information Rati.Bridge.LemmaReuse

def replay : Bool × Bool → Search
  | (false, false) => ⟨⟨true, 11⟩, ⟨false, 1⟩⟩
  | (false, true)  => ⟨⟨false, 11⟩, ⟨false, 2⟩⟩
  | (true, false)  => ⟨⟨true, 7⟩, ⟨true, 1⟩⟩
  | (true, true)   => ⟨⟨true, 2⟩, ⟨true, 4⟩⟩

def label (x : Bool × Bool) := x.1

theorem gains :
    gain replay id label false = 9 ∧ gain replay id label true = 2 := by
  decide +kernel

theorem observed : groups id label = Finset.univ := by
  decide +kernel

/-- A flat price per group supports inspecting exactly the first group
at any price from two through nine, including both ties. -/
theorem price_interval (c : ℚ) :
    (∃ p : Policy (Bool × Bool) Bool, p.inspect = Bool.not ∧
      Retains (play replay id (p.go label)) ∧
      net replay id label (fun _ => c) p =
        net replay id label (fun _ => c) (select replay id label (fun _ => c))) ↔
      2 ≤ c ∧ c ≤ 9 := by
  rw [schedule_iff, observed]
  simp [Bool.forall_bool, Optimal, gains.1, gains.2, and_comm]

def price (_ : Bool) : ℚ := 3
def chosen := select replay id label price

/-- No inspection saves four. Inspecting everywhere would save fifteen
before paying six. Selective inspection saves ten after paying three. -/
theorem comparison :
    saved replay label (best replay label) = 4 ∧
    saved replay id (best replay id) - (∑ n ∈ groups id label, price n) = 9 ∧
    net replay id label price chosen = 10 := by
  decide +kernel

theorem safe : Retains (play replay id (chosen.go label)) :=
  select_retains replay id label price

theorem strict :
    max (saved replay label (best replay label))
      (saved replay id (best replay id) - (∑ n ∈ groups id label, price n)) <
      net replay id label price chosen := by
  rw [comparison.1, comparison.2.1, comparison.2.2]
  norm_num

end StoppingInformationExamples
