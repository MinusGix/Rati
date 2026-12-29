import Rati.LogicalInduction.FourValued

/-!
A delayed contradiction. The negative report does not let us infer an
unrelated atom. The second example tests the scope of finite certificates.
-/

namespace EvidenceExamples

open Rati.LogicalInduction Rati.LogicalInduction.MovingClaims
open Rati.LogicalInduction.FourValued

def a : Formula Bool := .atom false
def b : Formula Bool := .atom true

/-- The positive report arrives on day zero and its opposite on day one. -/
def reports : ℕ → Set (Formula Bool)
  | 0 => {a}
  | 1 => {.neg a}
  | _ => ∅

def D := system reports

def forced (c : Claim Bool) : Test (Claim Bool) :=
  ⟨[(c, -1)], -1, 1, zero_le_one⟩

def counterexamples (premises : Finset (Formula Bool)) (c : Claim Bool) : ℕ :=
  ((system reports).countermodels premises (forced c)).card

/-- Of the 16 assignments, four support a without conflict. Releasing ¬a
removes all four. Two assignments still have no positive support for b. -/
theorem counts :
    counterexamples {a} (a, .both) = 4 ∧
    counterexamples {a, .neg a} (a, .both) = 0 ∧
    counterexamples {a, .neg a} (b, .positive) = 2 := by
  decide +kernel

/-- The same semantic checker discharges the proof in a dated certificate. -/
def day_one : D.Certificate 1 (forced (a, .both)) where
  premises := {a, .neg a}
  available := by
    intro r hr
    rw [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨0, by decide, by simp [D, system, reports]⟩
    · exact ⟨1, le_rfl, by simp [D, system, reports]⟩
  sound := by
    apply ((system reports).countermodels_empty {a, .neg a} (forced (a, .both))).mp
    apply Finset.card_eq_zero.mp
    have h := counts.2.1
    unfold counterexamples at h
    exact h

theorem too_early : ¬ Nonempty (D.Certificate 0 (forced (a, .both))) := by
  rintro ⟨c⟩
  let w (_ : Bool) : State := (true, false)
  have hw : w ∈ D.stream.atDay 0 := by
    rintro r ⟨d, hd, hr⟩
    have e : d = 0 := by omega
    subst d
    change r = a at hr
    subst r
    rfl
  have h := c.valid w hw
  norm_num [Test.quote, D, system, forced, a, w, interpret, PropExpr.fold, payoff, observe] at h

#eval counterexamples {a} (a, .both)
#eval counterexamples {a, .neg a} (a, .both)
#eval counterexamples {a, .neg a} (b, .positive)

namespace Infinite

/-- A model is either a witness indexed by a natural, or no witness.
Report i rules out witness i. Here the first release is already infinite. -/
def scan : Evidence (Option ℕ) Unit ℕ where
  eval w _ := if w.isSome then 1 else 0
  unit _ _ := by split <;> norm_num
  accepts i w := w ≠ some i
  release _ := Set.univ

def no_witness : Test Unit := ⟨[((), 1)], 0, 1, zero_le_one⟩

theorem valid_without_certificate :
    scan.Survives none ∧
    (∀ w ∈ scan.stream.atDay 0, no_witness.quote (scan.eval w) ≤ no_witness.upper) ∧
    ¬ Nonempty (scan.Certificate 0 no_witness) := by
  refine ⟨fun _ _ _ => by simp [scan], ?_, ?_⟩
  · rintro (_ | i) hw
    · simp [Test.quote, scan, no_witness]
    · exact (hw i ⟨0, le_rfl, Set.mem_univ _⟩ rfl).elim
  · rintro ⟨c⟩
    let i := c.premises.sup id + 1
    have accepted (j) (hj : j ∈ c.premises) : scan.accepts j (some i) := by
      have below : j ≤ c.premises.sup id := Finset.le_sup (f := id) hj
      exact fun h => (Nat.lt_succ_of_le below).ne (Option.some.inj h).symm
    have h := c.sound (some i) accepted
    norm_num [Test.quote, scan, no_witness] at h

end Infinite

end EvidenceExamples
