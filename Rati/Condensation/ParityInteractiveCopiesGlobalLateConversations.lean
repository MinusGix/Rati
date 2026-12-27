/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalLateSplit
import Rati.Condensation.ParityInteractiveCopiesGlobalComparison

/-!
# Exact cost of choosing a late conversation before seeing the task
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

namespace LawData

/-- Keep the speaking order and ask for both opposite marks. -/
def oppositeBoth (a : Plan) : Plan := (!a.1,a.2.1,.both)

variable (l : LawData) {μ : Law Bool} {r : Bool} (e : μ.p r = l.q)
include e

theorem opposite_form (a : Plan) : Form l.n μ (Plan.say r (oppositeBoth a)) := by
  have k := ((l.late_modes (m := .both)).mpr (.inr (.inl rfl))).2
  rcases a with ⟨b,o,m⟩
  cases o
  · exact .inl ⟨(!b,r),e,.both,k,fun _ _ => Iff.rfl⟩
  exact .inr ⟨(!b,r),e,.both,k,fun _ _ => Iff.rfl⟩

theorem force (a : Plan) (w : Repeats l.n a.2.2) :
    ∃ P : Reward, P ∈ Channel.tests l.weights ∧
      l.loss (decide (a.2.2 = .rare)) ≤
        (view μ r (oppositeBoth a)).optimum P - (view μ r a).optimum P := by
  rcases a with ⟨b,o,m⟩
  change Repeats l.n m at w
  obtain ⟨z,h,v⟩ := l.stake (decide (m = .rare))
  have k : (strong (decide (m = .rare))).covers m := by
    rcases l.late_modes.mp w with rfl|rfl|rfl <;> decide
  have d := witness e l.small h.stable (!b) o w.1 k (show Mode.both ≠ .full by decide)
  rw [Bool.not_not,show agree l.q .both = l.q from rfl,show differ l.q .both = 0 from rfl,
    l.prize_eq,v] at d
  exact ⟨_,h.test (!b) o,d⟩

variable {S : Type} [Fintype S] {s : World Bool Bool → S}

/-- The worst rival is common to all three late modes.
A four-action problem witnesses this loss. -/
theorem cost {a : Plan} (w : Repeats l.n a.2.2)
    (i : (Dialogue.signal μ μ s).BlackwellDominates (view μ r a))
    (j : (view μ r a).BlackwellDominates (Dialogue.signal μ μ s)) :
    IsGreatest (competing l.n μ (Uncertain.contamination l.n l.c) s)
      (l.loss (decide (a.2.2 = .rare))) := by
  obtain ⟨P,h,k⟩ := l.force e a w
  exact certificate e l.crossed i j (fun d => l.upper e a d w) (l.opposite_form e a) h k

theorem conversations {d : ℕ} (h : Transcript d s) (v : maxExcess (raw l.n μ s) = value l.n) :
    ∃ a : Plan, Repeats l.n a.2.2 ∧
      (Dialogue.signal μ μ s).BlackwellDominates (view μ r a) ∧
      (view μ r a).BlackwellDominates (Dialogue.signal μ μ s) ∧
      IsGreatest (competing l.n μ (Uncertain.contamination l.n l.c) s)
        (l.loss (decide (a.2.2 = .rare))) := by
  obtain ⟨a,w,i,j⟩ := represented e l.crossed h v
  exact ⟨a,w,i,j,l.cost e w i j⟩

end LawData

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
