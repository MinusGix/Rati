/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesForecast
import Rati.Condensation.ParityInteractiveCopiesTransfers
import Rati.Condensation.ParityInteractiveCopiesRecords

/-!
# Exact prediction frontiers for all optimal conversations
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

variable {n : Noise} {μ : Law Bool} {i : Binary.Report} {m : Mode}
  {S E : Type} [Fintype E] {s : World Bool Bool → S} {ρ : Law E}
  {d : ℕ} {proj : E → World Bool Bool} {Y : Finset Bool → Type}
  {a : (D : Finset Bool) → E → Y D}

/-- Coordinates are in speaking order. The full reply has a single
jointly optimal decision. The other modes give the subset sums of
the independently distinguishable disagreements. -/
def errors (n : Noise) (m : Mode) : Set (Bool → ℝ) :=
  if m = .full then {Risk.rate n.p (rate n) 1} else frontier n.p (rate n) m

theorem record_errors (h : μ.p i.2 = rate n) (m : Mode) :
    (law n μ μ).DecisionFrontier parity (record i m) (errors n m) := by
  unfold errors
  split
  · rename_i l
    subst m
    exact (Risk.predict_marked (full_ordered h) (unit n).1 zero_le_one (readable n)).pareto
  rename_i k
  have b := mark_frontier n μ i k (by rw [h]; exact readable n)
  rwa [h] at b

theorem Starts.predict (h : Starts n μ s) :
    ∃ m, Allowed n m ∧ (law n μ μ).DecisionFrontier parity s (errors n m) := by
  obtain ⟨i,c,m,k,e⟩ := h
  exact ⟨m,k,(record_errors c m).same fun w z => (e w z).symm⟩

theorem Form.predict (h : Form n μ s) :
    ∃ (b : Bool) (m : Mode), Allowed n m ∧
      (law n μ μ).DecisionFrontier (fun j => parity (j ^^ b)) s (errors n m) := by
  rcases h with h|h
  · obtain ⟨m,k,w⟩ := h.predict
    exact ⟨false,m,k,by simpa using w⟩
  obtain ⟨m,k,w⟩ := h.predict
  have p := w.pull (swap_push n μ μ)
  have z : (fun j => (parity j : World Bool Bool → Bool) ∘ Prod.swap) =
      (fun j => parity (j ^^ true)) := by
    funext j
    cases j <;> rfl
  rw [z] at p
  exact ⟨true,m,k,p⟩

/-- Exact deterministic prediction frontier for every optimal
decodable code, on any finite extension. The Boolean b names
the first speaker. -/
theorem forecast (push : ρ.Push (law n μ μ) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a) (sent : Public d proj (a Finset.univ))
    (opt : worst ρ (fun i => obs i ∘ proj) a = value n) :
    ∃ (b : Bool) (m : Mode), Allowed n m ∧ ρ.DecisionFrontier (fun j => parity (j ^^ b) ∘ proj)
      (a Finset.univ) (errors n m) := by
  obtain ⟨_,f,h,e⟩ := sent
  obtain ⟨b,m,k,w⟩ := ((records_iff push dec h e).mp opt).1.predict
  exact ⟨b,m,k,(w.pull push).same (fun u v => (e u v).symm)⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
