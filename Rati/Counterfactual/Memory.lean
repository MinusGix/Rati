/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Counterfactual.RelevantCloth
import Rati.Physics.DecisionMemory

/-!
# What must a reasoner retain about a damaged dependency network?

The readout asks whether a wire still has all its premises. A supported
wire may be contaminated by a clash. The queries below deliberately
forget that additional distinction.
-/

namespace Rati.Counterfactual.RelCloth

open Physics

variable {W : Type} [DecidableEq W] [Fintype W] (sys : RelCloth W)

/-- The one bit of the four-valued readout used in these experiments. -/
def support : Experiment W (Finset W) Bool :=
  ⟨fun u S => decide (sys.IsSupported S u)⟩

theorem support_iff (u : W) (S : Finset W) :
    sys.support.run u S = true ↔ sys.evalRelWire S u ≠ .n := by
  by_cases h : sys.IsSupported S u <;> by_cases hc : sys.IsContaminated S u <;>
    simp [support, evalRelWire, h, hc]

/-- The unknown context is the wire that was removed. -/
def singleCut : Experiment W W Bool :=
  ⟨fun u v => sys.support.run u (ClothSystem.sever v Finset.univ)⟩

theorem singleCut_iff (u v : W) :
    sys.singleCut.run u v = true ↔ ¬ sys.DependsOn u v := by
  simp only [singleCut, support, decide_eq_true_eq, IsSupported, ClothSystem.sever,
    Finset.mem_erase, Finset.mem_univ, and_true]
  exact ⟨fun h huv => h v huv rfl, fun h w hw he => h (he ▸ hw)⟩

/-- Single cuts give the same support answers everywhere exactly within
a strongly connected component. -/
theorem singleCut_response_iff (v w : W) :
    sys.singleCut.response v = sys.singleCut.response w ↔
      sys.DependsOn v w ∧ sys.DependsOn w v := by
  have test (u a b : W) (h : sys.singleCut.response a = sys.singleCut.response b) :
      sys.DependsOn u a ↔ sys.DependsOn u b := by
    have he : sys.singleCut.run u a = sys.singleCut.run u b := congrFun h u
    apply not_iff_not.mp
    rw [← singleCut_iff, ← singleCut_iff, he]
  constructor
  · intro h
    exact ⟨(test v v w h).mp (sys.dependsOn_refl v),
      (test w v w h).mpr (sys.dependsOn_refl w)⟩
  · rintro ⟨hvw, hwv⟩
    funext u
    apply Bool.eq_iff_iff.mpr
    rw [Experiment.response, Experiment.response, singleCut_iff, singleCut_iff]
    exact not_congr ⟨fun h => sys.dependsOn_trans h hvw, fun h => sys.dependsOn_trans h hwv⟩

def furtherCuts : Experiment (W × Finset W) (Finset W) Bool :=
  ⟨fun (u, D) S => sys.support.run u (S \ D)⟩

def restore : Experiment (W × Finset W) (Finset W) Bool :=
  ⟨fun (u, D) S => sys.support.run u (S ∪ D)⟩

/-- Asking about any additional deletions gives no new distinctions
once every current support answer is available. -/
theorem furtherCuts_response_iff (S T : Finset W) :
    sys.furtherCuts.response S = sys.furtherCuts.response T ↔
      sys.support.response S = sys.support.response T := by
  have cut (u : W) (D A : Finset W) :
      sys.furtherCuts.run (u, D) A = true ↔
        sys.support.run u A = true ∧ ∀ v, sys.DependsOn u v → v ∉ D := by
    simp only [furtherCuts, support]
    rw [decide_eq_true_eq, decide_eq_true_eq]
    simp only [IsSupported, Finset.mem_sdiff]
    exact ⟨fun h => ⟨fun v hv => (h v hv).1, fun v hv => (h v hv).2⟩,
      fun h v hv => ⟨h.1 v hv, h.2 v hv⟩⟩
  constructor
  · intro h
    funext u
    simpa [Experiment.response, furtherCuts] using congrFun h (u, ∅)
  · intro h
    funext ⟨u, D⟩
    have he : sys.support.run u S = sys.support.run u T := congrFun h u
    apply Bool.eq_iff_iff.mpr
    rw [Experiment.response, Experiment.response, cut, cut, he]

/-- The result survives adaptive choices of further cuts with reset. -/
theorem furtherCuts_test {A : Type} {S T : Finset W}
    (h : sys.support.response S = sys.support.response T)
    (test : Experiment.Test (W × Finset W) Bool A) :
    sys.furtherCuts.conduct S test = sys.furtherCuts.conduct T test :=
  sys.furtherCuts.conduct_eq ((sys.furtherCuts_response_iff S T).mpr h) test

/-- Restoring all wires except the one queried tests its original presence. -/
theorem restore_test (u : W) (S : Finset W) :
    sys.restore.run (u, Finset.univ.erase u) S = true ↔ u ∈ S := by
  simp only [restore, support, decide_eq_true_eq, IsSupported, Finset.mem_union,
    Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro h
    exact (h u (sys.dependsOn_refl u)).resolve_right (fun hn => hn rfl)
  · intro hu v _
    by_cases h : v = u
    · exact Or.inl (h.symm ▸ hu)
    · exact Or.inr h

theorem restore_injective : Function.Injective sys.restore.response := by
  intro S T h
  ext u
  rw [← sys.restore_test u S, ← sys.restore_test u T]
  exact iff_of_eq (congrArg (· = true) (congrFun h (u, Finset.univ.erase u)))

/-- With no later side information the message must then encode the entire
active set. This lower bound also covers encoders that mix all the wires. -/
theorem restore_lower {M : Type} [Fintype M] {store : Finset W → M}
    (h : sys.restore.Sufficient store) :
    2 ^ Fintype.card W ≤ Fintype.card M := by
  rw [← Fintype.card_finset]
  exact Fintype.card_le_of_injective store (fun _ _ he => sys.restore_injective (h he))

end Rati.Counterfactual.RelCloth
