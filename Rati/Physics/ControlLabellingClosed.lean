/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlLabellingProduct
public import Rati.Physics.ControlHistories

/-!
# Uniform initialization when only the external readout is fixed

Characterize all coordinate changes on the closed machine that preserve
a specified external reading. Conjugation preserves each physical trajectory,
but a constant initial register in the new coordinates can correspond to
different old values in different external contexts.
-/

@[expose] public section

namespace Rati.Physics

variable {M S : Type}

namespace Labelling

/-- Decode the new label in the context where it was used. -/
def chart (c : Layout S M) : M × S ≃ M × S where
  toFun z := (c z.2 z.1, z.2)
  invFun z := ((c z.2).symm z.1, z.2)
  left_inv z := Prod.ext ((c z.2).symm_apply_apply _) rfl
  right_inv z := Prod.ext ((c z.2).apply_symm_apply _) rfl

/-- Every invertible change of coordinates preserving the external
readout is exactly a context-dependent permutation of the register. -/
theorem chart_iff (e : M × S ≃ M × S) :
    (∀ z, (e z).2 = z.2) ↔ ∃! c, chart c = e := by
  constructor
  · intro fixed
    have inv (z) : (e.symm z).2 = z.2 :=
      (fixed _).symm.trans (congrArg Prod.snd (e.apply_symm_apply z))
    let c (s : S) : Equiv.Perm M := {
      toFun m := (e (m, s)).1
      invFun m := (e.symm (m, s)).1
      left_inv m := by
        have eq : ((e (m, s)).1, s) = e (m, s) := Prod.ext rfl (fixed (m, s)).symm
        change (e.symm ((e (m, s)).1, s)).1 = m
        rw [eq, e.symm_apply_apply]
      right_inv m := by
        have eq : ((e.symm (m, s)).1, s) = e.symm (m, s) := Prod.ext rfl (inv (m, s)).symm
        change (e ((e.symm (m, s)).1, s)).1 = m
        rw [eq, e.apply_symm_apply] }
    exact ⟨c, Equiv.ext fun z => Prod.ext rfl (fixed z).symm, fun d eq =>
      funext fun s => Equiv.ext fun m => congrArg (fun u : M × S ≃ M × S =>
        (u (m, s)).1) eq⟩
  · rintro ⟨c, rfl, _⟩ _
    rfl

end Labelling

namespace Embedded.ClosedSystem

open Labelling

variable (F : ClosedSystem M S) (c : Layout S M)

/-- The same closed evolution in the new coordinates. -/
def recode : ClosedSystem M S :=
  ⟨fun z => (chart c).symm (F.step (chart c z))⟩

theorem recode_run (n : ℕ) (m : M) (s : S) :
    (F.recode c).run n m s = F.run n (c s m) s := by
  induction n generalizing m s with
  | zero => rfl
  | succ n ih =>
    let z := F.step (c s m, s)
    change (F.recode c).run n ((c z.2).symm z.1) z.2 = F.run n z.1 z.2
    rw [ih, Equiv.apply_symm_apply]

/-- All contexts and times are tested with the same initial register. -/
def profile (m : M) (s : S) (n : ℕ) := F.run n m s

/-- Membership in the intersection permits a different successful seed
in each register description. -/
def assuredProfiles := forced (V := fun _ => ℕ → S) F.profile

theorem menu_iff (f : S → ℕ → S) :
    f ∈ menu (V := fun _ => ℕ → S) F.profile c ↔
      ∃ m, ∀ s n, (F.recode c).run n m s = f s n := by
  simp only [menu, Set.mem_ofPred_eq, recode_run, funext_iff, profile]

theorem assuredProfiles_iff (f : S → ℕ → S) :
    f ∈ F.assuredProfiles ↔ ∀ d : Layout S M, ∃ m, ∀ s n, (F.recode d).run n m s = f s n :=
  forall_congr' fun d => F.menu_iff d f

/-- Distinct profiles surviving all changes of chart give one
indecomposable state coordinate and permit every cut of the contexts. -/
theorem assuredProfiles_product {f g : S → ℕ → S}
    (h : f ∈ F.assuredProfiles) (k : g ∈ F.assuredProfiles) (diff : f ≠ g) :
    (assured F.profile).ProductView (V := fun _ : Unit => S) (fun _ => id) ∧
      ∀ B, ControlFactors.Cut (V := fun _ => ℕ → S) F.assuredProfiles B :=
  ⟨assured_product F.profile h k diff, (oneSite (V := fun _ => ℕ → S) F.profile).cut⟩

end Embedded.ClosedSystem
end Rati.Physics
