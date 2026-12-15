/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.RelativeCalibration

/-!
# Which dictionary and which physics can the reader identify?

A reached sensor label can be translated up to equality of one-step
response rows. A bijection can fill one missing entry by elimination.
The common names of the hidden states are always arbitrary.
-/

@[expose] public section

namespace Rati.Physics.Relative

variable {A L S T : Type}

namespace Data

/-- All archive labels have different action responses. -/
def Separates (D : Data A L) := Function.Injective D.first

/-- At most one sensor label never appears after an action. -/
def Covers (D : Data A L) := ∀ y z, ¬ D.Seen y → ¬ D.Seen z → y = z

end Data

namespace World

variable (W : World A L S)

theorem fits_iff (p : Equiv.Perm L) :
    W.data.Fits p ↔ ∀ y, W.data.Seen y → W.data.first (p y) = W.live y := by
  constructor
  · rintro h _ ⟨x, a, rfl⟩
    exact (h x a).trans (W.second_eq x a)
  · intro h x a
    exact (h _ ⟨x, a, rfl⟩).trans (W.second_eq x a).symm

/-- Swapping two indistinguishable archive rows preserves every observation. -/
private theorem swap_rows [DecidableEq L] {x z : L} (eq : W.data.first x = W.data.first z) :
    W.data.Fits (W.translate.trans (Equiv.swap x z)) := by
  rw [fits_iff]
  intro y _
  rw [← W.translated y, Equiv.trans_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- A local criterion even when the whole dictionary is ambiguous. -/
theorem entry_iff {y : L} (seen : W.data.Seen y) (x : L) :
    (∃ p : Equiv.Perm L, W.data.Fits p ∧ p y = x) ↔ W.data.first x = W.live y := by
  classical
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (W.fits_iff _).mp hp _ seen
  · intro h
    exact ⟨_, W.swap_rows ((W.translated y).trans h.symm), Equiv.swap_apply_left _ _⟩

/-- The observed tables force the entire relative dictionary. -/
def Identified := ∀ p : Equiv.Perm L, W.data.Fits p → p = W.translate

theorem identified_iff : W.Identified ↔ W.data.Separates ∧ W.data.Covers := by
  classical
  constructor
  · intro unique
    constructor
    · intro x z eq
      have h := DFunLike.congr_fun (unique _ (W.swap_rows eq)) (W.translate.symm x)
      simpa using h.symm
    · intro y z hy hz
      have fit : W.data.Fits ((Equiv.swap y z).trans W.translate) := by
        rw [fits_iff]
        intro w hw
        have a : w ≠ y := fun eq => hy (eq ▸ hw)
        have b : w ≠ z := fun eq => hz (eq ▸ hw)
        rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne a b, translated]
      have h := DFunLike.congr_fun (unique _ fit) y
      simpa using h.symm
  · rintro ⟨sep, cover⟩ p hp
    have known (y : L) (hy : W.data.Seen y) : p y = W.translate y :=
      sep (((W.fits_iff p).mp hp y hy).trans (W.translated y).symm)
    ext y
    by_cases seen : W.data.Seen y
    · exact known y seen
    · let z := W.translate.symm (p y)
      have eq : W.translate z = p y := W.translate.apply_symm_apply _
      have miss : ¬ W.data.Seen z := by
        intro hz
        have zy := p.injective ((known z hz).trans eq)
        exact seen (zy ▸ hz)
      exact eq.symm.trans (congrArg W.translate (cover z y miss seen))

/-- The same phenomenon described with different names for physical states. -/
def Renaming (V : World A L T) : Prop :=
  ∃ g : S ≃ T, (∀ s, V.memory (g s) = W.memory s) ∧
    (∀ s, V.sensor (g s) = W.sensor s) ∧ ∀ s a, g (W.step s a) = V.step (g s) a

/-- The one-step table plus the relative dictionary determines all physics
up to a simultaneous renaming of the hidden states. -/
theorem renaming_iff (V : World A L T) :
    W.Renaming V ↔ W.data.first = V.data.first ∧ W.translate = V.translate := by
  constructor
  · rintro ⟨g, mem, sense, step⟩
    constructor
    · funext x a
      have h : g (W.memory.symm x) = V.memory.symm x := V.memory.injective (by simp [mem])
      change W.sensor _ = V.sensor _
      rw [← h, ← step, sense]
    · ext y
      have h : g (W.sensor.symm y) = V.sensor.symm y := V.sensor.injective (by simp [sense])
      simp [translate, ← h, mem]
  · rintro ⟨first, dict⟩
    let g := W.sensor.trans V.sensor.symm
    have mem (s : S) : V.memory (g s) = W.memory s := by
      change V.translate (W.sensor s) = _
      rw [← dict]
      simp [translate]
    refine ⟨g, mem, fun s => by simp [g], ?_⟩
    intro s a
    apply V.sensor.injective
    have h : W.data.first (W.memory s) a = V.data.first (V.memory (g s)) a := by rw [mem, first]
    simpa [data, g] using h

/-- Identification of the dictionary is exactly identification of the
physical description up to hidden-state names. -/
theorem physics_iff :
    W.Identified ↔ ∀ V : World A L L, V.data = W.data → W.Renaming V := by
  constructor
  · intro unique V same
    apply (W.renaming_iff V).mpr
    exact ⟨by rw [same], (unique _ (same ▸ V.fits)).symm⟩
  · intro h p hp
    obtain ⟨V, same, eq⟩ := (realization_iff _ _).mpr hp
    exact eq.symm.trans ((W.renaming_iff V).mp (h V same)).2.symm

/-- Any absolute sensor dictionary is compatible with the entire measured
history. Both the archive encoding and the physics change along with it. -/
theorem any_sensor (q : T ≃ L) :
    ∃ V : World A L T, V.sensor = q ∧ V.data = W.data ∧ V.translate = W.translate := by
  let V : World A L T :=
    ⟨q.trans W.translate, q, fun t a => q.symm (W.live (q t) a)⟩
  have dict : V.translate = W.translate := by ext; simp [translate, V]
  have live : V.live = W.live := by
    funext y a
    simp [V, World.live]
  have first : V.data.first = W.data.first := by
    funext x
    obtain ⟨y, rfl⟩ := W.translate.surjective x
    rw [W.translated, ← dict, V.translated, live]
  have second : V.data.second = W.data.second := by
    funext x a
    rw [V.second_eq, W.second_eq, first, live]
  exact ⟨V, rfl, congrArg₂ Data.mk first second, dict⟩

end World

end Rati.Physics.Relative
