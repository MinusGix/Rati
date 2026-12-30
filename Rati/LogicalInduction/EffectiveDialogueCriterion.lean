/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveDialogueGate
import Rati.LogicalInduction.EffectiveSignalExample

/-!
# A criterion for trading with finite but adaptive observations

The promise A contains the answers to every possible observation.
In each interior interval one allowed tape must have all its finite
parts realized densely. For total procedures this reduces to the
finite-question criterion. For honest replies the tape must itself
come from some unit price, possibly outside the interval.
-/

namespace Rati.LogicalInduction.Universal.Effective.Dialogue

open Adaptive Reader

variable {ι Φ World : Type*} {test : ι → ℚ → Bool} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {A : Set (ι → Bool)} {r : (ι → Bool) → Policy Φ}

theorem protects_iff_open (sub : truthful test ⊆ A) (cover : CountableSubcover A)
    (ends : Signal.Endpoints W eval claim) (unresolved : Unresolved W eval claim)
    (proof : Confirmed W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) :
    Dialogue.Protects W eval test claim A ↔ Centers test A := by
  refine ⟨fun can => ?_, fun rich => rich.protects sub ends proof unit live⟩
  by_contra lack
  obtain ⟨f, done, win⟩ := exploits sub cover lack unresolved proof
    (fun n w hw => unit w (W.anti (Nat.zero_le _) hw) _)
  obtain ⟨P, prices, safe⟩ := can _ (Set.countable_singleton f) (by simpa using done)
  exact safe _ ⟨f, rfl, rfl⟩ (win P (fun n => prices n _))

theorem protects_iff (sub : truthful test ⊆ A) (cover : CountableSubcover A)
    (ends : Signal.Endpoints W eval claim) (proof : Confirmed W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) :
    Dialogue.Protects W eval test claim A ↔
      Centers test A ∨ ∃ m, ∀ n ≥ m, ∀ w ∈ W.atDay n, eval w (claim n) = 1 := by
  rcases ends.alternative with ongoing | late
  · rw [protects_iff_open sub cover ends ongoing proof unit live]
    refine or_iff_left ?_ |>.symm
    rintro ⟨m, known⟩
    obtain ⟨n, le, w, hw, eq⟩ := ongoing m
    exact zero_ne_one (eq.symm.trans (known n le w hw))
  exact iff_of_true (fun C count _ => Signal.known _ unit late C count) (.inr late)

theorem truthful_iff
    (ends : Signal.Endpoints W eval claim) (unresolved : Unresolved W eval claim)
    (proof : Confirmed W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) :
    Dialogue.Protects W eval test claim (truthful test) ↔ Centers test (truthful test) :=
  protects_iff_open (Set.Subset.refl _) (subcover_truthful _) ends unresolved proof unit live

open OpenFrontier

theorem bits_iff (sub : truthful test ⊆ A) (cover : CountableSubcover A) :
    Dialogue.Protects bits bitPayoff test id A ↔ Centers test A := by
  have zero : ∀ n, ∃ w ∈ bits.atDay n, bitPayoff w (id n) = 0 :=
    fun n => ⟨fun i => decide (i < n), fun i hi => by simp [hi], by simp [bitPayoff]⟩
  exact protects_iff_open sub cover (fun n => .inl (zero n)) (fun n => ⟨n, le_rfl, zero n⟩)
    (fun n => ⟨n+1, fun w hw => by simp [bitPayoff, hw n (Nat.lt_succ_self _)]⟩)
    (fun w _ j => by unfold bitPayoff; split <;> simp)
    ⟨fun _ => true, Set.mem_iInter.mpr (fun _ _ _ => rfl)⟩

theorem bits_truthful_iff :
    Dialogue.Protects bits bitPayoff test id (truthful test) ↔ Centers test (truthful test) :=
  bits_iff (Set.Subset.refl _) (subcover_truthful _)

/-- A center at each positive left endpoint implies a single dense
answer on the whole interval for every fixed finite set of questions. -/
theorem Centers.room (rich : Centers test A) : Room test := by
  classical
  obtain ⟨c, pos, le, hit⟩ := rich
  refine ⟨c, pos, le, fun S => ?_⟩
  have finite : (Set.range (pattern test S)).Finite := S.powerset.finite_toSet.subset (by
    rintro _ ⟨d, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.filter_subset ..))
  apply Signal.denseAnswer_of_finite_range finite pos
  intro a ap lt
  obtain ⟨v, _, center⟩ := hit a ap lt
  refine ⟨S.filter fun i => v i, fun l u lo gap hi => ?_⟩
  obtain ⟨d, dl, du, agree⟩ := center S l u lo gap hi
  exact ⟨d, dl, du, Finset.filter_congr fun i mem => by
    rw [show test i d = v i from agree i mem]⟩

theorem centers_univ_iff : Centers test Set.univ ↔ Room test := by
  refine ⟨Centers.room, fun rich => ?_⟩
  obtain ⟨c, pos, le, ok⟩ := rich
  obtain ⟨v, good⟩ := thick_iff_center.mp ok
  exact ⟨c, pos, le, fun _ ap _ => ⟨v, trivial, fun S l u lo => good S l u (ap.trans lo)⟩⟩

/-- Reading the entire answer vector at once entails the criterion
for querying just finitely many of its bits on each truthful path. -/
theorem centers_of_interior (dense : Signal.Interior (answers test)) :
    Centers test (truthful test) := by
  obtain ⟨c, pos, le, hit⟩ := dense
  refine ⟨c, pos, le, fun a ap lt => ?_⟩
  obtain ⟨v, hv⟩ := hit a ap lt
  obtain ⟨l, al, lc⟩ := exists_between lt
  obtain ⟨u, lu, uc⟩ := exists_between lc
  obtain ⟨d, dl, du, rfl⟩ := hv l u al lu uc
  refine ⟨_, truthful_mem (ap.trans (al.trans dl)).le (du.le.trans (uc.le.trans le)),
    fun S x y lo gap hi => ?_⟩
  obtain ⟨e, xe, ey, eq⟩ := hv x y lo gap hi
  exact ⟨e, xe, ey, fun i _ => congrFun eq i⟩

end Rati.LogicalInduction.Universal.Effective.Dialogue
