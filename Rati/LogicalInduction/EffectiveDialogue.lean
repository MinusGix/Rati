/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveReaderCoherent
import Rati.LogicalInduction.EffectiveSignalCriterion

/-!
# Asking questions subject to a promise

An answer tape must belong to a set A. At every allowed tape a finite
part of it suffices to decide today's orders. The questions needed to
do this may depend on today's replies. The extreme promises are the
whole binary cube and the actual replies to some unit discount.
-/

namespace Rati.LogicalInduction.Universal.Effective.Dialogue

open Adaptive Reader

variable {ι Φ World : Type*} {test : ι → ℚ → Bool} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {A : Set (ι → Bool)} {r : (ι → Bool) → Policy Φ}

/-- Answer tapes arising from possible prices. -/
def truthful (test : ι → ℚ → Bool) : Set (ι → Bool) :=
  answers test '' Set.Icc 0 1

theorem truthful_countable (test : ι → ℚ → Bool) : (truthful test).Countable :=
  (Set.to_countable _).image _

theorem truthful_mem {d : ℚ} (lo : 0 ≤ d) (hi : d ≤ 1) :
    answers test d ∈ truthful test := ⟨d, ⟨lo, hi⟩, rfl⟩

/-- Local determination of the chosen expressions on every promised tape.
This makes no assumption about how quickly the tests can be computed. -/
def Finishes (A : Set (ι → Bool)) (r : (ι → Bool) → Policy Φ) : Prop :=
  ∀ (n : ℕ) (h : Fin n → Φ → ℚ) v, v ∈ A → ∃ S : Finset ι,
    ∀ w ∈ A, Match S w v → (r w).day n h = (r v).day n h

theorem Finishes.mono {B : Set (ι → Bool)} (done : Finishes A r)
    (sub : B ⊆ A) : Finishes B r := by
  intro n h v hv
  obtain ⟨S, ok⟩ := done n h v (sub hv)
  exact ⟨S, fun w hw => ok w (sub hw)⟩

theorem finishes_const (a : Policy Φ) : Finishes A (fun _ => a) :=
  fun _ _ _ _ => ⟨∅, fun _ _ _ => rfl⟩

/-- The set of tapes where termination is required can include impossible
answers. Requiring more terminations restricts the class of traders. -/
def Protects (W : WorldStream World) (eval : World → Φ → ℚ)
    (test : ι → ℚ → Bool) (claim : ℕ → Φ) (A : Set (ι → Bool)) : Prop :=
  ∀ C : Set ((ι → Bool) → Policy Φ), C.Countable → (∀ f ∈ C, Finishes A f) →
    ∃ P : Market Φ ℚ, UnitPrices P ∧ IsLogicalInductorStream W eval
      ((fun f => Signal.execute (answers test) claim f P) '' C) P

theorem Protects.mono {B : Set (ι → Bool)} (can : Dialogue.Protects W eval test claim A)
    (sub : A ⊆ B) : Dialogue.Protects W eval test claim B :=
  fun C count done => can C count (fun f hf => (done f hf).mono sub)

/-- In each interior interval there is one allowed answer tape whose
every finite restriction is realized densely throughout the interval. -/
def Centers (test : ι → ℚ → Bool) (A : Set (ι → Bool)) : Prop :=
  ∃ c : ℚ, 0 < c ∧ c ≤ 1 ∧ ∀ a : ℚ, 0 < a → a < c → ∃ v ∈ A, Center test a c v

theorem Centers.mono {B : Set (ι → Bool)} (centers : Centers test A)
    (sub : A ⊆ B) : Centers test B := by
  obtain ⟨c, pos, le, dense⟩ := centers
  refine ⟨c, pos, le, fun a ha small => ?_⟩
  obtain ⟨v, hv, hit⟩ := dense a ha small
  exact ⟨v, sub hv, hit⟩

theorem Centers.joint (centers : Centers test A) (sub : truthful test ⊆ A)
    (rules : ℕ → (ι → Bool) → Policy Φ)
    (done : ∀ i, Finishes A (rules i)) :
    ∃ c : ℚ, 0 < c ∧ c ≤ 1 ∧ Signal.Rich (answers test) rules c := by
  classical
  obtain ⟨c, pos, le, dense⟩ := centers
  refine ⟨c, pos, le, fun n h a ha small => ?_⟩
  obtain ⟨v, hv, hit⟩ := dense a ha small
  choose ask agree using fun i => done i n h v hv
  refine ⟨v, fun l u lo lt hi => ?_⟩
  obtain ⟨d, dl, du, good⟩ := hit ((Finset.range (n+1)).biUnion ask) l u lo lt hi
  refine ⟨d, dl, du, ?_⟩
  funext i
  have real : answers test d ∈ truthful test :=
    truthful_mem (ha.trans (lo.trans dl)).le (du.le.trans (hi.le.trans le))
  apply agree i.val _ (sub real)
  exact good.mono fun _ hm => Finset.mem_biUnion.mpr
      ⟨i.val, Finset.mem_range.mpr i.isLt, hm⟩

theorem Finishes.pinned [DecidableEq Φ] (done : Finishes A r)
    (pin : ℕ → Bool) (claim : ℕ → Φ) (signal : ℚ → ι → Bool) :
    Finishes A (Signal.pinned pin claim signal r) := by
  intro n h v hv
  let k := fun i : Fin n => Known.quote pin claim (fun _ => 1) i.val (h i)
  obtain ⟨S, agree⟩ := done n k v hv
  refine ⟨S, fun w hw eq => ?_⟩
  have same : (r (if pin n then signal 0 else w)).day n k =
      (r (if pin n then signal 0 else v)).day n k := by
    cases pin n <;> simp [agree w hw eq]
  exact congrArg (Known.day pin claim (fun _ => 1) n) same

theorem Centers.at_open (centers : Centers test A) (sub : truthful test ⊆ A)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0) (proof : Confirmed W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) : Dialogue.Protects W eval test claim A := by
  obtain ⟨v, hv⟩ := live
  intro C count done
  let z : (ι → Bool) → Policy Φ := fun _ => fixedPolicy 0
  let rules := Set.enumerateCountable count z
  have cover : C ⊆ Set.range rules := Set.subset_range_enumerate count z
  have ok (i) : Finishes A (rules i) := by
    have mem := Set.range_enumerateCountable_subset count z (Set.mem_range_self i)
    rcases mem with eq | h
    · change rules i = z at eq
      rw [eq]
      exact finishes_const _
    exact done _ h
  obtain ⟨c, pos, le, rich⟩ := centers.joint sub rules ok
  obtain ⟨P, prices, safe⟩ := rich.exists_market pos le unit
    (p := eval v) (fun n _ _ lo _ => lo v (Set.mem_iInter.mp hv n))
    (unit v (Set.mem_iInter.mp hv 0)) (proof.top hv) zero
  exact ⟨P, prices, fun T mem => safe T (Set.image_mono cover mem)⟩

/-- Arbitrary delays and intermittent open dates are allowed. -/
theorem Centers.protects (centers : Centers test A) (sub : truthful test ⊆ A)
    (ends : Signal.Endpoints W eval claim) (proof : Confirmed W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) : Dialogue.Protects W eval test claim A := by
  classical
  intro C count done
  rcases ends.alternative with unresolved | late
  · obtain ⟨pin, t, same, known, zero⟩ := ends.select unresolved
    apply Signal.pinned_market pin claim _ same known
    apply centers.at_open sub zero (fun n => proof (t n)) unit live _ (count.image _)
    rintro _ ⟨f, hf, rfl⟩
    exact (done _ hf).pinned _ _ _
  exact Signal.known _ unit late C count

end Rati.LogicalInduction.Universal.Effective.Dialogue
