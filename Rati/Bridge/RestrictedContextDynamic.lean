/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.RestrictedContextLimits

/-!
# Time-dependent records

A record can change its partition every day. We only ask prices to agree
up to vanishing error on inputs with the same current record, pointwise
for each pair and continuation. The exact obstruction consists of input
pairs merged arbitrarily late. All these identifications must be feasible
*together*, even if no date makes them simultaneously.

For a fixed finite alphabet, a time-dependent record with this relaxed
criterion exists exactly when a single exact, time-independent record
does. The inputs and queries can be arbitrary types.
-/

namespace Rati.Bridge.RestrictedContext

open Finset Rati.LogicalInduction

variable {X Z H M : Type} (r : X → X → Prop)

/-- A single identification, with a witness for the generating relation.
It need not belong to a pre-existing equivalence relation. -/
structure Pair (r : X → X → Prop) (Z : Type) where
  left : X
  right : X
  linked : r left right
  query : Z

private def test (p : Pair r Z) : Test (Quot.mk r) Z :=
  ⟨p.left, p.right, Quot.sound p.linked, p.query⟩

private noncomputable def requirement (p : Pair r Z) : Equation (X × Z) :=
  spread (Quot.mk r) (test r p)

private theorem requirement_value (p : Pair r Z) (q : X × Z → ℚ) :
    value q (requirement r p).asset - (requirement r p).target =
      q (p.left,p.query) - q (p.right,p.query) := by
  unfold requirement
  rw [spread_value]
  exact sub_zero _

/-- Imposing only the generating identifications already forces the
entire equivalence closure. -/
private theorem reads_of_fits {q : X × Z → ℚ} (ok : Fits (requirement r) q) :
    Reads (Quot.mk r) q := by
  intro z x y h
  have eq (a b : X) (hab : r a b) : q (a,z) = q (b,z) :=
    sub_eq_zero.mp ((requirement_value r ⟨a,b,hab,z⟩ q).symm.trans (sub_eq_zero.mpr (ok _)))
  exact congrArg (Quot.lift (fun a => q (a,z)) eq) h

variable (v : H → X × Z → ℚ) (streams : Set (WorldStream H))

/-- If the requested quotient is impossible, a fixed finite set of
*generators* witnesses an enduring price discrepancy in every safe market.
This does not charge extra tests for taking the equivalence closure. -/
theorem persistent_gap [Finite H] (bad : ¬ SupportsOn (Quot.mk r) v streams) :
    ∃ W ∈ streams, ∃ s : Finset (Pair r Z), s.card ≤ (points W.limit).card ∧
      ∀ P, IsLogicalInductorStream W v Set.univ P →
        ∃ p ∈ s, ∃ ε : ℚ, 0 < ε ∧ ∃ N, ∀ n ≥ N,
          ε < |P n (p.left,p.query) - P n (p.right,p.query)| := by
  obtain ⟨W,bad⟩ := not_forall.mp bad
  obtain ⟨hW,bad⟩ := Classical.not_imp.mp bad
  have no : ¬ Admits v (requirement r) W Set.univ := by
    rintro ⟨P,safe,fit⟩
    exact bad ⟨P,safe,fun n => reads_of_fits r (fit n)⟩
  rw [admits_iff v _ W (fun _ => Set.mem_univ _)] at no
  have possible : ∃ q : X × Z → ℚ, Fits (requirement r) q :=
    ⟨fun _ => 0,fun p => sub_eq_zero.mp
      ((requirement_value r p _).trans (sub_self _))⟩
  rw [and_iff_right possible] at no
  exact ⟨W,hW,by simpa only [requirement_value] using separates (requirement r) W v no⟩

variable (code : ℕ → X → M)

/-- A pair receives identical records at arbitrarily late dates. -/
def Repeats (x y : X) : Prop := ∀ N, ∃ n ≥ N, code n x = code n y

/-- Identify every recurrent pair and take the equivalence closure. -/
def archive : X → Quot (Repeats code) := Quot.mk (Repeats code)

/-- The error tolerance is pointwise. No common rate across queries or
inputs is required. Nothing is demanded at dates when records differ. -/
def Tracks (P : Market (X × Z) ℚ) : Prop :=
  ∀ x y z, ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n ≥ N, code n x = code n y →
    |P n (x,z) - P n (y,z)| ≤ ε

private theorem small {a b ε : ℚ} (pos : 0 < ε) (eq : a = b) : |a - b| ≤ ε := by
  rw [eq, sub_self, abs_zero]
  exact pos.le

theorem tracks_of_reads {P : Market (X × Z) ℚ} (h : ∀ n, Reads (code n) (P n)) :
    Tracks code P :=
  fun _ _ z _ pos => ⟨0,fun n _ hit => small pos (h n z hit)⟩

/-- The sequence of records is fixed across evidence paths. -/
def Dynamic : Prop :=
  ∀ W ∈ streams, ∃ P, IsLogicalInductorStream W v Set.univ P ∧ Tracks code P

/-- A single safe market respecting all recurrent mergers suffices, per
stream. Conversely, pointwise approximation by a varying record already
forces joint feasibility for its recurrent pairs. -/
theorem dynamic_iff [Finite H] :
    Dynamic v streams code ↔ SupportsOn (archive code) v streams := by
  constructor
  · intro ok
    by_contra no
    obtain ⟨W,hW,_,_,miss⟩ := persistent_gap (Repeats code) v streams no
    obtain ⟨P,safe,tracks⟩ := ok W hW
    obtain ⟨p,_,ε,pos,k,hk⟩ := miss P safe
    obtain ⟨t,ht⟩ := tracks p.left p.right p.query ε pos
    obtain ⟨n,hn,hit⟩ := p.linked (max k t)
    exact (hk n (le_trans (le_max_left k t) hn)).not_ge
      (ht n (le_trans (le_max_right k t) hn) hit)
  intro ok W hW
  obtain ⟨P,safe,read⟩ := ok W hW
  refine ⟨P,safe,fun x y z ε pos => ?_⟩
  by_cases recurs : Repeats code x y
  · have e : archive code x = archive code y := Quot.sound recurs
    exact ⟨0,fun n _ _ => small pos (read n z e)⟩
  unfold Repeats at recurs
  push Not at recurs
  obtain ⟨k,hk⟩ := recurs
  exact ⟨k,fun n hn hit => (hk n hn hit).elim⟩


/-- On any chosen finite set of inputs, sufficiently late records always
distinguish different classes of the recurrent quotient. -/
theorem eventually_refines {I : Type} [Finite I] (rep : I → X) :
    ∃ N, ∀ n ≥ N, Function.FactorsThrough (archive code ∘ rep) (code n ∘ rep) := by
  have pair (p : I × I) : ∃ k, ∀ n ≥ k, code n (rep p.1) = code n (rep p.2) →
      archive code (rep p.1) = archive code (rep p.2) := by
    by_contra! no
    have recur : Repeats code (rep p.1) (rep p.2) := by
      intro k
      obtain ⟨n,hn,hit,_⟩ := no k
      exact ⟨n,hn,hit⟩
    obtain ⟨_,_,_,ne⟩ := no 0
    exact ne (Quot.sound recur)
  choose time ht using pair
  obtain ⟨N,hN⟩ := Finite.bddAbove_range time
  exact ⟨N,fun n hn i j => ht (i,j) n (le_trans (hN (Set.mem_range_self _)) hn)⟩

/-- With finitely many inputs, a single causal rule can even respect each
date's actual record exactly. Before the common cutoff it posts zero. -/
theorem exact_iff [Finite H] [Finite X] :
    (∃ q : ℕ → Set H → X × Z → ℚ, (∀ n S, Reads (code n) (q n S)) ∧
      ∀ W ∈ streams, IsLogicalInductorStream W v Set.univ (fun n => q n (W.atDay n))) ↔
      Dynamic v streams code := by
  constructor
  · rintro ⟨q,read,safe⟩ W hW
    exact ⟨_,safe W hW,tracks_of_reads code (fun n => read n _)⟩
  intro ok
  obtain ⟨q,read,safe⟩ := (causal_iff _ _ _).mpr ((dynamic_iff _ _ _).mp ok)
  obtain ⟨N,hn⟩ := eventually_refines code id
  refine ⟨fun n S => if N ≤ n then q S else fun _ => 0, fun n S => ?_,
    fun W hW T ht bad => safe W hW T ht (transfer (t := N) ?_ bad)⟩
  · dsimp only
    split
    · next h => exact fun z _ _ eq => read S z (hn n h eq)
    · exact fun _ _ _ _ => rfl
  exact fun _ h => ⟨rfl,ite_eq_left h⟩

/-- Even an infinite population of inputs cannot yield more recurrent
classes than the size of a finite alphabet. -/
theorem archive_embeds [Finite M] : Nonempty (Quot (Repeats code) ↪ M) := by
  classical
  let _ := Fintype.ofFinite M
  have bound (s : Finset (Quot (Repeats code))) : s.card ≤ Fintype.card M := by
    let rep := fun i : s => i.val.out
    obtain ⟨n,h⟩ := eventually_refines code rep
    have hi : Function.Injective (code n ∘ rep) := by
      intro i j eq
      have e : Quot.mk (Repeats code) i.val.out = Quot.mk (Repeats code) j.val.out :=
        h n le_rfl eq
      rw [Quot.out_eq, Quot.out_eq] at e
      exact Subtype.ext e
    simpa using Fintype.card_le_of_injective _ hi
  have : Finite (Quot (Repeats code)) := by
    rw [← Set.finite_univ_iff]
    by_contra inf
    obtain ⟨s,_,hs⟩ := Set.Infinite.exists_subset_card_eq inf (Fintype.card M + 1)
    exact (Nat.not_succ_le_self _) (hs ▸ bound s)
  let _ := Fintype.ofFinite (Quot (Repeats code))
  exact Function.Embedding.nonempty_of_card_le (by simpa using bound univ)

/-- Allowing a different partition on every date and vanishing pointwise
errors does not reduce the minimum finite memory requirement. -/
theorem dynamic_capacity_iff [Finite H] [Finite M] :
    (∃ d : ℕ → X → M, Dynamic v streams d) ↔
      ∃ store : X → M, SupportsOn store v streams := by
  constructor
  · rintro ⟨d,ok⟩
    obtain ⟨enc⟩ := archive_embeds d
    refine ⟨enc ∘ archive d, fun W hW => ?_⟩
    obtain ⟨P,safe,read⟩ := (dynamic_iff v streams d).mp ok W hW
    exact ⟨P,safe,fun n z _ _ e => read n z (enc.injective e)⟩
  rintro ⟨store,ok⟩
  refine ⟨fun _ => store, fun W hW => ?_⟩
  obtain ⟨P,safe,read⟩ := ok W hW
  exact ⟨P,safe,tracks_of_reads _ read⟩

end Rati.Bridge.RestrictedContext
