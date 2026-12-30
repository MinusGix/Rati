/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalPacking
import Rati.LogicalInduction.UniversalSupportCone

/-!
# Bounded support for the ticket test

When the shares in a list of tickets belong to a d-dimensional subspace,
at most d+1 positively rescaled tickets from the list preserve both the
total shares and the total demand. The extra coordinate records demand.
A rescaling preserves the original date and witness world. The result works
over any ordered field, including the rationals.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {m : ℕ} {D : R}

namespace Ticket

/-- Only positive rescalings of original tickets are allowed. -/
structure Reduction (D : R) (ts us : List (Ticket W eval m)) : Prop where
  shares : (us.map Ticket.shares).sum = (ts.map Ticket.shares).sum
  demand : (us.map (Ticket.demand D)).sum = (ts.map (Ticket.demand D)).sum
  source : ∀ u ∈ us, ∃ t ∈ ts, ∃ (a : R) (ha : 0 < a), u = t.scale a ha.le

theorem demand_scale (D a : R) (ha : 0 ≤ a) (t : Ticket W eval m) :
    (t.scale a ha).demand D = a * t.demand D := by
  simp only [demand, scale, value_smul]
  ring

private theorem sum_get {I M : Type*} [AddCommMonoid M] (ts : List I) (f : I → M) :
    (∑ i, f (ts.get i)) = (ts.map f).sum := by
  have eq := congrArg (fun us : List I => (us.map f).sum) (List.ofFn_get ts)
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using eq

private theorem sum_slots {I M : Type*} [AddCommMonoid M] (s : Finset I) (f : s → M) :
    (s.attach.toList.map f).sum = ∑ i : s, f i := by
  classical
  rw [← List.sum_toFinset f s.attach.nodup_toList, toList_toFinset, univ_eq_attach]

/-- The subspace need only contain the shares in this particular list.
There is no dimension bound on the ambient language. -/
theorem compress_in (D : R) (ts : List (Ticket W eval m)) (S : Submodule R (Portfolio Φ R))
    [Module.Finite R S] (inside : ∀ t ∈ ts, t.shares ∈ S) :
    ∃ us, us.length ≤ Module.finrank R S + 1 ∧ Reduction D ts us := by
  classical
  let v : Fin ts.length → S × R := fun i =>
    (⟨(ts.get i).shares, inside _ (ts.get_mem i)⟩, (ts.get i).demand D)
  obtain ⟨s, _, size, a, pos, eq⟩ := Support.compress R v univ
  rw [sum_subtype s (F := inferInstanceAs (Fintype ↥s)) (fun _ => Iff.rfl)] at eq
  let ticket (i : s) := (ts.get i).scale (a i) (pos i i.property).le
  refine ⟨s.attach.toList.map ticket, ?_, ?_, ?_, ?_⟩
  · rw [List.length_map, length_toList, card_attach]
    rw [Module.finrank_prod (R := R) (M := S) (M' := R), Module.finrank_self] at size
    exact size
  · rw [List.map_map, sum_slots, ← sum_get ts]
    have h := congrArg (fun p : S × R => (p.1 : Portfolio Φ R)) eq
    simpa only [Prod.fst_sum, Prod.smul_fst, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      Function.comp_apply, ticket, scale, v] using h
  · rw [List.map_map, sum_slots, ← sum_get ts]
    simp only [Function.comp_apply, ticket, demand_scale]
    simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd eq
  intro u hu
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
  exact ⟨ts.get i, ts.get_mem _, a i, pos i i.property, rfl⟩

/-- A list using shares in a fixed finite set of claims needs at most
one more ticket than the number of those claims. -/
theorem compress_on (D : R) (ts : List (Ticket W eval m)) (s : Finset Φ)
    (inside : ∀ t ∈ ts, t.shares.support ⊆ s) :
    ∃ us, us.length ≤ s.card + 1 ∧ Reduction D ts us := by
  let S := Finsupp.supported R R (↑s : Set Φ)
  let e : S ≃ₗ[R] (s →₀ R) := Finsupp.supportedEquivFinsupp _
  let : Module.Finite R S := Module.Finite.equiv e.symm
  have rank : Module.finrank R S = s.card := by
    rw [e.finrank_eq, Module.finrank_finsupp_self, Fintype.card_coe]
  rw [← rank]
  exact compress_in D ts S fun t ht => (Finsupp.mem_supported R _).mpr (inside t ht)

theorem Reduction.support {ts us : List (Ticket W eval m)} {s : Finset Φ}
    (h : Reduction D ts us) (inside : ∀ t ∈ ts, t.shares.support ⊆ s) :
    ∀ u ∈ us, u.shares.support ⊆ s := by
  intro u hu
  obtain ⟨t, ht, a, ha, rfl⟩ := h.source u hu
  exact Finsupp.support_smul.trans (inside t ht)

end Ticket

/-- In an arbitrary language, test each finite claim set separately.
The list length is bounded by the size of that set plus one. -/
theorem balanced_iff_supported :
    Balanced W eval m D ↔ ∀ (s : Finset Φ) (ts : List (Ticket W eval m)),
      (∀ t ∈ ts, t.shares.support ⊆ s) → ts.length ≤ s.card + 1 →
      (ts.map Ticket.shares).sum = 0 → (ts.map (Ticket.demand D)).sum ≤ 0 := by
  classical
  refine ⟨fun ok _ ts _ _ => ok ts, fun test ts cancel => ?_⟩
  let s := ts.toFinset.biUnion fun t => t.shares.support
  have inside (t) (ht : t ∈ ts) : t.shares.support ⊆ s :=
    fun _ h => mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr ht, h⟩
  obtain ⟨us, size, eq⟩ := Ticket.compress_on D ts s inside
  rw [← eq.demand]
  exact test s us (eq.support inside) size (eq.shares.trans cancel)

/-- With d claims, testing lists of at most d+1 tickets suffices,
regardless of how many dates or possible worlds there are. -/
theorem balanced_iff_short [Fintype Φ] :
    Balanced W eval m D ↔ ∀ ts : List (Ticket W eval m),
      ts.length ≤ Fintype.card Φ + 1 →
      (ts.map Ticket.shares).sum = 0 → (ts.map (Ticket.demand D)).sum ≤ 0 := by
  refine ⟨fun ok ts _ => ok ts, fun test => balanced_iff_supported.mpr ?_⟩
  exact fun s ts _ size => test ts (size.trans (Nat.add_le_add_right (card_le_univ s) 1))

end Rati.LogicalInduction.Universal
