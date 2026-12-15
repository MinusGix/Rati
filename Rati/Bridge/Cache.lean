/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bridge.Preparation

/-!
# Which records can save work?

A normal form for arbitrary deterministic memories of the setup transcript.
The live instruction for each class of encounter is fixed in advance.
Decoders may use the entire message and live result.
-/

namespace Rati.Bridge.ProgramChoice.Preparation

open Deadline Rati.LogicalInduction.Decision

structure Cache where
  answer : Bool := false
  layout : Bool := false
  deriving DecidableEq, Repr

namespace Cache

def bits (c : Cache) := c.answer.toNat + c.layout.toNat

def Available (c : Cache) (k : Kit) : Prop :=
  (c.answer → k.knowsAnswer) ∧ (c.layout → k.knowsLayout)

instance (c : Cache) (k : Kit) : Decidable (c.Available k) := by
  unfold Available
  infer_instance

/-- A simulated regular encounter can use either fact, but only the
layout decodes arbitrary strangers. -/
def Supports (c : Cache) (r f : Mode) : Prop :=
  (r = .lookup → c.answer) ∧ (r = .simulate → c.answer ∨ c.layout) ∧
    f ≠ .lookup ∧ (f = .simulate → c.layout)

def encode (c : Cache) (k : Kit) (t : Kit.Transcript) : World :=
  (c.answer && (k.recover t).1, c.layout && (k.recover t).2)

/-- Disabled fields are constant. Count only distinct messages. -/
theorem capacity (c : Cache) (k : Kit) :
    (Finset.univ.image (c.encode k)).card ≤ 2 ^ c.bits := by
  suffices h : ∀ a b : Bool, (Finset.univ.image
      (fun w : World => (a && w.1, b && w.2))).card ≤ 2 ^ (a.toNat + b.toNat) by
    apply le_trans _ (h c.answer c.layout)
    apply Finset.card_le_card
    intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨k.recover t, Finset.mem_univ _, rfl⟩
  decide +kernel

/-- The layout bit is executable as the timeout branch. A cached
answer is an already compiled fixed action. -/
def read (c : Cache) (regular : Bool) (m : World) (o : Option Bool) : ActionPD :=
  if regular && c.answer then move (!m.1) else move (!(o.getD (!m.2)))

private theorem decode (l a : Bool) (m : World) (mode : Mode)
    (live : mode ≠ .lookup) (cal : mode = .simulate → m.2 = l) :
    move (!((mode.signal l a).getD (!m.2))) = move (!a) := by
  cases mode with
  | lookup => contradiction
  | simulate =>
    rw [Mode.signal, cal rfl]
    cases l <;> cases a <;> rfl
  | prove => simp [Mode.signal, (evidence a).2]
  | probe => simp [Mode.signal, (evidence a).1]

theorem correct {c : Cache} {k : Kit} {r f : Mode} (available : c.Available k)
    (ok : c.Supports r f) :
    Correct (c.encode k ∘ k.collect) r f (c.read true) (c.read false) := by
  have layout (w : World) (h : c.layout) : (c.encode k (k.collect w)).2 = w.2 := by
    simp [encode, h, (k.recover_eq w).2 (available.2 h)]
  constructor
  · intro w
    apply (optimal _ _).mpr
    by_cases hit : c.answer = true
    · simp [read, encode, hit, (k.recover_eq w).1 (available.1 hit)]
    · simp only [read, hit, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
      exact decode _ _ _ _ (fun h => hit (ok.1 h))
        (fun h => layout w ((ok.2.1 h).resolve_left hit))
  · intro w a
    apply (optimal _ _).mpr
    exact decode _ _ (c.encode k (k.collect w)) f ok.2.2.1
      (fun h => layout w (ok.2.2.2 h))

end Cache

section Arbitrary

variable {M : Type} {k : Kit} {encode : Kit.Transcript → M}
  {r f : Mode} {readR readF : M → Option Bool → ActionPD}

/-- The range size includes all outputs of the encoder on attainable
transcripts. No charge is needed for unused message values. -/
def states (store : World → M) [DecidableEq M] : ℕ :=
  (Finset.univ.image store).card

private theorem two [DecidableEq M] {store : World → M} {x y : World}
    (h : store x ≠ store y) : 2 ≤ states store := by
  exact Finset.one_lt_card.mpr ⟨store x, Finset.mem_image_of_mem _ (Finset.mem_univ _),
    store y, Finset.mem_image_of_mem _ (Finset.mem_univ _), h⟩

private theorem four [DecidableEq M] {store : World → M}
    (a : ∀ i j, store (false, i) ≠ store (true, j))
    (b : ∀ i j, store (i, false) ≠ store (j, true)) : 4 ≤ states store := by
  have inj : Function.Injective store := by
    rintro ⟨x, y⟩ ⟨u, v⟩ eq
    cases x <;> cases u <;> cases y <;> cases v <;> grind
  rw [states, Finset.card_image_of_injective _ inj]
  decide +kernel

/-- No more than the original message capacity is required, even if
the encoder could compute any function of the purchased transcript. -/
theorem compress [DecidableEq M] (ok : Correct (encode ∘ k.collect) r f readR readF) :
    ∃ c : Cache, c.Available k ∧ c.Supports r f ∧
      2 ^ c.bits ≤ states (encode ∘ k.collect) := by
  let store := encode ∘ k.collect
  have collision (x y : World) (hx : x.1 = false) (hy : y.1 = true)
      (same : r.signal x.2 false = r.signal y.2 true) : store x ≠ store y := by
    intro eq
    have u : readR (store x) (r.signal x.2 x.1) = move (!x.1) := (optimal _ _).mp (ok.1 x)
    have v : readR (store y) (r.signal y.2 y.1) = move (!y.1) := (optimal _ _).mp (ok.1 y)
    rw [hy] at v
    rw [hx, same, eq, v] at u
    contradiction
  have stranger (x y : World) (same : f.signal x.2 false = f.signal y.2 true) :
      store x ≠ store y := by
    intro eq
    have u : readF (store x) (f.signal x.2 false) = .C := (optimal _ _).mp (ok.2 x false)
    have v : readF (store y) (f.signal y.2 true) = .D := (optimal _ _).mp (ok.2 y true)
    rw [same, eq, v] at u
    contradiction
  have fresh : f ≠ .lookup := by
    rintro rfl
    exact stranger (false, false) _ rfl rfl
  have a (hr : r = .lookup) (i j) : store (false, i) ≠ store (true, j) :=
    collision _ _ rfl rfl (by rw [hr]; rfl)
  have b (hf : f = .simulate) (i j) : store (i, true) ≠ store (j, false) :=
    stranger _ _ (by rw [hf]; rfl)
  have knowsA (hr : r = .lookup) : k.knowsAnswer := by
    by_contra! missing
    obtain ⟨i, j, same⟩ := k.missing_answer (Bool.eq_false_iff.mpr missing)
    exact a hr i j (congrArg encode same)
  have knowsB (hf : f = .simulate) : k.knowsLayout := by
    by_contra! missing
    obtain ⟨i, j, same⟩ := k.missing_layout (Bool.eq_false_iff.mpr missing)
    exact b hf j i (congrArg encode same.symm)
  by_cases hr : r = .lookup
  · by_cases hf : f = .simulate
    · exact ⟨⟨true, true⟩, ⟨fun _ => knowsA hr, fun _ => knowsB hf⟩,
        by simp [Cache.Supports, fresh], four (a hr) (fun i j => (b hf j i).symm)⟩
    · exact ⟨⟨true, false⟩, by simp [Cache.Available, knowsA hr],
        by simp [Cache.Supports, fresh, hf], two (a hr false false)⟩
  by_cases hf : f = .simulate
  · exact ⟨⟨false, true⟩, by simp [Cache.Available, knowsB hf],
      by simp [Cache.Supports, fresh, hr], two (b hf false false)⟩
  by_cases sim : r = .simulate
  · have ne := collision (false, true) (true, false) rfl rfl (by rw [sim]; rfl)
    by_cases ha : k.knowsAnswer
    · exact ⟨⟨true, false⟩, by simp [Cache.Available, ha],
        by simp [Cache.Supports, fresh, hf], two ne⟩
    · have hb : k.knowsLayout := by
        by_contra! no
        apply ne
        exact congrArg encode (k.missing_both (Bool.eq_false_iff.mpr ha) (Bool.eq_false_iff.mpr no))
      exact ⟨⟨false, true⟩, by simp [Cache.Available, hb],
        by simp [Cache.Supports, hr, fresh], two ne⟩
  refine ⟨{}, by simp [Cache.Available], by simp [Cache.Supports, hr, hf, sim, fresh], ?_⟩
  exact Finset.card_pos.mpr ⟨store (false, false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

end Arbitrary

end Rati.Bridge.ProgramChoice.Preparation
