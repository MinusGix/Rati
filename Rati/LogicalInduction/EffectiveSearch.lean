/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.RE

/-!
# Effective search for recognizable witnesses

A recognizer can be tested with a finite time allowance by a primitive
recursive predicate. Searching over both the code of a candidate and
the allowance gives a partial procedure that returns a witness whenever
one exists. It can skip invalid codes and unfinished computations.
-/

@[expose] public section

namespace Rati.LogicalInduction.Universal.Effective

open Nat.Partrec (Code)
open Encodable (encode decode)
open Primrec

variable {α β : Type*} [Primcodable α] [Primcodable β]

theorem re_comp {p : β → Prop} {f : α → β} (hp : REPred p) (hf : Computable f) :
    REPred (fun x => p (f x)) :=
  Partrec.comp hp hf

theorem re_and {p q : α → Prop} (hp : REPred p) (hq : REPred q) :
    REPred (fun x => p x ∧ q x) := by
  have step : Partrec₂ fun a (_ : Unit) => Part.assert (q a) fun _ => Part.some () :=
    Partrec.comp hq Computable.fst
  exact (Partrec.bind hp step).dom_re.of_eq fun x => by simp [Part.bind_dom, Part.assert]

/-- Recognition is equivalent to the existence of a natural
certificate checked by a primitive recursive predicate. -/
theorem re_iff_exists_prim {p : α → Prop} :
    REPred p ↔ ∃ r : α → ℕ → Prop, PrimrecRel r ∧ ∀ a, p a ↔ ∃ t, r a t := by
  constructor
  · intro hp
    unfold REPred Partrec at hp
    obtain ⟨c, run⟩ := Code.exists_code.mp hp
    let r (a : α) (t : ℕ) := (Code.evaln t c (encode a)).isSome = true
    have test : Primrec₂ fun a : α => fun t => Code.evaln t c (encode a) :=
      Code.primrec_evaln.comp ((snd.pair (const c)).pair (Primrec.encode.comp fst))
    refine ⟨r, Primrec.eq.comp₂ (option_isSome.comp₂ test) (Primrec₂.const true), fun a => ?_⟩
    have eq : (c.eval (encode a)).Dom ↔ p a := by rw [run]; simp [Part.assert]
    rw [← eq, Part.dom_iff_mem]
    simp only [r, Code.evaln_complete, Option.isSome_iff_exists, Option.mem_def]
    exact exists_comm
  rintro ⟨r, hr, spec⟩
  classical
  have test : Primrec₂ fun a n => if r a n then some () else none :=
    Primrec.ite hr (const (some ())) (const none)
  refine (Partrec.rfindOpt test.to_comp).dom_re.of_eq fun a => ?_
  rw [Nat.rfindOpt_dom, spec]
  simp

/-- Search over candidate and certificate codes together. The
procedure halts exactly when there is a witness, including when
the candidate type has no designated default. -/
theorem search_re {p : α → β → Prop}
    (hp : REPred (fun x : α × β => p x.1 x.2)) :
    ∃ f : α →. β, Partrec f ∧ (∀ a, (f a).Dom ↔ ∃ b, p a b) ∧
      ∀ a, ∀ b ∈ f a, p a b := by
  classical
  obtain ⟨r, hr, spec⟩ := re_iff_exists_prim.mp hp
  let test (a : α) (n : ℕ) := (decode n.unpair.1 : Option β).bind
    fun b => if r (a, b) n.unpair.2 then some b else none
  have check : Primrec₂ test := by
    have candidate : Primrec fun v : α × ℕ => (decode v.2.unpair.1 : Option β) :=
      Primrec.decode.comp (fst.comp (unpair.comp snd))
    have valid : PrimrecPred fun v : (α × ℕ) × β => r (v.1.1, v.2) v.1.2.unpair.2 :=
      hr.comp ((fst.comp fst).pair snd) (snd.comp (unpair.comp (snd.comp fst)))
    exact candidate.option_bind (Primrec.ite valid (option_some.comp snd) (const none)).to₂
  have sound (a) (b) (hit : b ∈ Nat.rfindOpt (test a)) : p a b := by
    obtain ⟨n, found⟩ := Nat.rfindOpt_spec hit
    unfold test at found
    obtain ⟨y, _, ok⟩ := Option.bind_eq_some_iff.mp found
    split at ok
    · next cert =>
      obtain rfl := Option.some.inj ok
      exact (spec (a, y)).mpr ⟨_, cert⟩
    contradiction
  refine ⟨_, Partrec.rfindOpt check.to_comp, fun a => ⟨?_, ?_⟩, sound⟩
  · intro dom
    obtain ⟨b, hit⟩ := Part.dom_iff_mem.mp dom
    exact ⟨b, sound a b hit⟩
  rintro ⟨b, ok⟩
  obtain ⟨t, cert⟩ := (spec (a, b)).mp ok
  exact Nat.rfindOpt_dom.mpr ⟨Nat.pair (encode b) t, b, by simp [test, cert]⟩

theorem re_exists {p : α → β → Prop}
    (hp : REPred (fun x : α × β => p x.1 x.2)) : REPred (fun a => ∃ b, p a b) := by
  obtain ⟨_, prog, dom, _⟩ := search_re hp
  exact prog.dom_re.of_eq dom

/-- A total recognizable relation has a computable choice function. -/
theorem choose_re {p : α → β → Prop}
    (hp : REPred (fun x : α × β => p x.1 x.2)) (total : ∀ a, ∃ b, p a b) :
    ∃ f : α → β, Computable f ∧ ∀ a, p a (f a) := by
  obtain ⟨f, prog, dom, sound⟩ := search_re hp
  have done (a) := (dom a).mpr (total a)
  exact ⟨fun a => (f a).get (done a), prog.of_eq_tot (fun a => ⟨done a, rfl⟩),
    fun a => sound a _ ⟨done a, rfl⟩⟩

/-- Run the first `m a` recognizers in sequence. The next run starts
only when all the previous tests have succeeded. -/
theorem re_forall_lt {p : α → ℕ → Prop} {m : α → ℕ}
    (hp : REPred (fun x : α × ℕ => p x.1 x.2)) (hm : Computable m) :
    REPred (fun a => ∀ i < m a, p a i) := by
  let test (a : α) (i : ℕ) := Part.assert (p a i) fun _ => Part.some ()
  let run (a : α) (n : ℕ) := n.rec (motive := fun _ => Part Unit) (Part.some ())
    fun i prev => prev.bind fun _ => test a i
  have step : Partrec₂ fun a (s : ℕ × Unit) => test a s.1 :=
    Partrec.comp hp (Computable.fst.pair (Computable.fst.comp Computable.snd))
  have prog : Partrec (fun a => run a (m a)) :=
    Partrec.nat_rec hm (Partrec.const' (Part.some ())) step
  have dom (a i) : (test a i).Dom ↔ p a i := by simp [test, Part.assert]
  refine prog.dom_re.of_eq fun a => ?_
  induction m a with
  | zero => simp [run]
  | succ n ih =>
    change ((run a n).bind fun _ => test a n).Dom ↔ _
    rw [Part.bind_dom]
    constructor
    · rintro ⟨prev, last⟩ i hi
      rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with lt | rfl
      · exact ih.mp prev i lt
      exact (dom a _).mp last
    intro all
    exact ⟨ih.mpr fun i hi => all i (Nat.lt_succ_of_lt hi),
      (dom a _).mpr (all n (Nat.lt_succ_self _))⟩

theorem re_forall_le {p : α → ℕ → Prop} {m : α → ℕ}
    (hp : REPred (fun x : α × ℕ => p x.1 x.2)) (hm : Computable m) :
    REPred (fun a => ∀ i ≤ m a, p a i) :=
  (re_forall_lt hp (Computable.succ.comp hm)).of_eq fun _ => by simp [Nat.lt_succ_iff]

theorem re_either {p q : α → Prop} (hp : REPred p) (hq : REPred q) :
    REPred (fun x => p x ∨ q x) := by
  obtain ⟨_, run, spec⟩ := Partrec.merge' hp hq
  exact run.dom_re.of_eq fun a => by simpa [Part.assert] using (spec a).2

theorem re_some {p : α → β → Prop} {rows : α → List β}
    (comp : Computable rows) (test : REPred fun x : α × β => p x.1 x.2) :
    REPred (fun a => ∃ r ∈ rows a, p a r) := by
  have member : PrimrecRel (fun xs : List β => fun r => r ∈ xs) :=
    Primrec.eq.exists_mem_list.of_eq fun _ _ => by simp
  have mem : REPred (fun x : α × β => x.2 ∈ rows x.1) :=
    re_comp (PrimrecPred.computablePred member).to_re
      ((comp.comp Computable.fst).pair Computable.snd)
  exact re_exists (p := fun a r => r ∈ rows a ∧ p a r) (re_and mem test)

open Computable in
theorem re_all {p : α → β → Prop} {rows : α → List β}
    (d : β) (comp : Computable rows) (test : REPred fun x : α × β => p x.1 x.2) :
    REPred (fun a => ∀ r ∈ rows a, p a r) := by
  have atIndex : REPred (fun x : α × ℕ => p x.1 ((rows x.1).getD x.2 d)) :=
    re_comp test (fst.pair ((Primrec.list_getD d).to_comp.comp (comp.comp fst) snd))
  refine (re_forall_lt (p := fun a i => p a ((rows a).getD i d))
    atIndex (list_length.comp comp)).of_eq ?_
  intro a
  constructor
  · intro all r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    simpa [List.getD, hi] using all i hi
  intro all i hi
  simpa [List.getD, hi] using all _ (List.getElem_mem hi)

end Rati.LogicalInduction.Universal.Effective
