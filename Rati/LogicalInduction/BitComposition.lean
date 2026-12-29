/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.BitProgram

/-!
# Composing metered programs

Time bounds include copying both inputs and outputs. Substitution of
polynomials pays for feeding an intermediate value to another program.
-/

@[expose] public section

namespace Rati.LogicalInduction.BitCost

open Clock

variable {α β γ : Type} [Packed α] [Packed β] [Packed γ]

namespace Fast

/-- Sum the internal work and the tariff on the arguments and result. -/
theorem of_exec {f : α → β} (e : Code) (s t : Clock)
    (h : ∀ x, size (f x) ≤ s.atSize (size x))
    (a : ∀ x, ∃ k, k ≤ t.atSize (size x) ∧ e.exec (pack x) = bill (pack x) (pack (f x)) k) :
    Fast f := by
  let u := plus arg s
  let p := plus t (plus u ((plus u (num 1)).power 6))
  refine ⟨e, p, ⟨fun x => ?_, fun x => ?_⟩⟩
  · obtain ⟨k, _, r⟩ := a x
    rw [r]
    rfl
  · obtain ⟨k, l, r⟩ := a x
    rw [r]
    simp only [p, u, atSize, at_power, bill, tariff]
    have b := Nat.add_le_add_left (h x) (size x)
    exact Nat.add_le_add l (Nat.add_le_add b (Nat.pow_le_pow_left (Nat.add_le_add_right b 1) 6))

theorem basic {f : α → β} (op : Op) (s : Clock) (a : ∀ x, op.eval (pack x) = pack (f x))
    (b : ∀ x, size (f x) ≤ s.atSize (size x)) : Fast f := by
  apply of_exec (.basic op) s (num 0) b
  intro x
  exact ⟨0, le_rfl, by rw [Code.exec, a]⟩

theorem id : Fast (fun x : α => x) :=
  basic .input arg (fun _ => rfl) (fun _ => le_rfl)

theorem const (b : β) : Fast (fun _ : α => b) :=
  basic (.literal (pack b)) (num (size b)) (fun _ => rfl) (fun _ => le_rfl)

theorem fst : Fast (fun x : α × β => x.1) := by
  apply basic .first arg (fun _ => rfl)
  rintro ⟨x, y⟩
  simp [atSize]
  omega

theorem snd : Fast (fun x : α × β => x.2) := by
  apply basic .second arg (fun _ => rfl)
  rintro ⟨x, y⟩
  simp [atSize]
  omega

theorem congr {f g : α → β} (h : Fast f) (e : ∀ x, f x = g x) : Fast g :=
  funext e ▸ h

theorem comp {f : β → γ} {g : α → β} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => f (g x)) := by
  obtain ⟨e, p, a⟩ := hg
  obtain ⟨d, q, b⟩ := hf
  refine of_exec (.seq e d) (q.subst p) (plus p (q.subst p)) ?_ ?_
  · intro x
    rw [at_subst]
    exact (b.size_le _).trans (q.mono (a.size_le x))
  · intro x
    refine ⟨_, ?_, by rw [Code.exec, a.out, b.out]⟩
    simp only [atSize, at_subst]
    exact Nat.add_le_add (a.time x) ((b.time _).trans (q.mono (a.size_le x)))

theorem pair {f : α → β} {g : α → γ} (hf : Fast f) (hg : Fast g) :
    Fast (fun x => (f x, g x)) := by
  obtain ⟨e, p, a⟩ := hf
  obtain ⟨d, q, b⟩ := hg
  refine of_exec (.pair e d) (plus (plus p q) (num 1)) (plus p q) ?_ ?_
  · intro x
    rw [size_pair]
    exact Nat.add_le_add_right (Nat.add_le_add (a.size_le x) (b.size_le x)) 1
  · intro x
    exact ⟨_, Nat.add_le_add (a.time x) (b.time x), by rw [Code.exec, a.out, b.out]; rfl⟩

theorem choose {b : α → Bool} {f g : α → β} (hb : Fast b) (hf : Fast f) (hg : Fast g) :
    Fast (fun x => if b x then f x else g x) := by
  have h : Fast (fun x : Bool × β × β => if x.1 then x.2.1 else x.2.2) := by
    apply basic .choose arg
    · rintro ⟨(_|_), y, z⟩ <;> rfl
    · rintro ⟨(_|_), y, z⟩ <;> simp [atSize] <;> omega
  exact h.comp (hb.pair (hf.pair hg))

theorem ite {P : α → Prop} [DecidablePred P] {f g : α → β}
    (h : Fast (fun x => decide (P x))) (hf : Fast f) (hg : Fast g) :
    Fast (fun x => if P x then f x else g x) := by
  simpa using h.choose hf hg

end Fast

end Rati.LogicalInduction.BitCost
