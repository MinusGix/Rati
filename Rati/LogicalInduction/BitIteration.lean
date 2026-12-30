/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.BitLists
public import Mathlib.Logic.Function.Iterate

/-!
# Polynomially many transitions on polynomially bounded states

A machine may update an entire state at each step. A bound on the
number of steps alone is insufficient. A second polynomial bounds the
size of every reachable intermediate state. Both bounds are uniform
over the input.
-/

@[expose] public section

namespace Rati.LogicalInduction.BitCost

open Clock

variable {α β γ : Type} [Packed α] [Packed β] [Packed γ]

theorem size_flatten (l : List (List α)) : size l.flatten ≤ size l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatten_cons, size_cons]
    exact (append_le _ _).trans (by omega)

theorem Fast.flatten {l : α → List (List β)} (h : Fast l) :
    Fast (fun x => (l x).flatten) := by
  have a : Fast (fun l : List (List β) => l.flatten) := by
    apply basic .flatten arg _ size_flatten
    intro l
    have e : (l.map pack).flatMap Cell.items = l.flatten.map pack := by
      induction l <;> simp_all
    simp only [Op.eval, pack_list, Cell.items_list, e]
  exact a.comp h

theorem Fast.flatMap {l : α → List β} {f : α × β → List γ} (h : Fast l) (k : Fast f) :
    Fast (fun x => (l x).flatMap fun b => f (x,b)) := by
  simpa only [List.flatMap_def] using (h.map k).flatten

/-- Produce a physical clock tape of a prescribed polynomial length. -/
def Clock.tape : Clock → List Bool → List Bool
  | arg, w => w
  | num k, _ => List.replicate k false
  | plus a b, w => a.tape w ++ b.tape w
  | times a b, w => (a.tape w).flatMap (fun _ => b.tape w)

theorem Clock.fast (p : Clock) : Fast p.tape := by
  induction p with
  | arg => exact Fast.id
  | num _ => exact Fast.const _
  | plus _ _ h k => exact h.append k
  | times _ _ h k => exact h.flatMap (k.comp Fast.fst)

theorem Clock.tape_length (p : Clock) (w : List Bool) :
    (p.tape w).length = p.atSize w.length := by
  induction p <;> simp_all [tape, atSize]

theorem Runs.steps {e : Code} {p : Clock} {f : β → β} (h : Runs e p f) (b : β)
    {B n : ℕ} (small : ∀ i ≤ n, size (f^[i] b) ≤ B) :
    (repeatStep e.exec (pack b) n).1 = pack (f^[n] b) ∧
    (repeatStep e.exec (pack b) n).2 ≤ n * p.atSize B := by
  induction n with
  | zero => simp [repeatStep]
  | succ n ih =>
    obtain ⟨eq, le⟩ := ih fun i hi => small i (Nat.le_succ_of_le hi)
    simp only [repeatStep, eq, h.out, Function.iterate_succ_apply', Nat.succ_mul]
    exact ⟨trivial, Nat.add_le_add le ((h.time _).trans (p.mono (small n (Nat.le_succ _))))⟩

/-- Compile a loop. Both preparation and each call inside the loop are
charged, even when the final output is only a bit. -/
theorem Fast.iterate {t : α → List γ} {g : α → β} {f : β → β}
    (ht : Fast t) (hg : Fast g) (hf : Fast f) (B : Clock)
    (small : ∀ x i, i ≤ (t x).length → size (f^[i] (g x)) ≤ B.atSize (size x)) :
    Fast (fun x => f^[(t x).length] (g x)) := by
  obtain ⟨e, p, h⟩ := ht.pair hg
  obtain ⟨d, q, k⟩ := hf
  let span := plus p B
  let fee := plus span ((plus span (num 1)).power 6)
  let work := times p (q.subst B)
  refine Fast.of_exec (.seq e (.loop d)) B (plus p (plus work fee))
    (fun x => small x _ le_rfl) ?_
  intro x
  obtain ⟨eq, bound⟩ := k.steps (g x) (small x)
  have len : (t x).length ≤ p.atSize (size x) := by
    have a := h.size_le x
    rw [size_pair] at a
    have := length_le (t x)
    omega
  have a := Nat.add_le_add (h.size_le x) (small x _ le_rfl)
  have cost : tariff (size (t x, g x)) (size (f^[(t x).length] (g x))) ≤
      fee.atSize (size x) := by
    simp only [fee, span, atSize, at_power, tariff]
    exact Nat.add_le_add a (Nat.pow_le_pow_left (Nat.add_le_add_right a 1) 6)
  have steps : (repeatStep d.exec (pack (g x)) (t x).length).2 ≤ work.atSize (size x) := by
    simp only [work, atSize, at_subst]
    exact bound.trans (Nat.mul_le_mul_right _ len)
  refine ⟨_, Nat.add_le_add (h.time x) (Nat.add_le_add steps cost), ?_⟩
  rw [Code.exec, h.out, Code.exec]
  simp only [pack_pair, pack_list, Cell.second, Cell.first, Cell.items_list, List.length_map,
    eq, bill]
  rfl

theorem Fast.clocked {g : List Bool → β} {f : β → β} (hg : Fast g) (hf : Fast f)
    (t B : Clock)
    (small : ∀ x i, i ≤ t.atSize x.length → size (f^[i] (g x)) ≤ B.atSize (size x)) :
    Fast (fun x => f^[t.atSize x.length] (g x)) := by
  simpa only [Clock.tape_length] using t.fast.iterate hg hf B
    (fun x i hi => small x i (by rwa [Clock.tape_length] at hi))

end Rati.LogicalInduction.BitCost
