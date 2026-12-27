/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MarkedPairs
import Rati.Condensation.BalanceWeights

/-!
# Quadratically many distinct words at each adjustment weight

A word starts with its ordered pair, then has two tracks using
that pair. The two independently movable markers give (k+1)^2
distinct words for every weight at depth k.
-/

noncomputable section
namespace Rati.Condensation.Law.Allocation
open Function

variable {E : Type} {k : ℕ}

abbrev Place (k : ℕ) := Unit ⊕ Bool × Fin (k+1)
abbrev Index (k : ℕ) := Place k × Bool
abbrev Kind (E : Type) (k : ℕ) := Fin (k+1) × Pair E
abbrev Marks (k : ℕ) := Bool → Fin (k+1)

def coins (e : E) (x : Kind E k × Marks k) : Place k → E × E
  | .inl _ => x.1.2.val
  | .inr (b,j) => track e x.1.2 x.1.1 (x.2 b) j

def code (e : E) (x : Kind E k × Marks k) (i : Index k) :=
  if i.2 then (coins e x i.1).1 else (coins e x i.1).2

theorem code_injective (e : E) : Injective (code (k := k) e) := by
  rintro ⟨⟨t,p⟩,i⟩ ⟨⟨s,q⟩,j⟩ a
  have u (m : Place k) : coins e ((t,p),i) m = coins e ((s,q),j) m :=
    Prod.ext (by simpa [code] using congrFun a (m,true))
      (by simpa [code] using congrFun a (m,false))
  have v : p = q := Subtype.ext (u (.inl ()))
  subst q
  have w (b : Bool) := track_eq (e := e) (p := p) (t := t) (t' := s) (i := i b)
    (i' := j b) (funext fun l => u (.inr (b,l)))
  rw [(w true).1,show i = j from funext fun b => (w b).2]

theorem index_size (k : ℕ) : Fintype.card (Index k) = 2*(3+2*k) := by
  simp [Index,Place]
  ring

def weight {I : Type} [Fintype I] (W : E → ℕ) (w : I → E) := ∏ i, (W (w i) : ℤ)

theorem code_weight (e : E) (W : E → ℕ) (x : Kind E k × Marks k) :
    weight W (code e x) = layer (pairWeight W) (W e ^ 2) k x.1 := by
  rcases x with ⟨⟨t,p⟩,i⟩
  rw [weight,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,code,Bool.false_eq_true,ite_true,ite_false,
    Fintype.prod_sum_type,Fintype.prod_unique,Fintype.prod_prod_type,coins,track_weight]
  simp only [layer,top,Nat.cast_pow,pow_add,pow_mul,pairWeight,Nat.cast_mul]
  ring

theorem weight_le (W : E → ℕ) {e : E} (u : ∀ i, W i ≤ W e) (x : Index k → E) :
    0 ≤ weight W x ∧ weight W x ≤ top (W e ^ 2) k := by
  refine ⟨Finset.prod_nonneg fun _ _ => by positivity,?_⟩
  have v := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => (W (x i) : ℤ))
    (g := fun _ => (W e : ℤ)) (fun _ _ => by positivity) (fun i _ => by exact_mod_cast u (x i))
  rwa [Finset.prod_const,Finset.card_univ,index_size,pow_mul,← Nat.cast_pow] at v

theorem enough (D : Type) [Fintype D] (C : ℕ) :
    ∃ k : ℕ, Nonempty (Slots D (C * (k + 1)) ↪ Marks k) := by
  let k := Fintype.card D * (Fintype.card D+1)*C
  refine ⟨k,Embedding.nonempty_of_card_le ?_⟩
  rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  unfold reserve
  rw [← mul_assoc,← mul_assoc,sq]
  exact Nat.mul_le_mul_right _ (Nat.le_succ k)

theorem primitive_pairs (W : E → ℕ)
    (h : ∀ p : ℕ, p.Prime → ∃ x y, x ≠ y ∧ ¬ p ∣ W x ∧ ¬ p ∣ W y) :
    Primitive (pairWeight W) := by
  intro p q
  obtain ⟨x,y,o,a,b⟩ := h p q
  exact ⟨⟨(x,y),o⟩,fun d => (q.dvd_mul.mp d).elim a b⟩

/-- Move the marked pairs to make every integer correction
available, then divide all the atoms into classes of equal weight. -/
theorem word_partition [Fintype E] {D : Type} [Fintype D] [Nonempty D] (W : E → ℕ)
    (h : Primitive (pairWeight W)) {e : E} (p : 0 < W e) (b : ∀ i, W i ≤ W e)
    (d : ∀ k : ℕ, (Fintype.card D : ℤ) ∣ ∑ x : Index k → E, weight W x) :
    ∃ (k : ℕ) (f : (Index k → E) → D) (m : ℤ), ∀ i, load (weight W) f i = m := by
  classical
  have u (i : Pair E) : pairWeight W i ≤ W e ^ 2 := by
    rw [pairWeight,sq]
    exact Nat.mul_le_mul (b _) (b _)
  obtain ⟨C,w⟩ := h.represent (by positivity : 0 < W e ^ 2) u
  obtain ⟨k,⟨g⟩⟩ := enough D C
  obtain ⟨m,t⟩ := d k
  let f := fun a : Kind E k × Slots D (C * (k+1)) => code e (a.1,g a.2)
  have i : Injective f := fun _ _ h =>
    Prod.ext (Prod.mk.inj (code_injective e h)).1 (g.injective (Prod.mk.inj (code_injective e h)).2)
  obtain ⟨y,l⟩ := balance (by unfold top; positivity) (weight_le W b)
    t (w k) i (fun a => code_weight e W (a.1,g a.2))
  exact ⟨k,y,m,l⟩

end Rati.Condensation.Law.Allocation
