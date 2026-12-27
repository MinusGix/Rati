/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ConditionalCopies
import Rati.Condensation.SimulatedSignal

/-!
# Hiding the active member of a list of experiments
-/

noncomputable section
namespace Rati.Condensation.Law.Push
open Real Set Rati.Learning

variable {F E S D : Type} [Fintype F] [Fintype E] [Fintype S] [Fintype D]
  {μ : Law E} {ν : Law F} {p : F → E} (h : ν.Push μ p) (q : F → S)
  {m : ℕ} [NeZero m] {ε : ℝ}

omit [Fintype S] in
/-- Every member has the original information costs. When its
index is hidden the list simulates the chosen coarsening exactly,
and the coarsening simulates the list up to the histogram error. -/
theorem hidden_list [Finite S] (d : S → D) (e : 0 ≤ ε)
    (b : ∀ x, Fintype.card E * log (m + 1 : ℝ) ≤ m * (2 * μ.p x * ε ^ 2)) :
    ∃ (L B : Type) (_ : Fintype L) (_ : Fintype B) (ρ : Law L)
        (v : L → Fin m → E) (s : L → B) (w : ∀ j, ρ.Push μ (fun a => v a j)),
      (∀ {X : Type} (x : E → X) (j), ρ.given (fun a => x (v a j)) s = ν.given (x ∘ p) q) ∧
      let R := (ρ.sample_push (fun j a => v a j) w).observe (s ∘ Prod.fst)
      R.BlackwellDominates (h.observe (d ∘ q)) ∧ (h.observe (d ∘ q)).Simulates R ε := by
  let _ := Fintype.ofFinite S
  obtain ⟨L,l,ρ,y,t,r,f,g,u⟩ := ν.conditional_copies (d ∘ q) m
  let v := word m p ∘ y
  let s := fun a => (word m q (y a),t a)
  have w (j) : ρ.Push μ (fun a => v a j) := (r j).comp h
  refine ⟨L,(Fin m → S) × D,l,inferInstance,ρ,v,s,w,?_,?_⟩
  · intro X x j
    refine (u (x ∘ p) q j).trans (ν.given_congr _ ?_)
    intro i j
    exact ⟨fun r => congrArg Prod.fst r,fun r => Prod.ext r (congrArg d r)⟩
  let z := fun a : L × Fin m => v a.1 a.2
  let a := ρ.sample_push (fun j a => v a j) w
  let T := Prod.snd ∘ (s ∘ (Prod.fst : L × Fin m → L))
  have k := ρ.sample_push (fun j a => y a j) r
  have same : (ρ.prod (position m)).SameLaw (fun a => (z a, T a)) ν
      (fun a => (p a, (d ∘ q) a)) := by
    intro i
    refine Eq.trans ?_ (k.mass (fun a => (p a,(d ∘ q) a)) i)
    have hq : (fun a : L × Fin m => (z a, T a)) =
        (fun a => (p a,(d ∘ q) a)) ∘ (fun a : L × Fin m => y a.1 a.2) :=
      funext fun c => Prod.ext rfl (f _ _).symm
    rw [hq]
  rw [← same.observe a h]
  refine ⟨⟨_,a.observe_map (s ∘ Prod.fst) Prod.snd⟩,
    a.simulates_of_given (s ∘ Prod.fst) Prod.snd e ?_⟩
  intro x
  have low := ρ.hidden_lower v t
  have high : (ρ.prod (position m)).given z Prod.fst ≤
      (ρ.prod (position m)).given z (s ∘ Prod.fst) :=
    (ρ.prod (position m)).given_le _ (fun _ _ eq => congrArg s eq)
  have j : ρ.given v t = m * (ρ.prod (position m)).given z T :=
    (g p).trans (congrArg ((m:ℝ) * ·) same.given.symm)
  rw [j] at low
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos m) : (0 : ℝ) < m)
  change m * ((ρ.prod (position m)).given z T -
    (ρ.prod (position m)).given z (s ∘ Prod.fst)) ≤ _
  linarith only [low,mul_le_mul_of_nonneg_left high (Nat.cast_nonneg m),b x]

/-- The same construction for any stochastic degradation. The
alphabet and the random rule do not enter the histogram bound. -/
theorem hidden_simulation (G : Channel S D ℝ) (e : 0 ≤ ε)
    (b : ∀ x, Fintype.card E * log (m + 1 : ℝ) ≤ m * (2 * μ.p x * ε ^ 2)) :
    ∃ (L B : Type) (_ : Fintype L) (_ : Fintype B) (ρ : Law L)
        (v : L → Fin m → E) (s : L → B) (w : ∀ j, ρ.Push μ (fun a => v a j)),
      (∀ {X : Type} (x : E → X) (j), ρ.given (fun a => x (v a j)) s = ν.given (x ∘ p) q) ∧
      let R := (ρ.sample_push (fun j a => v a j) w).observe (s ∘ Prod.fst)
      R.BlackwellDominates (G.comp (h.observe q)) ∧ (G.comp (h.observe q)).Simulates R ε := by
  obtain ⟨J,_,τ,d,r,g⟩ := h.simulate_rule q G
  obtain ⟨L,B,l,i,ρ,v,s,w,a,c⟩ :=
    ((ν.prod_fst τ).comp h).hidden_list (Prod.map q id) d e b
  refine ⟨L,B,l,i,ρ,v,s,w,fun x j => (a x j).trans (g (x ∘ p)),?_⟩
  rwa [r] at c

end Rati.Condensation.Law.Push
