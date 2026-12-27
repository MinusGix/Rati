/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPublicFinite
import Rati.Condensation.ParityHistory

/-!
# The price of restricting decisions on efficient finite codes
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning

open Channel Experiment Filter

variable (n : Noise) {ε g : ℝ}

/-- Public observations at near-optimal price are uniformly close to
attainable observations on the same alphabet. The alphabet may grow. -/
theorem approximate (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : ℕ} [NeZero k] {S : Type} [Fintype S]
        {P : Channel (Bool × Bool) (S × Fin k) ℝ},
      Published (square n) read k (binaryRate n.p + δ) P →
        ∃ K : Channel (Bool × Bool) (S × Fin k) ℝ,
          Available n K ∧ Rewards n K P ε ∧ Rewards n P K ε := by
  classical
  obtain ⟨δ,d,h⟩ := Comparison.Equivalent.blocks (bit_equivalent n) e
  refine ⟨δ,d,?_⟩
  rintro k i S j _ ⟨F,m,ν,z,s,w,c,rfl⟩
  have : Nonempty S := ν.nonempty.map s
  obtain ⟨H,u⟩ := (h w s ((tension_le _ _ _).trans c)).2.2
  let K := H.comp (bitChannel n)
  have a : K.Simulates (w.withIndex s) ε := ⟨Channel.id,fun x => by rw [id_comp]; exact u x⟩
  have b : (w.withIndex s).Simulates K ε :=
    ⟨Channel.id,fun x => by rw [id_comp,tvDist_symm]; exact u x⟩
  exact ⟨K,available n H,fun {_} _ _ {_} p => a.bayes e.le _ p,
    fun {_} _ _ {_} p => b.bayes e.le _ p⟩

/-- Compare any two codes, even of different lengths. One binary
task comes within the sharp asymptotic bonus of every task, and
one ternary task within the requested tolerance. -/
theorem efficient (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k l : ℕ} [NeZero k] [NeZero l] {S T : Type} [Fintype S] [Fintype T]
        {P : Channel (Bool × Bool) (S × Fin k) ℝ}
        {Q : Channel (Bool × Bool) (T × Fin l) ℝ},
      Published (square n) read k (binaryRate n.p + δ) P →
      Published (square n) read l (binaryRate n.p + δ) Q →
        ∃ b ∈ values n Bool P Q, ∃ d ∈ values n (Option Bool) P Q,
          ∀ a ∈ P.gains Q (prior n).prob, a ≤ b + bonus n + ε ∧ a ≤ d + ε := by
  obtain ⟨δ,r,h⟩ := approximate n (show 0 < ε / 4 by positivity)
  refine ⟨δ,r,?_⟩
  intro k l i j S T m u P Q p q
  have : Nonempty S := by obtain ⟨_,_,ν,_,s,_⟩ := p; exact ν.nonempty.map s
  have : Nonempty T := by obtain ⟨_,_,ν,_,s,_⟩ := q; exact ν.nonempty.map s
  obtain ⟨K,s,f,a⟩ := h p
  obtain ⟨L,t,w,z⟩ := h q
  obtain ⟨b,y⟩ := maximum n K L Bool
  obtain ⟨d,v,o⟩ := three n s t
  obtain ⟨b',y',j'⟩ := lift_value n f z y.1
  obtain ⟨d',v',k'⟩ := lift_value n f z v
  refine ⟨b',y',d',v',?_⟩
  intro A H
  obtain ⟨X,iX,nX,g,E,rfl⟩ := (gains_iff _ _ _).mp H
  have p' : L.bayesValue (prior n) g - K.bayesValue (prior n) g ∈ K.gains L (prior n).prob :=
    subset n X ⟨g,E,rfl⟩
  constructor
  · linarith only [a E,w E,j',bound n s t y.2 p']
  linarith only [a E,w E,k',o.2 p']

/-- The margins over *all* binary tasks that can be approached by a
three-action task on actual codes, at every sufficiently large length. -/
def premia : Set ℝ :=
  {g | ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
    ∃ (S T : Type) (_ : Fintype S) (_ : Fintype T)
        (P : Channel (Bool × Bool) (S × Fin k) ℝ) (Q : Channel (Bool × Bool) (T × Fin k) ℝ),
      Published (square n) read k (binaryRate n.p + ε) P ∧
      Published (square n) read k (binaryRate n.p + ε) Q ∧
      Separation n P Q (g - ε)}

theorem operational : IsGreatest (premia n) (bonus n) := by
  constructor
  · obtain ⟨u,v,a,b,_,h⟩ := witness_exists n
    intro ε e
    filter_upwards [long_separation n (noisy_available n a) (missing_available n b)
      (binary n a b).2 (ternary n a b) e] with k y i
    obtain ⟨S,T,j,m,P,Q,p,q,s,_⟩ := y
    rw [h] at s
    exact ⟨S,T,j,m,P,Q,p,q,s⟩
  intro g t
  by_contra! r
  let η := (g - bonus n) / 3
  have a : 0 < η := by unfold η; linarith only [r]
  obtain ⟨δ,d,h⟩ := efficient n a
  obtain ⟨k,f,y⟩ := ((eventually_gt_atTop 0).and (t _ (lt_min d a))).exists
  have : NeZero k := ⟨f.ne'⟩
  obtain ⟨S,T,j,m,P,Q,p,q,u,v,w⟩ := y
  obtain ⟨b,x,_,_,z⟩ := h (Published.mono k p (add_le_add le_rfl (min_le_left _ _)))
    (Published.mono k q (add_le_add le_rfl (min_le_left _ _)))
  have Z := (z u (subset n _ v)).1
  have L := min_le_right δ η
  have W := w b x
  unfold η at Z L W
  linarith only [Z,L,W,r]

theorem binary_suffices :
    (∀ g ∈ premia n, g ≤ 0) ↔ 1 / 3 ≤ n.p := by
  have t := operational n
  rw [show (∀ g ∈ premia n, g ≤ 0) ↔ bonus n ≤ 0 from
    ⟨fun h => h _ t.1,fun h _ v => (t.2 v).trans h⟩,bonus_eq]
  refine ⟨fun h => ?_,fun h => ?_⟩
  · by_contra! e
    have k : 0 < 1 - 3 * n.p := by linarith only [e]
    have p : 0 < 2 - 3 * n.p := by linarith only [k]
    rw [max_eq_right k.le] at h
    exact h.not_gt (by positivity)
  rw [max_eq_left (by linarith only [h] : 1 - 3 * n.p ≤ 0)]
  simp

end Rati.Condensation.NoisyParity.Words.Public
