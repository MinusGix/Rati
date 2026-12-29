/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DeterministicDecision
import Rati.Condensation.TwoReaderBinaryCosts

/-!
# One deterministic file for private reports and decision tasks

A random file can be replaced without increasing any of finitely many
private conditional entropies or expected losses. At exceptional inputs
the new file tells the truth, so a decoder can take a best action.
The extra shared entropy is logarithmic in the number of constraints.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning Function

variable {E X B J T : Type} [Fintype E] [Fintype X] [Fintype J] [Fintype T]
    {μ : Law X} {ν : Law E} {x : E → X}

/-- Each new cell determines either the old label or the target.
Conditioning on it is at least as good as conditioning on the old label. -/
theorem given_announcement {A Y : Type} (ν : Law E) (s : E → B) (u : E → A) (y : A → Y)
    (f : E → B ⊕ A) (ok : ∀ i, f i = .inl (s i) ∨ f i = .inr (u i)) :
    ν.given (y ∘ u) f ≤ ν.given (y ∘ u) s := by
  let g i := (s i,f i)
  have e : ν.given (y ∘ u) g = ν.given (y ∘ u) f := by
    apply TwoReader.Rectangular.given_of_cells _ _ (fun _ _ a => congrArg Prod.snd a)
    intro i
    rcases ok i with a|a
    · left
      intro j h
      refine Prod.ext ?_ h
      rcases ok j with b|b
      · exact Sum.inl.inj (b.symm.trans (h.trans a))
      exact (Sum.inr_ne_inl (b.symm.trans (h.trans a))).elim
    right
    intro j h
    rcases ok j with b|b
    · exact (Sum.inl_ne_inr (b.symm.trans (h.trans a))).elim
    exact congrArg y (Sum.inr.inj (b.symm.trans (h.trans a)))
  rw [← e]
  exact ν.given_le _ (fun _ _ h => congrArg Prod.fst h)

theorem Push.deterministic_file [Finite B] (p : ν.Push μ x) (s : E → B)
    {Y : J → Type} (y : (i : J) → X → Y i) (d : T → X → B → ℝ)
    (best : T → X → B) (minimizes : ∀ t a b, d t a (best t a) ≤ d t a b) :
    ∃ f : X → B ⊕ X,
      μ.H f ≤ ν.H s + log (Fintype.card J + Fintype.card T + 1 : ℝ) ∧
      (∀ i, μ.given (y i) f ≤ ν.given (y i ∘ x) s) ∧
      ∀ t, μ.p.expect (fun a => d t a (Sum.elim id (best t) (f a))) ≤
        ν.p.expect (fun w => d t (x w) (s w)) := by
  let cost (j : J ⊕ T) := j.elim (fun i => ν.charge (y i ∘ x) s)
    (fun t w => d t (x w) (s w))
  obtain ⟨L,_,ρ,e,c,h,u,v⟩ := p.sparse_rows s cost
  obtain ⟨f,shared,ok⟩ := h.announce_exceptions (s ∘ e) c
  rw [Fintype.card_sum,Nat.cast_add] at shared
  refine ⟨f,shared.trans (add_le_add u le_rfl),fun i => ?_,fun t => ?_⟩
  · rw [← h.given]
    refine (given_announcement ρ _ _ _ _ ok).trans
      ((ν.given_le_charge ρ e (y i ∘ x) s).trans_eq ?_)
    exact (v (.inl i)).trans (ν.expect_charge _ _)
  refine le_trans ?_ (v (.inr t)).le
  rw [ProbDist.expect,← h.expect (fun a => d t a (Sum.elim id (best t) (f a)))]
  apply ρ.p.expect_mono
  intro a
  rcases ok a with k|k
  · rw [k]
    exact le_rfl
  rw [k]
  exact minimizes _ _ _

/-- The tasks may have unrelated action spaces, losses and
decoders. Each task gets its own decision on the same new file. -/
theorem Push.deterministic_tasks [Finite B] (p : ν.Push μ x) (s : E → B)
    {Y : J → Type} (y : (i : J) → X → Y i) {A : T → Type}
    (loss : (t : T) → X → A t → ℝ) (read : (t : T) → B → A t) :
    ∃ f : X → B ⊕ X,
      μ.H f ≤ ν.H s + log (Fintype.card J + Fintype.card T + 1 : ℝ) ∧
      (∀ i, μ.given (y i) f ≤ ν.given (y i ∘ x) s) ∧
      ∀ t, ∃ g : B ⊕ X → A t, μ.p.expect (fun a => loss t a (g (f a))) ≤
        ν.p.expect (fun w => loss t (x w) (read t (s w))) := by
  classical
  let _ := Fintype.ofFinite B
  have := ν.nonempty.map s
  let d (t : T) (a : X) (b : B) := loss t a (read t b)
  have pick (t a) : ∃ b, ∀ c, d t a b ≤ d t a c := by
    obtain ⟨b,_,m⟩ := Finset.exists_min_image Finset.univ (d t a) Finset.univ_nonempty
    exact ⟨b,fun c => m c (Finset.mem_univ _)⟩
  choose best h using pick
  obtain ⟨f,u,r,g⟩ := p.deterministic_file s y d best h
  exact ⟨f,u,r,fun t => ⟨read t ∘ Sum.elim id (best t),g t⟩⟩

/-- Only the partition matters. Name its cells using any alphabet
large enough to name the inputs. -/
theorem recode_read {A C : Type} (μ : Law X) (f : X → A) (e : X ↪ C) :
    ∃ (g : X → C) (read : C → A), read ∘ g = f ∧ μ.H g = μ.H f ∧
      ∀ {Y : Type} (y : X → Y), μ.given y g = μ.given y f := by
  have := μ.nonempty
  let g a := e (invFun f (f a))
  have same (a b) : g a = g b ↔ f a = f b := by
    refine ⟨fun h => ?_,congrArg (e ∘ invFun f)⟩
    exact (invFun_eq ⟨a,rfl⟩).symm.trans
      ((congrArg f (e.injective h)).trans (invFun_eq ⟨b,rfl⟩))
  refine ⟨g,f ∘ invFun e,?_,μ.H_congr same,fun {_} y => μ.given_congr y same⟩
  funext a
  exact (congrArg f (leftInverse_invFun e.injective _)).trans (invFun_eq ⟨a,rfl⟩)

theorem recode_file {A C : Type} (μ : Law X) (f : X → A) (e : X ↪ C) :
    ∃ g : X → C, μ.H g = μ.H f ∧
      ∀ {Y : Type} (y : X → Y), μ.given y g = μ.given y f := by
  obtain ⟨g,_,_,h,c⟩ := recode_read μ f e
  exact ⟨g,h,c⟩

theorem Push.deterministic_reports [Finite B] (p : ν.Push μ x) (s : E → B)
    {Y : J → Type} (y : (i : J) → X → Y i) {C : Type} (e : X ↪ C) :
    ∃ f : X → C, μ.H f ≤ ν.H s + log (Fintype.card J + 1 : ℝ) ∧
      ∀ i, μ.given (y i) f ≤ ν.given (y i ∘ x) s := by
  obtain ⟨f,u,r,_⟩ := p.deterministic_tasks s y (A:=fun _ : Empty => Unit)
    (fun _ _ _ => 0) (fun _ _ => ())
  obtain ⟨g,h,z⟩ := recode_file μ f e
  exact ⟨g,h.trans_le (by simpa using u),fun i => (z _).trans_le (r i)⟩

end Rati.Condensation.Law
