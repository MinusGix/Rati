/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DecisionRegion
import Rati.Condensation.BlockLimit

/-!
# Which additive decision losses fit a block compression budget?
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

open Filter Topology

variable {E X F B Y A J : Type} [Fintype E] [Fintype F]
    (μ : Law E) (x : Bool → E → X) (loss : J → X × X → A → ℝ) {n : ℕ}

/-- Total expected loss. The decision at each position can use the
entire common message. The two private records are unavailable. -/
def testLoss (ν : Law F) (p : F → Fin n → E) (s : F → B)
    (d : B → Fin n → A) (l : X × X → A → ℝ) :=
  ν.p.expect (fun a => ∑ i, l (reports x (p a i)) (d (s a) i))

/-- An actual block code attaining per-pair loss vector t within a
cost budget v per pair. Both readers must decode their full words. -/
def Plays (n : ℕ) (v : ℝ) (t : J → ℝ) : Prop :=
  ∃ (F : Type) (_ : Fintype F) (ν : Law F) (p : F → Fin n → E)
      (C : Finset Bool → Type) (s : (I : Finset Bool) → F → C I) (d : C Finset.univ → Fin n → A),
    ν.Push (μ.iid n) p ∧ Decodes (fun i => words n x i ∘ p) s ∧
    worst ν (fun i => words n x i ∘ p) s ≤ n * v ∧
    ∀ j, testLoss x ν p (s Finset.univ) d (loss j) = n * t j

/-- Closure in the cost and in all the loss tests. -/
def Playable (v : ℝ) (t : J → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ y, Plays μ x loss n (v+ε) y ∧ ∀ j, |y j - t j| ≤ ε

variable {μ x loss} {ν : Law F} {v : ℝ} {t : J → ℝ} {p : F → Fin n → E}

theorem sampled_expect [NeZero n] (ν : Law F) (f : F → Fin n → ℝ) :
    n * (ν.prod (position n)).p.expect (fun a => f a.1 a.2) =
      ν.p.expect (fun a => ∑ i, f a i) := by
  rw [ProbDist.expect,ProbDist.expect,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have k : (position n).p i = (n : ℝ)⁻¹ := by simp [position,ProbDist.uniform_apply]
  rw [Law.prod_apply]
  dsimp only
  rw [k]
  have pos : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

/-- The uniformly sampled history bounds cost and keeps each test
exactly. This form only requires a bound on tension. -/
theorem feasible_of_word (hn : 0 < n) (push : ν.Push (μ.iid n) p)
    {s : F → B} (d : B → Fin n → A)
    (price : tension ν (fun i => words n x i ∘ p) s ≤ n * v)
    (result : ∀ j, testLoss x ν p s d (loss j) = n * t j) :
    Feasible μ x loss v t := by
  have : NeZero n := ⟨hn.ne'⟩
  let ρ := ν.prod (position n)
  let proj := fun w : F × Fin n => p w.1 w.2
  let q := sampledHistory (fun i w => reports x (p w i)) s
  have h := sampled_tension x push s
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨_,inferInstance,ρ,proj,_,q,fun b => d b.1.1 b.2,h.1,
    le_of_mul_le_mul_left (h.2.trans price) pos,fun j => ?_⟩
  exact mul_left_cancel₀ pos.ne' ((sampled_expect ν
    (fun a i => loss j (reports x (p a i)) (d (s a) i))).trans (result j))

theorem Plays.feasible (ok : Plays μ x loss n v t) (hn : 0 < n) :
    Feasible μ x loss v t := by
  obtain ⟨F,_,ρ,r,C,s,d,push,dec,b,k⟩ := ok
  exact feasible_of_word hn push d ((tension_le _ _ _).trans ((lower ρ dec).trans b)) k

/-- A single cover preserves all tests exactly at once, at every
sufficiently large length with arbitrarily little extra cost. -/
theorem Feasible.plays [Finite J] (ok : Feasible μ x loss v t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Plays μ x loss n (v+ε) t := by
  let := Fintype.ofFinite J
  obtain ⟨G,_,ρ,r,q,d,push,b,k⟩ := ok.finite
  have pos : 0 < Fintype.card (TestLabels E J) := by simp [TestLabels]
  filter_upwards [overhead_small (Fintype.card G) pos he] with n le
  obtain ⟨s,dec,c,f⟩ := cover_losses ρ (fun i => x i ∘ r) q n
  obtain ⟨a⟩ := ρ.nonempty
  refine ⟨_,_,_,_,_,_,Sum.elim (fun u i => d (u i)) (fun _ _ => d (q a)),
    push.iid n,dec,c.trans ?_,fun j => ?_⟩
  · linarith only [le,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) n)]
  simp only [testLoss,raw,↓reduceIte,Sum.elim_inl]
  exact (f (fun a l => loss j a (d l))).trans (congrArg ((n : ℝ) * ·) (k j))

/-- Exact asymptotic decision region for any finite list of tasks and
finite joint action set. A limiting vector can always be achieved
with zero error in the expected losses and arbitrarily small cost slack. -/
theorem playable_iff [Finite A] [Finite J] :
    Playable μ x loss v t ↔ Feasible μ x loss v t := by
  constructor
  · intro ok
    apply feasible_closed
    intro ε he
    obtain ⟨n,hn,y,c,e⟩ := ((eventually_gt_atTop (0:ℕ)).and (ok ε he)).exists
    exact ⟨y,c.feasible hn,e⟩
  intro h ε he
  filter_upwards [h.plays he] with n play
  exact ⟨_,play,fun i => by simpa using he.le⟩

end Rati.Condensation.TwoReader
