/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveDialogueCover

/-!
# From missing common answers to a single trader

If no permitted tape has dense finite restrictions on the desired
interval, each permitted tape admits a finite observation and a gap.
Select the first matching observation from a countable subcover.
The gap trader now terminates at every promised tape.
-/

namespace Rati.LogicalInduction.Universal.Effective.Dialogue

open Adaptive Reader

variable {ι Φ World : Type*} {test : ι → ℚ → Bool} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {A : Set (ι → Bool)} {r : (ι → Bool) → Policy Φ}

open Signal Diagonal Diagonal.Game

theorem gaps (sub : truthful test ⊆ A) (cover : CountableSubcover A)
    (lack : ¬ Centers test A) (k : ℕ) :
    ∃ g : Gap (answers test) k, ∀ v ∈ A, ∃ S : Finset ι,
      ∀ w ∈ A, Match S w v → g.left w = g.left v ∧ g.right w = g.right v := by
  classical
  have pos : 0 < limit k := by unfold limit; positivity
  have cap : limit k ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (k : ℚ) + 1)).mpr
    have bound : (1 / 2 : ℚ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [Nat.cast_nonneg (α := ℚ) k]
  unfold Centers Center at lack
  push Not at lack
  obtain ⟨a, ap, _, holes⟩ := lack _ pos cap
  choose ask l u lo width hi miss using fun v : A => holes _ v.property
  obtain ⟨pick, spec⟩ := cover.choose ask
  have gap (d : ℚ) (ld : l (pick (answers test d)) < d) :
      u (pick (answers test d)) ≤ d := by
    by_contra! du
    have dl := ap.trans ((lo _).trans ld)
    have dh := du.le.trans ((hi _).le.trans cap)
    exact miss _ d ld du (spec _ (sub (truthful_mem dl.le dh))).1
  refine ⟨⟨a, l ∘ pick, u ∘ pick, ap, fun _ => lo _, fun _ => width _,
    fun _ => hi _, gap⟩, fun v hv => ?_⟩
  obtain ⟨S, same⟩ := (spec v hv).2
  exact ⟨S, fun w hw eq => ⟨congrArg l (same w hw eq), congrArg u (same w hw eq)⟩⟩

theorem forces (sub : truthful test ⊆ A) (cover : CountableSubcover A)
    (lack : ¬ Centers test A) :
    ∃ f : (ι → Bool) → Policy ℕ, Finishes A f ∧
    ∃ g : Rule, Solvent 2 g ∧ (∀ H, ∃ N, Forces 2 g H N) ∧
      ∀ P, execute (answers test) id f P = Game.trade g P := by
  choose g same using gaps sub cover lack
  refine ⟨Gap.policy g, ?_, Gate.rule (Gap.gate g), Gate.solvent _, Gate.grows _,
    Gap.execute_policy g⟩
  intro n h v hv
  let k := Gate.stage (Gap.gate g) n h
  obtain ⟨S, agree⟩ := same k v hv
  refine ⟨S, fun w hw eq => ?_⟩
  obtain ⟨lo, hi⟩ := agree w hw eq
  change DayStrategy.mk [(n, (g k).feature w n)] = DayStrategy.mk [(n, (g k).feature v n)]
  simp only [Gap.feature, lo, hi]

theorem Finishes.relabel {α : Type*} {f : (ι → Bool) → Policy α}
    (done : Finishes A f) (φ : α → Φ) : Finishes A (Signal.relabel f φ) := by
  intro n h v hv
  obtain ⟨S, agree⟩ := done n (Reader.pull φ h) v hv
  exact ⟨S, fun w hw eq => congrArg (Reader.Relabel.day φ) (agree w hw eq)⟩

theorem Finishes.delayed {t : ℕ → ℕ} (done : Finishes A r) (inc : StrictMono t) :
    Finishes A (Signal.delayed inc r) := by
  intro n h v hv
  let k := Function.invFun t n
  obtain ⟨S, agree⟩ := done k (Clock.past t h k) v hv
  refine ⟨S, fun w hw eq => ?_⟩
  have same := agree w hw eq
  unfold k at same
  simp only [Signal.delayed, Clock.delay, ofPolicy, same]

/-- A single procedure that meets the promise defeats every unit market.
No bound on the settlement time or number of questions is required. -/
theorem exploits (sub : truthful test ⊆ A) (cover : CountableSubcover A)
    (lack : ¬ Centers test A) (unresolved : Unresolved W eval claim)
    (proof : Confirmed W eval claim)
    (unit : ∀ n, ∀ w ∈ W.atDay n, 0 ≤ eval w (claim n) ∧ eval w (claim n) ≤ 1) :
    ∃ f : (ι → Bool) → Policy Φ, Finishes A f ∧
      ∀ P : Market Φ ℚ, (∀ n, 0 ≤ P n (claim n) ∧ P n (claim n) ≤ 1) →
        ExploitsStream W eval P (execute (answers test) claim f P) := by
  obtain ⟨t, inc, fresh⟩ := unresolved.select proof
  obtain ⟨f, done, g, safe, grow, eq⟩ := forces sub cover lack
  refine ⟨delayed inc (relabel f (claim ∘ t)), (done.relabel _).delayed inc, fun P prices => ?_⟩
  apply (exploits_delayed inc _ P).mpr
  apply (relabel_exploits f (claim ∘ t) id (P ∘ t) eval).mpr
  rw [eq]
  apply (fresh.diagonal_iff (fun n => unit (t n)) _ (Game.quantity g _)).mpr
  exact Game.exploits safe grow (fun n => prices (t n))

end Rati.LogicalInduction.Universal.Effective.Dialogue
