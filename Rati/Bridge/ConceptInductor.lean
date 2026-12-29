/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.ConceptTraining
import Rati.Condensation.ConceptMarket
import Rati.LogicalInduction.FinitePosterior
import Rati.LogicalInduction.CertifiedTraining

/-!
# A learned logical inductor for a changing transcript

Contrasts between expressions arrive on arbitrary days. The learner quotes
one half before the orientation is revealed. A single gradient step on the
orientation trains the shared parameter. New contrasts change the readout,
but the trained parameter is reused verbatim. The result is exactly the
uniform conditional mean over the remaining latent models on every day.
This suffices for non-exploitation by *all* traders, without a search step.
-/

namespace Rati.Bridge.ConceptInductor

open Rati.Condensation.ConceptTransfer Rati.Bridge.ConceptTraining
open Rati.LogicalInduction Rati.LogicalInduction.FinitePosterior
open Rati.LogicalInduction.SharedFeatures

variable {V Φ : Type*} [AddCommGroup V] [Module Bit V] (L : Lesson V Φ) (b : Bit)

/-- The direction reports are unchanged. Day one adds a single label,
the output on the zero vector (for words this is the empty word). -/
def evidence : Evidence (Bit × Rule V) Φ ((V × Bit) ⊕ Bit) where
  eval := L.evidence.eval
  unit := L.evidence.unit
  accepts r w := Sum.elim (fun z => L.evidence.accepts z w) (fun c => w.1 = c) r
  release n := {r | Sum.elim (fun z => z ∈ L.evidence.release n)
    (fun c => n = 1 ∧ c = b) r}

theorem survives : (evidence L b).Survives (b, L.truth) := by
  rintro n (r | c) h
  · exact L.survives b n r h
  · exact (show n = 1 ∧ c = b from h).2.symm

theorem plausible (n : ℕ) (w : Bit × Rule V) :
    w ∈ (evidence L b).stream.atDay n ↔
      report (L.seen n) w.2 = report (L.seen n) L.truth ∧ (1 ≤ n → w.1 = b) := by
  rw [← L.models]
  constructor
  · intro h
    exact ⟨fun r hr => h (.inl r) hr, fun hn => h (.inr b) ⟨1, hn, rfl, rfl⟩⟩
  · rintro ⟨h, hb⟩ (r | c) hr
    · exact h r hr
    · obtain ⟨d, hd, hdc⟩ := hr
      obtain ⟨rfl, rfl⟩ := (show d = 1 ∧ c = b from hdc)
      exact hb hd

noncomputable section

local instance [Finite V] : Finite (Rule V) :=
  Finite.of_injective (fun f : Rule V => (f : V → Bit)) (fun _ _ he => LinearMap.ext (congrFun he))

variable [Fintype V]

local instance (S : Submodule Bit V) : Fintype S.dualAnnihilator := Fintype.ofFinite _

def readout (n : ℕ) := model (Submodule.span Bit (L.seen n)) L.truth

/-- The parameter is trained just once, using only the original readout. -/
def prices : Market Φ ℚ := fun n x =>
  let u := if n = 0 then neutral else (readout L 0).step (anchor 0 b) neutral
  (readout L n).predict u (L.encode x)

theorem initial (x : Φ) : prices L b 0 x = 1/2 := by
  simp only [prices, ↓reduceIte, readout, model, interpolate, neutral]
  linarith [hidden_start (Submodule.span Bit (L.seen 0)) L.truth (L.encode x)]

theorem updated (n : ℕ) (x : Φ) :
    prices L b (n + 1) x =
      forecast (Submodule.span Bit (L.seen (n + 1))) L.truth b (L.encode x) := by
  have h : (readout L 0).step (anchor 0 b) neutral = fun _ => bit b :=
    step_anchor _ _ _ _ (at_zero _ _ 0) (by simp [at_zero, bit]) _
      (by intro j; norm_num [neutral])
  simp only [prices, Nat.succ_ne_zero, ↓reduceIte, h]
  simp only [readout, model, interpolate]
  rcases binary b with rfl | rfl <;> simp [bit]

/-- The unknown starting bit pairs worlds with opposite payoffs. -/
theorem fair_initial (x : Φ) : ∑ w ∈ live (evidence L b).stream 0,
    ((evidence L b).eval w x - prices L b 0 x) = 0 := by
  let U := live (evidence L b).stream 0
  let f (w : Bit × Rule V) := (evidence L b).eval w x - prices L b 0 x
  let flip (w : Bit × Rule V) := (w.1 + 1, w.2)
  have ok (w) (hw : w ∈ U) : flip w ∈ U := by
    simp only [U, mem_live, plausible, flip, show ¬ 1 ≤ (0 : ℕ) by decide,
      false_implies, and_true] at hw ⊢
    exact hw
  have back (w) (_ : w ∈ U) : flip (flip w) = w := by
    simp [flip, add_assoc, show (1 : Bit) + 1 = 0 by rfl]
  have eq : ∑ w ∈ U, f w = ∑ w ∈ U, -f w := by
    refine Finset.sum_nbij' flip flip ok ok back back ?_
    intro w _
    simp only [f, flip, evidence, Lesson.evidence, initial]
    rw [add_right_comm w.1 1, bit_add_one]
    ring
  rw [Finset.sum_neg_distrib] at eq
  change ∑ w ∈ U, f w = 0
  linarith

/-- After the anchor, consistent rules are exactly the shifts averaged in
the forecast. New contrasts can arrive on the very day of the prediction. -/
theorem fair_updated (n : ℕ) (x : Φ) :
    ∑ w ∈ live (evidence L b).stream (n + 1),
      ((evidence L b).eval w x - prices L b (n + 1) x) = 0 := by
  let rows := L.seen (n + 1)
  let S := Submodule.span Bit rows
  let e := versions rows L.truth
  let y (δ : S.dualAnnihilator) := bit (b + L.truth (L.encode x) + δ.val (L.encode x))
  calc
    _ = ∑ δ : S.dualAnnihilator, (y δ - prices L b (n + 1) x) := by
      symm
      refine Finset.sum_bij (fun δ _ => (b, (e δ).val)) ?_ ?_ ?_ ?_
      · intro δ _
        rw [mem_live, plausible]
        exact ⟨(e δ).property, fun _ => rfl⟩
      · intro δ _ η _ h
        exact e.injective (Subtype.ext (congrArg Prod.snd h))
      · rintro ⟨c, ψ⟩ hw
        rw [mem_live, plausible] at hw
        have hb : c = b := hw.2 (Nat.succ_pos n)
        let v : {ψ // report rows ψ = report rows L.truth} := ⟨ψ, hw.1⟩
        exact ⟨e.symm v, Finset.mem_univ _, Prod.ext hb.symm (congrArg Subtype.val
          (e.apply_symm_apply v))⟩
      · intro δ _
        change y δ - _ = bit (b + (L.truth + δ.val) (L.encode x)) - _
        rw [LinearMap.add_apply, ← add_assoc]
    _ = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, updated]
      change (∑ δ, y δ) - (Fintype.card S.dualAnnihilator : ℚ) *
        ((∑ δ, y δ) / (Fintype.card S.dualAnnihilator : ℚ)) = 0
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sub_self]

theorem fair :
    Fair (evidence L b).stream (evidence L b).eval (prices L b) (fun _ => 1) := by
  intro n x
  simp only [one_mul]
  cases n with
  | zero => exact fair_initial L b x
  | succ n => exact fair_updated L b n x

/-- In this model the learned prices themselves meet the criterion against
every trader. The raw language can be infinite or even uncountable. -/
theorem unexploitable :
    IsLogicalInductorStream (evidence L b).stream (evidence L b).eval Set.univ (prices L b) :=
  all_traders (fair L b) (fun _ _ => zero_lt_one)

open UnconditionalSuite MovingClaims

/-- Hence arbitrary countable pools may even be selected after the learner
has been fixed. They play no role in the construction of its prices. -/
theorem guarantees [Countable Φ] (pool : CountableSection4Pool Φ)
    (audit : ℕ → ℕ → Test Φ) :
    CertifiedTraining.Guarantees (evidence L b) pool audit (prices L b) := by
  refine CertifiedTraining.guarantees _ _ _ (survives L b) ?_
    (fun T _ => unexploitable L b T (Set.mem_univ _))
  intro n x
  cases n with
  | zero => rw [initial]; norm_num
  | succ n => rw [updated]; exact forecast_unit ..

end

end Rati.Bridge.ConceptInductor
