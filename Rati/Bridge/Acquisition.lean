/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.ConceptTraining

/-!
# Paying for evidence before the target arrives

The nine offers are an anchor and eight independent coordinate comparisons.
Each costs 1/64. A parameter a in [0,1] puts mass a on the first basis
vector and distributes the remaining mass uniformly on all 256 vectors.

We evaluate the actual trained prices at each possible terminal purchase set.
Their net gain is independent of the hidden rule and bit. The bounds therefore
hold even if purchases depend on answers so far, provided target demand does
not change conditional on the transcript.
-/

namespace Rati.Bridge.Acquisition

open Rati.Condensation.ConceptTransfer Rati.Bridge.ConceptTraining

abbrev Vector8 := Fin 8 → Bit

structure Plan where
  anchor : Bool
  rows : Finset (Fin 8)

def Plan.count (p : Plan) : ℕ := p.rows.card + p.anchor.toNat

/-- Net improvement relative to half-price predictions with no purchases. -/
def net (a : ℚ) (p : Plan) : ℚ :=
  (if p.anchor then
    (1 - a) * 2 ^ p.rows.card / 1024 + (if 0 ∈ p.rows then a / 4 else 0)
  else 0) - p.count / 64

section Prices

noncomputable def basis := Pi.basisFun Bit (Fin 8)

noncomputable def Plan.space (p : Plan) :=
  Submodule.span Bit (basis '' (p.rows : Set (Fin 8)))

theorem Plan.rank (p : Plan) : Module.finrank Bit p.space = p.rows.card := by
  unfold Plan.space
  rw [Set.image_eq_range]
  exact (finrank_span_eq_card
    (basis.linearIndependent.comp (fun i : p.rows => i.val) Subtype.val_injective)).trans
      (Fintype.card_coe _)

theorem Plan.first (p : Plan) : basis 0 ∈ p.space ↔ 0 ∈ p.rows := by
  constructor
  · intro h
    by_contra missing
    exact basis.linearIndependent.notMem_span_image (s := (p.rows : Set (Fin 8))) missing h
  · exact fun h => Submodule.subset_span ⟨0, h, rfl⟩

noncomputable def loss (a : ℚ) (θ : Rule Vector8) (b : Bit) (q : Vector8 → ℚ) :=
  (1 - a) * brier q θ b + a * (q (basis 0) - bit (b + θ (basis 0))) ^ 2

noncomputable def score (a : ℚ) (p : Plan) (θ : Rule Vector8) (b : Bit) :=
  loss a θ b (trained p.space θ b 0) -
    loss a θ b (trained p.space θ b p.anchor.toNat) - p.count / 64

/-- The value formula holds for every world and purchase set. The comparison
uses the same trained readout before and after the optional anchor. -/
theorem net_eq (a : ℚ) (p : Plan) (θ : Rule Vector8) (b : Bit) :
    net a p = score a p θ b := by
  unfold net score loss
  cases h : p.anchor
  · simp
  · have gain := value_of_anchor b p.space θ
    rw [p.rank, Module.finrank_pi, Fintype.card_fin] at gain
    simp only [Bool.toNat_true, ↓reduceIte, price_before, bit_sq]
    rw [price_after] at gain ⊢
    by_cases hit : 0 ∈ p.rows
    · rw [ite_eq_left hit, forecast_known (p.first.mpr hit)]
      linarith [congrArg (fun v => (1 - a) * v) gain]
    · rw [ite_eq_right hit, forecast_unresolved (mt p.first.mp hit), bit_sq]
      linarith [congrArg (fun v => (1 - a) * v) gain]

end Prices

def Optimal (a : ℚ) (cap : ℕ) (p : Plan) : Prop :=
  p.count ≤ cap ∧ ∀ q : Plan, q.count ≤ cap → net a q ≤ net a p

/-- This includes the final set chosen by any adaptive purchase policy.
The scoring forecast is fixed, and the target is drawn after the policy stops. -/
theorem Optimal.beats_policy {a : ℚ} {cap : ℕ} {p : Plan} (best : Optimal a cap p)
    (policy : Rule Vector8 → Bit → Plan) (budget : ∀ θ b, (policy θ b).count ≤ cap)
    (θ : Rule Vector8) (b : Bit) :
    score a (policy θ b) θ b ≤ score a p θ b := by
  rw [← net_eq, ← net_eq]
  exact best.2 _ (budget θ b)

def abstain : Plan := ⟨false, ∅⟩
def focus : Plan := ⟨true, {0}⟩
def seven : Plan := ⟨true, Finset.univ.erase 7⟩
def full : Plan := ⟨true, Finset.univ⟩

/-- Value of the anchor and r rows including the first, for 1 ≤ r ≤ 8. -/
def gain (a : ℚ) (r : ℕ) : ℚ :=
  (1 - a) * 2 ^ r / 1024 + a / 4 - (r + 1 : ℚ) / 64

theorem no_anchor (a : ℚ) (p : Plan) (h : p.anchor = false) :
    net a p = -(p.rows.card : ℚ) / 64 := by
  simp [net, h, Plan.count, neg_div]

theorem net_abstain (a : ℚ) : net a abstain = 0 := by
  simp [net, abstain, Plan.count]

theorem net_focus (a : ℚ) : net a focus = (127 * a - 15) / 512 := by
  norm_num [net, focus, Plan.count]
  ring

theorem net_seven (a : ℚ) : net a seven = a / 8 := by
  norm_num [net, seven, Plan.count, Finset.card_erase_of_mem]
  ring

theorem net_full (a : ℚ) : net a full = 7 / 64 := by
  norm_num [net, full, Plan.count]
  ring

/-- With no complementary information, even the anchor costs more than
its improvement. A buyer based only on immediate gain stops at once. -/
theorem first_loses {a : ℚ} (ha : 0 ≤ a) (p : Plan) (one : p.count = 1) :
    net a p < 0 := by
  unfold net
  rw [one]
  cases h : p.anchor
  · norm_num
  · have empty : p.rows = ∅ := by
      simpa [Plan.count, h] using one
    simp [empty]
    linarith

/-- A sequence with increasing increments attains its maximum at an endpoint. -/
private theorem endpoints (f : ℕ → ℚ) (convex : ∀ i, 2 * f (i + 1) ≤ f i + f (i + 2))
    {r k : ℕ} (lo : 1 ≤ r) (hi : r ≤ k) : f r ≤ max (f 1) (f k) := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    by_cases endpt : r = k + 1
    · exact endpt ▸ le_max_right _ _
    have prev := ih lo (show r ≤ k by omega)
    apply prev.trans
    refine max_le (le_max_left ..) ?_
    by_cases h : f k ≤ f 1
    · exact h.trans (le_max_left ..)
    have ne : k ≠ 1 := by rintro rfl; exact h le_rfl
    have before := ih (show 1 ≤ k - 1 by omega) (by omega)
    rw [max_eq_right (le_of_not_ge h)] at before
    have c := convex (k - 1)
    rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at c
    exact le_trans (show f k ≤ f (k + 1) by linarith) (le_max_right ..)

/-- For 1 ≤ k ≤ 8 the three terms are all attainable. Compare abstention,
the focused pair and the largest anchored bundle containing the first row. -/
theorem bound {a : ℚ} (ha : 0 ≤ a) (hb : a ≤ 1) {k : ℕ}
    (p : Plan) (affordable : p.count ≤ k + 1) :
    net a p ≤ max 0 (max (gain a 1) (gain a k)) := by
  cases h : p.anchor
  · rw [no_anchor a p h]
    apply le_trans _ (le_max_left ..)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)
  · have hi : p.rows.card ≤ k := by simpa [Plan.count, h] using affordable
    by_cases pos : 1 ≤ p.rows.card
    · have cap : net a p ≤ gain a p.rows.card := by
        simp only [net, h, ↓reduceIte, Plan.count, Bool.toNat_true, Nat.cast_add,
          Nat.cast_one, gain]
        split <;> linarith
      apply cap.trans
      refine le_trans (endpoints _ ?_ pos hi) (le_max_right ..)
      intro i
      have hn := mul_nonneg (sub_nonneg.mpr hb) (show (0 : ℚ) ≤ 2 ^ i by positivity)
      simp only [gain, pow_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      linarith
    · have one : p.count = 1 := by
        simp [Plan.count, h, show p.rows.card = 0 by omega]
      exact (first_loses ha p one).le.trans (le_max_left ..)

private theorem finalists {a : ℚ} (ha : 0 ≤ a) (hb : a ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (bundle : Plan) (cost : bundle.count ≤ k + 1) (value : net a bundle = gain a k)
    (nonneg : 0 ≤ net a bundle) (p : Plan) (hp : p.count ≤ k + 1) :
    Optimal a (k + 1) p ↔ net a focus ≤ net a p ∧ net a bundle ≤ net a p := by
  constructor
  · intro h
    exact ⟨h.2 focus (by simp [focus, Plan.count, hk]), h.2 bundle cost⟩
  · rintro ⟨short, long⟩
    refine ⟨hp, fun q hq => (bound ha hb q hq).trans ?_⟩
    rw [← value, show gain a 1 = net a focus by rw [net_focus]; norm_num [gain]; ring]
    exact max_le (nonneg.trans long) (max_le short long)

/-- With eight purchases a rank-seven bundle ties abstention at uniform
demand. At 5/21 point mass the focused pair catches up to the bundle. -/
theorem at_eight {a : ℚ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    (Optimal a 8 seven ↔ a ≤ 5/21) ∧
    (Optimal a 8 focus ↔ 5/21 ≤ a) ∧
    (Optimal a 8 abstain ↔ a = 0) := by
  have best := finalists ha hb (k := 7) (by decide) seven (by decide)
    (by rw [net_seven]; norm_num [gain]; ring) (by rw [net_seven]; positivity)
  rw [best seven (by decide), best focus (by decide), best abstain (by decide)]
  simp only [net_focus, net_seven, net_abstain, le_refl, true_and, and_true]
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩

/-- With nine purchases a full solution has positive value at every demand
mixture. The focused pair becomes competitive at 71/127 point mass. -/
theorem at_nine {a : ℚ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    (Optimal a 9 full ↔ a ≤ 71/127) ∧ (Optimal a 9 focus ↔ 71/127 ≤ a) := by
  have best := finalists ha hb (k := 8) (by decide) full (by decide)
    (by rw [net_full]; norm_num [gain]; ring) (by rw [net_full]; norm_num)
  rw [best full (by decide), best focus (by decide)]
  simp only [net_focus, net_full, le_refl, true_and, and_true]
  constructor <;> constructor <;> intro h <;> linarith

/-- Uniform demand has an exact budget threshold, including the tie at eight. -/
theorem uniform_abstain (cap : ℕ) : Optimal 0 cap abstain ↔ cap ≤ 8 := by
  constructor
  · intro best
    by_contra! tooMuch
    have loss := best.2 full (by rw [show full.count = 9 by decide]; omega)
    rw [net_full, net_abstain] at loss
    norm_num at loss
  · intro affordable
    have best := (at_eight (a := 0) le_rfl (by norm_num)).2.2.mpr rfl
    exact ⟨by simp [abstain, Plan.count], fun q hq => best.2 q (hq.trans affordable)⟩

end Rati.Bridge.Acquisition
