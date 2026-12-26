/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRefinedValue
import Rati.Condensation.ParityDoubleSolution

/-!
# Prediction and the first strict improvement for refined parity reports
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority
variable {E X S : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool} {s : E → S}

namespace Experiment
variable (e : Experiment n μ x b)
include e

omit e in
private theorem copy {U D : Type} [Fintype U] [Fintype D]
    {α : Law U} {ρ : Law D} {proj : D → Masks.World U U} {q : D → E}
    (h : Model n μ x b α ρ proj q) {r : Bool → ℝ}
    (t : ρ.Predicts (fun i => Masks.parity i ∘ proj) (s ∘ q) r) :
    μ.Predicts (fun i => Words.read i ∘ b) s r := by
  have same (i) : Masks.parity i ∘ proj = (Words.read i ∘ b) ∘ q := by
    funext w
    exact congrArg (Words.read i) (h.agree w)
  simpa only [Predicts,same,h.lift.error] using t

theorem gate_prediction (g : ∃ j, ∀ w v, s w = s v ↔ gate j (b w) = gate j (b v)) :
    μ.Predicts (fun i => Words.read i ∘ b) s (fun _ => n.p / 2) := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := e.model
  exact copy h ((h.gate_iff.mp g).predict h.push)

theorem flag_prediction (hi : star.p ≤ n.p) (f : Flags n μ x b s) :
    let P := μ.Predicts (fun i => Words.read i ∘ b) s
    P (Risk.pinned n) ∨ P (fun i => Risk.pinned n (!i)) := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := e.model
  exact (Risk.from_flags h.push hi (h.flags_iff.mp f)).imp (copy h) (copy h)

theorem flag_error (hi : star.p ≤ n.p) (f : Flags n μ x b s) (i : Bool) (d : S → Bool) :
    0.391 < μ.error (Words.read i ∘ b) s d := by
  rcases e.flag_prediction hi f with ⟨_,r⟩|⟨_,r⟩
  · exact (Risk.above_floor hi i).trans_le ((r i).2 d)
  exact (Risk.above_floor hi (!i)).trans_le ((r i).2 d)

variable {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
  (dec : Decodes x a) (opt : worst μ x a = optimum n)
include dec opt

/-- A single decision rule minimizes both bit errors. All values
refer to the actual message, without access to private records. -/
theorem prediction :
    let P := μ.Predicts (fun i => Words.read i ∘ b) (a Finset.univ)
    (n.p ≤ star.p ∧ P (fun _ => n.p / 2)) ∨
      (star.p ≤ n.p ∧ (P (Risk.pinned n) ∨ P (fun i => Risk.pinned n (!i)))) := by
  rcases ((e.optimal_iff dec).mp opt).1 with ⟨lo,g⟩|⟨hi,f⟩
  · exact Or.inl ⟨lo,e.gate_prediction g⟩
  exact Or.inr ⟨hi,e.flag_prediction hi f⟩

theorem error_jump (hi : star.p < n.p) (i : Bool) (d : Y Finset.univ → Bool) :
    0.391 < μ.error (Words.read i ∘ b) (a Finset.univ) d := by
  rcases ((e.optimal_iff dec).mp opt).1 with ⟨lo,_⟩|⟨high,f⟩
  · exact False.elim (hi.not_ge lo)
  exact e.flag_error high f i d

theorem floor (i : Bool) (d : Y Finset.univ → Bool) :
    Distortion.onePairFloor n ≤ μ.error (Words.read i ∘ b) (a Finset.univ) d := by
  obtain ⟨_,_,_,_,_,ρ,proj,q,h⟩ := e.model
  let z := fun i => Masks.obs i ∘ proj
  let t := a Finset.univ ∘ q
  have m : worst ρ z (raw z t) = optimum n := by
    rw [raw_worst,h.cost e]
    exact e.optimal_iff_shared.mpr ((e.optimal_iff dec).mp opt).1
  have l := Distortion.optimal_floor n h.push (raw_decodes z t) m i
    (Sum.elim d (fun _ => false))
  rw [← h.lift.error]
  refine l.trans_eq ?_
  have bit : Masks.parity i ∘ proj = (Words.read i ∘ b) ∘ q :=
    funext fun w => congrArg (Words.read i) (h.agree w)
  simp only [bit,error,raw,↓reduceIte,Sum.elim_inl,t]
  apply ProbDist.expect_congr
  intro w
  split <;> simp_all only

end Experiment

/-- One fixed pair of matching binary masks and a five-label encoder
beat the cost of every refined one-pair code, and the prediction of
every one-pair code attaining the global minimum. -/
theorem two_pairs (n : Noise) :
    ∃ (w : Law Bool) (B : Type) (_ : Fintype B) (s : Double.Masked → B)
      (d : Bool → B → Fin 2 → Bool),
      Fintype.card B ≤ 5 ∧ Decodes Double.view (raw Double.view s) ∧
      ∀ {E X : Type} [Fintype E] {μ : Law E} {x : Bool → E → X}
        {b : E → Bool × Bool} {Y : Finset Bool → Type} {a : (A : Finset Bool) → E → Y A},
        Experiment n μ x b → Decodes x a →
        worst (Double.experiment n w) Double.view (raw Double.view s) < 2 * worst μ x a ∧
        (worst μ x a = optimum n → ∀ i j (g : Y Finset.univ → Bool),
          (Double.experiment n w).mistakes (Double.bits i) s (d i) <
            2 * μ.error (Words.read j ∘ b) (a Finset.univ) g) := by
  obtain ⟨w,B,_,s,d,card,cost,errors⟩ := Double.improves n
  refine ⟨w,B,inferInstance,s,d,card,raw_decodes _ _,?_⟩
  intro E X inst μ x b Y a e dec
  rw [raw_worst]
  exact ⟨cost.trans_le (mul_le_mul_of_nonneg_left (e.lower dec) zero_le_two),
    fun opt i j g => (errors i).trans_le
      (mul_le_mul_of_nonneg_left (e.floor dec opt j g) zero_le_two)⟩

end Rati.Condensation.NoisyParity.Refined
