/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityMasks
import Rati.Condensation.ParityConverse
import Rati.Condensation.ProductEntropy

/-!
# Forgetting the private masks

Keep the joint law of the two parities and the shared label, then add
fresh fair binary masks. The original converse applies to this extension.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real TwoReader

variable {E S U V : Type}

def parity (i : Bool) (w : World U V) : Bool := if i then w.2.1 else w.1.1

def bits (w : World U V) := (w.1.1, w.2.1)

theorem reads (i : Bool) : Function.FactorsThrough (parity (U := U) (V := V) i) (obs i) := by
  intro u v he
  cases i
  · exact congrArg Prod.fst (Sum.inl.inj he)
  · exact congrArg Prod.fst (Sum.inr.inj he)

variable [Fintype E] [Fintype U] [Fintype V] {ρ : Law E} {n : Noise}
  {μ : Law U} {ν : Law V} {proj : E → World U V}

theorem info_pair {X : Type} (ρ : Law E) (x : Bool → E → X) :
    info ρ x = ρ.H (x false) + ρ.H (x true) - ρ.H (fun w => (x false w, x true w)) := by
  unfold info
  congr 1
  apply ρ.H_congr
  intro u v
  simp [block_eq, Bool.forall_bool]

theorem info_reports (push : ρ.Push (law n μ ν) proj) :
    info ρ (fun i => obs i ∘ proj) = log 2 - binEntropy n.p := by
  rw [← info_eq n μ ν, info, info, push.H, push.H, push.joint]

theorem bits_mass (push : ρ.Push (law n μ ν) proj) (b c : Bool) :
    ρ.mass (bits ∘ proj) (b, c) = cell n b c := by
  rw [push.mass]
  have h := expect_bits n μ ν (fun i j => if (i, j) = (b, c) then 1 else 0)
  cases b <;> cases c <;>
    simpa [Law.mass, bits, Rati.Learning.ProbDist.expect, mul_ite] using h

theorem parity_mass (push : ρ.Push (law n μ ν) proj) (i v : Bool) :
    ρ.mass (parity i ∘ proj) v = 1 / 2 := by
  rw [push.mass]
  let f := fun b c : Bool => if (if i then c else b) = v then (1 : ℝ) else 0
  have rate : (∑ b, ∑ c, cell n b c * f b c) = 1 / 2 := by
    cases i <;> cases v <;> norm_num [f, cell, Fintype.sum_bool] <;> ring
  rw [← rate, ← expect_bits n μ ν f]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : parity i w = v <;> simp [f, parity] at h ⊢ <;> simp [h]

theorem info_bits (push : ρ.Push (law n μ ν) proj) :
    info ρ (fun i => parity i ∘ proj) = log 2 - binEntropy n.p := by
  let b := parity false ∘ proj
  let c := parity true ∘ proj
  have joint (u v : Bool) : ρ.mass (fun e => (b e, c e)) (u, v) = cell n u v :=
    bits_mass push u v
  have bm : ρ.mass b true = 1 / 2 := parity_mass push false true
  have cm : ∀ v, ρ.mass c v = 1 / 2 := parity_mass push true
  have cond : ρ.given b c = binEntropy n.p := by
    rw [ρ.given_binary b c (fun v => if v then 1 - n.p else n.p)
      (fun v => by rw [joint, cm]; cases v <;> norm_num [cell] <;> ring)]
    simp only [Fintype.sum_bool, cm, ↓reduceIte, Bool.false_eq_true, binEntropy_one_sub]
    ring
  have ent : ρ.H b = log 2 := by rw [ρ.H_binary, bm, one_div, binEntropy_two_inv]
  rw [info_pair]
  unfold Law.given at cond
  change ρ.H b + ρ.H c - ρ.H (fun w => (b w, c w)) = _
  linarith only [ent, cond]

/-- Attach two fair coins, independently of the entire original extension. -/
private def fresh (ρ : Law E) : Law (E × Report) := ρ.prod (uniform Report)

private theorem fresh_apply (w : E × Report) : (fresh ρ).p w = ρ.p w.1 / 4 := by
  simp [fresh, Law.prod_apply, uniform, Report, div_eq_mul_inv]

private def encode (proj : E → World U V) (w : E × Report) : NoisyParity.World :=
  ((w.2.1, xor w.2.1 (proj w.1).1.1), (w.2.2, xor w.2.2 (proj w.1).2.1))

omit [Fintype E] [Fintype U] [Fintype V] in
private theorem encode_eq (w : E × Report) (y : NoisyParity.World) :
    encode proj w = y ↔
      bits (proj w.1) = (left y, right y) ∧ w.2 = (y.1.1, y.2.1) := by
  simp only [encode, bits, left, right, bit, Prod.ext_iff]
  cases w.2.1 <;> cases w.2.2 <;> cases y.1.1 <;> cases y.2.1 <;> simp

private theorem fresh_push (push : ρ.Push (law n μ ν) proj) :
    (fresh ρ).Push n.law (encode proj) := by
  intro y
  have mass : (fresh ρ).mass (encode proj) y =
      ρ.mass (bits ∘ proj) (left y, right y) / 4 := by
    rw [Law.mass, Fintype.sum_prod_type, Law.mass, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_eq_single (y.1.1, y.2.1)]
    · by_cases h : bits (proj e) = (left y, right y) <;> simp [encode_eq, h, fresh_apply]
    · exact fun z _ ne => by simp [encode_eq, ne]
    · simp
  rw [mass, bits_mass push]
  change cell n (left y) (right y) / 4 = n.weight y
  unfold cell Noise.weight
  split <;> ring

omit [Fintype E] [Fintype U] [Fintype V] in
private theorem decode (i : Bool) (w : E × Report) :
    bit (NoisyParity.obs i (encode proj w)) = parity i (proj w.1) := by
  cases i <;> simp [NoisyParity.obs, encode, bit, parity]

/-- The original objective bound applies after hiding each reader's mask.
At equality the shared label must be determined by the two parities. -/
theorem parity_bound (push : ρ.Push (law n μ ν) proj) (s : E → S) :
    n.target ≤ objective ρ (fun i => parity i ∘ proj) s ∧
    (objective ρ (fun i => parity i ∘ proj) s ≤ n.target →
      Function.FactorsThrough s (bits ∘ proj)) := by
  have h := fresh_push push
  let x := fun i => NoisyParity.obs i ∘ encode proj
  let t := s ∘ (Prod.fst : E × Report → E)
  have lift : (fresh ρ).Push ρ Prod.fst := ρ.prod_fst (uniform Report)
  have side (i : Bool) : (fresh ρ).given t (x i) ≤ ρ.given s (parity i ∘ proj) := by
    let b := parity i ∘ proj
    have read : Function.FactorsThrough (b ∘ Prod.fst : E × Report → Bool) (x i) := by
      intro u v e
      exact (decode i u).symm.trans ((congrArg bit e).trans (decode i v))
    refine ((fresh ρ).given_le t read).trans_eq ?_
    unfold Law.given
    exact congrArg₂ (· - ·) (lift.H (fun w => (s w, b w))) (lift.H b)
  have equal : info (fresh ρ) x = info ρ (fun i => parity i ∘ proj) := by
    rw [info_bits push, ← n.binary_eq, ← n.info_eq, info, info]
    unfold x
    rw [h.H, h.H, h.joint]
  have le : objective (fresh ρ) x t ≤ objective ρ (fun i => parity i ∘ proj) s := by
    unfold objective
    rw [equal, show (fresh ρ).H t = ρ.H s from lift.H s]
    exact max_le_max (max_le_max (side false) (side true))
      (by linarith only [side false, side true])
  have bound := objective_lower h t
  refine ⟨bound.trans le, fun opt u v eq => ?_⟩
  have shared := (optimal_shared_iff h t).mp (le_antisymm (le.trans opt) bound)
  let m : Report := (false, false)
  rcases shared with ⟨fixed, _⟩ | ⟨⟨b, same⟩, _⟩
  · exact fixed (u, m) (v, m)
  · apply (same (u, m) (v, m)).mpr
    have mask : encode proj (u, m) = encode proj (v, m) := by
      obtain ⟨l, r⟩ := Prod.mk.inj (show bits (proj u) = bits (proj v) from eq)
      simp [encode, l, r]
    rw [mask]

end Rati.Condensation.NoisyParity.Masks
