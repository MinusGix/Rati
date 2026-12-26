/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDisclosure

/-!
# Two independent marks with priority

A marked positive left parity wins. Failing that, a marked positive right
parity wins. The three possible messages are left, right and neither.
The two readers need only their own masks to recognize eligibility.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real TwoReader

variable {U V : Type}

/-- The right mark is announced only in the absence of a left announcement. -/
def reply (u : U → Bool) (v : V → Bool) (w : World U V) : Bool :=
  !flag u w && w.2.1 && v w.2.2

/-- The two flags are disjoint, so at most three labels are used. -/
def priority (u : U → Bool) (v : V → Bool) (w : World U V) : Bool × Bool :=
  (flag u w, reply u v w)

namespace Priority

def left (p q r : ℝ) :=
  (binEntropy (p * r) + (1 - q) * binEntropy ((1 - p) * r)) / 2

def second (p q r : ℝ) := (1 - (1 - p) * q) * r / 2

def entropy (p q r : ℝ) :=
  negMulLog (q / 2) + negMulLog (second p q r) + negMulLog (1 - q / 2 - second p q r)

def joint (p q r : ℝ) :=
  log 2 - binEntropy p + left p q r + side p q - entropy p q r

def cost (p q r : ℝ) := max (max (left p q r) (side p q)) (joint p q r)

variable [Fintype U] [Fintype V] (n : Noise) (μ : Law U) (ν : Law V)
  (u : U → Bool) (v : V → Bool)

/-- Conditional probability of the second message given the left report. -/
private def chance (p r : ℝ) (keep : U → Bool) (x : Bool × U) :=
  if x.1 then (if keep x.2 then 0 else (1 - p) * r) else p * r

private theorem reply_joint (x : Bool × U) :
    (law n μ ν).mass (fun w => (reply u v w, w.1)) (true, x) =
      (law n μ ν).mass Prod.fst x * chance n.p (ν.mass v true) u x := by
  rw [left_mass, Law.mass, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]
    rcases x with ⟨b, i⟩
    cases b <;> cases hu : u i <;>
      simp only [reply, flag, hu, Bool.not_true, Bool.not_false, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_and, Bool.false_eq_true, Prod.mk.injEq, and_true, law_apply,
        cell, ↓reduceIte, Finset.sum_const_zero, add_zero, chance, Law.mass, Finset.mul_sum,
        mul_ite, mul_zero] <;>
      apply Finset.sum_congr rfl <;> intro j _ <;> cases v j <;> simp <;> ring
  · exact fun y _ ne => by simp [ne]
  · simp

private theorem average (r : ℝ) (g : ℝ → ℝ) (zero : g 0 = 0) :
    (∑ x, (law n μ ν).mass Prod.fst x * g (chance n.p r u x)) =
      (g (n.p * r) + (1 - μ.mass u true) * g ((1 - n.p) * r)) / 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [left_mass, chance, Bool.false_eq_true, ↓reduceIte]
  have off : (∑ i, μ.p i / 2 * g (n.p * r)) = g (n.p * r) / 2 := by
    rw [← Finset.sum_mul, ← Finset.sum_div, μ.p.sum_eq_one]
    ring
  have on : (∑ i, μ.p i / 2 * g (if u i then 0 else (1 - n.p) * r)) =
      (1 - μ.mass u true) * g ((1 - n.p) * r) / 2 := by
    rw [← μ.p.sum_eq_one, Law.mass, ← Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    cases u i <;> simp [zero]
    ring
  rw [off, on]
  ring

theorem reply_mass :
    (law n μ ν).mass (reply u v) true =
      second n.p (μ.mass u true) (ν.mass v true) := by
  let ρ := law n μ ν
  have total : ρ.mass (reply u v) true =
      ∑ x, ρ.mass (fun w => (reply u v w, w.1)) (true, x) := by
    unfold Law.mass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_eq_single w.1]
    · simp
    · exact fun x _ ne => by simp [Ne.symm ne]
    · simp
  rw [total]
  dsimp only [ρ]
  simp_rw [reply_joint]
  rw [average n μ ν u (ν.mass v true) (fun x => x) rfl, second]
  ring

theorem given_left :
    (law n μ ν).given (priority u v) (obs false) =
      left n.p (μ.mass u true) (ν.mass v true) := by
  let ρ := law n μ ν
  have eq : ρ.given (priority u v) (obs false) = ρ.given (reply u v) Prod.fst := by
    unfold Law.given
    refine congrArg₂ (· - ·) (ρ.H_congr ?_) (ρ.H_congr (by simp [obs]))
    intro w z
    simp only [priority, obs, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by rw [flag, flag, h.2], h.1⟩, h.2⟩⟩
  rw [eq, ρ.given_binary _ _ _ (reply_joint n μ ν u v),
    average n μ ν u _ binEntropy binEntropy_zero, left]

theorem given_right :
    (law n μ ν).given (priority u v) (obs true) = side n.p (μ.mass u true) := by
  rw [← flag_right n μ ν u, Law.given, Law.given]
  apply congrArg (· - (law n μ ν).H (obs true))
  apply Law.H_congr
  intro w z
  simp only [priority, obs, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [reply, reply, h.1, h.2]⟩, h.2⟩⟩

theorem H_eq :
    (law n μ ν).H (priority u v) = entropy n.p (μ.mass u true) (ν.mass v true) := by
  let ρ := law n μ ν
  let s := priority u v
  have both : ρ.mass s (true, true) = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    simp only [s, priority, reply]
    cases flag u w <;> simp
  have first : ρ.mass s (true, false) = ρ.mass (flag u) true := by
    apply Finset.sum_congr rfl
    intro w _
    simp only [s, priority, reply]
    cases flag u w <;> simp
  have last : ρ.mass s (false, true) = ρ.mass (reply u v) true := by
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : flag u w = true <;> simp [s, priority, reply, hw]
  have total : (∑ a, ρ.mass s a) = 1 := by
    simpa [ρ.p.sum_eq_one] using ρ.group_on s Finset.univ (fun _ => Finset.mem_univ _) (fun _ => 1)
  rw [Fintype.sum_prod_type] at total
  simp only [Fintype.sum_bool, both, first, last] at total
  have rest : ρ.mass s (false, false) = 1 - ρ.mass (flag u) true - ρ.mass (reply u v) true :=
    by linarith
  change ρ.H s = _
  rw [Law.H_sum, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, both, first, last, rest, negMulLog_zero, zero_add]
  simp only [ρ, flag_mass, reply_mass, entropy, add_assoc]

theorem worst_eq :
    worst (law n μ ν) obs (raw obs (priority u v)) =
      cost n.p (μ.mass u true) (ν.mass v true) := by
  rw [raw_worst, objective, info_eq, given_left, given_right, H_eq, cost, joint]

end Priority

end Rati.Condensation.NoisyParity.Masks
