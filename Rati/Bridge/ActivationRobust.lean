/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.ActivationAlternatives

/-!
# Certifying a robust lottery over activation policies

Choose one disjoint pair of trigger sets at random before learning which
workload applies. A workload can change all gains, fees and the reference.
Use a common block incidence table, padding irrelevant blocks with zero
fees as needed. Each table already carries the desired normalization.

One certificate gives a policy lottery that earns at least the stated
floor on each workload and a workload lottery that bounds every policy.
The latter needs just one pair of setup allocations for the averaged table.
No enumeration of all deterministic policies is needed.
-/

namespace Rati.Bridge.ActivationRobust

open Finset ActivationAlternatives

variable {K : Type} [Fintype K]

def Probability (p : K → ℚ) : Prop := (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1

instance (p : K → ℚ) : Decidable (Probability p) := by
  unfold Probability
  infer_instance

def average (p f : K → ℚ) := ∑ k, p k * f k

def mean {J : Type} (p : K → ℚ) (f : K → J → ℚ) (j : J) :=
  average p (fun k => f k j)

private theorem constant {p : K → ℚ} (hp : Probability p) (z : ℚ) :
    average p (fun _ => z) = z := by
  rw [average, ← sum_mul, hp.2, one_mul]

private theorem average_le {p : K → ℚ} (hp : Probability p) {f : K → ℚ} {z : ℚ}
    (h : ∀ k, f k ≤ z) : average p f ≤ z :=
  (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hp.1 k)).trans_eq (constant hp z)

private theorem le_average {p : K → ℚ} (hp : Probability p) {f : K → ℚ} {z : ℚ}
    (h : ∀ k, z ≤ f k) : z ≤ average p f :=
  (constant hp z).symm.trans_le (sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (h k) (hp.1 k))

private theorem tight {p f g : K → ℚ} (hp : Probability p)
    (h : ∀ k, 0 < p k → f k ≤ g k) (rev : average p g ≤ average p f)
    (k : K) (hk : 0 < p k) : f k = g k := by
  have point : ∀ i ∈ univ, p i * f i ≤ p i * g i := by
    intro i _
    rcases (hp.1 i).eq_or_lt with eq | pos
    · simp [← eq]
    · exact mul_le_mul_of_nonneg_left (h i pos) pos.le
  have eq := le_antisymm (sum_le_sum point) rev
  exact mul_left_cancel₀ hk.ne' ((sum_eq_sum_iff_of_le point).mp eq k (mem_univ _))

private theorem witness {p f : K → ℚ} {z : ℚ} (hp : Probability p)
    (h : average p f ≤ z) : ∃ k, 0 < p k ∧ f k ≤ z := by
  by_contra! all
  have same := tight (f := fun _ => z) (g := f) hp (fun k hk => (all k hk).le)
    (h.trans_eq (constant hp z).symm)
  have zero (k : K) : p k = 0 :=
    le_antisymm (le_of_not_gt fun pos => (all k pos).ne (same k pos)) (hp.1 k)
  have total := hp.2
  simp [zero] at total

variable {B S I A : Type} [Fintype B] [DecidableEq S] [Fintype I] [Fintype A]
    (seen : B → Finset S) (pE pB : I → S → ℚ) (cE cB : I → B → ℚ) (r : I → ℚ)

/-- Signed improvement over the workload's reference for one deterministic policy. -/
def payoff (e t : Finset S) (i : I) :=
  value seen (pE i) (pB i) (cE i) (cB i) e t - r i

variable (E T : A → Finset S) (π : A → ℚ) (z : ℚ) (w : I → ℚ)

/-- The random choice is over whole policies. Each policy pays its own
setup on the original blocks before the returns are averaged. -/
def lottery (i : I) := average π fun a => payoff seen pE pB cE cB r (E a) (T a) i

def Strategy : Prop := Probability π ∧ ∀ a, Disjoint (E a) (T a)

instance : Decidable (Strategy E T π) := by
  unfold Strategy
  infer_instance

private theorem mean_net (p : I → S → ℚ) (c : I → B → ℚ) (e : Finset S) :
    average w (fun i => Activation.net seen (p i) (c i) e) =
      Activation.net seen (mean w p) (mean w c) e := by
  simp only [mean, average, Activation.net, mul_sub, mul_sum, sum_sub_distrib]
  exact congrArg₂ (· - ·) sum_comm sum_comm

/-- Mixing the workloads commutes with pricing a fixed pair because
incidence stays fixed. No independence between fees and gains is required. -/
theorem mean_payoff (e t : Finset S) :
    average w (payoff seen pE pB cE cB r e t) =
      value seen (mean w pE) (mean w pB) (mean w cE) (mean w cB) e t - average w r := by
  rw [value, ← mean_net, ← mean_net]
  simp only [payoff, average, value, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib]

theorem interchange :
    average w (lottery seen pE pB cE cB r E T π) =
      average π (fun a => average w (payoff seen pE pB cE cB r (E a) (T a))) := by
  simp only [lottery, average, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [Fintype S] (xE xB : B → S → ℚ)

/-- Subtract the mean reference once, outside the signal sum. -/
def bound := dual (mean w pE) (mean w pB) xE xB - average w r

def check : Bool :=
  decide (Strategy E T π ∧ (∀ i, z ≤ lottery seen pE pB cE cB r E T π i) ∧ Probability w ∧
    Activation.Feasible seen (mean w cE) xE ∧ Activation.Feasible seen (mean w cB) xB ∧
    bound pE pB r w xE xB ≤ z)

private theorem policy_le
    (he : Activation.Feasible seen (mean w cE) xE)
    (hb : Activation.Feasible seen (mean w cB) xB) (e t : Finset S) (h : Disjoint e t) :
    average w (payoff seen pE pB cE cB r e t) ≤ bound pE pB r w xE xB := by
  rw [mean_payoff, bound]
  exact sub_le_sub_right (weak_duality seen _ _ _ _ he hb h) _

/-- Soundness against competitors with any finite number of policies,
including policies absent from the proposed support. A witnessing workload
can always be taken from the support of the adversary's lottery. -/
theorem check_sound (ok : check seen pE pB cE cB r E T π z w xE xB = true) :
    Strategy E T π ∧ (∀ i, z ≤ lottery seen pE pB cE cB r E T π i) ∧
    ∀ {D : Type} [Fintype D] (F U : D → Finset S) (ρ : D → ℚ), Strategy F U ρ →
      ∃ i, 0 < w i ∧ lottery seen pE pB cE cB r F U ρ i ≤ z := by
  obtain ⟨valid, floor, hw, he, hb, le⟩ := of_decide_eq_true ok
  refine ⟨valid, floor, ?_⟩
  intro D _ F U ρ rival
  apply witness hw
  rw [interchange]
  exact (average_le rival.1 fun a =>
    policy_le seen pE pB cE cB r w xE xB he hb _ _ (rival.2 a)).trans le

/-- Both bounds are exact. Every positive-mass workload attains the floor
and every positive-mass policy is a best reply to the workload lottery. -/
theorem check_tight (ok : check seen pE pB cE cB r E T π z w xE xB = true) :
    bound pE pB r w xE xB = z ∧
    (∀ i, 0 < w i → lottery seen pE pB cE cB r E T π i = z) ∧
    ∀ a, 0 < π a → average w (payoff seen pE pB cE cB r (E a) (T a)) = z := by
  obtain ⟨valid, floor, hw, he, hb, le⟩ := of_decide_eq_true ok
  have low := le_average hw floor
  have point := fun a => policy_le seen pE pB cE cB r w xE xB he hb _ _ (valid.2 a)
  have high := average_le valid.1 point
  rw [← interchange] at high
  refine ⟨le_antisymm le (low.trans high), ?_, ?_⟩
  · intro i hi
    exact (tight (f := fun _ => z) hw (fun k _ => floor k)
      ((high.trans le).trans_eq (constant hw z).symm) i hi).symm
  · intro a ha
    rw [interchange] at low
    exact tight (g := fun _ => z) valid.1 (fun k _ => (point k).trans le)
      ((constant valid.1 z).trans_le low) a ha

end Rati.Bridge.ActivationRobust
