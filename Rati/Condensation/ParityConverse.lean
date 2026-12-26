/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCut

/-!
# Unrestricted optimum for two masked parity reports

No bound on the shared alphabet, no symmetry, and no agreement-preservation
assumption. The support of the extension is finite and the projection must
have the prescribed noisy-parity law.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity
open Real TwoReader

variable {E S : Type} [Fintype E] {μ : Law E} {n : Noise} {proj : E → World} {s : E → S}

/-- Up to renaming realized labels, the only candidates are a constant,
AND (tie false) and OR (tie true). Both branches are allowed at the switch. -/
def Noise.OptimalShared (n : Noise) (proj : E → World) (s : E → S) : Prop :=
  ((∀ u v, s u = s v) ∧ log 2 - binEntropy n.p ≤ binEntropy n.p / 2) ∨
  ((∃ b, ∀ u v, s u = s v ↔ tie (proj u) b = tie (proj v) b) ∧
    binEntropy n.p / 2 ≤ log 2 - binEntropy n.p)

private theorem info_push (push : μ.Push n.law proj) :
    info μ (fun i => obs i ∘ proj) = log 2 - binEntropy n.p := by
  have eq : info μ (fun i => obs i ∘ proj) = info n.law obs := by
    unfold info
    rw [push.H, push.H, push.joint]
  rw [eq, n.info_eq, n.binary_eq]

private theorem fixed_cost (push : μ.Push n.law proj) (fixed : ∀ u v, s u = s v) :
    objective μ (fun i => obs i ∘ proj) s = log 2 - binEntropy n.p := by
  have zero : μ.H s = 0 := by
    rw [← μ.H_const ()]
    exact μ.H_congr fun u v => ⟨fun _ => rfl, fun _ => fixed u v⟩
  have side (i : Bool) : μ.given s (obs i ∘ proj) = 0 :=
    (μ.given_zero_iff _ _).mpr fun u v _ => fixed u v
  rw [objective, side, side, zero, info_push push, max_self, add_zero, add_zero, sub_zero]
  exact max_eq_right (sub_nonneg.mpr binEntropy_le_log_two)

private theorem endpoint_cost (push : μ.Push n.law proj) (b : Bool)
    (same : ∀ u v, s u = s v ↔ tie (proj u) b = tie (proj v) b) :
    objective μ (fun i => obs i ∘ proj) s = binEntropy n.p / 2 ∧
    ∀ i, μ.given s (obs i ∘ proj) = binEntropy n.p / 2 := by
  let q : ℝ := if b then 1 else 0
  let t := fun e => tie (proj e) b
  have law : TieLaw n q μ proj t := by
    refine ⟨push, fun f => ?_⟩
    rw [← show μ.p.expect (fun e => chance q (proj e) * f (proj e)) =
      n.law.p.expect (fun w => chance q w * f w) from push.expect (fun w => chance q w * f w)]
    apply Rati.Learning.ProbDist.expect_congr
    intro e
    unfold t tie chance q
    split <;> cases b <;> simp [ite_mul]
  have side (i : Bool) : μ.given s (obs i ∘ proj) = μ.given t (obs i ∘ proj) := by
    unfold Law.given
    congr 1
    apply μ.H_congr
    simp only [Prod.mk.injEq, same, t, implies_true]
  have total : μ.H s = μ.H t := μ.H_congr same
  have cost := law.cost
  rw [raw_worst] at cost
  constructor
  · have eq : objective μ (fun i => obs i ∘ proj) s =
        objective μ (fun i => obs i ∘ proj) t := by
      rw [objective, side, side, total, objective]
    rw [eq, cost, ← n.and_cost]
    cases b
    · rfl
    · change tieCost n.p 1 = tieCost n.p 0
      simp only [tieCost, sideCost, mul_one, sub_self, mul_zero, binEntropy_zero,
        sub_zero, add_zero, zero_add]
      rw [show (1 - n.p) / 2 + n.p = 1 - (1 - n.p) / 2 by ring, binEntropy_one_sub]
  · intro i
    rw [side, law.conditional]
    cases b <;> simp [q, sideCost]

private theorem classify (push : μ.Push n.law proj)
    (le : objective μ (fun i => obs i ∘ proj) s ≤ n.target) :
    objective μ (fun i => obs i ∘ proj) s = n.target ∧ n.OptimalShared proj s := by
  have costs := le
  rw [objective, info_push push, max_le_iff, max_le_iff] at costs
  rcases Converse.shape push s costs.1.1 costs.1.2 costs.2 with fixed | ⟨b, h⟩
  · rw [fixed_cost push fixed, Noise.target] at le ⊢
    exact ⟨le_antisymm le (min_le_right _ _), Or.inl ⟨fixed, le.trans (min_le_left _ _)⟩⟩
  · rw [(endpoint_cost push b h).1, Noise.target] at le ⊢
    exact ⟨le_antisymm le (min_le_left _ _), Or.inr ⟨⟨b, h⟩, le.trans (min_le_right _ _)⟩⟩

/-- Characterization on every finite extension. The objective is the
worst excess with raw private reports, hence the best at fixed s. -/
theorem optimal_shared_iff (push : μ.Push n.law proj) (s : E → S) :
    objective μ (fun i => obs i ∘ proj) s = n.target ↔ n.OptimalShared proj s := by
  constructor
  · exact fun eq => (classify push eq.le).2
  · rintro (⟨fixed, le⟩ | ⟨⟨b, h⟩, le⟩)
    · exact (fixed_cost push fixed).trans (min_eq_right le).symm
    · exact (endpoint_cost push b h).1.trans (min_eq_left le).symm

theorem objective_lower (push : μ.Push n.law proj) (s : E → S) :
    n.target ≤ objective μ (fun i => obs i ∘ proj) s :=
  le_of_not_gt fun low => low.ne (classify push low.le).1

variable {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}

/-- The unrestricted converse, with arbitrary private records. -/
theorem unrestricted_lower (push : μ.Push n.law proj)
    (dec : Decodes (fun i => obs i ∘ proj) a) :
    n.target ≤ worst μ (fun i => obs i ∘ proj) a :=
  (objective_lower push _).trans (lower μ dec)

/-- Every optimizer has one of the stated shared partitions, even before
replacing the private records by raw reports. -/
theorem optimal_shared (push : μ.Push n.law proj)
    (dec : Decodes (fun i => obs i ∘ proj) a)
    (opt : worst μ (fun i => obs i ∘ proj) a = n.target) :
    n.OptimalShared proj (a Finset.univ) :=
  (classify push ((lower μ dec).trans_eq opt)).2

/-- A private record pays no extra entropy exactly when the observation
and shared record together determine it. -/
private theorem private_cost {x : Bool → E → Report} (μ : Law E)
    (dec : Decodes x a) (i : Bool) :
    μ.given (a Finset.univ) (x i) ≤ μ.score a {i} - μ.H (x i) ∧
    (μ.given (a Finset.univ) (x i) = μ.score a {i} - μ.H (x i) ↔
      Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w, x i w))) := by
  have h : Function.FactorsThrough (fun w => (a Finset.univ w, x i w)) (block a (cone {i})) :=
    fun _ _ he => Prod.ext ((block_eq a).mp he _ (mem_cone.mpr (Finset.subset_univ _))) (dec i he)
  rw [Law.given, single, Law.joint, sub_le_sub_iff_right, sub_left_inj]
  refine ⟨μ.H_mono h, (μ.H_eq_iff h).trans ?_⟩
  constructor
  · exact fun k _ _ he => (block_eq a).mp (k he) {i} (mem_cone.mpr (Finset.Subset.refl _))
  · intro k u v he
    apply (block_eq a).mpr
    rw [pair]
    intro B hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact k he
    · exact (Prod.mk.inj he).1

/-- Full equality case. Private coordinates can be recoded, but neither
can carry randomness beyond its own report and the shared label. -/
theorem optimal_iff (push : μ.Push n.law proj) (dec : Decodes (fun i => obs i ∘ proj) a) :
    worst μ (fun i => obs i ∘ proj) a = n.target ↔
      n.OptimalShared proj (a Finset.univ) ∧
      ∀ i, Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w, obs i (proj w))) := by
  have acc := accounting μ a
  constructor
  · intro eq
    have shared := optimal_shared push dec eq
    refine ⟨shared, fun i => (private_cost μ dec i).2.mp ?_⟩
    have costs := eq.le
    rw [worst, max_le_iff, max_le_iff] at costs
    refine le_antisymm (private_cost μ dec i).1 ?_
    rcases shared with ⟨fixed, _⟩ | ⟨⟨b, same⟩, _⟩
    · have info := info_push push
      unfold TwoReader.info at info
      have zero : μ.H (a Finset.univ) = 0 := by
        rw [← μ.H_const ()]
        exact μ.H_congr fun u v => ⟨fun _ => rfl, fun _ => fixed u v⟩
      have side (j : Bool) := (private_cost μ dec j).1
      have z (j : Bool) : μ.given (a Finset.univ) (obs j ∘ proj) = 0 :=
        (μ.given_zero_iff _ _).mpr fun u v _ => fixed u v
      have top : n.target ≤ log 2 - binEntropy n.p := min_le_right _ _
      cases i <;>
        linarith only [costs.2, acc, zero, info, side false, side true, z false, z true, top]
    · rw [(endpoint_cost push b same).2]
      have top : n.target ≤ binEntropy n.p / 2 := min_le_left _ _
      cases i
      · exact costs.1.1.trans top
      · exact costs.1.2.trans top
  · rintro ⟨shared, priv⟩
    have side (i : Bool) := (private_cost μ dec i).2.mpr (priv i)
    rw [← (optimal_shared_iff push _).mpr shared, worst, objective, side, side, info]
    congr 1
    linarith only [acc]

/-- Splitting copies of one base world in any contributing slot loses strictly.
The empty slot is unused and can carry arbitrary data. -/
theorem strict_of_random (push : μ.Push n.law proj) (dec : Decodes (fun i => obs i ∘ proj) a)
    {B : Finset Bool} (hb : B.Nonempty) (random : ¬ Function.FactorsThrough (a B) proj) :
    n.target < worst μ (fun i => obs i ∘ proj) a := by
  refine lt_of_le_of_ne (unrestricted_lower push dec) fun eq => ?_
  obtain ⟨shared, priv⟩ := (optimal_iff push dec).mp eq.symm
  apply random
  intro u v he
  have same : a Finset.univ u = a Finset.univ v := by
    rcases shared with ⟨fixed, _⟩ | ⟨⟨b, cells⟩, _⟩
    · exact fixed u v
    · exact (cells u v).mpr (by rw [he])
  obtain ⟨i, hi⟩ := hb
  have mem : B ∈ cone {i} := mem_cone.mpr (Finset.singleton_subset_iff.mpr hi)
  rw [pair, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl
  · exact priv i (Prod.ext same (congrArg (obs i) he))
  · exact same

/-- The minimum over all finite extensions is attained on the base table. -/
theorem Noise.minimum (n : Noise) :
    IsLeast {r : ℝ | ∃ (E : Type) (_ : Fintype E) (μ : Law E) (proj : E → World)
        (Y : Finset Bool → Type) (a : (B : Finset Bool) → E → Y B),
      μ.Push n.law proj ∧ Decodes (fun i => obs i ∘ proj) a ∧
        worst μ (fun i => obs i ∘ proj) a = r} n.target := by
  constructor
  · obtain ⟨Y, a, d, c⟩ := n.attainable
    exact ⟨World, inferInstance, n.law, id, Y, a, n.law.push_id, d, c⟩
  · rintro _ ⟨E, inst, μ, proj, Y, a, push, dec, rfl⟩
    exact unrestricted_lower push dec

end Rati.Condensation.NoisyParity
