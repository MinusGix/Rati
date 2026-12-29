import Rati.Condensation
import Rati.Learning.AdaptiveCoinExample
import Rati.Learning.BothOutcomes
import Rati.Learning.BinaryEqualStrength
import Rati.Learning.TagValidation
import Rati.Learning.CertificateTest
import Rati.Learning.CertificateHundred
import Rati.Learning.CertificateContrast
import Rati.Learning.CertificateStrict
import Rati.Condensation.ParityArchiveLimit
import Rati.Condensation.ParityFittedThousand
import Rati.Condensation.ParityAdaptiveLimit
import Rati.Learning.RarePrice
import Rati.Learning.DecisionLayers
import Rati.Learning.TwoStateCoinEntropy
import Rati.Learning.TwoStateUniformSeed

/-! Decision guarantees, universal archives and parity. See docs/CONDENSATION.md. -/

open Rati.Condensation

namespace CondensationExamples

namespace Storage
open Rati.Learning Channel JointOverlap

/-- A sensor reports a five-element set containing the truth. No
nonconstant fact is recoverable. Preserving all the reliable decisions
requires 252 labels, even with randomization. See CONDENSATION_RECORDS. -/
example :
    ∃ K : Channel (Fin 10) (Finset (Fin 10)) ℝ,
      (∀ i S, 0 < K i S ↔ i ∈ S ∧ S.card = 5) ∧
      (∀ {A : Type} (f : Fin 10 → A), Record.Knows (fun _ => K) f → ∀ i j, f i = f j) ∧
      ∀ m : ℕ, (∃ G : ℕ → Channel (Finset (Fin 10)) (Fin m) ℝ,
        Retains (fun _ => K) G) ↔ 252 ≤ m := by
  obtain ⟨K, a, l, v⟩ := layer (Fin 10) (show 0 < 5 by decide) (by decide)
  refine ⟨K, a, ?_, fun m => ?_⟩
  · intro A f h i j
    rw [Record.knows_iff, Record.via_pairs] at h
    apply h i j
    rw [← persists_pair, l]
    exact ⟨by simp, (Finset.card_insert_le i {j}).trans (by simp)⟩
  have r : Refining (fun _ => K) := fun _ _ _ => BlackwellDominates.refl _
  rw [JointOverlap.storage_iff r, v, Fintype.card_fin, Fintype.card_fin]
  rfl

end Storage

namespace Decisions
open Rati.Learning TwoReader Experiment

variable {E X D : Type} [Fintype E] [Fintype D] [Nonempty D]
    {μ : Law E} {x : Bool → E → X} {K : Channel E D ℝ} {v t : ℝ}

/-- Even if each task uses its own length and randomized code, one
deterministic file per length meets the same loss bound for every
bounded task. See CONDENSATION_MINIMAX. -/
example (h : ∀ ε : ℝ, 0 < ε →
    ∀ (prior : ProbDist E ℝ) (u : E → D → ℝ), Channel.UnitPayoff u →
      ∃ (k : ℕ) (_ : NeZero k) (B : Type) (_ : Fintype B) (L : Channel E (B × Fin k) ℝ),
        Published μ x k (v+ε) L ∧ K.bayesValue prior u - L.bayesValue prior u ≤ t+ε)
    (n : ℕ) [NeZero n] :
    ∃ f : PublicTable E (Alphabet E D) n,
      objective (μ.iid n) (words n x) f ≤ n * v +
        publicationCost (Fintype.card E) (Fintype.card D) n ∧
      Protects ((μ.iid n).push_id.withIndex f) K t :=
  (separate_blocks_iff.mpr h).deterministic n

/-- A single task detects the full loss against every competing
experiment at the budget. Above the floor it prices all three bills
even when the designer changes the budget. -/
example (b : singleRate μ x < v) :
    ∃ c prior u, Experiment.Support μ x K v (minimumError μ x K v) c prior u :=
  prices K b

/-- One fixed weighting of the two readers and their union gives
the same lower bound as charging the worst of the three bills. -/
example (a : 0 ≤ t) : ∃ w, SupportsPrice μ x K t (minimumPrice μ x K t) w :=
  word_weights μ x K a

example (a : 0 ≤ t) :
    IsGreatest (Set.range (weightedPrice μ x K t)) (minimumPrice μ x K t) :=
  worst_weighted μ x K a

open Histogram in
/-- For any weighting chosen before the law, a deterministic table
serves all laws with logarithmic total overhead. See CONDENSATION_WEIGHTS. -/
example [Nonempty E] (x : Bool → E → X) (K : Channel E D ℝ)
    (a : 0 ≤ t) (w : ProbDist (Option Bool) ℝ) (n : ℕ) [NeZero n] :
    ∃ (f : Sample E n → Sample E n) (R : Channel (Sample E n × Fin n) D ℝ),
      ∀ μ : Law E,
        (∀ e, tvDist (K e) (R.comp ((μ.iid n).push_id.withIndex f) e) ≤ t) ∧
        w.expect (account (excesses (μ.iid n) (words n x) (raw (words n x) f))) ≤
          n * weightedPrice μ x K t w + weightedFee (Fintype.card E) (Fintype.card D) n := by
  obtain ⟨f,R,_,_,h⟩ := weighted_archive x K a w n
  exact ⟨f,R,fun μ => ⟨(h μ id).2.1,(h μ id).2.2.2.2⟩⟩

open Histogram in
/-- A single simulator for the actual marked state, fixed even
before the choice of hidden source. At zero tolerance it produces
the exact target row. See CONDENSATION_DESIGN. -/
example [Nonempty E] (x : Bool → E → X) (K : Channel E D ℝ)
    (n : ℕ) [NeZero n] :
    ∃ (f : Sample E n → Sample E n) (R : Channel (Sample E n × Fin n) D ℝ),
      ∀ {F : Type} [Fintype F] (ν : Law F) (p : F → E),
        let z := f ∘ Law.word n p
        let y := fun i => x i ∘ p
        R.comp ((ν.iid n).push_id.withIndex z) = onStates K p ∧
        objective (ν.iid n) (words n y) z ≤ n * minimumPrice ν y (onStates K p) 0 +
          designOverhead (Fintype.card E) (Fintype.card D) n := by
  obtain ⟨f,R,h⟩ := design_table x K (le_refl 0) n
  exact ⟨f,R,fun {_} _ ν p => ⟨h.exact_read ν p,h.upper le_rfl ν p⟩⟩

open Histogram in
/-- Even when the largest bill can switch, the empirical optimum
underestimates the target in expectation by at most N − 1 nats in total. -/
example (a : 0 ≤ t) (n : ℕ) [NeZero n] :
    n * minimumPrice μ x K t ≤
      (μ.iid n).p.expect (fun z => n * designPrice x K t (Law.empirical z)) +
        (Fintype.card E - 1 : ℝ) :=
  empirical_floor μ x K n a

section Regret
open Histogram

/-- Choosing the weights after storage costs the ordinary rate of the
two augmented reports. See CONDENSATION_REGRET. -/
example (P : ProbDist E ℝ) :
    (∃ r ∈ profiles x K 0 P, RegretAtMost x K 0 P r v) ↔
      rate (augmented x Prod.fst Prod.snd) (K.joint P) ≤ v :=
  regret_minimum x K P v

/-- At exact simulation the support graphs alone decide whether one
archive meets every weighting within the logarithmic publication fee. -/
example [Nonempty E] :
    (∀ (n : ℕ) [NeZero n],
      AllWeights x K 0 n (designFee (Fintype.card E) (Fintype.card D) n)) ↔
      OutputStars x K :=
  all_weights_exact_iff

omit [Nonempty D] in
/-- Failure has a witness on three distinct equiprobable states. -/
example (h : ¬ OutputStars x K) :
    ∃ z : Fin 3 → E, Function.Injective z ∧ 0 < regretPrice x K (Law.empirical z) :=
  regret_three h

end Regret

section Disclosure
variable {G : Type} [Fintype G] {ρ : Law G} {p : G → E} {r : Option Bool → ℝ}

omit [Nonempty D] in
/-- Give the target output to both readers and solve ordinary condensation.
All three budget coordinates shift by conditional information. -/
example (h : ρ.Push μ p) (d : G → D) :
    r ∈ Budgets μ x (h.observe d) 0 ↔
      r - disclosure x h d ∈ unconstrained ρ (augmented x p d) := by
  rw [budgets_zero,disclosure_iff]

omit [Nonempty D] in
/-- The individual lower bounds can all be met at once exactly when
the augmented reports admit a perfect one-sample model. -/
example (h : ρ.Push μ p) (d : G → D) :
    (∃ b, IsLeast (Budgets μ x (h.observe d) 0) b) ↔ HasPerfect (augmented x p d) ρ :=
  least_budgets_iff x h d

omit [Nonempty D] in
/-- A richer forecast strictly helps precisely when the joint bill
of the target itself exceeds both individual bills. -/
example (h : ρ.Push μ p) (d : G → D) :
    minimumPrice μ x (h.observe d) 0 = directPrice μ x (h.observe d) ↔
      disclosure x h d none + residualInfo ρ (fun i => x i ∘ p) d ≤ individual x h d :=
  direct_optimal_iff x h d

end Disclosure

section Fitting
open Histogram Histogram.Fitting

/-- Either the upward bias divided by the square root vanishes
uniformly or one fixed source witnesses the failure at every length
up to a constant. This tests the fitted price. -/
example (a : 0 ≤ t) :
    ¬ SmallBias (designPrice x K t) ↔ ∃ P, RootGap (designPrice x K t) P :=
  design_dichotomy x K a

/-- Every nonuniform iid pair has a square-root fitting error under
full disclosure. Sending the word attains the exact price regardless. -/
example [Nonempty E] [DecidableEq E] (μ : Law E) (u : ¬ μ.IsUniform) :
    RootGap (designPrice (pair E) Channel.id 0) (μ.prod μ).p ∧
      ∀ (n : ℕ) [NeZero n] (ν : Law (E × E)),
        worst (ν.iid n) (words n (pair E)) (raw (words n (pair E)) id) =
          n * minimumPrice ν (pair E) Channel.id 0 :=
  ⟨(iid_pair_gap_iff μ).mpr u,fun n _ ν => (state_archive ν (pair E) n).2.2.2⟩

end Fitting

end Decisions

namespace Visible
open Rati.Learning TwoReader Histogram Filter

/-- Choose one table before any hidden source or its probabilities.
Its public file also reproduces the experiment at every sample length.
See CONDENSATION_UNIVERSAL. -/
example (X : Type) [Fintype X] [Nonempty X] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Sample (X × X) n → Label (X × X) n, Archive s (n * ε) :=
  archive_limit X he

/-- The entire sequence of encoders is fixed before the source.
The overhead divided by the square root of the length tends to zero
uniformly, with a logarithmic bound at every fixed law. See CONDENSATION_UNIFORM. -/
example (X : Type) [Fintype X] [Nonempty X] :
    let d := Fintype.card (X × X)
    ∃ z : Tables (X × X), (∀ n, Archive (z n) (allowance d n)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Archive (z n) (ε * Real.sqrt n)) ∧
      ∀ {F : Type} [Fintype F] (μ : Law F) (x : Bool → F → X),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, [NeZero n] →
          let y := words n x
          let t := z n ∘ Law.word n (reports x)
          worst (μ.iid n) y (raw y t) ∈ Set.Icc (n * singleRate μ x)
            (n * singleRate μ x + coefficient d * Real.log (n + 1 : ℝ) + C) :=
  adaptive_archive X

/-- The same score predicts the fluctuations of the empirical optimum.
The absolute error is taken before averaging. -/
example {E X : Type} [Fintype E] (x : Bool → E → X) {ε : ℝ} (e : 0 < ε) :
    ∃ C : ℝ, ∀ (μ : Law E) (n : ℕ) [NeZero n],
      (μ.iid n).p.expect (fun z =>
        |n * rate x (Law.empirical z) - ∑ i, rateScore μ x (z i)|) ≤ ε * Real.sqrt n + C :=
  linear_uniform x e

/-- Even if an outcome is absent from the sample, evaluating the
optimum at the empirical law costs at most a constant in expectation. -/
example {E X : Type} [Fintype E] (μ : Law E) (x : Bool → E → X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, [NeZero n] →
      (μ.iid n).p.expect (fun w => n * rate x (Law.empirical w)) ≤ n * singleRate μ x + C :=
  empirical_rate μ x

/-- Even a source with one constant report forces a growing total
allowance if the file has to preserve the whole statistical experiment. -/
example {n : ℕ} {s : Sample (Bool × Bool) n → Label (Bool × Bool) n}
    {a : ℝ} (h : Archive s a) : Real.log (n+1:ℝ) / 2 ≤ a :=
  h.necessary

def weights : Fin 3 → ℕ := ![2,3,5]

/-- The uniform and prime-weighted tests already force 19 bits of alphabet
capacity for a thousand ternary draws. A single decision test needs
exactly the same number of actions as there are count vectors. -/
example :
    ∃ Q : ProbDist (Fin 3) ℝ, (∀ i, Q i = (weights i : ℝ) / 10) ∧
      IsLeast {m : ℕ | ∃ K : Channel (Sample (Fin 3) 1000) (Fin m) ℝ,
        ∃ D, Restores K D ProbDist.uniform ∧ Restores K D Q} 501501 ∧
      IsLeast {m : ℕ | ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (u : Bool → A → ℝ),
        Fintype.card A = m ∧ Channel.UnitPayoff u ∧
          Checks ProbDist.uniform Q 1000 ProbDist.uniform u} 501501 := by
  have hp : ∀ i, Nat.Prime (weights i) := by decide +kernel
  have hi : Function.Injective weights := by unfold Function.Injective; decide +kernel
  obtain ⟨Q,_,b,h⟩ := prime_tests weights hp hi
  refine ⟨Q,fun i => ?_,?_⟩
  · rw [b]
    norm_num [Fin.sum_univ_succ,weights]
  have e : Nat.choose (Fintype.card (Fin 3) + 1000 - 1) 1000 = 501501 := by
    change Nat.choose 1002 1000 = 501501
    rw [← Nat.choose_symm (by decide : 1000 ≤ 1002)]
    norm_num [Nat.choose_two_right]
  rw [← e]
  exact ⟨h.archive_size 1000,h.menu 1000 (fun _ => by rw [ProbDist.uniform_apply]; positivity)⟩

example : 2^18 < 501501 ∧ 501501 ≤ 2^19 := by decide +kernel

end Visible

namespace AdaptiveSample
open Rati.Learning SampleConversion ErasedCoin

/-- A one-in-two marked erasure and a noisy coin. The best uniform
variance guarantee using one fixed unbiased score misses the
actual sharp rate. See LEARNING_PAIR_CONVERSION. -/
example : Vanishing input output (fun n => n * 10) (fun n => n * 1) ∧
    ¬ Vanishing input output (fun n => n * 9) (fun n => n * 1) ∧
    ¬ Fixed 10 ∧ Fixed (31/3) := by
  simp only [rate (growing_multiples (by decide : 0 < 1)),
    atLeast_multiples (by decide : 0 < 1), fixed_iff]
  norm_num

end AdaptiveSample

namespace RareSample
open Rati.Learning SampleConversion RarePrice Filter

/-- Every pair passes the quadratic test at 3, but we can
require exactly 100 inputs per requested output. -/
example {M N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    Comparison (input 100) (output 100) 3 ∧
    (Vanishing (input 100) (output 100) M N ↔ AtLeast M N 100) :=
  ⟨comparison 100,price (by norm_num) hn⟩

/-- Subtraction changes the order of the answer. -/
example {M N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    Comparison (input (-1)) (output (-1)) 3 ∧
    (Vanishing (input (-1)) (output (-1)) M N ↔
      Tendsto (fun i => (M i : ℝ) / N i) atTop atTop) :=
  ⟨comparison (-1),subtraction (by norm_num) hn⟩

end RareSample

namespace BinaryRecord
open Rati.Learning Channel TwoState.Storage

/-- Ten labels for every binary experiment. The threshold is exact
even when the instrument's original alphabet is left unrestricted. -/
example (ε : ℝ) :
    (∀ (Y : Type) [Fintype Y] [Nonempty Y] (K : Channel Bool Y ℝ),
      ∃ G : Channel Y (Fin 10) ℝ, (G.comp K).deficiency K ≤ ε) ↔
    1 / 200 ≤ ε := by
  have e := randomized_iff 9 ε
  norm_num at e ⊢
  exact e

/-- At the same loss, ten deterministic labels do not suffice. -/
example : ∃ K : Channel Bool (Outcome 9) ℝ, ∀ d : Outcome 9 → Fin 10,
    1 / 200 < ((ofDet d).comp K).deficiency K := by
  refine ⟨fixed.experiment 9, fun d => lt_of_lt_of_le ?_
    (fixed.extremal_le (ofDet d) (Fintype.card_fin _).le
      (fixed.avoids fun y => ⟨d y, by simp [fixed]⟩))⟩
  rw [Budget.value_eq]
  norm_num [fixed]
  have a : √2 < 2 := by
    exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have c := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have p := Real.sqrt_nonneg 2
  field_simp
  nlinarith

/-- An independent three-sided draw has a precise intermediate price. -/
example (ε : ℝ) :
    (∀ (Y : Type) [Fintype Y] [Nonempty Y] (K : Channel Bool Y ℝ),
      ∃ G : Channel Y (Fin 10) ℝ, Seeded (ProbDist.uniform (α := Fin 3)) G ∧
        (G.comp K).deficiency K ≤ ε) ↔
    (2 / 3) / (9 + √(4 / 3)) ^ 2 ≤ ε := by
  have e := odd_iff (Ω := Fin 3) (by rw [Fintype.card_fin]; exact ⟨1, rfl⟩) 9 ε
  rw [Budget.value_eq] at e
  norm_num [gridBudget] at e ⊢
  exact e

end BinaryRecord

-- (parity, left mask, right mask). Each instrument reports two bits.
abbrev World := Bool × Bool × Bool

def view (i : Bool) (w : World) : Bool × Bool :=
  let mask := if i then w.2.2 else w.2.1
  (mask, xor mask w.1)

def both : Finset Bool := {false, true}

theorem parity (i : Bool) (w : World) : xor (view i w).1 (view i w).2 = w.1 := by
  revert i w
  decide

/-- Any two contexts with the same parity are at most two edges apart.
Keep the left mask of x and the right mask of y at the intermediate context. -/
theorem cells (x y : World) : part view both x = part view both y ↔ x.1 = y.1 := by
  constructor
  · apply (universal view both Prod.fst).mpr
    intro i _ a b he
    rw [← parity i a, ← parity i b, he]
  · intro h
    let z : World := (x.1, x.2.1, y.2.2)
    have left : view false x = view false z := rfl
    have right : view true z = view true y := by simp [view, z, h]
    exact (visible view both (i := false) (by decide) left).trans
      (visible view both (i := true) (by decide) right)

/-- Parity is common knowledge at every world. The same component
test handles any event, including ones unrelated to parity. -/
theorem known_iff (s : Set World) (w : World) :
    Rati.LogicalInduction.EpistemicAgreement.IsCommonKnowledge
      (Knowledge.same (view false)) (Knowledge.same (view true)) s w ↔
    ∀ v : World, w.1 = v.1 → v ∈ s := by
  rw [Knowledge.knowledge_iff view]
  exact ⟨fun h v e => h ((part_eq_iff view both _ _).mp ((cells _ _).mpr e)),
    fun h v e => h v ((cells _ _).mp ((part_eq_iff view both _ _).mpr e))⟩

namespace SupportChange

/-- The possible reports are (0,0), (1,1) and a bridge (0,1).
Removing the bridge by restricting to some leaves two singleton cells. -/
def sensor (i : Bool) (w : Option Bool) : Bool := w.getD i

theorem intersection_changes :
    MeasurableSpace.comap (some : Bool → Option Bool) (⨅ i ∈ both, events (sensor i)) ≠
      (⨅ i ∈ both, MeasurableSpace.comap some (events (sensor i))) := by
  intro eq
  have a : Linked sensor both (some false) (some true) :=
    Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single ⟨false,by decide,show sensor false (some false) =
        sensor false none from rfl⟩) ⟨true,by decide,rfl⟩
  have b := (restrict_intersection_iff sensor both some).mp eq false true a
  have impossible : (false : Bool) = true :=
    constant_on_paths (fun i => sensor i ∘ some) both (f := id) (fun _ _ _ _ e => e) b
  contradiction

end SupportChange

/-- Even with extra randomness in the world, any conditioning variable
that makes the two reports independent must determine their parity. -/
theorem parity_of_independent {E C : Type} [Fintype E] {μ : Law E}
    (π : E → World) (c : E → C)
    (h : μ.Independent (fun w => (c w, view false (π w)))
      (fun w => (c w, view true (π w))) c) :
    Function.FactorsThrough (Prod.fst ∘ π) c := by
  have read (i : Bool) :
      Function.FactorsThrough (Prod.fst ∘ π) (fun w => (c w, view i (π w))) := by
    intro x y he
    have eq : view i (π x) = view i (π y) := congrArg Prod.snd he
    change (π x).1 = (π y).1
    rw [← parity i (π x), ← parity i (π y), eq]
  exact h.common (read false) (read true)

-- Conditioning on the left mask alone fails for every positive law.
example (μ : Law World) :
    ¬ μ.Independent (fun w => (w.2.1, view false w)) (fun w => (w.2.1, view true w))
      (fun w => w.2.1) := by
  intro h
  have read := parity_of_independent id (fun w => w.2.1) h
  exact Bool.false_ne_true (read (a := (false, false, false)) (b := (true, false, false)) rfl)

-- Every pair of individual cross-instrument bits takes all four combinations.
def bit (i j : Bool) (w : World) := if j then (view i w).2 else (view i w).1

#guard ∀ i j a b : Bool, ∃ w : World, bit false i w = a ∧ bit true j w = b
#eval [false, true].map fun s =>
  (Finset.univ.filter fun w : World => w.1 = s).card
#guard ∀ s : Bool, (Finset.univ.filter fun w : World => w.1 = s).card = 4

-- The three allowed readings are 00, 01, 11. Splicing would require 10.
def broken (i : Bool) (x : Fin 3) : Bool :=
  if i then decide (x ≠ 0) else decide (x = 2)

theorem missing_corner : ¬ Splices broken := by
  intro h
  have path : Linked broken (insert false {true}) 2 0 :=
    Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single ⟨true, by decide, rfl⟩ (b := (1 : Fin 3)))
      ⟨false, by decide, rfl⟩
  obtain ⟨z, hz, p⟩ := h {true} (by simp) false 2 0 path
  have eq : broken true z = broken true 0 := by
    apply constant_on_paths broken {true} _ p
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact fun _ _ he => he
  exact (by decide : ¬ ∃ z, broken false 2 = broken false z ∧ broken true z = broken true 0)
    ⟨z, hz, eq⟩

-- A word describes successive orientation flips. Ask only about the
-- result after a further nonempty word, never about the prefix directly.
def flips : List Bool → Bool
  | [] => false
  | b :: bs => xor b (flips bs)

theorem compose (xs ys : List Bool) : flips (xs ++ ys) = xor (flips xs) (flips ys) := by
  induction xs with
  | nil => simp [flips]
  | cons b bs ih => simp [flips, ih]

theorem continuations (xs ys : List Bool) :
    (∀ zs : List Bool, zs ≠ [] → flips (xs ++ zs) = flips (ys ++ zs)) ↔
      flips xs = flips ys := by
  constructor
  · intro h
    simpa [compose, flips] using h [true] (by decide)
  · intro h zs _
    rw [compose, compose, h]

/-- If the only access to the prefix is through the stored state,
every exact predictor must encode parity, even with no empty queries. -/
theorem state_encodes_parity {M : Type} (store : List Bool → M)
    (read : M → List Bool → Bool)
    (correct : ∀ xs zs, zs ≠ [] → read (store xs) zs = flips (xs ++ zs)) :
    Function.FactorsThrough flips store := by
  intro xs ys h
  apply (continuations xs ys).mp
  intro zs hz
  rw [← correct xs zs hz, ← correct ys zs hz, h]

-- The two tables have identical support. Independent bits admit a perfect
-- model. Giving the diagonal extra weight destroys conditional independence.
def coins (i : Bool) (w : Bool × Bool) := if i then w.2 else w.1

def equalWeights (E : Type) : Weights E := ⟨fun _ => 1, fun _ => by decide⟩

def diagonal : Weights (Bool × Bool) where
  weight w := if w.1 = w.2 then 2 else 1
  positive w := by split <;> decide

#guard (equalWeights (Bool × Bool)).failures coins = ∅
#guard diagonal.failures coins ≠ ∅
#guard diagonal.products coins {false} (false, false) (false, false) = (12, 9)
#eval diagonal.products coins {false} (false, false) (false, false)
#guard (equalWeights (Fin 3)).failures broken ≠ ∅
#guard (equalWeights World).failures view = ∅

-- Both observers still share exactly parity, but their two private masks
-- are now correlated within each parity class.
def coupledMasks : Weights World where
  weight w := if w.2.1 = w.2.2 then 2 else 1
  positive w := by split <;> decide

#guard coupledMasks.failures view ≠ ∅

-- Independent of the arithmetic checker, every choice of positive
-- probabilities on the three-row support is ruled out by the failed splice.
theorem no_model (μ : Law (Fin 3)) : ¬ HasPerfect broken μ := by
  intro h
  exact missing_corner (canonical_iff.mp h).shared.splices

/-- The failed splice gives a positive error floor for each fixed law.
All finite extensions and all decodable alphabets are included. -/
theorem broken_gap (μ : Law (Fin 3)) : 0 < μ.bestExcess broken :=
  (μ.bestExcess_nonneg broken).lt_of_ne fun eq =>
    no_model μ ((μ.bestExcess_eq_zero_iff broken).mp eq.symm)

/-- Even on a different support, one block incurs this much error. -/
example {F : Type} [Fintype F] {μ : Law (Fin 3)} {ρ : Law F} {π : F → Fin 3}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → F → Y B}
    (push : ρ.Push μ π) (d : Decodes (fun i => broken i ∘ π) a) :
    ∃ A, μ.joint broken A + μ.bestExcess broken ≤ ρ.score a A :=
  d.some_excess push

/-- The three-row problem reaches its minimum on at most five rows. -/
example (μ : Law (Fin 3)) :
    ∃ (F : Type) (_ : Fintype F) (ρ : Law F) (p : F → Fin 3) (S : Type) (s : F → S),
      Fintype.card F ≤ 5 ∧ ρ.Push μ p ∧
      let x := fun i => broken i ∘ p
      Decodes x (TwoReader.raw x s) ∧
        TwoReader.worst ρ x (TwoReader.raw x s) = μ.bestExcess broken := by
  simpa using TwoReader.minimum μ broken

/-- For any finite system, approximating every block arbitrarily well
already implies exact perfection. -/
example {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {X : I → Type}
    (x : (i : I) → E → X i) (μ : Law E) :
    (∀ ε : ℝ, 0 < ε → ∃ v ∈ μ.attainableScores x, ∀ A, v A ≤ μ.joint x A + ε) ↔
      HasPerfect x μ := μ.approximable_iff x

end CondensationExamples

namespace CondensationExamples.Words
open TwoReader Filter Topology

/-- Each reader decodes the whole word. The shared label can be
randomized even when both observation words are fixed. -/
example {E X : Type} [Fintype E] (μ : Law E) (x : Bool → E → X) :
    Tendsto (fun n : ℕ => (μ.iid n).bestExcess (words n x) / n) atTop (𝓝 (singleRate μ x)) :=
  block_limit μ x

/-- Every minimizing auxiliary gives each report exactly as much
information as the two reports share with one another. -/
example {E F X B : Type} [Fintype E] [Fintype F] {μ : Law E} {ν : Law F}
    (x : Bool → E → X) {p : F → E} (push : ν.Push μ p) (q : F → B)
    (opt : tension ν (fun i => x i ∘ p) q = singleRate μ x) :
    ∀ i, gained ν (fun i => x i ∘ p) q i = info μ x :=
  ((pinned_iff x push q).mp opt).1

/-- The same three-row obstruction that prevents a perfect model
forces a positive limit, strictly below every finite cost per pair. -/
example (μ : Law (Fin 3)) {n : ℕ} (hn : 0 < n) :
    0 < singleRate μ broken ∧ singleRate μ broken < blockValue μ broken n / n := by
  refine ⟨singleRate_pos μ broken (no_model μ),?_⟩
  rw [lt_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n),mul_comm]
  exact block_strict μ broken (no_model μ) hn

/-- Choose the shorter length first. Even choosing the independent
masks last cannot beat a long enough plain word. -/
example (μ : Law (Fin 3)) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ k : ℕ in atTop, ∀ {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V),
      blockValue μ broken k / k <
        ((μ.iid n).prod (α.prod β)).bestExcess (masked (words n broken)) / n :=
  eventually_beats_all_masks μ broken (no_model μ) hn

open Rati.Learning TwoReader.Experiment

/-- A noisy target may have forbidden outputs. The same one-draw
budget test decides exactness on all sufficiently small tuples. -/
example {E X D : Type} [Fintype E] [Fintype D] [Nonempty D]
    (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (v : ℝ) :
    ExactAt μ x K v ↔ Dominated μ x K v :=
  exact_iff_dominated

/-- Even the three-row obstruction permits exact silence at the
limiting price. Every inspected tuple has its original law conditional
on the public message. No finite positive length attains the price. -/
example (μ : Law (Fin 3)) {ε : ℝ} (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n r : ℕ, 1 ≤ r → (r : ℝ) ≤ δ * n →
      ∃ (F S : Type) (_ : Fintype F) (_ : Fintype S) (ν : Law F)
        (z : F → Fin n → Fin 3) (s : F → S) (h : ν.Push (μ.iid n) z),
        objective ν (fun i => words n broken i ∘ z) s ≤ n * (singleRate μ broken + ε) ∧
        h.Silent s r := by
  obtain ⟨δ,d,b⟩ := (exact_blank.mpr (le_refl (singleRate μ broken))) ε e
  refine ⟨δ,d,fun n r l k => ?_⟩
  obtain ⟨F,S,i,j,ν,z,s,y,h,c,m⟩ := b n r l k
  exact ⟨F,S,i,j,ν,z,s,h,c,Law.Push.silent_exact.mpr ⟨y,m⟩⟩

/-- One channel attains the closest worst-row approximation.
It can be held fixed as the price allowance shrinks. -/
example {E X D : Type} [Fintype E] [Fintype D] [Nonempty D]
    (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) {v : ℝ}
    (b : singleRate μ x ≤ v) :
    ∃ L : Channel E D ℝ, ExactAt μ x L v ∧ (∀ z, tvDist (K z) (L z) ≤ minimumError μ x K v) ∧
      L.deficiency K = minimumError μ x K v :=
  closest K b

/-- Averaging a channel over any projection preserving both
reports subtracts the same amount from price and information. -/
example {E Z X D : Type} [Fintype E] [Fintype Z] [Fintype D] [Nonempty D]
    {μ : Law E} {ρ : Law Z} {r : Z → E} (p : ρ.Push μ r)
    (x : Bool → E → X) (K : Channel Z D ℝ) :
    minimumPrice ρ (fun i => x i ∘ r) K 0 - mutualInfo ρ.p K =
      minimumPrice μ x (K.comp p.conditional) 0 - mutualInfo μ.p (K.comp p.conditional) :=
  projection_balance x p K

/-- Neither reader sees the independent fair coin. The public
observer wants the coin itself, with worst-row error at most a. -/
example {E X : Type} [Fintype E] (μ : Law E) (x : Bool → E → X) {a : ℝ} (h : 0 ≤ a) :
    minimumPrice (μ.prod Private.fairBit) (fun i => x i ∘ Prod.fst)
        (Channel.ofDet Prod.snd) a =
      singleRate μ x + (Real.log 2 - Real.binEntropy (min a (1/2))) :=
  hidden_coin μ x Private.fairBit rfl h

/-- Any deterministic label available at the limiting price can be
computed by either reader from a single report. -/
example {E X D : Type} [Fintype E] [Fintype D] [DecidableEq D] [Nonempty D]
    (μ : Law E) (x : Bool → E → X) (f : E → D) :
    ExactAt μ x (Channel.ofDet f) (singleRate μ x) ↔
      ∀ i, Function.FactorsThrough f (x i) :=
  readers_iff μ x f

/-- On the three-row obstruction, even conditional independence
with unspecified marginals has a sharp cutoff. -/
example (μ : Law (Fin 3)) (k : ℕ → ℕ) (b : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      IndependentCode μ broken n (k n) (singleRate μ broken + ε)) ↔
      Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  rw [independent_orders k b,or_iff_right (no_model μ)]

/-- At the minimum, using the requested signal as the forecast itself
is possible exactly when the signal preserves all the information of
a minimizer. -/
example {E X D : Type} [Fintype E] [Fintype D] [Nonempty D]
    (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) :
    directPrice μ x K = singleRate μ x ↔
      ExactAt μ x K (singleRate μ x) ∧ mutualInfo μ.p K = singleRate μ x + info μ x :=
  maximal_iff μ x K

/-- One constant for all lengths and all orders. The lower
endpoint already applies to the shortest nonempty inspection. -/
example {E X D : Type} [Fintype E] [Fintype D] [Nonempty D]
    (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n r : ℕ}, 1 ≤ r → r ≤ n →
      ExactCode μ x K n r (minimumPrice μ x K 0 + A * Real.sqrt ((r:ℝ) / n)) ∧
      ∀ {v : ℝ}, ExactCode μ x K n r v → minimumPrice μ x K 0 ≤ v := by
  obtain ⟨A,p,b⟩ := price_root μ x K
  exact ⟨A,p,fun {_ _} l k => ⟨b l k,fun {_} a => a.minimum l k⟩⟩

/-- The inspection fraction stays fixed as the price tolerance
tends to zero. Extra labels are affordable on a nonconstant
common part. A constant part requires a constant output. -/
example {E X D : Type} [Fintype E] [Fintype D] (μ : Law E)
    (x : Bool → E → X) (K : Channel E D ℝ) :
    FixedFraction (ExactCode μ x K) (singleRate μ x) ↔
      HasPerfect x μ ∧ (μ.push_id.observe (part x Finset.univ)).decisions = K.decisions ∧
        (info μ x = 0 → entropy (K.marginal μ.p) = 0) := by
  rw [fraction_iff,direct_zero_iff,and_assoc]

/-! A fresh-looking copy of a shared bit. -/

/-- At least a sixth of the positions can be tested simultaneously
at literally zero cost on a fair bit. -/
example {n r : ℕ} (μ : Law Bool) (fair : μ.IsUniform) (p : 1 ≤ r) (k : 6 * r ≤ n) :
    ExactCode μ (fun _ => id) (withTag μ id μ) n r 0 :=
  fair_copy μ fair p k

/-- With bias 2/3 a single position still works, but any two fail
at zero cost, however long the word. -/
example {n r : ℕ} (μ : Law Bool) (bias : μ.p true = 2 / 3) (k : 2 ≤ n) :
    ExactCode μ (fun _ => id) (withTag μ id μ) n r 0 ↔ r ≤ 1 :=
  biased_copy_iff (a := 1) (b := 2) (u := true) (by decide) (by decide)
    (by norm_num [bias]) k

/-- For a uniform common part, one free nonempty inspection
suffices for a positive fraction. This works for any requested
signal, including a different split in each row. -/
example {E J X D : Type} [Fintype E] [Fintype J] [Fintype D]
    (μ : Law E) (σ : Law J) (x : Bool → E → X) (j : E → J) (K : Channel E D ℝ)
    (u : μ.Push σ j) (b : σ.IsUniform) (f : ∀ i, Function.FactorsThrough j (x i))
    (common : info μ x = μ.H j) :
    FreeFraction (ExactCode μ x K) ↔ directPrice μ x K = 0 ∧
      ∃ m : ℕ, Law.HasDenominator (Fintype.card J ^ (m + 1)) (K.marginal μ.p) :=
  (uniform_free_iff u b f common).trans (uniform_one_iff u b f common)

namespace Tables

/-- Two common laws with three letters and the same reduced total, ten. -/
def first : Weights (Fin 3) where
  weight e := if e = 0 then 2 else if e = 1 then 3 else 5
  positive e := by split_ifs <;> decide

def second : Weights (Fin 3) where
  weight e := if e = 0 then 1 else if e = 1 then 3 else 6
  positive e := by split_ifs <;> decide

def tag (q : ℕ) [NeZero q] : Channel (Fin 3) (Fin 3 × Fin q) ℚ :=
  ⟨fun e => (ProbDist.dirac e).prod ProbDist.uniform⟩

def reports : Bool → Fin 3 → Fin 3 := fun _ => id

#guard first.freeBase reports = 10
#guard second.freeBase reports = 1
#guard first.freeTest reports (tag 2)
#guard first.freeTest reports (tag 5)
#guard !first.freeTest reports (tag 3)
#guard !second.freeTest reports (tag 2)
#guard second.freeTest reports (tag 1)
#guard !first.freeTest reports (Channel.ofDet (fun _ => true))

#guard first.priceClass reports (tag 2) = .free
#guard second.priceClass reports (tag 2) = .exponential
#guard first.priceClass reports (Channel.ofDet (fun _ => true)) = .gap

-- Repeated reports give one letter per component. Each common letter
-- aggregates two of the four equiprobable input rows.
def repeated : Bool → Bool × Bool → Bool := fun _ => Prod.fst

#guard (equalWeights (Bool × Bool)).freeBase repeated = 2
#guard !(diagonal.freeTest coins (Channel.ofDet (fun _ => true)))

example : FreeFraction (ExactCode first.law reports (Weights.asReal (tag 2))) :=
  (first.freeTest_fraction reports _).mp (by decide +kernel)

example {n : ℕ} (l : 0 < n) :
    ¬ ExactCode second.law reports (Weights.asReal (tag 2)) n 1 0 := by
  have no : ¬ second.freeTest reports (tag 2) := by decide +kernel
  exact fun h => no ((second.freeTest_order reports (tag 2) le_rfl
    (by decide +kernel)).mpr ⟨n,l,h⟩)

end Tables

/-- One successful pair is a complete test for unbounded copying order,
even for shared letters with arbitrary real probabilities. -/
example {E : Type} [Fintype E] (μ : Law E) :
    FreeOrders (ExactCode μ (fun _ => id) (withTag μ id μ)) ↔
      ∃ n : ℕ, 0 < n ∧ Supplies μ μ n 2 :=
  copy_orders_iff

example {σ : Law Bool} {n r : ℕ} (p : Transcendental ℚ (σ.p true)) (l : 2 ≤ n) :
    ExactCode σ (fun _ => id) (withTag σ id σ) n r 0 ↔ r ≤ 1 :=
  transcendental_copy_iff p l

/-- An explicit irrational exception. Both tests use the same six-input rule. -/
example {σ : Law Bool} (p : σ.p true ^ 2 = 1 / 2) :
    ExactCode σ (fun _ => id) (withTag σ id σ) 49 2 0 :=
  square_pair p

example {σ : Law Bool} {n d : ℕ} (p : σ.p true ^ 2 = 1 / 2)
    (l : (2 * (6 ^ d + 1)) ^ 2 ≤ n) :
    ExactCode σ (fun _ => id) (withTag σ id σ) n (2 ^ d) 0 :=
  square_copy p l

open Polynomial in
/-- An integer Bézout test at the irreducible polynomial decides the bit case. -/
example {σ : Law Bool} {Q : ℤ[X]} (i : Irreducible Q) (z : aeval (σ.p true) Q = 0) :
    FreeOrders (ExactCode σ (fun _ => id) (withTag σ id σ)) ↔
      Law.BitPoly.Passes Q :=
  bit_irreducible_iff i z

example {σ : Law Bool} {d : ℕ} {q : ℚ} (l : 0 < d) (e : σ.p true ^ d = q) :
    FreeOrders (ExactCode σ (fun _ => id) (withTag σ id σ)) ↔
      ∃ k s : ℕ, d = 2 ^ k * s ∧ q = (1 / 2) ^ s :=
  rational_power_iff l e

/-- A uniform draw from an irrational source does not ensure a free pair. -/
example : ∃ σ : Law Bool,
    FreeFraction (ExactCode σ (fun _ => id) (withTag σ id (Law.uniformOn Bool))) ∧
    ¬ ∃ n : ℕ, 0 < n ∧ Supplies σ σ n 2 := by
  obtain ⟨σ,h⟩ := half_exists (d := 3) (by decide)
  exact ⟨σ,cube_gap h⟩

/-- The different rules in the pair tests can be replaced by a single rule. -/
example {S : Set (Law Bool)} :
    CommonPair S ↔ S.Finite ∧ ∀ σ ∈ S, ∀ τ ∈ S, CommonPair {σ, τ} :=
  common_iff_pairwise

example : ∃ σ τ ρ : Law Bool,
    CommonPair {σ, τ} ∧ CommonPair {τ, ρ} ∧ ¬ CommonPair {σ, ρ} := by
  obtain ⟨σ,a⟩ := half_exists (d := 1) (by decide)
  obtain ⟨τ,b⟩ := half_exists (d := 2) (by decide)
  obtain ⟨ρ,c⟩ := half_exists (d := 4) (by decide)
  exact ⟨σ,τ,ρ,three_radicals (by simpa using a) b c⟩

/-- Any successful literal code works at every sufficiently large length. -/
example {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {x : Bool → E → X}
    {K : Rati.Learning.Channel E D ℝ} {m n r : ℕ}
    (h : ExactCode μ x K m r 0) (p : 0 < m) (k : 1 ≤ r) (l : (2 * m) ^ 2 ≤ n) :
    ExactCode μ x K n r 0 :=
  h.longer p k l

/-- Every rational channel on a shared bit has the same unbounded
and positive-fraction tests, whatever the bias. -/
example {D : Type} [Fintype D] (σ : Law Bool) {K : Rati.Learning.Channel Bool D ℝ}
    (h : RationalRows K) :
    FreeFraction (ExactCode σ (fun _ => id) K) ↔ FreeOrders (ExactCode σ (fun _ => id) K) :=
  rational_bit_fraction_iff h σ.push_id (fun _ _ _ a => a) (both_info σ)

/-- All channels on the cube root of half. -/
example {σ : Law Bool} {D : Type} [Fintype D] {K : Rati.Learning.Channel Bool D ℝ}
    (h : σ.p true ^ 3 = 1 / 2) :
    FreeOrders (ExactCode σ (fun _ => id) K) ↔
      directPrice σ (fun _ => id) K = 0 ∧ RowPowers 2 K :=
  odd_half_orders_iff σ.push_id (fun _ _ _ a => a) (both_info σ) (by decide) h

/-- The sixth root retains the square-root ring at a positive inspection fraction. -/
example {σ : Law Bool} {D : Type} [Fintype D] {K : Rati.Learning.Channel Bool D ℝ}
    (h : σ.p true ^ 6 = 1 / 2) :
    FreeFraction (ExactCode σ (fun _ => id) K) ↔
      directPrice σ (fun _ => id) K = 0 ∧
        ∀ e y, Law.BitPoly.Value (σ.p true ^ 3) (K e y) :=
  half_fraction_iff (a := 1) σ.push_id (fun _ _ _ a => a) (both_info σ) (by decide) h

/-- A different tag can stop at exactly two positions. -/
example : ∃ σ τ : Law Bool, σ.p true ^ 3 = 1 / 2 ∧ τ.p true = 3 * σ.p true - 2 ∧
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      ExactCode σ (fun _ => id) (withTag σ id τ) n r 0 ↔ r ≤ 2 :=
  cube_two_exists

/-- One source and one binary tag for every prescribed positive cutoff. -/
example : ∃ σ : Law Bool, σ.p true ^ 3 = 1 / 2 ∧ ∀ r : ℕ,
    ∃ τ : Law Bool, τ.p true = Int.fract (Law.BitPoly.stepSize 3 r * σ.p true) ∧
      ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
        ExactCode σ (fun _ => id) (withTag σ id τ) n k 0 ↔ k ≤ r + 1 :=
  cube_hierarchy

open Polynomial Law.BitPoly in
/-- A separate integer derivative test for each row probability. -/
example {σ : Law Bool} {D : Type} [Fintype D] {K : Channel Bool D ℝ}
    {Q : ℤ[X]} (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (b : IsUnit (eval 1 Q)) (r : ℕ) :
    (∃ n : ℕ, 0 < n ∧ ExactCode σ (fun _ => id) K n (r + 1) 0) ↔
      directPrice σ (fun _ => id) K = 0 ∧ ∀ e d, OrderValue Q (σ.p true) r (K e d) :=
  bit_order_iff σ.push_id (fun _ _ _ a => a) (both_info σ) i z l b

open Polynomial Law.BitPoly in
/-- Every repeatable channel samples its entries in one intermediate field. -/
example {σ : Law Bool} {D : Type} [Fintype D] {K : Channel Bool D ℝ}
    {Q : ℤ[X]} (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (b : IsUnit (eval 1 Q)) :
    FreeOrders (ExactCode σ (fun _ => id) K) ↔
      (∃ m, ExactCode σ (fun _ => id) K (m + 1) 1 0) ∧
        ∀ e d, K e d ∈ repeatField (σ.p true) :=
  bit_repeat_field_iff σ.push_id (fun _ _ _ a => a) (both_info σ) i z l b

/-- Free copying at a positive fraction for the square root of half. -/
example {σ : Law Bool} (p : σ.p true ^ 2 = 1 / 2) :
    FreeFraction (ExactCode σ (fun _ => id) (withTag σ id σ)) :=
  square_fraction p

/-- Even one input word can limit how many outputs can be inspected. -/
example {σ : Law Bool} {n r t : ℕ} (p : σ.p true ^ 2 = 1 / 2)
    (v : ExactCode σ (fun _ => id) (withTag σ id σ) n r 0) (h : 2 * t ≤ r) :
    (∑ k ∈ Finset.range (t+1), n.choose k) ^ 2 ≤ 2 ^ n :=
  square_volume p v h

/-- Every channel is covered when the common bias has a rational power. -/
example {σ : Law Bool} {d : ℕ} {q : ℚ} (l : 0 < d) (h : σ.p true ^ d = q)
    {D : Type} [Fintype D] (K : Channel Bool D ℝ) :
    FreeFraction (ExactCode σ (fun _ => id) K) ↔ FreeOrders (ExactCode σ (fun _ => id) K) :=
  rational_power_fraction_iff σ.push_id (fun _ _ _ a => a) (both_info σ) l h

open Law.Marginal in
/-- The stronger conclusion for tags allows separate inspections of both words. -/
example {σ κ : Law Bool} (p : σ.p true ^ 6 = 1 / 2) :
    ShortSeeds σ κ ↔ ∀ d, Law.BitPoly.Value (σ.p true ^ 3) (κ.p d) :=
  half_short_iff (a := 1) (b := 3) (by decide) p

open Law.Marginal in
/-- The lower bound needs only the output law on small tuples. -/
example {D : Type} [Fintype D] [Nontrivial D] (κ : Law D) (σ : Law Bool) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r m : ℕ}, 2 ≤ r → r ≤ n →
      ∀ {f : (Fin m → Bool) → Fin n → D}, Tuples (σ.iid m) f κ id r →
        c * inspectionSize n r ≤ m :=
  seed_lower κ σ

open Polynomial Law.BitPoly Law.Marginal.Consensus in
/-- All product tests share one mixture and one radix, even when
the defining polynomial has several roots in the open unit interval. -/
example {σ : Law Bool} {D : Type} [Fintype D] {κ : Law D} {Q : ℤ[X]}
    (h : Bias Q (σ.p true)) (t : ∀ d, RepeatValue Q (σ.p true) (κ.p d)) :
    ∃ ρ : Interior Q → Law D, ∃ g : ℕ, 0 < g ∧ IsCoprime Q (C (g:ℤ)) ∧
      ∀ N : ℕ, 1 < N → g ∣ N → ProductGrid σ κ ρ N := by
  obtain ⟨P⟩ := h.profiles t
  exact ⟨P.law,P.product_grid⟩

/-- No rationality hypotheses on the channel or on the common bit. -/
example {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {σ : Law Bool}
    {x : Bool → E → X} {j : E → Bool} {K : Channel E D ℝ}
    (u : μ.Push σ j) (read : ∀ i, Function.FactorsThrough j (x i))
    (common : info μ x = μ.H j) :
    FreeFraction (ExactCode μ x K) ↔ FreeOrders (ExactCode μ x K) :=
  bit_fraction_iff u read common

open Law.Marginal in
/-- Arbitrarily high matching inspections already give optimal length
even for two independently chosen sets of inspected positions. -/
example {D : Type} [Fintype D] [Nontrivial D] {σ : Law Bool} {κ : Law D}
    (h : FreeOrders (ExactCode σ (fun _ => id) (withTag σ id κ))) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n →
      (∀ {m : ℕ} {f : (Fin m → Bool) → Fin n → D}, Tuples (σ.iid m) f κ id r →
        c * inspectionSize n r ≤ m) ∧
      (∃ m : ℕ, (m : ℝ) ≤ A * inspectionSize n r ∧
        ∃ f : (Fin m → Bool) → Fin n → D, SeparateTuples σ κ r r f) :=
  sharp_bit_seed_length h

/-- The equivalence holds for every fixed finite experiment, even
when no common statistic has been supplied. -/
example {E X D : Type} [Fintype E] [Fintype D] {μ : Law E}
    {x : Bool → E → X} {K : Channel E D ℝ} :
    FreeFraction (ExactCode μ x K) ↔ FreeOrders (ExactCode μ x K) :=
  finite_fraction_iff

example {E : Type} [Fintype E] {σ : Law E} :
    FreeFraction (ExactCode σ (fun _ => id) (withTag σ id σ)) ↔
      ∃ n : ℕ, 0 < n ∧ Supplies σ σ n 2 :=
  finite_copy_fraction_iff

open Law.Marginal in
/-- One isolated draw at each order suffices for all the short seeds. -/
example {E D : Type} [Fintype E] [Fintype D] {σ : Law E} {κ : Law D} :
    ShortSeeds σ κ ↔ ∀ r, ∃ (n : ℕ) (f : (Fin n → E) → D), IsolatedDraw σ κ r f :=
  finite_short_iff.trans tag_isolated_iff

open Law.Marginal.Arithmetic in
/-- The field depends on the common source alone. -/
example {J D : Type} [Fintype J] [Fintype D] [Nontrivial D] {σ : Law J} {κ : Law D} :
    FiniteDimensional ℚ (sourceField σ) ∧
      (FreeFraction (ExactCode σ (fun _ => id) (withTag σ id κ)) ↔
        Mixed σ ∧ Draws σ κ ∧ ∀ d, κ.p d ∈ sourceField σ) :=
  ⟨inferInstance,finite_tag_field_iff⟩

open Law.Marginal.Arithmetic in
/-- The same finite set of real embeddings tests every requested
tag. No ordinary finite-word draw is assumed. -/
example {J D : Type} [Fintype J] [Fintype D] [Nontrivial D] {σ : Law J} {κ : Law D} :
    (places σ).ncard ≤ Module.finrank ℚ (sourceField σ) ∧
      (FreeFraction (ExactCode σ (fun _ => id) (withTag σ id κ)) ↔ Mixed σ ∧
        ∀ d, κ.p d ∈ sourceRing σ ∧ ∃ a : κ.p d ∈ sourceField σ,
          ∀ ι ∈ places σ, 0 < ι ⟨κ.p d,a⟩) :=
  ⟨places_bound σ,finite_tag_places_iff⟩

open Law.Marginal.Arithmetic in
/-- A single repeatable nonconstant event suffices to recover the
field and its visible real embeddings from the attainable bits. -/
example {J : Type} [Fintype J] {σ : Law J} (a : (splitValues σ).Nonempty) :
    Subfield.closure (splitValues σ) = sourceField σ ∧
      ∀ i : sourceField σ →ₐ[ℚ] ℝ, i ∈ places σ ↔
        ∀ x : sourceField σ, x.val ∈ splitValues σ → i x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨split_field a,places_iff a⟩

open Law.Marginal.Arithmetic in
/-- With that one event the entrywise closure depends only on direct
price. The inspection fraction may change with the tolerance. -/
example {E J X D : Type} [Fintype E] [Fintype J] [Fintype D] {μ : Law E} {σ : Law J}
    {x : Bool → E → X} {j : E → J} {K : Channel E D ℝ}
    (u : μ.Push σ j) (read : ∀ i, Function.FactorsThrough j (x i))
    (common : info μ x = μ.H j) (a : (splitValues σ).Nonempty) :
    FractionLimit μ x K ↔ directPrice μ x K = 0 := by
  rw [fraction_limit_iff u read common, and_iff_left (.inr a)]

open Law.Marginal.Arithmetic in
/-- For any fixed inspection order from two on, use a separate
integer polynomial for each entry of the requested tag law. -/
example {J D : Type} [Fintype J] [Fintype D] {σ : Law J} {κ : Law D}
    (m : Mixed σ) {r : ℕ} (l : 1 ≤ r) :
    (∃ n : ℕ, 0 < n ∧ Supplies σ κ n (r+1)) ↔
      ∀ d, ∃ P : MvPolynomial J ℤ, Jet.Contact σ.p.prob (r+1) (κ.p d) P ∧
        ∀ y ∈ Jet.locus σ, 0 < Jet.substitute y P :=
  finite_tag_order_iff m (.inl l)

open Law.Marginal.Arithmetic in
/-- No mixing hypothesis for signed conditional means. -/
example {J : Type} [Fintype J] (σ : Law J) :
    signedRing σ 0 = sourceRing σ ∧ Antitone (signedRing σ) ∧
      (⨅ r, signedRing σ r) = sourceRing σ ⊓ (sourceField σ).toSubring :=
  ⟨signedRing_zero σ,signedRing_anti σ,signed_intersection σ⟩

open Law.Marginal.Arithmetic in
/-- Every positive finite stage has the same number field. The
additive quotient of the algebraic part by that stage is finite. -/
example {J : Type} [Fintype J] (σ : Law J) {r : ℕ} (l : 1 ≤ r) :
    FiniteDimensional ℚ (algebraicField σ) ∧
      Subfield.closure (signedRing σ r : Set ℝ) = algebraicField σ ∧
      (signedClasses σ r).Finite :=
  ⟨inferInstance,signed_field σ l,signed_classes_finite σ r⟩

open Law.Marginal.Arithmetic in
/-- With algebraic letter masses, failure to copy on a pair gives
arbitrarily high finite cutoffs on the same mixed source. -/
example {J : Type} [Fintype J] [Nontrivial J] {σ : Law J}
    (m : Mixed σ) (a : ∀ i, IsAlgebraic ℚ (σ.p i)) :
    (¬ ∃ n, 0 < n ∧ Supplies σ σ n 2) ↔
      ∀ k : ℕ, ∃ t : ℕ, k < t ∧ (cutoffBits σ t).Nonempty :=
  fails_copy_iff_high_cutoffs m a

/-- On the cubic source, every open interval of biases contains
tags with every positive cutoff. The fair bias itself is repeatable. -/
example : ∃ σ : Law Bool, σ.p true ^ 3 = 1 / 2 ∧
    FreeFraction (ExactCode σ (fun _ => id) (withTag σ id (Law.uniformOn Bool))) ∧
    ∀ (r : ℕ) (V : Set ℝ), IsOpen V → (V ∩ Set.Ioo (0 : ℝ) 1).Nonempty →
      (V ∩ cutoffBits σ (r+1)).Nonempty := by
  obtain ⟨σ,h,d⟩ := cube_dense
  exact ⟨σ,h,(cube_gap h).1,d⟩

open Rati.Learning.Classification in
/-- A three-way question on a tag, inside any open bias window.
The uniform success is one third. Pointwise one can beat one third
eventually, but even eventual half success is impossible. -/
example : ∃ σ : Law Bool, σ.p true ^ 3 = 1 / 2 ∧
    ∀ V : Set ℝ, IsOpen V → (V ∩ Set.Ioo (0 : ℝ) 1).Nonempty →
      let s : Finset (WithTop ℕ) := {0,1,⊤}
      let K := menuSamples σ V s
      let f := menuLabel σ V s
      (∀ (N : ℕ) (b : ℝ), (∃ C : Rule (Fin N → Bool) (WithTop ℕ),
        UniformSuccess K f C b) ↔ b ≤ 1 / 3) ∧
      Beats K f 2 ∧ ¬ ∃ D, EventuallyHalf K f D := by
  obtain ⟨σ,h,m,all⟩ := cube_menu
  refine ⟨σ,h,?_⟩
  intro V ho hn
  let s : Finset (WithTop ℕ) := {0,1,⊤}
  have hs : (s : Set (WithTop ℕ)) ⊆ Set.range (tagOrder σ) := fun k _ => all k
  have h3 : s.card = 3 := by decide
  refine ⟨fun N b => ?_,order_exceptions σ (orderMenu_inside σ V s) id,?_⟩
  · simpa only [h3,Nat.cast_ofNat] using menu_uniform m ho hn hs (by decide) N b
  · intro half
    have hz : (0 : WithTop ℕ) ∈ s := by decide
    obtain ⟨a,b,hab⟩ := ((menu_half_iff m ho hn hs).mp half).resolve_left (not_not.mpr hz)
    have sub : s ⊆ ({a,b} : Finset (WithTop ℕ)) := by
      intro k hk
      simpa using hab hk
    have le := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    simp [h3] at le

open Rati.Learning.Classification in
/-- At the same cubic source, two revisable guesses work almost surely.
With a lifetime error budget of 1/32, even reaching some nonempty finite
list has probability at most 1/32. -/
example : ∃ σ : Law Bool, σ.p true ^ 3 = 1 / 2 ∧
    let K := menuSamples σ Set.univ Set.univ
    let f := menuLabel σ Set.univ Set.univ
    (∃ S : Reports Bool (Finset (WithTop ℕ)), (∀ n w, (S n w).card ≤ 2) ∧ Recovers K f S) ∧
    ∀ C : Regions Bool (WithTop ℕ), Confidence K f C (1/32) → ∀ x,
      (K x).stream.real {z | ∃ n,
        (C n (Rati.Learning.ProbDist.samplePrefix n z)).Nonempty ∧
        (C n (Rati.Learning.ProbDist.samplePrefix n z)).Finite} ≤ 1/32 := by
  obtain ⟨σ,h,m,all⟩ := cube_menu
  refine ⟨σ,h,menu_two σ _ _,fun C hc x => ?_⟩
  exact menu_finite_limit m isOpen_univ ⟨1/2,Set.mem_univ _,by constructor <;> norm_num⟩
    (fun k _ => all k) Set.infinite_univ hc x

open Law.Marginal.Arithmetic in
/-- Agreement with the signed equations at every order can coexist
with the impossibility of even one ordinary event. -/
example : ∃ (σ : Law Bool) (q : ℝ), q ∈ Set.Ioo (0 : ℝ) 1 ∧
    (∀ r, Signed σ r q) ∧ ¬ Positive σ q ∧ ∀ n, ¬ σ.IsolatedEvent n 0 q := by
  obtain ⟨σ,q,_,_,l,_,_,_,_,s,_,h,t⟩ := sign_gap
  exact ⟨σ,q,l,s,h,fun n => t n 0⟩

open Law.Marginal.Arithmetic in
example {E : Type} [Fintype E] {σ : Law E} {n : ℕ} (l : 1 < n) :
    σ.DrawsUniform n ↔ Mixed σ ∧ (n : ℝ)⁻¹ ∈ sourceRing σ :=
  uniform_iff σ l

/-- Just one successful pair of inspections forces algebraicity
of all channel entries, even when the source is transcendental. -/
example {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {x : Bool → E → X}
    {K : Channel E D ℝ} {n : ℕ} (l : 0 < n) (a : ExactCode μ x K n 2 0) (e : E) (d : D) :
    IsAlgebraic ℚ (K e d) :=
  a.algebraic l le_rfl e d

/-- One countable exceptional set works at all lengths and orders
from two onwards, even if the target law varies. -/
example {E : Type} [Fintype E] (σ : Law E) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ τ : Law Bool, τ.p true ∉ S →
      ∀ (D : Type) [Fintype D] (κ : Law D) (n r : ℕ), 0 < n → 2 ≤ r →
        (Supplies (σ.prod τ) κ n r ↔ Supplies σ κ n r) :=
  supplies_off_countable σ

/-- Copying and extracting a nontrivial uniform law are incomparable.
The cube root of half gives the other direction in `cube_gap`. -/
example : ∃ σ : Law Bool, FreeFraction (ExactCode σ (fun _ => id) (withTag σ id σ)) ∧
    (∀ n : ℕ, 1 < n → ¬ σ.DrawsUniform n) ∧
    ∀ n : ℕ, 0 < n → ∀ q : ℚ, σ.p true ^ n ≠ q := by
  obtain ⟨σ,_,z,h,_,u⟩ := quartic_gap
  exact ⟨σ,h,u,fun _ => quartic_no_power z⟩

end CondensationExamples.Words

namespace CondensationExamples.ParityWords
open Rati.Condensation.NoisyParity Rati.Condensation.NoisyParity.Words TwoReader Filter Topology

/-- Even optimized independent private masks on a single pair cost
strictly more than the limit for the original two instruments. -/
example (n : Noise) :
    Tendsto (fun k : ℕ => blockValue n.law NoisyParity.obs k / k) atTop (𝓝 (binaryRate n.p)) ∧
    binaryRate n.p < Masks.Priority.pinScore n := by
  refine ⟨?_,below_pin n⟩
  rw [← fair_mask_rate]
  exact block_limit _ _

/-- The limiting cost peaks strictly before the single-pair crossing. -/
example : peakNoise.p < Masks.Priority.star.p ∧
    binaryRate peakNoise.p = Real.log (tribonacci * (3-tribonacci) / 2) :=
  ⟨peak_before_star,peak_value⟩

/-- The shared message alone can have any limiting prediction error
in this interval at optimal cost. The readers with their private
records still recover the entire words exactly. -/
example (n : Noise) (t : ℝ) : LimitError n t ↔ n.p ≤ t ∧ t ≤ 1/2 :=
  limit_error_iff n t

/-- Different targets for the two Bayes errors are impossible. -/
example (n : Noise) (t : Bool → ℝ) :
    LimitErrors n t ↔ t false = t true ∧ n.p ≤ t false ∧ t false ≤ 1/2 :=
  limit_errors_iff n t

/-- A list of additive tests can be chosen after fixing the informative
encoder. The region over all codes is that of one randomized decision
from the bit in the limiting formula. -/
example (n : Noise) {A J : Type} [Finite A] [Finite J]
    (loss : J → Bool × Bool → A → ℝ) (t : J → ℝ) :
    Playable (Masks.square n) read loss (binaryRate n.p) t ↔ ViaBit n loss t :=
  playable_via_bit n loss t

/-- Always predicting agreement is asymptotically optimal, even with
access to the whole common message. -/
example (n : Noise) :
    IsLeast {t | Playable (Masks.square n) read (fun _ : Unit => noiseLoss)
      (binaryRate n.p) (fun _ => t)} n.p :=
  noise_error n

open Distortion

/-- The same operational price for prediction or pooled conditional
entropy. In particular there is a unique accuracy frontier. -/
example (n : Noise) {t v : ℝ} (ht : t ∈ Set.Icc 0 n.p) :
    (Predictable n v t ↔ cost n.p t ≤ v) ∧ (Predictable n v t ↔ Compressible n v t) :=
  ⟨cost_iff n ht.1,prediction_iff_entropy ht⟩

/-- At any positive error budget a fixed word length leaves a
strict gap, uniformly over all private refinements at fixed information. -/
example (n : Noise) {k : ℕ} {t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    ∃ ε : ℝ, 0 < ε ∧ Floor n k t (k * cost n.p t + ε) :=
  uniform_gap n ht hk

/-- One shared word can strictly improve the cost per pair and the
predictability of both bits over every optimal single-pair record. -/
example (n : Noise) :
    ∃ t ∈ Set.Icc 0 n.p, t < onePairFloor n ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, Code n k t (k * (Masks.optimum n - δ)) :=
  dominates n

/-- Already at length two, the same binary mask law on both sides
suffices. The comparison includes the better reader at the tie. -/
example (n : Noise) : Double.Improves n := Double.improves n

/-- Without any masks, four labels at length two match the gate's
error and save a strictly positive amount of entropy. -/
example (n : Noise) :
    Double.fee n.p < Real.binEntropy n.p ∧
      ∀ i, ((Masks.square n).iid 2).mistakes (words 2 read i) Double.encode
        Double.forecast = n.p :=
  (Double.gate_comparison n).2

/-- What price for mistakes is needed before it pays to do better
than the most informative construction at the free rate? -/
example (n : Noise) {w : ℝ} (h : 0 ≤ w) :
    Distortion.target n.p w = n.p ↔ w ≤ Real.log ((2-3*n.p)/(1-n.p)) :=
  target_free n h

open Masks.Priority in
example : Distortion.cost star.p (star.p/2) ∈ Set.Ioo (0.16044187554685 : ℝ) 0.16044187554686 :=
  gate_at_star

open Silence Masks.Weak

/-- At the same noise, the three choices for private masks first allow
a gain over silence at three different word lengths. -/
example (k : ℕ) :
    (blockValue (Masks.square demo) read k < k * information demo ↔ 19 ≤ k) ∧
    (fairBits 1 k < k * information demo ↔ 18 ≤ k) ∧
    (fairBits k k < k * information demo ↔ 10 ≤ k) :=
  ⟨no_masks k,one_fair_bit k,fair_bit_per_position k⟩

/-- The inexpensive test uses only the smallest report probability.
When its first positive result is j ≥ 18, the true cutoff is j or j−1. -/
example (n : Noise) {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V) :
    ∃ i, First n (Silence.value n α β) i ∧
      WithinOne (fun k => normalized n k (rarest α β k)) i := by
  obtain ⟨i,h,_⟩ := masked_first_length n α β
  exact ⟨i,h,masked_estimate h⟩

/-- The uncertainty in the unmasked transition at
k(2ᵏ I − log 2) = 1 shrinks faster than every inverse power of k. -/
example (d : ℕ) :
    Tendsto (fun k : ℕ => (k:ℝ)^d * Silence.width k) atTop (𝓝 0) :=
  width_rapid d

open Rati.Learning in
/-- Choose four binary bets before learning the size or the entries
of the candidate experiment. They suffice for exact comparison. -/
example (n : Noise) :
    ∃ u : Bool × Bool → Bool × Bool → Bool → ℝ,
      (∀ i, (bitChannel n).optimum (u i) = 0) ∧
      ∀ {A : Type} [Fintype A] (M : Channel (Bool × Bool) A ℝ),
        (bitChannel n).BlackwellDominates M ↔ ∀ i, M.optimum (u i) ≤ 0 :=
  (bit_complete n).state_tests_iff

/-- One simulator covers every decision at the sampled pair. In the
other direction the whole message recovers the fair bit exactly. -/
example (n : Noise) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      ∃ s : (Fin k → Triple) → Fin k → Bool,
        objective ((triple n).iid k) (fun i => words k read i ∘ Law.word k source) s ≤
          k * binaryRate n.p + Law.overhead 8 2 k ∧
        (((triple_push n).iid k).withIndex s).BlackwellDominates (bitChannel n) ∧
        (bitChannel n).Simulates (((triple_push n).iid k).withIndex s) ε :=
  universal_experiment n e

open Rati.Learning TwoReader.Experiment in
/-- A randomized readout of the fair bit and the entire public
observation simulate one another exactly. Only the price has slack. -/
example (n : Noise) {A : Type} [Fintype A] [Nonempty A]
    (G : Channel Bool A ℝ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      Code (Masks.square n) read (G.comp (bitChannel n)) k (binaryRate n.p + ε) 0 0 :=
  (exact_radius n _).mp (Channel.deficiency_zero.mpr ⟨G,rfl⟩).le _ e

open Rati.Learning TwoReader.Experiment in
/-- Simultaneous exact views on all tuples of up to r(k) distinct
positions, for any positive sublinear order r. -/
example (n : Noise) {A : Type} [Fintype A] (G : Channel Bool A ℝ) {ε : ℝ} (e : 0 < ε)
    (r : ℕ → ℕ) (a : ∀ᶠ k in atTop, 1 ≤ r k)
    (b : Tendsto (fun k => (r k : ℝ) / (k : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ExactCode (Masks.square n) read (G.comp (bitChannel n)) k (r k)
      (binaryRate n.p + ε) :=
  (exact_of_bit n _ ⟨G,rfl⟩).vanishing e r a b

open Rati.Learning TwoReader.Experiment in
/-- The best simultaneous error for a proposed experiment, even
with fresh private masks of arbitrary size at every length. -/
example (n : Noise) {A : Type} [Fintype A] [Nonempty A]
    (K : Channel (Bool × Bool) A ℝ) {a : ℝ}
    {U V : ℕ → Type} [∀ k, Fintype (U k)] [∀ k, Fintype (V k)]
    (α : ∀ k, Law (U k)) (β : ∀ k, Law (V k)) :
    (bitChannel n).deficiency K ≤ a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      CodeOn (((Masks.square n).iid k).prod_fst ((α k).prod (β k))) (masked (words k read)) K
        (binaryRate n.p + ε) a a :=
  exact_masked_radius n K α β

/-- Silence against every joint decision is possible precisely up to
sublinear size. The message law stays fixed under every assignment
to each tuple, even at finite length. -/
example (n : Noise) (r : ℕ → ℕ) (b : ∀ᶠ k in atTop, 1 ≤ r k ∧ r k ≤ k) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, Words.Order.SilentCode n k (r k)
        (binaryRate n.p + ε)) ↔
      Tendsto (fun k => (r k : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
  Words.Order.silent_order_iff n r b

open Rati.Learning TwoReader.Experiment in
/-- The channel obstruction and the size obstruction are separate.
Arbitrary independent private tapes change neither condition. -/
example (n : Noise) {A : Type} [Fintype A] [Nonempty A] (K : Channel (Bool × Bool) A ℝ)
    (r : ℕ → ℕ) (b : ∀ᶠ k in atTop, 1 ≤ r k ∧ r k ≤ k)
    {U V : ℕ → Type} [∀ k, Fintype (U k)] [∀ k, Fintype (V k)]
    (α : ∀ k, Law (U k)) (β : ∀ k, Law (V k)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ExactCodeOn (((Masks.square n).iid k).prod_fst ((α k).prod (β k)))
        (masked (words k read)) K (r k) (binaryRate n.p + ε)) ↔
      (bitChannel n).BlackwellDominates K ∧
        Tendsto (fun k => (r k : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
  exact_masks_order_iff n K r b α β

open Rati.Learning TwoReader.Experiment in
/-- The extra price per pair of exact product copies of the best public
bit has order √(r/k) for every 2 ≤ r ≤ k. The same constants work for
arbitrary independent private tapes. -/
example (n : Noise) :
    ∃ C : ℝ, 0 < C ∧ 0 < Words.Order.lower n ∧ ∀ k r : ℕ, 2 ≤ r → r ≤ k →
      ∀ {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V),
      ExactCodeOn (((Masks.square n).iid k).prod_fst (α.prod β))
        (masked (words k read)) (bitChannel n) r (binaryRate n.p + C * √((r:ℝ)/k)) ∧
      ∀ {v : ℝ}, ExactCodeOn (((Masks.square n).iid k).prod_fst (α.prod β))
        (masked (words k read)) (bitChannel n) r v →
        binaryRate n.p + Words.Order.lower n * √((r:ℝ)/k) ≤ v :=
  exact_masks_root n _ rfl

open Real TwoReader.Experiment in
/-- At order one the surcharge grows logarithmically. Matching bounds
hold simultaneously on every single position, including length one. -/
example (n : Noise) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 0 < k →
      ExactCode (Masks.square n) read (bitChannel n) k 1
        (binaryRate n.p + C * ((1 + log k) / k)) ∧
      ∀ {v : ℝ}, ExactCode (Masks.square n) read (bitChannel n) k 1 v →
        binaryRate n.p + c * ((1 + log k) / k) ≤ v := by
  obtain ⟨c,C,u,w,h⟩ := exact_finite_price n (bitChannel n) rfl
  refine ⟨c,C,u,w,fun k e => ?_⟩
  simpa only [Words.Order.overhead,↓reduceIte] using h k 1 le_rfl e

open Real in
/-- Dropping every condition on the meaning of the public message
still leaves a logarithmic total cost above the asymptotic line. -/
example (n : Noise) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 0 < k →
      blockValue (Masks.square n) read k - k * binaryRate n.p ∈
        Set.Icc (c * (1 + log k)) (C * (1 + log k)) :=
  block_length n

open Real in
/-- Neither tape law nor alphabet has to stay fixed as the length changes. -/
example (n : Noise) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 0 < k →
      ∀ {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V),
      (((Masks.square n).iid k).prod (α.prod β)).bestExcess (masked (words k read)) -
        k * binaryRate n.p ∈ Set.Icc (c * (1 + log k)) (C * (1 + log k)) :=
  masked_length n

open Rati.Learning TwoReader.Experiment Law.Marginal in
/-- A fixed public experiment inequivalent to the bit incurs at least
order r log(ek/r) total overhead for exact views up to order r. -/
example (n : Noise) {D : Type} [Fintype D] (K : Channel (Bool × Bool) D ℝ)
    (e : K.decisions ≠ (bitChannel n).decisions) :
    ∃ c : ℝ, 0 < c ∧ ∀ k r : ℕ, 1 ≤ r → r ≤ k → ∀ {v : ℝ},
      ExactCode (Masks.square n) read K k r v →
        binaryRate n.p + c * modulus (r / (k : ℝ)) ≤ v := by
  obtain ⟨c,b,l⟩ := Words.Latent.lower n e
  exact ⟨c,b,fun _ _ u t _ a => l.plain n a u t⟩

open Rati.Learning TwoReader.Experiment Law.Marginal in
/-- A strict garbling achieves the converse at every length and order.
The constants work simultaneously for all finite private mask laws. -/
example (n : Noise) {D : Type} [Fintype D] (K : Channel (Bool × Bool) D ℝ)
    (g : (bitChannel n).BlackwellDominates K) (e : K.decisions ≠ (bitChannel n).decisions) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k r : ℕ, 1 ≤ r → r ≤ k →
      ∀ {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V),
      ExactCodeOn (((Masks.square n).iid k).prod_fst (α.prod β))
        (masked (words k read)) K r (binaryRate n.p + C * modulus (r / (k : ℝ))) ∧
      ∀ {v : ℝ}, ExactCodeOn (((Masks.square n).iid k).prod_fst (α.prod β))
        (masked (words k read)) K r v →
        binaryRate n.p + c * modulus (r / (k : ℝ)) ≤ v :=
  exact_masks_strict_price n K g e

open Law.Marginal in
/-- The entire message can hide every choice of r pairs at this price. -/
example (n : Noise) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k r : ℕ, 1 ≤ r → r ≤ k →
      Words.Order.SilentCode n k r (binaryRate n.p + C * modulus (r / (k : ℝ))) ∧
      ∀ {v : ℝ}, Words.Order.SilentCode n k r v →
        binaryRate n.p + c * modulus (r / (k : ℝ)) ≤ v :=
  Words.Order.silent_price n

open Rati.Learning TwoReader.Experiment in
/-- Any finite public experiment. The two Blackwell comparisons select
the order of the finite surcharge. Neither alphabet size nor zeros in
the target restrict this statement. -/
example (n : Noise) {D : Type} [Fintype D] (K : Channel (Bool × Bool) D ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k r : ℕ, 1 ≤ r → r ≤ k →
      ExactCode (Masks.square n) read K k r (binaryRate n.p + C * priceScale n K k r) ∧
      ∀ {v : ℝ}, ExactCode (Masks.square n) read K k r v →
        binaryRate n.p + c * priceScale n K k r ≤ v :=
  public_price_plain n K

open Rati.Learning TwoReader.Experiment in
/-- The lower bound is uniform in the target and the tolerated
forward error. The reverse error can be arbitrary. -/
example (n : Noise) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Type} [Fintype D] [Nonempty D] (K : Channel (Bool × Bool) D ℝ)
      {k : ℕ} [NeZero k] {v ε η : ℝ}, Code (Masks.square n) read K k v ε η →
        (max ((bitChannel n).deficiency K - ε) 0)^2 ≤ C * (v - binaryRate n.p) := by
  obtain ⟨C,u,a⟩ := Words.Distance.controls n
  exact ⟨C,u,fun _ => fun {_} [_] {_ _ _} h => a.code n u h⟩

namespace PublicDecisions
open Public Rati.Learning

private noncomputable def fifth : Noise := ⟨1 / 5,by norm_num,by norm_num⟩
private theorem sixth : (1 : ℝ) / 6 ∈ Set.Icc 0 (1 / 2 : ℝ) := by norm_num
private theorem fourteenth : (1 : ℝ) / 14 ∈ Set.Icc 0 (1 / 2 : ℝ) := by norm_num

/-- No price assumption. A single parity guess and the five actions of
docs/CONDENSATION_TRANSFER.md test the whole experiment. -/
example {Y : Type} [Fintype Y] [Nonempty Y] (K : Channel (Bool × Bool) Y ℝ) :
    (bitChannel fifth).decisions = K.decisions ↔
      K.bayesValue (prior fifth) (Audit.test fifth) ≤ 7 / 10 ∧
      4 / 5 ≤ K.bayesValue (prior fifth) (predict false) := by
  rw [Audit.exact fifth false]
  norm_num [fifth]

/-- A table score at most 0.71 caps every advantage over the reference
at 7/90. Four outputs already suffice to attain that bound. -/
example :
    (∀ {Y : Type} [Fintype Y] [Nonempty Y] (K : Channel (Bool × Bool) Y ℝ),
      K.bayesValue (prior fifth) (Audit.test fifth) ≤ 71 / 100 →
        (bitChannel fifth).deficiency K ≤ 7 / 90) ∧
    ∃ K : Channel (Bool × Bool) (Fin 4) ℝ,
      K.bayesValue (prior fifth) (Audit.test fifth) = 71 / 100 ∧
        (bitChannel fifth).deficiency K = 7 / 90 := by
  have c : Audit.scale fifth = 70 / 9 := by
    rw [Audit.low fifth (by norm_num [fifth])]
    norm_num [Audit.first, Audit.ratio, agreementFlip, fifth]
  have b : Audit.base fifth = 7 / 10 := by norm_num [Audit.base, fifth]
  constructor
  · intro Y _ _ K h
    have u := Audit.power fifth K
    rw [c, b] at u
    linarith only [u, h]
  obtain ⟨K, e, f⟩ := Audit.Witness.sharp fifth (x := 1 / 100) (by
    norm_num [Audit.Witness.limit, Audit.ratio, agreementFlip, fifth])
  rw [b] at e
  rw [c] at f
  exact ⟨K, by linarith only [e], by linarith only [f]⟩

/-- A single score suffices inside the limiting family. -/
example {Y : Type} [Fintype Y] [Nonempty Y] (K : Channel (Bool × Bool) Y ℝ)
    (h : Available fifth K) :
    K.BlackwellDominates (bitChannel fifth) ↔
      K.bayesValue (prior fifth) (predict true) = 4 / 5 := by
  rw [recovers_iff fifth h true,shortfall,sub_eq_zero,eq_comm]
  norm_num [fifth]

/-- At 70% accuracy, the sharp worst losses to the full reference
are 3/22 at the source prior and 3/16 when the prior may change. -/
example {Y : Type} [Fintype Y] [Nonempty Y] (K : Channel (Bool × Bool) Y ℝ)
    (h : Available fifth K) (e : K.bayesValue (prior fifth) (predict true) = 7 / 10) :
    (3 / 22 : ℝ) ∈ upperBounds (K.gains (bitChannel fifth) (prior fifth).prob) ∧
      K.deficiency (bitChannel fifth) ≤ 3 / 16 := by
  have a : shortfall fifth true K = 1 / 10 := by rw [shortfall,e]; norm_num [fifth]
  have b := source_transfer fifth h true
  have c := (Public.transfer fifth h true).2
  rw [a] at b c
  have l : priorCeiling fifth (1 / 10) = 3 / 22 := by
    norm_num [priorCeiling,ceiling,Rati.Math.Tent.meeting,span,room,fifth,max_def]
  rw [l] at b
  refine ⟨b,?_⟩
  have r : ceiling fifth (1 / 10) = 3 / 20 := by
    norm_num [ceiling,Rati.Math.Tent.meeting,span,fifth]
  rw [r,show fifth.p = 1 / 5 from rfl] at c
  linarith only [c]

/-- Flip with probability 1/6 or erase with probability 1/3.
Both attainable observations predict either bit with 70% accuracy.
A third action increases the largest gain from 1/18 to 1/15. -/
private theorem equal_accuracy :
    let K := noisy fifth sixth
    let L := missing fifth sixth
    Available fifth K ∧ Available fifth L ∧ L.BlackwellDominates K ∧
      (∀ i, K.bayesValue (prior fifth) (predict i) = 7 / 10 ∧
        L.bayesValue (prior fifth) (predict i) = 7 / 10) ∧
      IsGreatest (values fifth Bool K L) (1 / 18) ∧
      IsGreatest (values fifth (Option Bool) K L) (1 / 15) ∧
      IsGreatest (K.gains L (prior fifth).prob) (1 / 15) := by
  have b : binaryValue fifth (1 / 6) (1 / 6) = 1 / 18 := by
    rw [equal_value fifth sixth]
    norm_num [advantage,charge,room,span,fifth]
  have d : advantage fifth (1 / 6) (1 / 6) = 1 / 15 := by norm_num [advantage,span,fifth]
  rw [← b,← d]
  have g := Public.full fifth sixth sixth
  refine ⟨noisy_available _ _,missing_available _ _,simulate_noisy _ _,?_,
    binary _ _ _,⟨ternary _ _ _,fun _ h => g.2 (Public.subset _ _ h)⟩,g⟩
  intro i
  rw [noisy_accuracy,missing_accuracy]
  norm_num [span,fifth]

/-- With erasure probability 1/7 the additive gap is as large
as possible among all pairs of attainable observations. -/
example :
    IsGreatest (losses fifth) (1 / 70) ∧
    advantage fifth (1 / 6) (1 / 14) - binaryValue fifth (1 / 6) (1 / 14) = 1 / 70 ∧
    (missing fifth fourteenth).BlackwellDominates (noisy fifth sixth) := by
  refine ⟨?_,?_,ordered _ _ _ (by norm_num)⟩
  · have h := sharp_bonus fifth
    rw [bonus_eq] at h
    norm_num [fifth] at h
    exact h
  norm_num [advantage,binaryValue,charge,room,span,fifth,edgeValue]

open Real Rati.Learning TwoReader.Experiment

private theorem log_bound {x : ℝ} (h : 0 < x) (k : ℕ) (u : x ≤ 2 ^ k) :
    log x ≤ (k:ℝ) * 0.6932 :=
  (log_le_log h u).trans ((log_pow _ _).trans_le
    (mul_le_mul_of_nonneg_left Masks.Weak.ln_two.2 (Nat.cast_nonneg k)))

private theorem finite_price (d : ℕ) (l : d ≤ 3) :
    Experiment.penalty 4 d 250000 ≤ (250000:ℕ) * (0.0065:ℝ) := by
  have le : supportSize 4 d ≤ 56 := by unfold supportSize; omega
  refine (totalCost_mono le le_rfl).trans
    ((totalCost_bound 56 4 250000 1 250000 4 (by decide) (by decide)).trans ?_)
  push_cast
  linarith only [log_bound (x := 250000+1) (by norm_num) 18 (by norm_num),
    log_bound (x := 1+8*(2+4)) (by norm_num) 6 (by norm_num),
    log_bound (x := 4+1) (by norm_num) 3 (by norm_num)]

/-- These are the two complete public messages at a specified finite
length. The binary prediction accuracies now lie in a short interval.
One three-action task gains at least 1/500 more than every binary task. -/
example :
    ∃ (S T : Type) (_ : Fintype S) (_ : Fintype T)
        (P : Channel (Bool × Bool) (S × Fin 250000) ℝ)
        (Q : Channel (Bool × Bool) (T × Fin 250000) ℝ),
      Published (Masks.square fifth) read 250000 (binaryRate fifth.p + 0.0065) P ∧
      Published (Masks.square fifth) read 250000 (binaryRate fifth.p + 0.0065) Q ∧
      Separation fifth P Q (1 / 500) ∧ ∀ i,
        P.bayesValue (prior fifth) (predict i) ∈ Set.Icc 0.70 0.705 ∧
        Q.bayesValue (prior fifth) (predict i) ∈ Set.Icc 0.70 0.705 := by
  obtain ⟨a,c,_,r,h,t,_⟩ := equal_accuracy
  have l : rewardError (Fintype.card Bool) 250000 ≤ 0.0041 := by
    rw [rewardError,sqrt_le_iff]
    norm_num [leakage,Law.alphabetLoss]
    linarith only [log_bound (x := 4) (by norm_num) 2 (by norm_num)]
  have u : rewardError (Fintype.card (Option Bool)) 250000 ≤ 0.005 := by
    rw [rewardError,sqrt_le_iff]
    norm_num [leakage,Law.alphabetLoss]
    linarith only [log_bound (x := 4) (by norm_num) 2 (by norm_num)]
  obtain ⟨S,T,j,m,P,Q,p,q,s,g⟩ := finite_separation fifth 250000 a c h.2 t.1 (g := 1 / 500)
    (by linarith only [l,u]) (finite_price _ (by simp)) (finite_price _ (by simp))
  refine ⟨S,T,j,m,P,Q,p,q,s,fun i => ?_⟩
  obtain ⟨v,w⟩ := g i
  rw [(r i).1] at v
  rw [(r i).2] at w
  exact ⟨⟨by linarith only [v.1],by linarith only [v.2,l]⟩,
    ⟨by linarith only [w.1],by linarith only [w.2,u]⟩⟩

/-- Even when the observation alphabets grow with block length,
the sharp limiting loss from using two actions is 1/70. -/
example : IsGreatest (premia fifth) (1 / 70) := by
  have h := operational fifth
  rw [bonus_eq] at h
  norm_num [fifth] at h
  exact h

/-- Exact accuracy and decision gains, now for two entire messages
of the same length. The cutoff depends on the price allowance. -/
example {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      ∃ (S T : Type) (_ : Fintype S) (_ : Fintype T)
          (P : Channel (Bool × Bool) (S × Fin k) ℝ)
          (Q : Channel (Bool × Bool) (T × Fin k) ℝ),
        Published (Masks.square fifth) read k (binaryRate fifth.p + ε) P ∧
        Published (Masks.square fifth) read k (binaryRate fifth.p + ε) Q ∧
        (∀ i, P.bayesValue (prior fifth) (predict i) = 7 / 10 ∧
          Q.bayesValue (prior fifth) (predict i) = 7 / 10) ∧
        IsGreatest (values fifth Bool P Q) (1 / 18) ∧
        IsGreatest (values fifth (Option Bool) P Q) (1 / 15) ∧
        IsGreatest (P.gains Q (prior fifth).prob) (1 / 15) := by
  obtain ⟨a,c,_,r,h,t,d⟩ := equal_accuracy
  filter_upwards [exact_pair fifth a c e] with k w i
  obtain ⟨S,T,j,m,P,Q,p,q,f,g⟩ := w
  refine ⟨S,T,j,m,P,Q,p,q,?_,?_⟩
  · intro l
    rw [Channel.bayes_of_decisions f,Channel.bayes_of_decisions g]
    exact r l
  rw [values_of_decisions fifth Bool f g,values_of_decisions fifth (Option Bool) f g,
    Channel.gains_of_decisions f g]
  exact ⟨h,t,d⟩

end PublicDecisions

end CondensationExamples.ParityWords

namespace CondensationExamples.Perturbation
open Rati.Condensation.NoisyParity

noncomputable def onePercent : Noise := ⟨1 / 100, by norm_num, by norm_num⟩

example : ¬ HasPerfect NoisyParity.obs onePercent.law := onePercent.no_perfect

example : energy onePercent.graph signal = 396 / 10000 := by
  rw [Noise.signal_energy]
  norm_num [onePercent]

example : onePercent.law.regret left Prod.snd NoisyParity.bit Noise.reward id = 1 / 100 := by
  rw [Noise.restoration, Noise.bit_error]
  rfl

example : onePercent.law.disagreement left Prod.snd = 198 / 10000 := by
  rw [Noise.disagreement]
  norm_num [onePercent]

example : onePercent.law.score slots Finset.univ =
    onePercent.law.joint NoisyParity.obs Finset.univ := onePercent.score_total

example : onePercent.law.Transfers left Prod.snd
    (1 - Real.exp (-(onePercent.law.score slots {true} - onePercent.law.H Prod.snd))) := by
  apply Law.translate_given
  rw [Noise.score_right, Noise.entropy]

end CondensationExamples.Perturbation

namespace CondensationExamples.Optimization
open Rati.Condensation.NoisyParity TwoReader

/-- The same hidden entropy is added to each coordinate of tension. -/
example {E X S : Type} [Fintype E] (μ : Law E) (x : Bool → E → X) (s : E → S) :
    worst μ x (raw x s) = tension μ x s + μ.given s (reports x) :=
  (raw_worst μ x s).trans (objective_eq_tension μ x s)

/-- The two earlier constructions can both lose to a genuinely randomized bit. -/
example (n : Noise) (low : Real.binEntropy (n.p / 2) < Real.log 2 - Real.binEntropy n.p) :
    ∃ μ : Law (NoisyParity.World × Bool),
      let x := fun i => NoisyParity.obs i ∘
        (Prod.fst : NoisyParity.World × Bool → NoisyParity.World)
      let s := fun w : NoisyParity.World × Bool => tie w.1 w.2
      μ.Push n.law Prod.fst ∧ ¬ Function.FactorsThrough s Prod.fst ∧
      Decodes x (raw x s) ∧
      worst μ x (raw x s) < min (worst n.law NoisyParity.obs slots)
        (worst n.law NoisyParity.obs (part NoisyParity.obs)) := by
  obtain ⟨μ, h⟩ := n.randomized (1 / 2) (by norm_num) (by norm_num)
  refine ⟨μ, h.push, Noise.genuinely_random, raw_decodes _ _, ?_⟩
  rw [h.cost, n.fair_cost, n.original_cost, n.constant_cost]
  exact lt_min (Real.binEntropy_strictMonoOn
    ⟨by linarith [n.pos], by linarith [n.small]⟩
    ⟨n.pos.le, by linarith [n.small]⟩ (by linarith [n.pos])) low

/-- Every genuinely randomized tie loses strictly to the optimum. -/
theorem tie_strict (n : Noise) (q : ℝ) (hq : 0 < q) (hu : q < 1) :
    n.target < tieCost n.p q := by
  obtain ⟨μ, h⟩ := n.randomized q hq hu
  rw [← h.cost]
  apply strict_of_random h.push (raw_decodes _ _) Finset.univ_nonempty
  intro det
  apply Noise.genuinely_random
  intro u v he
  simpa [raw] using det he

/-- Sharing the two masks gives four labels. The same label occurs on
both agreeing parities, so the agreement-preserving bound does not apply. -/
example (n : Noise) :
    n.target < worst n.law NoisyParity.obs (raw NoisyParity.obs (fun w => (w.1.1, w.2.1))) := by
  let masks : NoisyParity.World → Bool × Bool := fun w => (w.1.1, w.2.1)
  rw [raw_worst]
  refine lt_of_le_of_ne (objective_lower n.law.push_id masks) fun eq => ?_
  rcases (optimal_shared_iff n.law.push_id masks).mp eq.symm with ⟨fixed, _⟩ | ⟨⟨b, same⟩, _⟩
  · exact Bool.false_ne_true (congrArg Prod.fst
      (fixed ((false, false), (false, false)) ((true, false), (false, false))))
  · exact Bool.false_ne_true
      ((same ((false, false), (false, false)) ((false, true), (false, true))).mp rfl)

/-- The ordering in the guide's numerical example, with exact inequalities. -/
example (n : Noise) (sample : n.p = 0.046) :
    n.target < tieCost n.p (1 / 2) ∧
    tieCost n.p (1 / 2) < worst n.law NoisyParity.obs slots ∧
    worst n.law NoisyParity.obs slots < worst n.law NoisyParity.obs (part NoisyParity.obs) := by
  refine ⟨tie_strict n _ (by norm_num) (by norm_num), ?_⟩
  rw [n.fair_cost, n.original_cost, n.constant_cost, sample]
  have small : 2 * Real.binEntropy 0.1 < Real.log 2 := by
    have h := Real.log_pos (show 1 < (2 : ℝ) ^ 5 * 0.1 * 0.9 ^ 9 by norm_num)
    simp (disch := positivity) only [Real.log_mul, Real.log_pow] at h
    norm_num [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog] at h ⊢
    linarith
  have mono := Real.binEntropy_strictMonoOn
  exact ⟨mono (by norm_num) (by norm_num) (by norm_num),
    by linarith [mono (by norm_num) (by norm_num) (by norm_num : (0.046 : ℝ) < 0.1)]⟩

/-- On the low-noise side either deterministic tie rule beats or matches
every model, even on an extension with arbitrary private and shared labels. -/
example {E : Type} [Fintype E] {μ : Law E} {proj : E → NoisyParity.World}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (n : Noise) (low : n.p ≤ 0.17395) (b : Bool) (push : μ.Push n.law proj)
    (dec : Decodes (fun i => NoisyParity.obs i ∘ proj) a) :
    worst n.law NoisyParity.obs (raw NoisyParity.obs (fun w => tie w b)) ≤
      worst μ (fun i => NoisyParity.obs i ∘ proj) a := by
  have le := Real.binEntropy_strictMonoOn.monotoneOn
    ⟨n.pos.le, by linarith [n.small]⟩ ⟨by norm_num, by norm_num⟩ low
  have opt := (optimal_shared_iff (n.law.push_id) (fun w => tie w b)).mpr
    (Or.inr ⟨⟨b, fun _ _ => Iff.rfl⟩, by linarith [crossover_bounds.1]⟩)
  rw [raw_worst]
  exact opt.le.trans (unrestricted_lower push dec)

/-- At the switch the constant shared label and both deterministic tie
rules all attain the same minimum. -/
example : ∃ n : Noise, n.p ∈ Set.Ioo 0.17395 0.17396 ∧ n.target = Real.log 2 / 3 ∧
    worst n.law NoisyParity.obs (part NoisyParity.obs) = n.target ∧
    ∀ b, worst n.law NoisyParity.obs (raw NoisyParity.obs (fun w => tie w b)) = n.target := by
  obtain ⟨p, range, h, _⟩ := crossover
  let n : Noise := ⟨p, by linarith [range.1], by linarith [range.2]⟩
  have ent : Real.binEntropy n.p = 2 * Real.log 2 / 3 := h
  have same : Real.binEntropy n.p / 2 = Real.log 2 - Real.binEntropy n.p := by linarith
  refine ⟨n, range, ?_, ?_, ?_⟩
  · rw [Noise.target, min_eq_left same.le]
    linarith
  · rw [n.constant_cost, Noise.target, min_eq_right same.ge]
  · intro b
    rw [raw_worst]
    exact (optimal_shared_iff n.law.push_id (fun w => tie w b)).mpr
      (Or.inr ⟨⟨b, fun _ _ => Iff.rfl⟩, same.le⟩)

/-- Above the crossover every optimal shared label is constant, even when
the encoder has access to extra randomness. -/
example {E : Type} [Fintype E] {μ : Law E} {proj : E → NoisyParity.World}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (n : Noise) (high : 0.17396 ≤ n.p) (push : μ.Push n.law proj)
    (dec : Decodes (fun i => NoisyParity.obs i ∘ proj) a)
    (opt : worst μ (fun i => NoisyParity.obs i ∘ proj) a = n.target) :
    ∀ u v, a Finset.univ u = a Finset.univ v := by
  have le := Real.binEntropy_strictMonoOn.monotoneOn
    ⟨by norm_num, by norm_num⟩ ⟨n.pos.le, by linarith [n.small]⟩ high
  rcases optimal_shared push dec opt with ⟨fixed, _⟩ | ⟨_, bound⟩
  · exact fixed
  · linarith [crossover_bounds.2]

end CondensationExamples.Optimization

namespace CondensationExamples.PrivateMasks
open Rati.Condensation.NoisyParity TwoReader

/-- The original low-noise example keeps its sharp lower bound for every
choice of independent masks and all probability-preserving extensions. -/
example {U V E : Type} [Fintype U] [Fintype V] [Fintype E] {n : Noise}
    {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → Masks.World U V}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (push : ρ.Push (Masks.law n μ ν) proj)
    (dec : Decodes (fun i => Masks.obs i ∘ proj) a) (sample : n.p = 0.046) :
    Real.binEntropy 0.046 / 2 ≤ worst ρ (fun i => Masks.obs i ∘ proj) a := by
  rw [← sample]
  exact Masks.low_noise_lower push dec (Masks.low_of_le (by linarith))

/-- An eight-value uniform left mask and any independent right mask beat
every model on the original experiment, even with hidden coins. -/
example {U V E : Type} [Fintype U] [Nonempty U] [Fintype V] [Fintype E]
    (u : U) (eight : Fintype.card U = 8) (ν : Law V) {ρ : Law E} {proj : E → NoisyParity.World}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (n : Noise) (lo : 0.17 ≤ n.p) (hi : n.p ≤ 0.18)
    (push : ρ.Push n.law proj) (dec : Decodes (fun i => NoisyParity.obs i ∘ proj) a) :
    let flag := Masks.flag (V := V) (Masks.mark u)
    Decodes Masks.obs (raw Masks.obs flag) ∧
      worst (Masks.law n (Masks.uniform U) ν) Masks.obs (raw Masks.obs flag) <
        worst ρ (fun i => NoisyParity.obs i ∘ proj) a := by
  have win : Masks.Improves n (Masks.uniform U) ν (Masks.mark u) := by
    rw [Masks.improves_iff, Masks.mark_mass]
    simpa [Masks.uniform, eight, one_div] using Masks.eighth_cost_lt n lo hi
  exact ⟨win.1, win.2.trans_le (unrestricted_lower push dec)⟩

/-- Keeping the masks binary and changing only their weights also works. -/
example (n : Noise) (sample : n.p = 0.17) :
    let m := Masks.coin (1 / 8) (by norm_num) (by norm_num)
    Masks.Improves n m m id := by
  intro m
  rw [Masks.improves_iff, m.push_id]
  exact Masks.eighth_cost_lt n sample.ge (by linarith)

/-- Any strict improvement requires at least one mask to tell its reader
something about the shared slot beyond the reader's own parity. -/
example {U V E : Type} [Fintype U] [Fintype V] [Fintype E] {n : Noise}
    {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → Masks.World U V}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (push : ρ.Push (Masks.law n μ ν) proj)
    (dec : Decodes (fun i => Masks.obs i ∘ proj) a)
    (win : worst ρ (fun i => Masks.obs i ∘ proj) a < n.target) :
    ∃ i, 0 < Masks.maskInfo ρ proj (a Finset.univ) i := by
  by_contra! none
  linarith only [win, Masks.corrected_lower push dec, none false, none true]

/-- The sum of the individual mask information terms strictly exceeds
any positive saving. Even with both masks, less than half the old
optimum can be saved. -/
example {U V E : Type} [Fintype U] [Fintype V] [Fintype E] {n : Noise}
    {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → Masks.World U V}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (push : ρ.Push (Masks.law n μ ν) proj)
    (dec : Decodes (fun i => Masks.obs i ∘ proj) a)
    (win : worst ρ (fun i => Masks.obs i ∘ proj) a < n.target) :
    let saving := n.target - worst ρ (fun i => Masks.obs i ∘ proj) a
    let d := Masks.maskInfo ρ proj (a Finset.univ)
    saving < d false + d true ∧ saving < n.target / 2 := by
  have strict := lt_of_le_of_ne (Masks.corrected_lower push dec)
    (fun h => win.ne ((Masks.corrected_eq_iff push dec).mp h.symm).1)
  dsimp only
  constructor
  · linarith only [strict]
  · linarith only [Masks.half_lt push dec]

/-- Mark one left value out of eight and one right value out of seven.
Left wins simultaneous marks. This strict improvement is checked in Lean. -/
example (n : Noise) (sample : n.p = 0.16) :
    Masks.Priority.Wins n (Masks.uniform (Fin 8)) (Masks.uniform (Fin 7))
      (Masks.mark 0) (Masks.mark 0) := by
  rw [Masks.Priority.wins_iff, Masks.mark_mass, Masks.mark_mass,
    Masks.Priority.target_eq n (by linarith), sample]
  simpa [Masks.uniform, one_div] using Masks.Priority.eighth_seventh

/-- At the crossing no independent finite masks can strictly improve
the unrestricted parity value, even on a random extension. -/
example (n : Noise) (atRoot : n.p = Masks.Priority.star.p) : ¬ Masks.Helps n := by
  rw [Masks.helps_iff,atRoot]
  exact lt_irrefl _

/-- The upper endpoint of the rational bracket already permits strict improvement. -/
example (n : Noise) (above : 0.15895568287412 ≤ n.p) : Masks.Helps n := by
  apply Masks.helps_of_above
  exact Masks.Priority.star.noise.2.trans_le (by norm_num [Masks.Priority.pHi] at *; linarith)

/-- Optimizing over the mask laws still leaves a strict gap above the
general harmonic lower bound. The strict upper bound uses the priority rule. -/
example (n : Noise) (above : Masks.Priority.star.p < n.p) :
    Masks.harmonicBound n < Masks.optimum n ∧ Masks.optimum n < n.target :=
  ⟨(Masks.optimum_bounds n).1, (Masks.helps_iff_optimum_lt n).mp (Masks.helps_of_above n above)⟩

/-- The lower endpoint is covered by the unrestricted converse. -/
example (n : Noise) (below : n.p ≤ 0.15895568287411) :
    ¬ Masks.Helps n := by
  rw [Masks.helps_iff n]
  exact not_lt.mpr (le_trans (by norm_num [Masks.Priority.pLo] at *; linarith)
    Masks.Priority.star.noise.1.le)

open Masks.Priority

/-- At one-fifth noise, the kernel computes the cutoffs 5 and 6,
with a price quote of 90 ticks of size 1/512 nat. -/
example : Search.plan (1/5) 64 = ⟨false,5,6,90⟩ := Search.six

-- The same search also selects the gate or two empty mark sets.
#guard Search.plan (1/10) 1 == ⟨true,0,0,1⟩
#guard Search.plan (1/5) 8 == ⟨false,0,0,12⟩
#guard Search.plan (1/5) 4096 == ⟨false,367,403,5707⟩

/-- These bounds include the price of running the actual returned record. -/
example {n : Noise} {p : ℚ} (hp : n.p = p) (k : ℕ) :
    let o := Search.plan p (2^k)
    worst (Search.dice n (2^k)) Masks.obs (raw Masks.obs o.message) - Masks.optimum n ∈
      Set.Icc 0 (1 / (2 : ℝ)^k) :=
  Search.fair_bits hp k

/-- Choose this common law before learning the noise. The reader may
change which local event to mark after the noise becomes known. -/
example (N : ℕ) (h : 0 < N) :
    ∃ (A : Type) (_ : Fintype A) (α : Law A), Search.Serves α N ∧
      α.H id < 0.897126 * Real.log 2 := by
  obtain ⟨A,_,α,g,_,e⟩ := Search.under_one_bit h
  exact ⟨A,inferInstance,α,g,e⟩

/-- Supplying the entire initial grid through 9/64 needs at least
five outcomes, even for laws with extra event probabilities. -/
example {U : Type} [Fintype U] (μ : Law U) (g : Masks.EventGrid.Initial μ 64 9) :
    5 ≤ Fintype.card U := by
  by_contra! small
  have h := g.card (by decide) (by decide) (k := 3) (by omega)
  exact (by decide : ¬ (9 < 2 ^ (3 : ℕ))) h

/-- A sorted list of atom sizes suffices to certify uniform accuracy.
The two copies are independent and the records may depend on n. -/
example {U : Type} [Fintype U] (μ : Law U)
    (g : ∀ i, min star.r (μ.p i) ≤ Masks.Stability.smaller μ i + 0.001)
    (n : Noise) : Masks.fixedValue n μ μ ≤ Masks.optimum n + 0.0006 := by
  have w := (Masks.Stability.window_iff (by norm_num : (0 : ℝ) ≤ 0.001)
    (show star.r ≤ 1 by linarith only [star.hr.2])).mpr g
  linarith only [w.loss n]

/-- The cap applies to one common law per resolution. Every finite
alphabet and every admissible family of records enters the converse. -/
example (b : ℝ) :
    Masks.Stability.CommonBudget b ↔ Real.binEntropy star.r + star.r * (2 * Real.log 2) ≤ b :=
  Masks.Stability.common_iff

example : Masks.EventGrid.reserveCost star.r / Real.log 2 ∈
    Set.Ioo (0.89712517066110472 : ℝ) 0.89712517066110474 :=
  Masks.Stability.common_bits

/-- The same information comparison locates the crossing on the full
noise interval, without specifying a decimal search box. -/
example : ∃! n : Noise, balancedInfo n (Real.binEntropy n.p / 2) =
    Real.log 2 - Real.binEntropy n.p := by
  simpa only [pinning_eq,sub_eq_zero] using unique_crossing

/-- At p = 0.16 the optimal priority rule strictly improves the old minimum. -/
example (n : Noise) (sample : n.p = 0.16) :
    Pinned n (pinScore n) ∧ Masks.optimum n = pinScore n ∧ pinScore n < n.target := by
  have high : star.p < n.p := star.noise.2.trans_le (by rw [sample]; norm_num [pHi])
  have root := pinScore_pinned n high.le
  exact ⟨root,Masks.optimum_eq_pinScore n,root.improves high⟩

/-- A test for optimality within the priority family. It only uses the
three pairwise mutual informations of the candidate, with no fitted biases. -/
example {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V)
    (u : U → Bool) (v : V → Bool) (n : Noise) (high : star.p ≤ n.p) :
    let ρ := Masks.law n μ ν
    let s := Masks.priority u v
    worst ρ Masks.obs (raw Masks.obs s) = pinScore n ↔
      ∀ i, ρ.H s - ρ.given s (Masks.obs i) = info ρ Masks.obs :=
  (pinScore_pinned n high).optimal_iff_info μ ν u v

/-- Even allowing either flag to be any predicate on the reader's bit
and mask, the best score from the crossing onward is the same pin.
The set includes arbitrary extensions and decodable private records. -/
example (n : Noise) (high : star.p ≤ n.p) :
    IsLeast (Masks.Local.attainable n) (pinScore n) :=
  Masks.Local.least_of_pinned (pinScore_pinned n high)

/-- Below the crossing every such rule loses strictly. The parity-only
choice completes the formula on the whole interval without a table check. -/
example (n : Noise) :
    IsLeast (insert n.target (Masks.Local.attainable n)) (pinScore n) ∧
      (n.p < star.p → ∀ z ∈ Masks.Local.attainable n, n.target < z) :=
  Masks.Local.minimum n

/-- The exact price per unit probability of disagreeing with a fixed label.
The two necessary tests are a bit and a single agreeing pair. -/
example (n : Noise) (k : ℝ) :
    (∀ f : Bool × Bool → Bool, Masks.gain (Masks.square n) f Prod.fst Prod.snd ≤
      k * (1 - (Masks.square n).mass f false)) ↔
    2 * (Real.log 2 - Real.binEntropy n.p) ≤ k ∧
      Real.binEntropy ((1 - n.p) / 2) - Real.binEntropy n.p ≤ k * ((1 - n.p) / 2) :=
  Masks.square_rate_iff n k

/-- The scalar formula for all noise levels, including all finite
extensions of the observations and arbitrary decodable records. -/
example (n : Noise) :
    IsGreatest {t ∈ budgets n | balancedInfo n t ≤ Real.log 2 - Real.binEntropy n.p}
      (Masks.optimum n) :=
  Masks.optimum_greatest n

/-- Binary masks always suffice to realize this value. -/
example (n : Noise) :
    ∃ (μ ν : Law Bool) (s : Masks.World Bool Bool → Bool × Bool),
      Decodes Masks.obs (raw Masks.obs s) ∧
      worst (Masks.law n μ ν) Masks.obs (raw Masks.obs s) = Masks.optimum n :=
  Masks.optimum_binary n

section RichReports
open Refined

/-- Each reader can recover its own bit. Even if the richer observations
are not given as products, keeping mutual information fixed suffices. -/
example {E X : Type} [Fintype E] {n : Noise} {μ : Law E}
    {x : Bool → E → X} {b : E → Bool × Bool}
    (pair : μ.Push (Masks.square n) b)
    (reads : ∀ i, Function.FactorsThrough (Words.read i ∘ b) (x i))
    (same : info μ x ≤ Real.log 2 - Real.binEntropy n.p)
    (above : star.p < n.p) (hit : μ.bestExcess x = Masks.optimum n) :
    9 ≤ Fintype.card E ∧ ∀ i, 3 ≤ (Set.range (x i)).ncard :=
  (show Experiment n μ x b from ⟨pair,reads,same⟩).size above hit

/-- The same nine worlds at the crossing realize both optimal forecasts.
A gate gives each bit error below 8%, whereas every decoder of the
ordered flags has more than 39.1% error on either bit. -/
example (n : Noise) (atPeak : n.p = star.p) :
    let μ := Ternary.source n atPeak.ge false true
    Fintype.card Ternary.Space = 9 ∧
      Experiment n μ Ternary.report (Ternary.bitsOf true) ∧
      Split n μ Ternary.report (Ternary.bitsOf true) := by
  have e := Ternary.experiment n atPeak.ge false true
  exact ⟨Ternary.nine,e,e.split_iff.mpr
    ⟨atPeak,false,_,_,Ternary.tests n atPeak.ge false true⟩⟩

end RichReports

namespace CountTable
open Refined Filter Topology

abbrev Cell := Fin 3 × Fin 3

/-- The nine weights are [3,24,3], [4,2,4], [8,4,8].
Increment the largest entry to break the pattern. -/
def table (extra : ℕ) : Weights Cell where
  weight w := if w.1 = 0 then
      if w.2 = 0 then 3 else if w.2 = 1 then 24 + extra else 3
    else (if w.2 = 1 then 2 else 4) * (if w.1 = 1 then 1 else 2)
  positive w := by split_ifs <;> positivity

def rowCol (i : Bool) (w : Cell) := if i then w.2 else w.1

#eval ((table 0).parity rowCol (0,0), (table 0).noise rowCol (0,0),
  (table 1).parity rowCol (0,0))

#eval ((table 0).fittedNoise rowCol, (table 1).fittedNoise rowCol,
  ((table 1).winners rowCol).card)

theorem accepted : (table 0).parity rowCol (0,0) := by decide +kernel

example : ¬ ∃ n b, Experiment n (table 1).law rowCol b := by
  rw [← (table 1).parity_iff rowCol (0,0)]
  decide +kernel

/-- The noise and both bits are inferred. No number of extra fair bits
reaches the infimum on this table. Larger finite supplies get arbitrarily close. -/
example :
    ∃ n : Noise, n.p = 1/5 ∧ Experiment n (table 0).law rowCol ((table 0).bits rowCol (0,0)) ∧
      let v := Private.draws (table 0).law rowCol Private.fairBit Private.fairBit
      Antitone v ∧ Tendsto v atTop (𝓝 (pinScore n)) ∧
        ∀ i, pinScore n < v i ∧ ∃ j > i, v j < v i := by
  obtain ⟨n,p,e⟩ := (table 0).parity_sound rowCol (0,0) accepted
  have a : (table 0).noise rowCol (0,0) = 1/5 := by decide +kernel
  rw [a] at p
  push_cast at p
  have hi : star.p < n.p := star.noise.2.trans (by rw [p]; norm_num [pHi])
  exact ⟨n,p,e,e.stream (table 0).rational Private.fairBit_rational Private.fairBit_rational hi⟩

def rows (i : Fin 3) := decide (i ≠ 0)

theorem fit : rows ∈ (table 1).winners rowCol ∧
    (table 1).fittedNoise rowCol = 1465 / 7442 := by decide +kernel

/-- The changed table is outside the exact model. A covariance fit
still identifies both original bits in every cell. -/
example :
    Fit.Best (Fit.observed (table 1).law rowCol) ((table 1).complete rowCol rows) ∧
      Fit.applyRule ((table 1).complete rowCol rows) rowCol = (table 0).bits rowCol (0,0) := by
  refine ⟨((table 1).winner rowCol fit.1).1,?_⟩
  exact funext (by decide +kernel)

/-- Interpreting the 61 counts as a sample gives no definite decision
at failure probability 1/32. The other examples are separate inputs. -/
example :
    Fit.screen 3 61 5 ((table 1).fittedNoise rowCol) = .undecided ∧
    Fit.screen 3 20000 5 (1/5) = .helps ∧ Fit.screen 3 40000 5 (1/10) = .noGain ∧
    Fit.screen 3 10000000 5 (159/1000) = .undecided := by decide +kernel

/-- An ordered sample with two disagreements in ten draws. -/
def ten (i : Fin 10) : Bool × Bool := (decide (i.val < 5),decide (i.val < 4 ∨ i.val = 5))

#eval (Fit.fitNoise ten, Fit.assess 5 ten)

example : Fit.fitNoise ten = 1/5 ∧ Fit.assess 5 ten = .undecided := by decide +kernel

/-- Each pair of positions contains both row bits. Every `period` pairs,
flip both column bits. These are test inputs, without any sampling assumption. -/
def balanced (period i : ℕ) :=
  let x := i % 2 == 0
  (x,x ^^ ((i / 2) % period == 0))

def display (period n : ℕ) :=
  Fit.watch 5 n (fun i => balanced period i)

#guard display 4 1024 == none
#guard display 4 8192 == some true
#guard display 32 8192 == none
#guard display 32 16384 == some false

/-- Both noises are inside the old 18-decimal enclosure.
The next rational update distinguishes them. -/
example (n m : Noise) (hn : n.p = 0.1589556828741161572306)
    (hm : m.p = 0.1589556828741161572307) : ¬ Masks.Helps n ∧ Masks.Helps m := by
  have a := Fit.compareNoise_valid (n := n) (p := 0.1589556828741161572306)
    (by norm_num at hn ⊢; exact hn) 90
  have b := Fit.compareNoise_valid (n := m) (p := 0.1589556828741161572307)
    (by norm_num at hm ⊢; exact hm) 90
  have h : Fit.compareNoise 58 0.1589556828741161572306 = .undecided ∧
      Fit.compareNoise 90 0.1589556828741161572306 = .noGain ∧
      Fit.compareNoise 90 0.1589556828741161572307 = .helps := by decide +kernel
  rw [h.2.1] at a
  rw [h.2.2] at b
  exact ⟨a,b⟩

example (b : ℕ) :
    let z := Refinement.enclose b
    Refinement.Accurate b z.p star.p ∧ Refinement.Accurate b z.q star.q ∧
      Refinement.Accurate b z.r star.r ∧
      Refinement.Accurate b z.value (Real.binEntropy star.p / 2) :=
  Refinement.enclose_spec b

example {N : ℕ} [NeZero N] (w : Fin N → Bool × Bool) :
    Fit.countFit w = Fit.fitNoise w ∧ Fit.fixed.test 5 w = (Fit.assess 5 w).answer :=
  ⟨Fit.countFit_eq w,Fit.fixed_test 5 w⟩

variable {E X : Type} [Fintype E] [Fintype X] [DecidableEq X] {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool} {n : Noise}

/-- The same procedure works without knowing the two bit maps. -/
example (e : Experiment n μ x b) (N : ℕ) [NeZero N] :
    (μ.iid N).chance (fun w => ¬ (Fit.assess 5 (reports x ∘ w)).valid n) ≤ 1/32 := by
  have h := Fit.assess_error e 5 N
  norm_num at h
  exact h

/-- At the exact crossing the rule abstains with high probability,
no matter how many samples were requested. -/
example (e : Experiment n μ x b) (atPeak : n.p = star.p) (N : ℕ) [NeZero N] :
    15/16 ≤ Fit.frequency μ (Fit.reportTest x N 5) .undecided := by
  have h := Fit.at_crossing (N := N) e atPeak 5
  norm_num at h
  exact h

open Rati.Learning.Classification in
/-- A learner given only report pairs can be consistent everywhere
even though the best fixed-sample uniform success is one half. -/
example (P : Fit.Population X) (N : ℕ) (v : ℝ) :
    Learnable (Fit.reportChannel X) Fit.maskAnswer ∧
      ((∃ C : Rule (Fin N → X × X) Bool,
        UniformSuccess (Fit.reportChannel X) Fit.maskAnswer C v) ↔ v ≤ 1 / 2) ∧
      (SeparatedAt (Fit.reportChannel X) Fit.maskAnswer P ↔ P.n.p ≠ star.p) :=
  ⟨Fit.mask_learnable P,Fit.mask_uniform P N v,Fit.mask_separated P⟩

open Rati.Learning.Classification in
/-- The monitor may be consulted indefinitely. At the crossing any
procedure with this error budget can speak on at most 1/16 of streams. -/
example [MeasurableSpace X] [MeasurableSingletonClass X] (P : Fit.Population X)
    (ht : P.n.p = star.p) :
    let D : Decision (X × X) Bool := Fit.watch 5
    Safe (Fit.reportChannel X) Fit.maskAnswer D (1/32) ∧
      D.coverage (Fit.reportChannel X P) ≤ 1/16 := by
  have h := Fit.watch_safe (X := X) 5
  exact ⟨by norm_num at h; exact h,(Fit.mask_coverage h P ht).trans (by norm_num)⟩

open Rati.Learning.Classification in
/-- After a definite answer the user can stop. If observation continues
the same display eventually distinguishes all three cases almost surely. -/
example [MeasurableSpace X] [MeasurableSingletonClass X] (P : Fit.Population X) :
    let D : Decision (X × X) Bool := Fit.watch 5
    Stabilizes (Fit.reportChannel X) Fit.outcome D ∧
      (P.n.p ≠ star.p →
        (D.correct (some (Fit.maskAnswer P))).Exponential (Fit.reportChannel X P)) :=
  ⟨Fit.watch_stabilizes 5,Fit.watch_correct 5 P⟩

end CountTable

/-- The old minimum is the starting budget. The fixed weight works
without deciding which side of the crossing contains n. -/
example (n : Noise) (k : ℕ) :
    |(Budget.step n)^[k] n.target - Masks.optimum n| ≤
      (1/7 : ℝ)^k * (n.target - Masks.optimum n) :=
  Budget.error n k

/-- After the initial query, each midpoint evaluation gives at least
three more bits. Both ends of the interval are explicit. -/
example (n : Noise) (k : ℕ) :
    Masks.optimum n ∈ (Budget.search n k).points ∧
      (Budget.search n (k+1)).width ≤ (Budget.search n k).width / 8 :=
  ⟨(Budget.encloses n k).1,Budget.eight n k⟩

/-- After just one midpoint query, the upper endpoint is attainable
with binary masks and saves at least 24/25 of the available improvement. -/
example (n : Noise) :
    ∃ (μ ν : Law Bool) (s : Masks.World Bool Bool → Bool × Bool),
      Decodes Masks.obs (raw Masks.obs s) ∧
      24/25 * (n.target - Masks.optimum n) ≤
        n.target - worst (Masks.law n μ ν) Masks.obs (raw Masks.obs s) := by
  obtain ⟨μ,ν,s,dec,e⟩ := Budget.upper_binary n 1
  refine ⟨μ,ν,s,dec,?_⟩
  rw [e]
  have h := Budget.retained_uniform n 1
  norm_num at h
  linarith only [h]

/-- Check the rounded probabilities themselves. No assumption about
the accuracy of the computation that proposed them is needed. -/
example (n : Noise) (hp : n.p = 0.2) :
    cost n.p 0.08976172 0.09862229 ≤ 0.174126785 ∧
      0.999999 * (n.target - Masks.optimum n) ≤ n.target - cost n.p 0.08976172 0.09862229 := by
  have h := Budget.Capture.checked_cost (n := n) (p := 0.2)
    (q := 0.08976172) (r := 0.09862229) (f := 0.999999) (u := 0.174126785)
    (by norm_num at hp ⊢; exact hp) (by decide +kernel)
  norm_num at h ⊢
  exact ⟨h.1,h.2.2⟩

/-- Each trial gives both bounds without locating the crossing first.
The minimum and maximum of the three costs have the same gate cap. -/
example (n : Noise) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Masks.optimum n ∈ Set.Icc (min (Real.binEntropy n.p / 2) (minCost n.p x y))
      (min (Real.binEntropy n.p / 2) (cost n.p x y)) :=
  trial_bracket n hx hy

/-- Nine decimal places in a trial pair certify an interval narrower than 10⁻⁹ nats
for the actual minimum, with every logarithm bounded in Lean. -/
example (n : Noise) (sample : n.p = 0.16) :
    Masks.optimum n ∈ Set.Icc 0.2178200932 0.2178200939 :=
  Trial.at_16 sample

/-- The four costs enclose the peak and give an error bar for the noise
itself. The half-square restriction matters for this second problem. -/
example (n : Noise) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hy : y ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Real.binEntropy star.p / 2 ∈ Set.Icc (lowerEnd n x y) (peakUpper n x y) ∧
    |n.p - star.p| ≤ (1 - 2 * star.p) / Real.log 2 * (peakUpper n x y - lowerEnd n x y) :=
  ⟨peak_bracket n hx hy,peakFactor_bound n hx hy⟩

/-- The smallest possible multiplier is forced by taking both marks zero
and letting the noise approach independence. -/
example : IsLeast {c : ℝ | ∀ (n : Noise) (x y : ℝ), x ∈ Set.Icc (0 : ℝ) (1 / 2) →
    y ∈ Set.Icc (0 : ℝ) (1 / 2) → |n.p - star.p| ≤ c * peakSpread n x y}
    ((1 - 2 * star.p) / Real.log 2) :=
  peakFactor_least

/-- Nine digits in a trial triple locate the peak without inverting entropy. -/
example : Real.binEntropy star.p / 2 ∈ Set.Icc (0.2189670492 : ℝ) 0.2189670498 ∧
    star.p ∈ Set.Icc (0.1589556824 : ℝ) 0.1589556836 :=
  Trial.peak_short

/-- From a single set of four costs recover the peak and both marks
locally. R measures the original costs in nats, before the update. -/
example (n : Noise) (x y : ℝ) (h : Sweep.InBox (n.p, x, y)) :
    let R := peakSpread n x y
    dist (n.p, x, y) (star.p, star.q, star.r) ≤ 10/9 * R ∧
    dist (Sweep.step (n.p, x, y)) (star.p, star.q, star.r) ≤ R/9 :=
  Sweep.spread_bound n x y h

/-- Sixteen exact updates suffice for an error of at most 5·10⁻¹⁹. -/
example : dist (Sweep.trial 16) (star.p, star.q, star.r) ≤ 0.0000000000000000005 :=
  (Sweep.trial_error 16).trans (by norm_num)

/-- The executable version rounds at each step. Its output and
the error against the real crossing are both kernel-checked. -/
example : Sweep.Decimal.run 16 =
    (0.15895568287411615723, 0.12673699299473831725, 0.14718598574409702332) ∧
    dist (Sweep.Decimal.realPoint (Sweep.Decimal.run 16)) (star.p, star.q, star.r) <
      0.0000000000000000009 :=
  ⟨Sweep.Decimal.run_sixteen,Sweep.Decimal.accuracy le_rfl⟩

/-- Any trial with all three costs below the gate certifies that
independent masks can help. The converse holds globally as well. -/
example (n : Noise) :
    Masks.Helps n ↔ ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1,
      cost n.p x y < Real.binEntropy n.p / 2 :=
  helps_iff_trial n

open Masks.Weak

/-- The stationary comparison holds even below the crossing. Here
x and y are flag probabilities and the private biases are 2x and 2y.
The additional scalar tests in FlagBound.Marked.support are needed
to transfer this bound to arbitrary labels. -/
example {n : Noise} {x y α β : ℝ} (s : Stationary n x y α β)
    (hx : x ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hy : y ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (ha : 0 ≤ α) (hb : 0 ≤ β) :
    (1 + α + β) * pinScore n ≤ weighted n α β (2 * x) (2 * y) :=
  FlagBound.anchor s hx hy ha hb

/-- The middle label condition and the entire classification now
have proofs in Lean. Neither is an input to this example. -/
example (n : Noise) : Masks.FullSolution n := Masks.fullSolution n

/-- Every pair of laws works through the crossing. Afterward the
laws must supply the pinned event probabilities. -/
example (n : Noise) {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V) :
    Attains n μ ν ↔ n.p ≤ star.p ∨ Fits n μ ν :=
  Masks.attains_iff

/-- Which *fixed* mask pairs start helping immediately? These are
precisely the pairs that supply both crossing event probabilities. -/
example {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V) :
    (∀ ε : ℝ, 0 < ε → ∃ n : Noise, n.p ∈ Set.Ioo star.p (star.p + ε) ∧ CanSave n μ ν) ↔
      Fits crossingNoise μ ν :=
  Masks.onset_iff

/-- The best identically distributed binary masks are separated from the
unrestricted optimum by a positive amount at every noise above the crossing. -/
example (n : Noise) (high : star.p < n.p) :
    Masks.optimum n < Masks.commonValue Bool n.p := by
  apply (Masks.common_bounds n Bool).1.lt_of_ne
  intro eq
  simpa [high.not_ge] using (Masks.common_eq_iff n Bool).mp eq.symm

/-- Just above the crossing every binary bias still gives the old value.
The neighborhood is independent of the bias and the extension. -/
example : ∃ ε : ℝ, 0 < ε ∧ ∀ n : Noise, n.p ∈ Set.Ioo star.p (star.p + ε) →
    Masks.optimum n < Masks.commonValue Bool n.p ∧ Masks.commonValue Bool n.p = n.target := by
  obtain ⟨ε,pos,h⟩ := Masks.binary_plateau
  refine ⟨ε,pos,fun n hn => ⟨?_,h n hn.2⟩⟩
  rw [h n hn.2,← Masks.helps_iff_optimum_lt,Masks.helps_iff]
  exact hn.1

/-- For two independent copies of a binary law, a single inversion
suffices when the shared record chooses the first positive local test. -/
example (n : Noise) : IsLeast (insert n.target (Diagonal.testScores n)) (Diagonal.value n) :=
  Diagonal.minimum n

example (n : Noise) :
    (∃ t ∈ Diagonal.testScores n, t < n.target) ↔ Diagonal.crossing.p < n.p :=
  Diagonal.test_iff n

/-- A direct test on the common bias. Its sign also tells which
way to move a trial probability in a bisection. -/
example (n : Noise) :
    ∃! q, q ∈ Set.Icc (0 : ℝ) 1 ∧ Diagonal.slack n q = 0 :=
  Diagonal.unique_bias n

example (n : Noise) (high : Diagonal.crossing.p ≤ n.p) (μ : Law Bool) :
    let ρ := Masks.law n μ μ
    let s := Masks.priority id id
    worst ρ Masks.obs (raw Masks.obs s) = Diagonal.value n ↔
      ρ.given s (Masks.obs true) ≤ Real.binEntropy n.p / 2 ∧
      ρ.H s - ρ.given s (Masks.obs false) = info ρ Masks.obs :=
  Diagonal.optimal_iff_info n high μ id

/-- The critical noise is unchanged by arbitrary finite extensions or
more general shared records. It exceeds the unrestricted crossing. -/
example : star.p < Masks.binaryOnset ∧ Masks.binaryOnset = Diagonal.crossing.p ∧
    Masks.binaryOnset ∈ Set.Ioo (0.160109564507229876 : ℝ) 0.160109564507229878 :=
  ⟨Masks.binaryOnset_bounds.1,Masks.binaryOnset_eq_crossing,Masks.binaryOnset_bracket⟩

/-- The two classes have exactly the same improving noises.
The value theorem below also identifies their best saving. -/
example (n : Noise) :
    (∃ μ : Law Bool, CanSave n μ μ) ↔ ∃ t ∈ Diagonal.testScores n, t < n.target :=
  Masks.binary_ordered_iff n

/-- A single comparison on a specified law decides whether *any*
common binary bias can save. Test the mark spending the gate budget. -/
example (n : Noise) :
    let μ := Masks.coin _ (Diagonal.gateMark_pos n) (Diagonal.gateMark_lt n)
    let ρ := Masks.law n μ μ
    let s := Masks.priority id id
    (∃ ν : Law Bool, CanSave n ν ν) ↔ info ρ Masks.obs < ρ.H s - ρ.given s (Masks.obs false) :=
  Masks.binary_information_iff n

example (n : Noise) :
    Masks.optimum n < n.target ∧ Masks.commonValue Bool n.p = n.target ↔
      n.p ∈ Set.Ioc star.p Diagonal.crossing.p :=
  Masks.distinct_bias_window n

example (n : Noise) :
    (∃ μ : Law Bool, CanSave n μ μ) ↔ Masks.binaryOnset < n.p :=
  Masks.binary_canSave_iff n

example (n : Noise) :
    Masks.commonValue Bool n.p = n.target ↔ n.p ≤ Masks.binaryOnset :=
  Masks.binary_equal_iff n

/-- The common binary value and optimal bias over all finite extensions.
At and below the tie, any bias can use the gate. -/
example (n : Noise) : Masks.commonValue Bool n.p = Diagonal.value n :=
  Masks.binary_value_all n

example (n : Noise) (μ : Law Bool) :
    Masks.fixedValue n μ μ = Masks.commonValue Bool n.p ↔
      n.p ≤ Diagonal.crossing.p ∨ ∃ b, μ.p b = Diagonal.bias n :=
  Masks.binary_optimal_all_iff

/-- A single scalar equation evaluates the full minimum. -/
example (n : Noise) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (root : Diagonal.slack n q = 0) :
    Masks.commonValue Bool n.p = Masks.side n.p q :=
  Masks.binary_root hq root

/-- A symmetric alternative avoids a cutoff in the root equation.
Send the two mark bits. Either reader gives the same information test. -/
example (n : Noise) :
    ∃! q, q ∈ Set.Icc (0 : ℝ) 1 ∧ joint n.p q q = Masks.side n.p q :=
  Diagonal.unique_balance n

example (n : Noise) (μ : Law Bool) (i : Masks.Binary.Report) (j : Bool) :
    let ρ := Masks.law n μ μ
    let s := Masks.Binary.announce i .both
    gained ρ Masks.obs s j = info ρ Masks.obs ↔ μ.p i.2 = Diagonal.balanced n :=
  Masks.Binary.both_iff n μ i j

example (n : Noise) : Masks.commonValue Bool n.p =
    min (Real.binEntropy n.p / 2) (Masks.side n.p (Diagonal.balanced n)) :=
  Masks.binary_symmetric_value n

/-- Separate senders can use arbitrary private laws, unequal alphabets
and any decodable private records. Three budgets reduce to one joint
comparison after independently filling the two singleton budgets. -/
example (n : Noise) (l r j : ℝ) :
    Masks.Parallel.feasible n (l,r,j) ↔
      0 ≤ l ∧ 0 ≤ r ∧ joint n.p (firstMark n r) (firstMark n l) ≤ j :=
  Masks.Parallel.feasible_iff n

example (n : Noise) :
    IsLeast (maxExcess '' Masks.Parallel.attainable n)
      (min (Real.binEntropy n.p) (Masks.side n.p (Diagonal.balanced n))) :=
  Masks.Parallel.minimum n

example (n : Noise) :
    Masks.Parallel.value n < Masks.Parallel.plain n ↔ Masks.Parallel.threshold.p < n.p :=
  Masks.Parallel.helps_iff n

example : Masks.Parallel.threshold.p ∈
    Set.Ioo (0.089119332154477213 : ℝ) 0.089119332154477215 := by
  simpa [Masks.Parallel.low,Masks.Parallel.high] using Masks.Parallel.bracket

example (n : Noise) :
    Masks.Parallel.value n ≤ Masks.Parallel.value Masks.Parallel.threshold ∧
      (Masks.Parallel.value n = Masks.Parallel.value Masks.Parallel.threshold ↔
        n.p = Masks.Parallel.threshold.p) :=
  Masks.Parallel.peak n

example (n : Noise) {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V) :
    (∃ z ∈ Masks.Parallel.available n μ ν, maxExcess z = Masks.Parallel.value n) ↔
      n.p ≤ Masks.Parallel.threshold.p ∨
        (HasEvent μ (Diagonal.balanced n) ∧ HasEvent ν (Diagonal.balanced n)) :=
  Masks.Parallel.optimal_iff n μ ν

/-- With the laws fixed, strict gains form one possibly empty
interval. Its left endpoint reaches the universal threshold exactly
when both laws supply the event requested there. -/
example (n : Noise) {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V) :
    Masks.Parallel.Wins n μ ν ↔
      n.p ∈ Set.Ioo (Masks.Parallel.start μ ν) (Masks.Parallel.stop μ ν).p :=
  Masks.Parallel.interval_iff

example {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V) :
    Masks.Parallel.start μ ν = Masks.Parallel.threshold.p ↔
      HasEvent μ (Diagonal.balanced Masks.Parallel.threshold) ∧
      HasEvent ν (Diagonal.balanced Masks.Parallel.threshold) :=
  Masks.Parallel.start_eq

example (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] :
    (∃ n, Masks.Parallel.Wins n (Masks.uniform U) (Masks.uniform V)) ↔
      4 ≤ max (Fintype.card U) (Fintype.card V) :=
  Masks.Parallel.uniform_iff U V

/-- The whole bit and the two grid neighbors of the information
root give the exact best price for equally sized uniform masks. -/
example (n : Noise) (U : Type) [Fintype U] [Nonempty U] :
    IsLeast (maxExcess '' Masks.Parallel.available n (Masks.uniform U) (Masks.uniform U))
      (Masks.Parallel.gridValue n (Fintype.card U)) :=
  Masks.Parallel.grid_minimum n (Masks.uniform_grid U) (Masks.uniform_grid U)

example (n : Noise) (p : n.p = 0.09) :
    Masks.Parallel.Wins n (Masks.uniform (Fin 9)) (Masks.uniform (Fin 9)) ∧
    ¬ Masks.Parallel.Wins n (Masks.uniform (Fin 10)) (Masks.uniform (Fin 10)) :=
  Masks.Parallel.nine_ten p

section
open Masks.Parallel

/-- A fixed pair of laws only needs two event probabilities per side. -/
example (n : Noise) {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V) :
    ∃ q r s t, CanReveal μ q r ∧ CanReveal ν s t ∧
      IsLeast (maxExcess '' available n μ ν) (maxExcess (revealCosts n q r s t)) :=
  reveal_minimum n μ ν

/-- For two independent coins of bias 1/64 this price requires all
three labels on each side. See also binary_too_small. -/
example :
    IsLeast (maxExcess '' available quarter rareCoin rareCoin)
      ((63/64 : ℝ)^2 * (Real.log 2 - Real.binEntropy (1/4))) :=
  rare_minimum

/-- One cost comparison at noise 1/4 decides whether simultaneous
replacement is possible, retaining every decision about the bits. -/
example {U V W Z : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype Z]
    (μ : Law U) (ν : Law V) (σ : Law W) (τ : Law Z) :
    Simulates Set.univ μ ν σ τ ↔ Reproduces quarter μ ν σ τ :=
  simulates_quarter

example (n : Noise) :
    UniversalTest n ↔ lastExposure.p < n.p :=
  universal_iff n

example (n : Noise) :
    IsLeast (maxExcess '' available n (Masks.uniform Bool) (Masks.uniform Bool)) (plain n) ∧
    (Reproduces n (Masks.uniform Bool) (Masks.uniform Bool) (Masks.uniform Unit)
      (Masks.uniform Unit) ↔ n.p ≤ lastExposure.p) :=
  ⟨small_minimum n Bool Bool (by decide) (by decide),fair_hidden n⟩

end

/-- Eight weighted outcomes simulate the 255-point grid in both
directions at every noise. Matching just the budgets at 1/4 forces
at least eight outcomes per sender. -/
example :
    ∃ (U : Type) (_ : Fintype U) (μ : Law U), Fintype.card U = 8 ∧ μ.H id < 2 * Real.log 2 ∧
      Masks.Parallel.Simulates Set.univ (Masks.uniform (Fin 255)) (Masks.uniform (Fin 255)) μ μ ∧
      Masks.Parallel.Simulates Set.univ μ μ
        (Masks.uniform (Fin 255)) (Masks.uniform (Fin 255)) := by
  have g : Masks.EventGrid (Masks.uniform (Fin 255)) 255 := by
    simpa using Masks.uniform_grid (Fin 255)
  obtain ⟨U,i,μ,h,c,a⟩ := Masks.EventGrid.optimal g.1
  have upper := (c 8).mpr (by decide)
  have lower := mt (c 7).mp (by decide)
  refine ⟨U,i,μ,by omega,a.trans_lt (Masks.EventGrid.entropy_lt_two _),?_⟩
  exact ⟨(Masks.Parallel.simulates_grid g g h h).mpr ⟨dvd_refl _,dvd_refl _⟩,
    (Masks.Parallel.simulates_grid h h g g).mpr ⟨dvd_refl _,dvd_refl _⟩⟩

example {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V)
    (h : Masks.Parallel.Reproduces Masks.Parallel.quarter
      (Masks.uniform (Fin 255)) (Masks.uniform (Fin 255)) μ ν) :
    8 ≤ Fintype.card U ∧ 8 ≤ Fintype.card V := by
  have g : Masks.EventGrid (Masks.uniform (Fin 255)) 255 := by
    simpa using Masks.uniform_grid (Fin 255)
  obtain ⟨u,v⟩ := (Masks.Parallel.grid_test g g).mp h
  have size (k : ℕ) (hk : 255 < 2^k) : 8 ≤ k := by
    by_contra! lt
    exact (show ¬ 255 < 2^7 by decide) (hk.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  exact ⟨size _ (u.card g.1),size _ (v.card g.1)⟩

/-- A single gate is exactly what a joint encoder with a common
binary law adds to the separate optimum. With arbitrary laws a
joint encoder strictly improves on separate messages everywhere. -/
example (n : Noise) :
    Masks.commonValue Bool n.p = min (Real.binEntropy n.p / 2) (Masks.Parallel.value n) ∧
      (Masks.commonValue Bool n.p = Masks.Parallel.value n ↔ Diagonal.crossing.p ≤ n.p) ∧
      Masks.optimum n < Masks.Parallel.value n :=
  ⟨Masks.Parallel.binary_formula n,Masks.Parallel.equality_iff n,Masks.Parallel.joint_advantage n⟩

section Conversation
open Masks

/-- The complete price curve for retained transcripts with freely
chosen finite private laws. -/
example (n : Noise) (d : ℕ) :
    Interactive.price n d = (if d = 0 then Weak.information n else if d = 1 then
      min (Real.binEntropy n.p) (side n.p (Interactive.OneWay.mark n)) else Dialogue.value n) ∧
    (Interactive.price n (d+1) < Interactive.price n d ↔ d < 2) :=
  ⟨Interactive.prices n d,Interactive.drops n d⟩

/-- A single sender can use the entropy dual of the noise. -/
example (n : Noise) :
    let q := Interactive.OneWay.mark n
    Real.binEntropy (q/2) = Weak.information n ∧ q < 1 - 2*n.p ∧
      Interactive.OneWay.dual (Interactive.OneWay.dual n) = n :=
  ⟨(Interactive.OneWay.mark_iff n
    (Set.Ioo_subset_Icc_self (Interactive.OneWay.mark_mem n))).mp rfl,
    Interactive.OneWay.mark_lt_corr n,Interactive.OneWay.dual_dual n⟩

example : Interactive.OneWay.switchNoise.p ∈
    Set.Ioo (0.098139351474485722 : ℝ) 0.098139351474485725 := by
  simpa [Interactive.OneWay.lowP,Interactive.OneWay.highP] using Interactive.OneWay.bracket

example (n : Noise) :
    (Parallel.value n < Interactive.price n 1 ↔ Parallel.threshold.p < n.p) ∧
    (Interactive.price n 1 < Parallel.plain n ↔ Interactive.OneWay.switchNoise.p < n.p) :=
  ⟨Interactive.separate_gain n,Interactive.OneWay.helps_iff⟩

/-- Once the partial mark wins, either mask must supply the event. -/
example (n : Noise) {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V) :
    (∃ z ∈ (Interactive.protocol 1).available n μ ν, maxExcess z = Interactive.price n 1) ↔
      n.p ≤ Interactive.OneWay.switchNoise.p ∨
        Weak.HasEvent μ (Interactive.OneWay.mark n) ∨ Weak.HasEvent ν (Interactive.OneWay.mark n) :=
  Interactive.OneWay.events_iff

/-- Prescribing the laws gives a window for a single message.
Its upper endpoint is unchanged by allowing separate messages. -/
example (n : Noise) {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V) :
    Interactive.OneWay.fixed n μ ν < Parallel.plain n ↔
      n.p ∈ Set.Ioo (Interactive.OneWay.firstNoise μ ν) (Parallel.stop μ ν).p :=
  Interactive.OneWay.interval

/-- The cheaper of two ways to use one coin already wins against
any finite public conversation with that mask restriction. -/
example (n : Noise) :
    IsLeast (maxExcess '' Interactive.OneMask.attainable n)
      (min (Dialogue.fullPrice n) (Interactive.price n 1)) :=
  Interactive.OneMask.formula n ▸ Interactive.OneMask.minimum n

example : Interactive.OneMask.switchNoise.p ∈
    Set.Ioo (0.108884312081055000 : ℝ) 0.108884312081055005 := by
  simpa [Interactive.OneMask.lowP,Interactive.OneMask.highP] using Interactive.OneMask.bracket

/-- Paying for a reply on a hit can leave the price unchanged.
It creates a genuine conflict if the same guess must serve both bits. -/
example (n : Noise) {U : Type} [Fintype U] (μ : Law U)
    (u : Bool × U → Bool) (h : Interactive.OneMask.switchNoise.p ≤ n.p)
    (k : Parallel.Pure (Axis.ofMask μ) u (Interactive.OneMask.width n)) :
    let s := Interactive.OneMask.record u false true
    let ρ := law n μ (uniform Unit)
    let e := Interactive.OneMask.errors n false true
    maxExcess (Interactive.OneMask.raw n μ s) = Interactive.OneMask.value n ∧
    ρ.BayesErrors Masks.parity s e ∧ ¬ ρ.Predicts Masks.parity s e := by
  have p : Interactive.OneMask.Allowed n false true := .inr ⟨h,rfl⟩
  have a := Interactive.OneMask.frontier k p
  have f : Interactive.OneMask.Form n μ (Interactive.OneMask.record u false true) :=
    ⟨_,_,_,k,p,fun _ _ => Iff.rfl⟩
  exact ⟨f.price,a.errors,fun b => (Interactive.OneMask.conflict_pos n).ne'
    (a.predicts_iff.mp b)⟩

/-- Two independent samples from one binary law. Either use one
mask with a reply or send two marks separately. -/
example (n : Noise) :
    IsLeast (maxExcess '' Interactive.Copies.attainable n)
      (min (Interactive.OneMask.value n) (Parallel.value n)) :=
  Interactive.Copies.choice n ▸ Interactive.Copies.minimum n

example : Interactive.Copies.switchNoise.p ∈
    Set.Ioo (0.099088836897359515 : ℝ) 0.099088836897359519 := by
  simpa [Interactive.Copies.lowP,Interactive.Copies.highP] using Interactive.Copies.bracket

example (n : Noise) (μ : Law Bool) (d : ℕ) :
    (∃ z ∈ (Interactive.protocol d).available n μ μ, maxExcess z = Interactive.Copies.value n) ↔
      2 ≤ d ∧ Weak.HasEvent μ (Interactive.Copies.rate n) :=
  Interactive.Copies.fixed_iff

namespace SharedCoin
open Interactive.Copies

noncomputable def privateCoin (n : Noise) : Law Bool :=
  coin (rate n) (rate_mem n).1 ((rate_mem n).2.trans (by norm_num))

/-- At the price tie, 26 conversation partitions give 22 distinct
sets of conditional action laws. Eight are maximal under inclusion. -/
example :
    let n := Interactive.Copies.switchNoise
    let μ := privateCoin n
    (partitions n μ).ncard = 26 ∧ (profiles n μ).ncard = 22 ∧
      {p | Maximal (· ∈ profiles n μ) p}.ncard = 8 := by
  let n := Interactive.Copies.switchNoise
  have a : (privateCoin n).p true = rate n := rfl
  obtain ⟨b,c⟩ := profile_count a
  change (partitions n _).ncard = _ ∧ (profiles n _).ncard = _ ∧ _
  rw [partition_count a,b,c]
  simp [Plan.count,Plan.classCount,Plan.maximalCount,n]

/-- At the same tie, two optimal transcripts on one law are
indistinguishable to every randomized decision problem on the
bits. A pair of error caps separates their deterministic guesses. -/
example :
    let n := Interactive.Copies.switchNoise
    let μ := privateCoin n
    let r := record (true,true) .split
    let t := record (true,true) .bit
    maxExcess (Interactive.Copies.raw n μ r) = Interactive.Copies.value n ∧
    maxExcess (Interactive.Copies.raw n μ t) = Interactive.Copies.value n ∧
    (Dialogue.signal μ μ r).decisions = (Dialogue.signal μ μ t).decisions ∧
    ∃ e : Bool → ℝ, (∃ d, ∀ j, (law n μ μ).error (Masks.parity j) r d ≤ e j) ∧
      ¬∃ d, ∀ j, (law n μ μ).error (Masks.parity j) t d ≤ e j := by
  let n := Interactive.Copies.switchNoise
  exact split_choice (i := (true,true)) (μ := privateCoin n) (n := n) rfl
    (allowed_iff.mpr ⟨le_rfl,order_limits.1.le⟩)

/-- At 14% disagreement, answering on the common face of a
disagreement is the unique robust choice when the first speaker,
marked bit and reply on a miss are fixed. -/
example :
    let n : Noise := ⟨0.14,by norm_num,by norm_num⟩
    let μ := privateCoin n
    let q := rate n
    let c := q ^ 3 / (1 + q)
    IsLeast {e | ∃ m, Protects n μ (true,true) m e} c ∧
    ∀ m, Protects n μ (true,true) m c ↔ m = .heavy := by
  let n : Noise := ⟨0.14,by norm_num,by norm_num⟩
  have b : Interactive.Copies.switchNoise.p ≤ n.p := by
    refine Interactive.Copies.bracket.2.le.trans ?_
    norm_num [Interactive.Copies.highP,n]
  have t : ¬ n.p ≤ Disclosure.bit.limit.p := by
    apply not_le.mpr
    exact Disclosure.bit.bracket.2.trans (by norm_num [Disclosure.hi,n])
  have u : n.p ≤ Disclosure.heavy.limit.p := by
    exact le_trans (by norm_num [Disclosure.lo,n]) Disclosure.heavy.bracket.1.le
  have a : (privateCoin n).p (true,true).2 = rate n := rfl
  have r : regret n = rate n ^ 3 / (1 + rate n) := by simp [regret,t,u,heavyLoss]
  refine ⟨r ▸ minimax (i := (true,true)) a b,fun m => ?_⟩
  have c := protects_regret (i := (true,true)) (m := m) a
  rw [r,Robust,ite_eq_right t,ite_eq_left u] at c
  exact c.trans ⟨fun h => h.2,by rintro rfl; exact ⟨⟨by decide,allowed_iff.mpr ⟨b,u⟩⟩,rfl⟩⟩

/-- At 15%, the two informative marks tie with an unknown prior.
For the noisy pair itself, marking a disagreement wins strictly. -/
example :
    let n : Noise := ⟨0.15,by norm_num,by norm_num⟩
    let μ := privateCoin n
    let q := rate n
    let i := (true,true)
    (∀ m, Protects n μ i m (regret n) ↔ m = .rare ∨ m = .both) ∧
      ∀ m, Prior.Protects n μ i (square n).p m (n.p * q^2 * (1-q) / 2) ↔ m = .rare := by
  let n : Noise := ⟨0.15,by norm_num,by norm_num⟩
  have a : (privateCoin n).p (true,true).2 = rate n := rfl
  have u : Disclosure.heavy.limit.p < n.p :=
    Disclosure.heavy.bracket.2.trans (by norm_num [Disclosure.hi,n])
  have t := order_limits.2.2.1.trans u
  have b := (order_limits.1.trans (order_limits.2.1.trans t)).le
  have r : Repeats n .rare := ⟨by decide,allowed_iff.mpr b⟩
  have s : Repeats n .both := ⟨by decide,allowed_iff.mpr b⟩
  constructor
  · intro m
    rw [protects_regret (i := (true,true)) a,Robust,ite_eq_right t.not_ge,ite_eq_right u.not_ge]
    exact ⟨And.right,fun e => ⟨by rcases e with rfl|rfl <;> assumption,e⟩⟩
  intro m
  have h := (Prior.noisy (i := (true,true)) a b).2 m
  rw [ite_eq_right t.not_ge,ite_eq_right u.not_ge,ite_eq_right t.not_ge,ite_eq_right u.not_ge] at h
  exact h.trans ⟨And.right,by rintro rfl; exact ⟨r,rfl⟩⟩

/-- At 15% noise, the simultaneous marks are minimax at 30%
contamination but still suboptimal at 29%. The opening stays fixed. -/
example :
    let n : Noise := ⟨0.15,by norm_num,by norm_num⟩
    let wins (c : ℝ) := Uncertain.Protects n (privateCoin n) (true,true)
      (Uncertain.contamination n c) .both
      (Uncertain.rareCap (rate n) (Uncertain.total c) (Uncertain.disagreement n c))
    ¬ wins 0.29 ∧ wins 0.30 := by
  let n : Noise := ⟨0.15,by norm_num,by norm_num⟩
  have a : (privateCoin n).p (true,true).2 = rate n := rfl
  have u : Disclosure.heavy.limit.p < n.p :=
    Disclosure.heavy.bracket.2.trans (by norm_num [Disclosure.hi,n])
  have h := Uncertain.fifteen n rfl
  have f (c : ℝ) (b : c ∈ Set.Icc (0 : ℝ) 1) :=
    (Uncertain.late_policy (i := (true,true)) a u b).2 .both
  exact ⟨fun v => by
    have w := ((f 0.29 (by norm_num) |>.mp v).resolve_left (by decide)).2
    linarith only [w,h.1],
    (f 0.30 (by norm_num)).mpr (.inr ⟨rfl,by linarith only [h.2]⟩)⟩

/-- When selecting the reply with an external public coin, the
very same threshold makes a fair draw optimal. -/
example :
    let n : Noise := ⟨0.15,by norm_num,by norm_num⟩
    let share (c : ℝ) :=
      let l := Uncertain.losses n (Uncertain.total c) (Uncertain.disagreement n c)
      Rati.Learning.Choice.share l.1 l.2
    share 0.29 < 1/2 ∧ share 0.30 = 1/2 := by
  let n : Noise := ⟨0.15,by norm_num,by norm_num⟩
  have u : Disclosure.heavy.limit.p < n.p :=
    Disclosure.heavy.bracket.2.trans (by norm_num [Disclosure.hi,n])
  have r := Uncertain.fifteen n rfl
  have b := Uncertain.contaminated n (true,true) (show (0.29 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  have v := Uncertain.lottery_half (order_limits.2.2.1.trans u) b.pos b.positive
  refine ⟨lt_of_le_of_ne v.2.1 (fun e => ?_),
    (Uncertain.fair_iff u (c := 0.30) (by norm_num)).mpr ?_⟩
  · have t := (Uncertain.fair_iff u (c := 0.29) (by norm_num)).mp e
    linarith only [t,r.1]
  linarith only [r.2]

/-- At 14% noise with the actual prior, 37 rounds cannot improve
on repeating the best single reply. With 38 rounds one can. -/
example :
    let n : Noise := ⟨0.14,by norm_num,by norm_num⟩
    let better (N : ℕ) [NeZero N] :=
      ∃ ε < Uncertain.regret n (Uncertain.total 0) (Uncertain.disagreement n 0),
      ∃ s : Fin N → Mode,
        Uncertain.Scheduled n (privateCoin n) (true,true) (Uncertain.contamination n 0) s ε
    ¬ better 37 ∧ better 38 := by
  let n : Noise := ⟨0.14,by norm_num,by norm_num⟩
  have u : Disclosure.bit.limit.p < n.p :=
    Disclosure.bit.bracket.2.trans (by norm_num [Disclosure.hi,n])
  have h := Uncertain.contaminated n (true,true) (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  have f := Uncertain.schedule_improves (μ := privateCoin n) h rfl u
  have r := (Uncertain.fourteen n rfl).1
  refine ⟨fun v => ?_, (f 38).mpr (by exact_mod_cast r.2)⟩
  have a := (f 37).mp v
  exact r.1.not_gt (by exact_mod_cast a)

/-- Now require a single schedule per source that works even before
the family of future priors is specified. -/
example : ¬ Uncertain.ImprovesAll 40 ∧ Uncertain.ImprovesAll 41 := by
  rw [Uncertain.fixed_iff,Uncertain.fixed_iff]
  decide

/-- Let the rival change the marked bit as well as the answer.
Now even stopping has the very same worst loss as marking rare
disagreements, despite strictly less information. -/
example :
    let n : Noise := ⟨0.15,by norm_num,by norm_num⟩
    let μ := privateCoin n
    let t := 1-rate n
    let s (m : Mode) := record (true,true) m
    IsGreatest (Global.gains n μ (s .stop)) (t^2*(1-t^2)/(1+t^2)) ∧
    IsGreatest (Global.gains n μ (s .rare)) (t^2*(1-t^2)/(1+t^2)) := by
  let n : Noise := ⟨0.15,by norm_num,by norm_num⟩
  have u : Disclosure.heavy.limit.p < n.p :=
    Disclosure.heavy.bracket.2.trans (by norm_num [Disclosure.hi,n])
  have b := order_limits.2.2.1.trans u
  have z := order_limits.1.trans (order_limits.2.1.trans b)
  have e : (privateCoin n).p true = rate n := rfl
  have f (m : Mode) (a : Allowed n m) :
      IsGreatest (Global.gains n (privateCoin n) (record (true,true) m))
        ((1-rate n)^2*(1-(1-rate n)^2)/(1+(1-rate n)^2)) := by
    have k : Form n (privateCoin n) (record (true,true) m) :=
      .inl ⟨(true,true),e,m,a,fun _ _ => Iff.rfl⟩
    have j := Global.conversations e z k.two k.price
    rw [Global.radius_eq z.le,ite_eq_right b.not_ge,ite_eq_right u.not_ge] at j
    exact j
  exact ⟨f .stop (allowed_iff.mpr z.le),f .rare (allowed_iff.mpr z.le)⟩

/-- With 25% of the prior unknown, the same two replies separate.
The opponent may still change either speaker or the marked bit. -/
example :
    let n : Noise := ⟨0.15,by norm_num,by norm_num⟩
    let μ := privateCoin n
    let g (m : Mode) := Global.competing n μ (Uncertain.contamination n 0.25)
      (record (true,true) m)
    ∃ x y, IsGreatest (g .rare) x ∧ IsGreatest (g .stop) y ∧ x < y := by
  let n : Noise := ⟨0.15,by norm_num,by norm_num⟩
  have u : Disclosure.heavy.limit.p < n.p :=
    Disclosure.heavy.bracket.2.trans (by norm_num [Disclosure.hi,n])
  let l : Global.Late.LawData := ⟨n,u,0.25,by norm_num⟩
  have e : (privateCoin n).p true = l.q := rfl
  have f (m : Mode) (a : Repeats n m) :
      IsGreatest (Global.competing n (privateCoin n) (Uncertain.contamination n 0.25)
        (record (true,true) m)) (l.loss (decide (m = .rare))) :=
    l.cost e (a := (true,false,m)) a (Rati.Learning.Channel.BlackwellDominates.refl _)
      (Rati.Learning.Channel.BlackwellDominates.refl _)
  refine ⟨l.loss true,l.loss false,f .rare (l.late_modes.mpr (.inr (.inr rfl))),
    f .stop (l.late_modes.mpr (.inl rfl)),l.prefer_iff.mpr ⟨?_,?_⟩⟩
  · exact (l.fifteen rfl).1.2.trans (by norm_num [l])
  norm_num [l]

end SharedCoin

/-- Either relax the common bias or let a joint encoder see both
reports. Taking the cheaper option gives the unrestricted price. -/
example (n : Noise) :
    Masks.optimum n = min (commonValue Bool n.p) (Dialogue.value n) ∧
    (max (commonValue Bool n.p) (Dialogue.value n) < Interactive.Copies.value n ↔
      n.p ∈ Set.Ioo Dialogue.switchNoise.p Diagonal.crossing.p) :=
  ⟨Interactive.Copies.joint_choice n,(Interactive.Copies.windows n).1⟩

/-- A single uniqueness result covers eight one-pair models and
the long-block limit. -/
example (m : Masks.Model) (n : Noise) :
    Masks.Model.cost n m ≤ m.height ∧ (Masks.Model.cost n m = m.height ↔ n = m.hardest) :=
  m.peak n

example (d : ℕ) (hd : 2 ≤ d) (n : Noise) :
    Interactive.price n d ≤ Dialogue.value Dialogue.switchNoise ∧
    (Interactive.price n d = Dialogue.value Dialogue.switchNoise ↔ n = Dialogue.switchNoise) := by
  rw [(Interactive.reply_iff n).mpr hd]
  exact Dialogue.peak n

/-- Even with unequal budgets the value of a reply has a simple domain. -/
example (n : Noise) {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    Dialogue.jointFloor n l r < Parallel.jointFloor n l r ↔
      l ∈ Set.Ioo 0 (Real.binEntropy n.p) ∧ r ∈ Set.Ioo 0 (Real.binEntropy n.p) :=
  Dialogue.gain_iff n hl hr

/-- Add the agreement gate to either communication model. -/
example (n : Noise) :
    (commonValue Bool n.p, optimum n) =
      (min (Real.binEntropy n.p / 2) (Parallel.value n),
        min (Real.binEntropy n.p / 2) (Dialogue.value n)) :=
  Dialogue.gate_pair n

/-- Changing just the cap in one scalar equation evaluates both minima. -/
example (n : Noise) {t : ℝ} (h : t ∈ Dialogue.allowances n) :
    (Dialogue.balance n (Dialogue.fullPrice n) t = 0 ↔ t = Dialogue.value n) ∧
    (Dialogue.balance n (Real.binEntropy n.p / 2) t = 0 ↔ t = optimum n) :=
  ⟨Dialogue.dialogue_root n h, Dialogue.joint_root n h⟩

example : Dialogue.switchNoise.p ∈
    Set.Ioo (0.095376534502827770 : ℝ) 0.095376534502827774 := by
  simpa [Dialogue.lowP, Dialogue.highP] using Dialogue.switch_bracket

example (n : Noise) : (∃ μ : Law Bool, Dialogue.Attains n μ (uniform Unit)) ↔
    n.p ≤ Dialogue.switchNoise.p :=
  Dialogue.one_sided n

/-- On one source the same optimal price can buy two good predictions
or two poor ones. The four bounds here are certified in Lean. -/
example :
    let n := Dialogue.switchNoise
    ∃ μ ν : Law Bool, ∃ e f : Bool → ℝ, Dialogue.Profile n μ ν e ∧ Dialogue.Profile n μ ν f ∧
      e false < 0.086 ∧ e true < 0.010 ∧ 0.314 < f false ∧ 0.307 < f true := by
  obtain ⟨μ,ν,a,b⟩ := Dialogue.same_source
  obtain ⟨u,v,w,z⟩ := Dialogue.switch_errors
  exact ⟨μ,ν,_,_,a,b,u.2.trans (by norm_num),v.2.trans (by norm_num),
    lt_trans (by norm_num) w.1,lt_trans (by norm_num) z.1⟩

/-- Arbitrary finite conversations retaining the complete transcript. -/
example (n : Noise) (d : ℕ) :
    (∃ z ∈ (Interactive.protocol d).attainable n, maxExcess z = optimum n) ↔
      2 ≤ d ∧ star.p ≤ n.p :=
  Interactive.rounds_iff n d

/-- Compactness alone already gives a six-message bound. -/
example (n : Noise) :
    IsLeast (maxExcess '' (⋃ d, (Interactive.protocol d).attainable n))
      (Interactive.price n 6) ∧ Interactive.price n 2 = Dialogue.value n :=
  ⟨by rw [Interactive.six]; exact Interactive.all_minimum n, Interactive.two n⟩

/-- At a fixed noise below the switch, no sequence of larger
conversations or mask alphabets can approach the joint optimum. -/
example (n : Noise) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ d z, z ∈ (Interactive.protocol d).attainable n →
      optimum n + ε ≤ maxExcess z) ↔ n.p < star.p :=
  Interactive.uniform_gap n

/-- The lower bound holds before the four-report reduction. The
price is achieved by one reply for every imperfect flip rate. -/
example (n : Noise) (d : ℕ) :
    (Interactive.price n d = Dialogue.value n ↔ 2 ≤ d) ∧
      IsLeast ((fun z => maxExcess z - optimum n) '' (⋃ k, (Interactive.protocol k).attainable n))
        (max 0 (Dialogue.value n - Real.binEntropy n.p / 2)) :=
  ⟨Interactive.reply_iff n,Interactive.gap_minimum n⟩

example (n : Noise) {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
    {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → Masks.World U V}
    {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D} {d : ℕ}
    (push : ρ.Push (Masks.law n μ ν) proj) (dec : Decodes (fun i => Masks.obs i ∘ proj) a)
    (messages : Interactive.Public d proj (a Finset.univ)) :
    Dialogue.value n ≤ worst ρ (fun i => Masks.obs i ∘ proj) a :=
  Interactive.records_lower n push dec messages

/-- Equality for arbitrary finite transcripts forces the very same
partition as an optimal reply, even on the original source. -/
example (n : Noise) {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
    {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → Masks.World U V}
    {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D} {d : ℕ}
    (push : ρ.Push (Masks.law n μ ν) proj) (dec : Decodes (fun i => Masks.obs i ∘ proj) a)
    (messages : Interactive.Public d proj (a Finset.univ)) :
    worst ρ (fun i => Masks.obs i ∘ proj) a = Dialogue.value n ↔
      Interactive.OptimalShared n μ ν proj (a Finset.univ) ∧
      ∀ i, Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w,Masks.obs i (proj w))) :=
  Interactive.optimal_records_iff push dec messages

/-- An arbitrary number of turns cannot replace a missing event
probability if the goal is to attain the free-law optimum. -/
example (n : Noise) (d : ℕ) {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V) :
    (∃ z ∈ (Interactive.protocol d).available n μ ν, maxExcess z = Dialogue.value n) ↔
    2 ≤ d ∧ ∃ q r, Dialogue.Wins n q r ∧
      ((Weak.HasEvent μ q ∧ Weak.HasEvent ν r) ∨ (Weak.HasEvent ν q ∧ Weak.HasEvent μ r)) :=
  Interactive.events_iff

open Interactive.ThirdTurn in
/-- The mask probabilities matter. With both ternary laws fixed,
exactly three messages attain the arbitrary-depth minimum. -/
example (d : ℕ) :
    (∃ z ∈ (Interactive.protocol d).available source mask mask,
      maxExcess z = Priority.left source.p (1/128) (11/64)) ↔ 3 ≤ d :=
  messages d

open Interactive.ThirdTurn in
example :
    (∃ z ∈ (Interactive.protocol 3).available source mask mask,
      ∀ t ∈ (Interactive.protocol 2).available source mask mask,
        maxExcess z + 0.0015 < maxExcess t) ∧
    IsLeast (maxExcess '' (⋃ d, (Interactive.protocol d).available source mask mask))
      (Priority.left source.p (1/128) (11/64)) :=
  ⟨third_beats_two,exact_minimum⟩

end Conversation

/-- No extra randomness can give another optimizer. The marked branch
allows priority, both marks, or a separate disagreement label. -/
example {n : Noise} {μ : Law Bool} {E S : Type} [Fintype E] {ρ : Law E}
    {proj : E → Masks.World Bool Bool} (s : E → S)
    (push : ρ.Push (Masks.law n μ μ) proj) :
    objective ρ (fun j => Masks.obs j ∘ proj) s = Masks.commonValue Bool n.p ↔
      (n.p ≤ Diagonal.crossing.p ∧ Masks.GateShared proj s) ∨
      (Diagonal.crossing.p ≤ n.p ∧ Masks.Binary.Form n μ proj s) :=
  Masks.binary_shared_iff push

/-- On the marked branch the fourth label can lower one reader's
error by the mass of a single cell. All three pairs are attainable. -/
example (n : Noise) (r : Bool → ℝ) :
    let q := Diagonal.bias n
    let e := (1 - 2 * (1 - n.p) * q + (1 - n.p) * q ^ 2) / 2
    Masks.Binary.Attainable n r ↔
      (n.p ≤ Diagonal.crossing.p ∧ ∀ j, r j = n.p / 2) ∨
      (Diagonal.crossing.p ≤ n.p ∧
        ((∀ j, r j = e) ∨ ∃ j, r j = e ∧ r (!j) = e - n.p * q ^ 2 / 2)) :=
  Masks.binary_forecasts n r

/-- The same law is sampled independently by both readers. The
minimum depends on its permitted support size in just three ways. -/
example (n : Noise) (U : Type) [Fintype U] [Nonempty U] :
    Masks.commonValue U n.p =
      if Fintype.card U ≤ 1 then n.target
      else if Fintype.card U = 2 then Diagonal.value n
      else Masks.optimum n :=
  Masks.common_by_size n U

/-- A fixed common bias helps immediately exactly when it has
the indicated atom. A rounded value need not qualify. -/
example (μ : Law Bool) :
    (∀ ε : ℝ, 0 < ε → ∃ n : Noise,
        n.p ∈ Set.Ioo Diagonal.crossing.p (Diagonal.crossing.p + ε) ∧ CanSave n μ μ) ↔
      ∃ b, μ.p b = Diagonal.gateMark Diagonal.crossing :=
  Masks.binary_onset_iff

example (n : Noise) (μ : Law Bool) (cap : n.p ≤ 0.16011) (win : CanSave n μ μ) :
    ∃ b, |μ.p b - Diagonal.gateMark Diagonal.crossing| < 168 * (n.p - Diagonal.crossing.p) :=
  Masks.binary_location cap win

/-- The common binary minimum also has its own unique global peak. -/
example (n : Noise) :
    Masks.commonValue Bool n.p ≤ Real.binEntropy Diagonal.crossing.p / 2 ∧
      (Masks.commonValue Bool n.p = Real.binEntropy Diagonal.crossing.p / 2 ↔
        n.p = Diagonal.crossing.p) :=
  Masks.binary_peak n

/-- Until 0.16011 even a fixed pair of arbitrary finite laws keeps
at least one twentieth of each gate-budget increase as extra saving. -/
example {n m : Noise} {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V)
    (win : CanSave n μ ν) (up : n.p ≤ m.p) (cap : m.p ≤ 0.16011) :
    n.target - Masks.fixedValue n μ ν + (m.target - n.target) / 20 ≤
      m.target - Masks.fixedValue m μ ν :=
  Masks.fixed_saving_growth (Masks.fixed_lt_iff.mpr win) up cap

/-- At the crossing a two-label gate is always available. The same
two mask laws also admit the three-label solution exactly when they fit. -/
example (n : Noise) (cross : n.p = star.p)
    {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V) (k : ℕ) :
    (∃ (E S : Type) (_ : Fintype E) (ρ : Law E) (proj : E → Masks.World U V) (s : E → S),
      ρ.Push (Masks.law n μ ν) proj ∧
      objective ρ (fun i => Masks.obs i ∘ proj) s = Masks.optimum n ∧
      (Set.range s).ncard = k) ↔ k = 2 ∨ (Fits n μ ν ∧ k = 3) := by
  rw [Masks.TiesOnFour.count_iff (Masks.tiesOnFour n)]
  simp [cross]

/-- The pairwise-information test distinguishes the two types of
optimizer, even at the exact crossing. -/
example {n : Noise}
    {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
    {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → Masks.World U V}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (push : ρ.Push (Masks.law n μ ν) proj) (dec : Decodes (fun i => Masks.obs i ∘ proj) a)
    (opt : worst ρ (fun i => Masks.obs i ∘ proj) a = Masks.optimum n) (i : Bool) :
    ρ.H (a Finset.univ) - ρ.given (a Finset.univ) (Masks.obs i ∘ proj) =
      info ρ (fun j => Masks.obs j ∘ proj) ↔ (Set.range (a Finset.univ)).ncard = 3 := by
  have solution := Masks.fullSolution n
  exact ((solution.2 push dec).mp opt).1.balanced_iff_three push i

/-- The same threshold is the unique peak. -/
example (n : Noise) :
    Masks.optimum n ≤ Real.binEntropy star.p / 2 ∧
      (Masks.optimum n = Real.binEntropy star.p / 2 ↔ n.p = star.p) :=
  Masks.peak n

/-- Each intermediate value of the scalar formula occurs exactly once
on either side of the peak. -/
example {t : ℝ} (h : t ∈ Set.Ioo 0 (Real.binEntropy star.p / 2)) :
    (∃! n : Noise, n.p < star.p ∧ pinScore n = t) ∧
      (∃! n : Noise, star.p < n.p ∧ pinScore n = t) :=
  ⟨score_inverse_below h,score_inverse_above h⟩

/-- Even choosing the other law after the noise is known leaves
only finitely many exact matches above the crossing. -/
example {U : Type} [Fintype U] (μ : Law U) :
    {n : Noise | star.p < n.p ∧ Masks.CanPartner n μ}.Finite :=
  (Masks.middleFlags.finite_partners μ).1

/-- One mask is uniform. The partner may have any finite law. -/
example (U : Type) [Fintype U] [Nonempty U] :
    (∃ n : Noise, star.p < n.p ∧ Masks.CanPartner n (Masks.uniform U)) ↔ 7 ≤ Fintype.card U :=
  Masks.middleFlags.uniform_partner U

/-- A one-in-eight event plays the first role at a lower noise than
the second. These are the only possibilities above the crossing. -/
example :
    ∃ n m : Noise, star.p < n.p ∧ n.p < m.p ∧
      firstMark n (pinScore n) = 1 / 8 ∧ secondMark m (pinScore m) = 1 / 8 ∧
      {i : Noise | star.p < i.p ∧ Masks.CanPartner i (Masks.uniform (Fin 8))} = {n,m} :=
  Masks.middleFlags.uniform_eight_hits

/-- At the same law and the same optimal compression score, a gate
predicts either parity with less than 8% error. Every decoder using
only the other optimal shared message has more than 39.1% error. -/
example :
    ∃ (α : Law (Option Bool)) (g : Masks.World (Option Bool) (Option Bool) → Bool)
      (s : Masks.World (Option Bool) (Option Bool) → Bool × Bool),
      let ρ := Masks.law crossingNoise α α
      worst ρ Masks.obs (raw Masks.obs g) = Masks.optimum crossingNoise ∧
      worst ρ Masks.obs (raw Masks.obs s) = Masks.optimum crossingNoise ∧
      ∃ d, ∀ i, ρ.error (Masks.parity i) g d < 0.08 ∧
        ∀ f, 0.391 < ρ.error (Masks.parity i) s f :=
  Masks.Risk.same_source

namespace FrozenRecords
open Rati.Learning Masks.Frozen

/-- Design the shared label once. Only the later noise varies.
The two costs tie at the crossing. Independent gate retention and a
fixed sample budget have different exact simulation thresholds. -/
example :
    ∃ D : Device,
      worst (D.source crossingNoise) Masks.obs (raw Masks.obs hit) =
        Masks.optimum crossingNoise ∧
      worst (D.source crossingNoise) Masks.obs (raw Masks.obs D.marks) =
        Masks.optimum crossingNoise ∧
      ∀ (m n : ℕ), 0 < n →
        ((D.gates.iid m).BlackwellDominates (D.flags.iid n) ↔ n ≤ m) ∧
        (¬ (D.flags.iid m).BlackwellDominates (D.gates.iid n)) ∧
        ∀ r : ℝ, ∀ hr : r ∈ Set.Icc (0 : ℝ) 1,
          ((D.partialGates hr).iid n).BlackwellDominates (D.flags.iid n) ↔ keep ≤ r := by
  obtain ⟨D⟩ := devices
  exact ⟨D, D.tied.1, D.tied.2, fun m n hn =>
    ⟨D.gate_count, D.no_return m hn, fun _ hr => D.retention hn hr⟩⟩

/-- The reverse error for one gate is exponentially small and strictly
positive. These constants do not identify its best exponent. -/
example (D : Device) {m : ℕ} (hm : 0 < m) :
    (D.flags.iid m).Simulates D.gates (1500 / m * Real.exp (-(m:ℝ) / 12000)) ∧
      ∀ ε, (D.flags.iid m).Simulates D.gates ε → 1 / (96 * (6 : ℝ) ^ m) ≤ ε :=
  ⟨D.approximate_gate hm, fun _ h => D.gate_lower hm h⟩

/-- The two test laws determine the order on the whole family.
See Device.classify for the passage from any attaining decoder. -/
example {D : Device} {Y Z : Type} [Fintype Y] [Fintype Z] {K : Channel Noise Y ℝ}
    {L : Channel Noise Z ℝ} {u v x y : Noise} (a : D.Fitted u K) (b : D.Fitted v L)
    {m n : ℕ} (hn : 0 < n) (hne : x ≠ y) :
    (K.iid m).BlackwellDominates (L.iid n) ↔
      n ≤ m ∧ tvDist (L x) (L y) ≤ tvDist (K x) (K y) :=
  a.exchange b hn hne

/-- If a wrong answer about the side of the crossing costs the
distance to it, one gate rule beats every randomized flag rule
with up to 43 times as many samples in worst-case regret. -/
example (D : Device) {m n : ℕ} (hn : 169 ≤ n) (hm : m ≤ 43 * n) :
    ∃ x y : Noise, ∀ (d : (Fin m → Bool × Bool) → ProbDist Bool ℝ) (w : Noise),
      loss w ((D.gateLaw w).iid n) Masks.Frozen.choose <
        (loss x ((D.flagLaw x).iid m) d + loss y ((D.flagLaw y).iid m) d) / 2 := by
  obtain ⟨x, y, _, _, h⟩ := D.beats hn hm
  exact ⟨x, y, fun d w => (h d w).1.trans_lt (h d w).2⟩

/-- Tolerance is for the full output law, jointly over all gates.
A single noisy estimate followed by independent draws suffices
with a fixed overhead. -/
example (D : Device) {m n : ℕ} (hm : 0 < m) (hn : 250 ≤ n) :
    ((D.flags.iid m).Simulates (D.gates.iid n) 0.01 → 600 * n < m) ∧
      (D.flags.iid m).Simulates (D.gates.iid n) (Real.sqrt (248 * n / m)) :=
  ⟨D.six_hundred hn, D.stream_bound hm n⟩

open Filter Topology in
example (D : Device) {M N : ℕ → ℕ} {e : ℕ → ℝ}
    (h : ∀ᶠ i in atTop, (D.flags.iid (M i)).Simulates (D.gates.iid (N i)) (e i))
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ i in atTop, 978.73 * N i < (M i : ℝ) :=
  D.necessary_flags h hn he (by norm_num) ratio_end.1.1

open SampleConversion

/-- A fixed number of ordered records per gate. 979 suffices
asymptotically, while 978 fails, even if the simulator processes
the whole sample at once. -/
example (D : Device) :
    Vanishing D.flags D.gates (fun n => n * 979) (fun n => n * 1) ∧
    ¬ Vanishing D.flags D.gates (fun n => n * 978) (fun n => n * 1) := by
  rw [D.make_gates (growing_multiples Nat.zero_lt_one),
    D.make_gates (growing_multiples Nat.zero_lt_one),
    atLeast_multiples Nat.zero_lt_one, atLeast_multiples Nat.zero_lt_one]
  simp only [Nat.cast_one, mul_one, Nat.cast_ofNat, not_le]
  constructor <;> linarith only [ratio_end.1.1, ratio_end.1.2]

/-- In the reverse direction, a single gate per 688 labels
suffices. A single gate per 689 fails. -/
example (D : Device) :
    Vanishing D.gates D.flags (fun n => n * 1) (fun n => n * 688) ∧
    ¬ Vanishing D.gates D.flags (fun n => n * 1) (fun n => n * 689) := by
  have ha : 0 < 688 := by decide
  have hb : 0 < 689 := by decide
  rw [D.make_flags (growing_multiples ha), D.make_flags (growing_multiples hb),
    atLeast_multiples ha, atLeast_multiples hb]
  simp only [Nat.cast_one, Nat.cast_ofNat, div_mul_eq_mul_div, div_le_iff₀ ratio_zero_pos,
    not_le]
  constructor <;> linarith only [ratio_end.2.1, ratio_end.2.2]

/-- A faithful intermediate data set forces a loss on return.
The intermediate sample size is an unrestricted function of n. -/
example (D : Device) :
    (∃ J, Vanishing D.gates D.flags (fun n => n * 1000) J ∧
      Vanishing D.flags D.gates J (fun n => n * 703)) ∧
    ¬ (∃ J, Vanishing D.gates D.flags (fun n => n * 1000) J ∧
      Vanishing D.flags D.gates J (fun n => n * 704)) := by
  rw [D.cycle_blocks (by decide : 0 < 703), D.cycle_blocks (by decide : 0 < 704)]
  simp only [Nat.cast_ofNat, not_le]
  constructor <;> linarith only [efficiency_box.1, efficiency_box.2]

open Filter in
/-- A later scientist wants independent samples of the disagreement
indicator. No fixed multiple of the squared output count suffices
for an optimal one-pair record. -/
example {D : Device} {Y : Type} [Fintype Y] {K : Channel Noise Y ℝ}
    {x : Noise} (h : D.Fitted x K) {M N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    Vanishing K disagreements M N ↔
      Tendsto (fun i => (M i : ℝ) / (N i : ℝ) ^ 2) atTop atTop :=
  h.disagreements_iff hn

/-- Mark one in a hundred disagreements on average. Exactly one
hundred public readings per requested bit suffice asymptotically.
Every gate answer remains available. -/
example (D : Device) :
    ∃ s : Selection, s.rate = 1 / 100 ∧ s.archive.BlackwellDominates D.gates ∧
      Vanishing s.archive disagreements (fun n => n * 100) (fun n => n * 1) ∧
      ¬ Vanishing s.archive disagreements (fun n => n * 99) (fun n => n * 1) := by
  let s : Selection := ⟨1 / 100, by norm_num, by norm_num⟩
  refine ⟨s,rfl,s.keep_gate D,?_⟩
  rw [s.sharp (growing_multiples Nat.zero_lt_one), s.sharp (growing_multiples Nat.zero_lt_one),
    atLeast_multiples Nat.zero_lt_one, atLeast_multiples Nat.zero_lt_one]
  norm_num [s]

/-- One fixed selection meets the storage tolerance simultaneously
throughout the gate regime. -/
example {ε : ℝ} (he : 0 < ε) :
    ∃ s : Selection, ∀ x : Noise, x.p ≤ star.p →
      s.cost x ∈ Set.Ioo (Masks.optimum x) (Masks.optimum x + ε) := by
  obtain ⟨s,_,h,_⟩ := Selection.affordable he
  exact ⟨s,h⟩

open Filter in
/-- Compare all mark rates, even when the selected fraction exceeds
a half. The rate for the gate and mark changes formula there. -/
example (μ ν : Law Bool) {M N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    (Vanishing (record (fun x => Masks.law x μ ν) Selection.label) disagreements M N ↔
      AtLeast M N (max (1 / μ.p true) (3 - 2 * μ.p true))) ∧
    (Vanishing (record (fun x => Masks.law x μ ν) Selection.mark) disagreements M N ↔
      AtLeast M N (2 / μ.p true - 1)) :=
  ⟨Selection.all_rates μ ν hn,Selection.alone μ ν hn⟩

open Filter BinarySource.EqualStrength in
/-- Both instruments have strength 3/8, accuracy 3/4 and the same
fair output law. One certifies the bit one time in three. -/
example {M N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    (Vanishing ((link true).comp disagreements) disagreements M N ↔ AtLeast M N 3) ∧
    (Vanishing ((link false).comp disagreements) disagreements M N ↔ Superquadratic M N) :=
  costs disagreement_range hn

open BinarySource in
/-- Choose any list before seeing the instruments. Both can
predict a single bit with error at most 1%. At the same one-bit
decision values and survey strength, one can reproduce a sample
with just two readings per bit. -/
example {I : Type} [Finite I] {A : I → Type} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (g : ∀ i, Bool → A i → ℝ) :
    ∃ K L : Channel Bool Tags.Reading ℝ,
      (∀ i, K.optimum (g i) = L.optimum (g i)) ∧ BinaryLink.strength K = BinaryLink.strength L ∧
      K.Simulates Channel.id (1 / 100) ∧ L.Simulates Channel.id (1 / 100) ∧
      Vanishing (K.comp disagreements) disagreements (fun n => n * 2) (fun n => n * 1) ∧
      ∀ M, Vanishing (L.comp disagreements) disagreements M (fun n => n * 1) ↔
        Superquadratic M (fun n => n * 1) := by
  obtain ⟨K,L,h⟩ := Tags.six g (a:=98/100) (w:=1/2) (by norm_num) (by norm_num)
  have cost := h.cost _ _ disagreement_range
  refine ⟨K,L,h.values,h.survey,by convert h.left using 1; norm_num,
    by convert h.right using 1; norm_num,?_,fun M =>
      (cost M _ (growing_multiples Nat.zero_lt_one)).2⟩
  rw [(cost _ _ (growing_multiples Nat.zero_lt_one)).1,atLeast_multiples Nat.zero_lt_one]
  norm_num

open BinarySource in
/-- Two equal exact readings on the assertion test give the
certificate probability. Such a stopping point always exists. -/
example {Y : Type} [Fintype Y] (K : Channel Bool Y ℝ) :
    ∃ n : ℕ, bid K n = bid K (n + 1) ∧ bid K n = certified K true := by
  obtain ⟨n,h⟩ := (bid_stops K).exists
  exact ⟨n,h,(bid_iff K (lt_add_one _)).mp h⟩

open BinarySource.Calibration BinarySource.Calibration.Binary in
/-- Calibrate a two-label device on one hundred known true inputs.
Assume every possible label on false has probability at least a half.
A ninth known false input buys the full value of learning the false row. -/
example : IsLeast {r : ℝ | Feasible (1/2) 8 100 r} (1/289) ∧
    ∀ m ≥ 9, IsLeast {r : ℝ | Feasible (1/2) m 100 r} (1/484) := by
  refine ⟨?_,fun _ h => ninth h⟩
  have h := eight
  rw [eight_risk] at h
  norm_num at h
  exact h

open BinarySource.Calibration in
/-- A third possible label rules out the same guarantee at
every finite count of negative examples, even far beyond nine. -/
example (m : ℕ) : 1/484 < minimax (Fin 3) (1/2) m 100 := by
  rw [← Binary.price_hundred]
  exact gap (by simp) (by norm_num) (by decide) m

open BinarySource.Calibration Filter in
/-- With one quarter divided by n as the miss probability, a
third label increases the leading minimax error by a third. -/
example : Tendsto (fun j : ℕ => minimax (Fin 3) (1/2) (j+2) (2^j) /
    minimax Bool (1/2) (j+2) (2^j)) atTop (nhds (4/3)) :=
  sharp_contrast

open CountSimulation in
/-- A thousand pairs need exactly 1001 possible labels to supply
the whole disagreement experiment. Even two design points force
this many. Both the encoder and decoder may randomize. -/
example :
    IsLeast {m : ℕ | ∃ (K : Channel (Word 1000) (Fin m) ℝ), ∃ D,
      Restores K D (disagreements ⟨1/8,by norm_num,by norm_num⟩) ∧
      Restores K D (disagreements ⟨1/4,by norm_num,by norm_num⟩)} 1001 :=
  archive_size 1000 (by rw [yes];norm_num) (by rw [no];norm_num) (by rw [yes,yes];norm_num)

open Masks.Frozen.Block in
/-- The sum alone simulates the full observations at every noise.
Appending it to another archive costs at most log(n+1) extra nats. -/
example {U V Y : Type} [Fintype U] [Fintype V] [Fintype Y] (μ : Law U) (ν : Law V)
    {n : ℕ} (s : Sample U V n → Y) (x : Noise) :
    Same (archive μ ν (total (n:=n))) (Masks.Frozen.Block.reports μ ν n) ∧
    objective ((Masks.law x μ ν).iid n) (words n Masks.obs) (save s) ≤
      objective ((Masks.law x μ ν).iid n) (words n Masks.obs) s + Real.log (n+1:ℝ) := by
  exact ⟨sufficient μ ν n,(raw_worst _ _ _).symm.trans_le ((upgrade μ ν s).2.2 x)⟩

open Words.Universal CountSimulation in
/-- One table works at every noise and needs no mask. The
private files still give both labs their full observations.
The cost of all 1,000 pairs is less than half the best
single-pair cost repeated at the crossing. -/
example :
    ∃ s : Words.Universal.Input 1000 → Word 1000,
      (∀ w i, (changes w i (s w)).card ≤ (different w).card) ∧
      ∀ {A B : Type} [Fintype A] [Fintype B] (μ : Law A) (ν : Law B),
        Same (Block.archive μ ν (send s)) (Block.reports μ ν 1000) ∧
        (∀ x : Noise, expense μ ν s x < 102) ∧
        2 * expense μ ν s crossingNoise < ((1000 : ℕ) : ℝ) * Masks.optimum crossingNoise :=
  Words.Universal.thousand

open Words.Fitted Words.Universal in
/-- At the gate's accuracy one can still save more than an eighth
at the crossing, with the noise unknown. Meets includes exact
simulation and an excess bound at every noise. -/
example :
    ∃ s : Input 1000 → Input 1000, Meets s (1/2) (Words.Fitted.bound 1000) ∧
      (∀ (x : Noise) i, forecasts s x i ≤ 1000 * (x.p/2)) ∧
      ∀ {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V),
        bill s μ ν crossingNoise < (7/8) * (1000 * Masks.optimum crossingNoise) :=
  Words.Fitted.thousand

open Words.Fitted Words.Universal in
/-- Pick the length and an error fraction, then one table for every
noise and mask law. The bound includes both branches of the curve. -/
example {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ s : Input n → Input n,
      Meets s c (4.43 + 4 * Real.log (n+1:ℝ)) :=
  Words.Adaptive.all_fractions hn hc

open Words.Fitted Words.Universal in
/-- At c = 3/4 the trial changes from a common guess to two
guesses at frequency 4/9. The guarantee holds across the switch. -/
example :
    Words.Adaptive.joinAt (3/4) = 4/9 ∧
    ∃ s : Input 1000 → Input 1000, Meets s (3/4) 32.1 :=
  ⟨by norm_num [Words.Adaptive.joinAt],Words.Adaptive.thousand (by norm_num)⟩

open Words.Fitted in
/-- At c = 0, the verbatim words attain the bound exactly. -/
example {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V)
    {n : ℕ} (hn : 0 < n) (x : Noise) :
    (∀ i, forecasts (n:=n) id x i = 0) ∧ bill (n:=n) id μ ν x = n * Real.binEntropy x.p := by
  rw [← Words.Distortion.cost_zero x]
  exact (Words.Adaptive.verbatim hn μ ν).2.2 x

end FrozenRecords

/-- A uniform bound on the excess price of retaining the gate.
See also `Masks.Risk.frozen`, with both encoders fixed across the interval. -/
example (n : Noise) (above : star.p ≤ n.p) :
    Real.binEntropy n.p / 2 ≤ Masks.optimum n + 2.58 * (n.p - star.p) :=
  sub_le_iff_le_add'.mp (Masks.Risk.gate_price above).2

/-- All three pairwise informations agree in every optimizer strictly
above the crossing. -/
example {n : Noise} (high : star.p < n.p)
    {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
    {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → Masks.World U V}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (push : ρ.Push (Masks.law n μ ν) proj) (dec : Decodes (fun i => Masks.obs i ∘ proj) a)
    (opt : worst ρ (fun i => Masks.obs i ∘ proj) a = Masks.optimum n) (i : Bool) :
    ρ.H (a Finset.univ) - ρ.given (a Finset.univ) (Masks.obs i ∘ proj) =
      info ρ (fun j => Masks.obs j ∘ proj) := by
  have shape := (((Masks.fullSolution n).2 push dec).mp opt).1
  have count := Masks.TiesOnFour.labels (Masks.tiesOnFour n) push dec opt
  exact (shape.balanced_iff_three push i).mpr (count.resolve_left (fun h => high.not_ge h.1)).2

/-- For a fixed pair of mask laws the entire test is for two events,
one of each pinned probability, in either order. -/
example {n : Noise} (high : star.p < n.p)
    {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V) :
    let q := firstMark n (pinScore n)
    let r := secondMark n (pinScore n)
    Attains n μ ν ↔ (HasEvent μ q ∧ HasEvent ν r) ∨ (HasEvent ν q ∧ HasEvent μ r) :=
  Masks.attains_iff.trans (or_iff_right high.not_ge)

/-- Different biased bits suffice. For identically distributed masks
the smallest possible common alphabet has three values. -/
example (n : Noise) (high : star.p < n.p) :
    (∃ μ ν : Law Bool, Attains n μ ν ∧ μ ≠ ν) ∧
    (∃ μ : Law (Option Bool), Attains n μ μ) ∧
    (∀ μ : Law Bool, ¬ Attains n μ μ) := by
  have h : Masks.TiesOnFour n := Masks.tiesOnFour n
  have ne (μ : Law Bool) (e : Attains n μ μ) : False := by
    simpa using h.identical_lower high e
  obtain ⟨μ,ν,s,dec,eq⟩ := Masks.optimum_binary n
  have hit : Attains n μ ν :=
    ⟨_,inferInstance,Masks.law n μ ν,id,_,raw Masks.obs s,(Masks.law n μ ν).push_id,dec,eq⟩
  exact ⟨⟨μ,ν,hit,fun same => ne μ (same.symm ▸ hit)⟩,h.identical_ternary,ne⟩

/-- Near independence there is a purely analytic two-sided bound.
It includes the optimum over all finite mask laws and random extensions. -/
example (n : Noise) (high : 31 / 64 ≤ n.p) :
    let I := information n
    let r := scale n
    2 * I * r * (1 - 3 * r) ≤ I - Masks.optimum n ∧
      I - Masks.optimum n ≤ 2 * I * r * (1 + 64 * r) :=
  ⟨saving_lower n high, saving_upper n high⟩

/-- The cost of two identical binary masks compared to the unrestricted
minimum is at most 134 I r², without fitting a pair of biases. -/
example (n : Noise) (high : 31 / 64 ≤ n.p) :
    ∃ m : Law Bool, worst (Masks.law n m m) Masks.obs (raw Masks.obs (Masks.priority id id)) -
      Masks.optimum n ≤ 134 * information n * scale n ^ 2 := by
  have h := equalMark_mem n ((scale_small n high).trans (by norm_num))
  let m := Masks.coin (equalMark n) h.1 h.2
  refine ⟨m,?_⟩
  rw [worst_eq,m.push_id]
  exact equalMark_gap n high

open Filter Topology in
/-- The first three terms of the reciprocal saving follow analytically.
Replace optimum_inBand by pin_inBand or equalMark_inBand
to get the same limit for those explicit choices. -/
example {q : ℕ → Noise} (hp : Tendsto (fun i => (q i).p) atTop (𝓝 (1 / 2 : ℝ))) :
    Tendsto (fun i =>
      let I := information (q i)
      let L := -Real.log I
      2 * I^2 / (I - Masks.optimum (q i)) - L - Real.log L) atTop (𝓝 1) := by
  simpa only [saving,sub_neg_eq_add] using optimum_inBand.expansion hp

/-- Even a tie forces silence if every atom on both sides is large.
The private records have to be recodings of the original reports. -/
example {n : Noise} (high : 31 / 64 ≤ n.p)
    {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
    {μ : Law U} {ν : Law V} (left : Coarse n μ) (right : Coarse n ν)
    {ρ : Law E} {proj : E → Masks.World U V} (push : ρ.Push (Masks.law n μ ν) proj)
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (dec : Decodes (fun i => Masks.obs i ∘ proj) a) :
    worst ρ (fun i => Masks.obs i ∘ proj) a = information n ↔
      (∃ z, ∀ w, a Finset.univ w = z) ∧
      ∀ i, Function.FactorsThrough (a {i}) (Masks.obs i ∘ proj) :=
  left.optimal_iff right (weak_of_high n high) push dec

/-- Withholding the reply on a collision saves one value at p = 0.499.
No one-sided marked subset of this uniform law can do the same. -/
example {n : Noise} (h : n.p = 0.499) {U : Type} [Fintype U] [Nonempty U]
    (size : Fintype.card U = 4238195) :
    CanSave n (Masks.uniform U) (Masks.uniform U) ∧
      ∀ u, ¬ Masks.Improves n (Masks.uniform U) (Masks.uniform U) u :=
  ⟨Veto.saves_at h size, Veto.no_disclosure_below h size.le (Masks.uniform U)⟩

/-- At this noise the veto achieves the least size, even allowing an
arbitrary finite extension and arbitrary private slots. -/
example {n : Noise} (h : n.p = 0.499) {U : Type} [Fintype U] [Nonempty U] :
    CanSave n (Masks.uniform U) (Masks.uniform U) ↔ 4238195 ≤ Fintype.card U := by
  rw [uniform_canSave_iff (by norm_num [corr,h]),SizeCertificate.at_499 h]

/-- In the whole weak regime the ceiling of the veto cutoff and its
immediate predecessor are the only possible minimum sizes. -/
example (n : Noise) (high : 31 / 64 ≤ n.p) :
    uniformSize n = ⌈vetoCut n⌉₊ ∨ uniformSize n + 1 = ⌈vetoCut n⌉₊ :=
  uniformSize_two (weak_of_high n high)

/-- The earlier relative bounds give the asymptotic expansion. -/
example (n : Noise) (high : 31 / 64 ≤ n.p) :
    uniformSize n ∈ savingSizes n ∧
      1 - 96 * information n < 2 * scale n * uniformSize n ∧
        2 * scale n * uniformSize n < 1 + 2 * scale n :=
  ⟨uniformSize_mem (weak_of_high n high),uniformSize_bounds (weak_of_high n high)⟩

open Filter Topology in
/-- The least useful uniform size is asymptotic to I divided by the
best possible saving. Both quantities allow any finite extension. -/
example {q : ℕ → Noise} (hp : Tendsto (fun i => (q i).p) atTop (𝓝 (1 / 2 : ℝ))) :
    Tendsto (fun i => uniformSize (q i) * saving (q i) / information (q i)) atTop (𝓝 1) :=
  size_times_saving_limit hp

end CondensationExamples.PrivateMasks

namespace CondensationExamples.Symmetry
open Rati.Condensation.NoisyParity SymmetricBit

/-- Priority uses a private mask as a tie breaker. It preserves the two
requested symmetries and has cost strictly between AND and a fair tie. -/
example (n : Noise) :
    Real.binEntropy n.p / 2 < (policy true).side n ∧
    (policy true).side n < (policy false).side n := by
  simpa only [policy_side, ↓reduceIte, Bool.false_eq_true] using
    And.intro (strict_premium n) (strict_saving n)

example (k : SymmetricBit) (a : Bool) : k.lose a a = 1/2 := k.diagonal a

end CondensationExamples.Symmetry

namespace CondensationExamples.Phase
open Rati.Condensation.Phase

/-- A rule with intermediate risk can be optimal for an open interval
of prices even though each extreme price picks a different rule. -/
example : ∃ p, (Point.mk 2 1).cost p < (Point.mk 1 2).cost p ∧
    (Point.mk 2 1).cost p < (Point.mk 4 0).cost p := by
  apply (middle_iff (a := ⟨1, 2⟩) (b := ⟨2, 1⟩) (c := ⟨4, 0⟩) (by norm_num) (by norm_num)).mpr
  norm_num [switch]

end CondensationExamples.Phase

namespace CondensationExamples.Scale
open Rati.Condensation.Scale

/-- After pairing bits the parent can distinguish zero, one or two flips. -/
example (p : ℝ) : Counts.merge ⟨1-p, p⟩ ⟨1-p, p⟩ =
    ⟨(1-p)^2, 2*p*(1-p)⟩ := by
  unfold Counts.merge
  congr 1 <;> ring

end CondensationExamples.Scale

namespace CondensationExamples.Critical
open Rati.Condensation.Critical

example (θ : ℝ) : thin 2 (poisson θ) = poisson θ :=
  poisson_fixed 2 (by norm_num) θ

example (x : Scale.Counts) (pos : 0 < x.zero) (lt : x.zero < 1) :
    x.merge x ≠ x := by
  intro h
  exact (raw_fixed x h).1.elim pos.ne' lt.ne

end CondensationExamples.Critical

namespace CondensationExamples.Continuum
open Rati.Condensation.Continuum

example (S : Finset (Fin 6) → Prop) (h : ClosedSplits S) : S Finset.univ := by
  rw [split_iff_even h]
  decide

example (θ : ℝ) : state (θ/4) ^ 4 = state θ := block_fixed θ (b := 4) (by decide)

end CondensationExamples.Continuum

namespace CondensationExamples.Dense
open Rati.Condensation.Overlap Rati.Condensation.Dense Rati.Learning

/-- Every compatible pair in a triangle-free graph can be marked. -/
example {V : Type} [Fintype V] (q : ProbDist V ℝ) (edge : V → V → ℝ)
    (sym : ∀ x y, edge x y = edge y x)
    (h : ∀ x y, edge x y ∈ Set.Icc (0 : ℝ) 1)
    (free : markedTriangles q edge edge = 0) : density q edge ≤ 1 / 2 := by
  have le := marked_bound q edge edge sym (fun x y => (h x y).1)
    (fun _ _ => le_rfl) (fun x y => (h x y).2)
  linarith

end CondensationExamples.Dense

namespace CondensationExamples.Coverage
open Rati.Condensation.Coverage

/-- A six-clique-free compatibility test cannot reach the list threshold. -/
example {V : Type} [Fintype V] (H : V → V → ℝ) (w : V → ℝ)
    (sym : ∀ x y, H x y = H y x) (range : ∀ x y, H x y ∈ Set.Icc (0 : ℝ) 1)
    (pos : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1)
    (free : cliques H 6 w = 0) : cliques H 2 w < 815 / 1000 := by
  by_contra! dense
  have lower := six_cliques H sym (fun x y => (range x y).1)
    (fun x y => (range x y).2) w pos mass dense
  linarith

end CondensationExamples.Coverage

namespace CondensationExamples.Reuse
open Rati.Condensation.Reuse Real

/-- Give the core priority. The width is 1/2 and the mean number
of competing core pairs is 1/8. -/
example (r : ℝ) (hr : 5576 / 10000 ≤ r)
    (empty : exp (-1 / 8) ≤ 8825 / 10000) :
    118 / 10000 < r ^ 6 * (8 * (1 - exp (-1 / 8))) ^ 15 :=
  (core_six hr (by linarith : (94 : ℝ) / 100 ≤ 8 * (1 - exp (-1 / 8)))).2

end CondensationExamples.Reuse

namespace CondensationExamples.Inverse
open Rati.Condensation.Inverse

/-- A large rival response must be visible when replacing a single part. -/
example {f v fresh hit mixed : ℝ} (hv : 0 < v) (base : f - 1 / 63 ≤ fresh)
    (multi : v * hit ≤ 2 * (v - f)) (curve : 255 / 100 * v ≤ (2 + v) * f) :
    265 / 1000 < mixed - hit ∨ 265 / 1000 < fresh - mixed :=
  one_part (inverse_response hv base multi curve le_rfl)

example (v t : ℝ) : gaussianRay v (t / √(4 : ℝ)) ^ 4 = gaussianRay v t :=
  pool_fixed v t (m := 4) (by decide)

end CondensationExamples.Inverse

namespace CondensationExamples.Recursion
open Rati.Condensation.Recursion

/-- The same list gives a predictor at every index, even after a
small loss of rival volume. -/
example {p u v m x y : ℝ} (hp : 0 < p) (small : p ≤ 1 / 2000)
    (cap : u - v ≤ p)
    (rich : 0 < u - 1.38 * (1 - Real.exp (-m)))
    (best : v - 1.38 * (1 - Real.exp (-(m - p))) ≤ u - 1.38 * (1 - Real.exp (-m)))
    (cond : (u - v) / p ≤ x) (fresh : y ≤ 1 - v + 1 / 1000) :
    0.37 < x - y := by
  have h := deletion (by norm_num : (0 : ℝ) ≤ 1.38) hp cap rich best
  linarith only [filter_response h cond fresh, small]

end CondensationExamples.Recursion

namespace CondensationExamples.Latent
open Rati.Condensation.Latent

/-- A menu that covers every split at this information cost cannot
explain a competitive law under the marked triangle estimate. -/
example {easy info τ θ cost : ℝ} (nonneg : 0 ≤ easy) (small : info < 0.219)
    (marked : easy * Real.log 2 ≤ info + 2 * τ + 1 / 1000)
    (tiny : τ ≤ 0.0001) (ln : 0.693 ≤ Real.log 2) (hθ : 0 < θ)
    (charge : (1 - easy) * (0.04 * θ) ≤ cost) (low : cost ≤ 0.0272 * θ) : False :=
  (not_lt_of_ge low) (latent_floor nonneg small marked tiny ln hθ charge
    (by norm_num : (0.516 : ℝ) < 1)).2.1

end CondensationExamples.Latent

namespace CondensationExamples.Reconstruction
open Rati.Condensation.Reconstruction

/-- A nontrivial kernel vector supplies a second assignment. -/
example {ι : Type} [Fintype ι] (m : ι → ι → Bit) (x z : ι → Bit)
    (ker : system m z = 0) (nz : z ≠ 0) :
    ∃ y, system m y = system m x ∧ y ≠ x := by
  by_contra! no
  exact nz ((unique_iff m x).mp no z ker)

/-- Fewer than 45% of the retained trials admit local agreement. -/
example {u loss roots spatial other : ℝ}
    (rank : 0.419 ≤ u) (small : loss ≤ 0.004)
    (mass : 0.25 + 0.75 * u - loss ≤ roots)
    (gate : spatial ≤ 0.25) (hard : other ≤ 0.001) :
    spatial + other < 0.45 * roots :=
  (reconstruction_gap rank small mass gate hard).2

end CondensationExamples.Reconstruction

namespace CondensationExamples.Multiplicity
open Rati.Condensation.Multiplicity

/-- A third decomposition must contribute more than 2.5 times the
ordered pair count if the collision surplus beats the 4.45 benchmark. -/
example {pairs waste triples : ℝ} (pos : 0 ≤ waste)
    (surplus : 4.45 * waste < pairs)
    (bound : 7 * pairs - 20 * waste ≤ triples) :
    2.5 * pairs < triples := by linarith

/-- Lists of size at most four cannot support the required integral,
even if the local filter drops one percent of the records. -/
example {pairs waste p : ℝ} (pmax : p ≤ 0.01)
    (gap : 4 * (0.21639 - (0.6932 - 0.5) - 0.0024) - 4 * p ≤ pairs - 4 * waste)
    (cap : pairs ≤ 4 * waste) : False := by
  have h := five_floor (large := 0) gap (by linarith)
  linarith

end CondensationExamples.Multiplicity
