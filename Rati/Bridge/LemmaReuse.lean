/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.ContextMarket
import Rati.Bridge.OneSlot
import Rati.Learning.Channel

/-!
# Which differences matter for buying a reusable lemma?

Compare two fixed protocols on the same later batch of goals. Count the
change in checked successes, the signed work saved and every charged use.
Choose one protocol for the whole batch before seeing which continuation
will occur. The purchase incurs setup once.

A record must support the best purchase decision for every finite lottery
of continuations and every nonnegative prize, retrieval fee and setup price.
The only rows it can merge without preserving all three quantities are rows
that can never justify buying. Mixing a profitable continuation with a loss
can make the *size* of the loss decisive.
-/

namespace Rati.Bridge.LemmaReuse

open Rati.Learning

/-- Differences are signed. Positive work savings mean less work with the
lemma. Setup and the additional per-use charge are accounted for separately. -/
@[ext] structure Ledger where
  extra : ℚ
  saved : ℚ
  uses : ℕ
  deriving DecidableEq, Repr

def Ledger.gross (r : Ledger) (prize fee : ℚ) : ℚ :=
  prize * r.extra + r.saved - fee * r.uses

def Ledger.net (r : Ledger) (prize fee setup : ℚ) : ℚ := r.gross prize fee - setup

/-- Work includes unsuccessful searches and checking. -/
structure Attempt where
  accepted : Bool
  work : ℕ
  deriving Repr

def Attempt.utility (a : Attempt) (prize : ℚ) : ℚ :=
  prize * a.accepted.toNat - a.work

/-- A matched replay. Count retrievals even when the assisted attempt fails. -/
structure Pair where
  plain : Attempt
  assisted : Attempt
  uses : ℕ
  deriving Repr

section Batch

variable {G : Type} [Fintype G]

/-- The goal index is shared between protocols, including on missed goals. -/
def batch (run : G → Pair) : Ledger where
  extra := ∑ g, (((run g).assisted.accepted.toNat : ℚ) - (run g).plain.accepted.toNat)
  saved := ∑ g, (((run g).plain.work : ℚ) - (run g).assisted.work)
  uses := ∑ g, (run g).uses

theorem batch_net (run : G → Pair) (prize fee setup : ℚ) :
    (batch run).net prize fee setup =
      (∑ g, ((run g).assisted.utility prize - fee * (run g).uses)) - setup -
      ∑ g, (run g).plain.utility prize := by
  simp only [Ledger.net, Ledger.gross, batch, Attempt.utility, Finset.sum_sub_distrib,
    Nat.cast_sum, Finset.mul_sum, mul_sub]
  ring

/-- Preserve each checked baseline result, even when a different new success
would leave the total number of solves unchanged. -/
def Retains (run : G → Pair) : Prop :=
  ∀ g, (run g).plain.accepted → (run g).assisted.accepted

def weighted (run : G → Pair) (prize : G → ℚ) (fee setup : ℚ) : ℚ :=
  (∑ g, prize g * (((run g).assisted.accepted.toNat : ℚ) - (run g).plain.accepted.toNat)) +
    (batch run).net 0 fee setup

theorem weighted_const (run : G → Pair) (p fee setup : ℚ) :
    weighted run (fun _ => p) fee setup = (batch run).net p fee setup := by
  rw [weighted, ← Finset.mul_sum]
  change p * (batch run).extra + _ = _
  unfold Ledger.net Ledger.gross
  ring

/-- Winning for every nonnegative goal-specific prize requires both
cost recovery and no lost goals. A short failed attempt cannot masquerade
as a universally better protocol. -/
theorem robust_iff (run : G → Pair) (fee setup : ℚ) :
    (∀ prize : G → ℚ, (∀ g, 0 ≤ prize g) → 0 ≤ weighted run prize fee setup) ↔
      Retains run ∧ 0 ≤ (batch run).net 0 fee setup := by
  classical
  let base := (batch run).net 0 fee setup
  constructor
  · intro h
    have nonneg : 0 ≤ base := by
      simpa only [weighted_const, base] using h (fun _ => 0) (fun _ => le_rfl)
    refine ⟨fun g checked => ?_, nonneg⟩
    by_contra miss
    have bad := h (fun j => if j = g then base + 1 else 0) (by
      intro j
      split <;> linarith)
    simp [weighted, base, ite_mul, checked, Bool.eq_false_iff.mpr miss] at bad
    linarith
  · rintro ⟨keep, nonneg⟩ prize hp
    apply add_nonneg _ nonneg
    apply Finset.sum_nonneg
    intro g _
    apply mul_nonneg (hp g)
    by_cases checked : (run g).plain.accepted
    · simp [checked, keep g checked]
    · simp [Bool.eq_false_iff.mpr checked]

/-- A fixed deployment repeated n times. The setup fee does not scale with n. -/
def Ledger.repeat (r : Ledger) (n : ℕ) : Ledger :=
  ⟨n * r.extra, n * r.saved, n * r.uses⟩

theorem repeat_net (r : Ledger) (n : ℕ) (prize fee setup : ℚ) :
    (r.repeat n).net prize fee setup = n * r.gross prize fee - setup := by
  simp only [Ledger.net, Ledger.gross, Ledger.repeat, Nat.cast_mul]
  ring

theorem profitable_horizon_iff (r : Ledger) (prize fee : ℚ) {setup : ℚ} (hs : 0 ≤ setup) :
    (∃ n : ℕ, 0 < (r.repeat n).net prize fee setup) ↔ 0 < r.gross prize fee := by
  simp only [repeat_net, sub_pos]
  constructor
  · rintro ⟨n, h⟩
    by_contra! bad
    exact h.not_ge ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) bad).trans hs)
  · intro h
    obtain ⟨n, hn⟩ := exists_nat_gt (setup / r.gross prize fee)
    exact ⟨n, (div_lt_iff₀ h).mp hn⟩

end Batch

section Information

variable {I : Type} [Fintype I] (μ : ProbDist I ℚ) (v : I → ℚ)

/-- v is the net change for each possible batch. Buy before learning which. -/
def hidden : ℚ := max 0 (μ.expect v)

/-- Upper bound with the identity of the batch revealed before buying. -/
def announced : ℚ := μ.expect fun i => max 0 (v i)

/-- Exact value of advance notice, including setup on the buy branch only. -/
theorem early_premium :
    announced μ v - hidden μ v =
      min (announced μ v) (announced μ (fun i => -v i)) := by
  have balance : announced μ v - announced μ (fun i => -v i) = μ.expect v := by
    unfold announced
    rw [← ProbDist.expect_sub]
    apply μ.expect_congr
    intro i
    rcases le_total 0 (v i) with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]
  unfold hidden
  rcases le_total 0 (μ.expect v) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
    linarith
  · rw [max_eq_left h, min_eq_left (by linarith), sub_zero]

private theorem announced_pos :
    0 < announced μ v ↔ ∃ i, 0 < μ i ∧ 0 < v i := by
  unfold announced ProbDist.expect
  rw [Finset.sum_pos_iff_of_nonneg (fun i _ =>
    mul_nonneg (μ.nonneg i) (le_max_left _ _))]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro i
  simp [mul_pos_iff, lt_max_iff, not_lt.mpr (μ.nonneg i)]

theorem early_helps_iff :
    hidden μ v < announced μ v ↔
      (∃ i, 0 < μ i ∧ 0 < v i) ∧ (∃ j, 0 < μ j ∧ v j < 0) := by
  rw [← sub_pos, early_premium, lt_min_iff, announced_pos, announced_pos]
  simp only [neg_pos]

end Information

variable {X M Z : Type}

/-- Either action is optimal at equality. -/
def Optimal (value setup : ℚ) (buy : Bool) : Prop :=
  if buy then setup ≤ value else value ≤ setup

/-- The threshold decision attains the hidden-batch value, accounting for
one setup charge conditional on purchase. -/
theorem optimal_iff {I : Type} [Fintype I] (μ : ProbDist I ℚ) (r : I → Ledger)
    (p f setup : ℚ) (buy : Bool) :
    Optimal (μ.expect fun i => (r i).gross p f) setup buy ↔
      hidden μ (fun i => (r i).net p f setup) =
        if buy then μ.expect (fun i => (r i).net p f setup) else 0 := by
  cases buy <;> simp [Optimal, hidden, Ledger.net, ProbDist.expect_sub]

/-- Each nonnegative setup price may have its own decoder. -/
def Decides (value : X → ℚ) (store : X → M) : Prop :=
  ∀ setup : ℚ, 0 ≤ setup → ∃ buy : M → Bool, ∀ x, Optimal (value x) setup (buy (store x))

private theorem Decides.bound {value : X → ℚ} {store : X → M}
    (ok : Decides value store) {x y : X} (same : store x = store y) :
    value x ≤ max 0 (value y) := by
  by_contra! gap
  have hy := le_max_right (0 : ℚ) (value y)
  have hz := le_max_left (0 : ℚ) (value y)
  obtain ⟨buy, best⟩ := ok ((value x + max 0 (value y)) / 2) (by linarith)
  have a := best x
  have b := best y
  rw [same] at a
  cases h : buy (store y) <;> simp only [Optimal, h, Bool.false_eq_true, ↓reduceIte] at a b <;>
    linarith

/-- Equal records must have equal values once one of them can justify
paying a strictly positive price. -/
theorem Decides.equal {value : X → ℚ} {store : X → M}
    (ok : Decides value store) {x y : X} (same : store x = store y) (good : 0 < value x) :
    value x = value y := by
  have h := ok.bound same
  have hy := (lt_max_iff.mp (good.trans_le h)).resolve_left (lt_irrefl _)
  rw [max_eq_right hy.le] at h
  exact le_antisymm h (by simpa [max_eq_right good.le] using ok.bound same.symm)

/-- Give an arbitrary second outcome positive weight while keeping the
mixture profitable. -/
theorem exists_positive_mix {u : ℚ} (hu : 0 < u) (v : ℚ) :
    ∃ t : ℚ, 0 < t ∧ t ≤ 1 ∧ 0 < (1 - t) * u + t * v := by
  let t := u / (u + |v| + 1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_one (by positivity : 0 < u + |v| + 1)).mpr (by
    linarith [abs_nonneg v])
  have ht_eq : t * (u + |v| + 1) = u := div_mul_cancel₀ _ (by positivity)
  have gain : 0 < (1 - t) * u + t * v := by
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs v) ht.le]
  exact ⟨t, ht, ht', gain⟩

/-- A continuation z describes the whole later batch. An arbitrary finite
lottery may place positive mass on any finite set of continuations. -/
def Sufficient (profile : X → Z → Ledger) (store : X → M) : Prop :=
  ∀ (I : Type) [Fintype I] (μ : ProbDist I ℚ) (z : I → Z) (p f : ℚ),
    0 ≤ p → 0 ≤ f → Decides (fun x => μ.expect fun i => (profile x (z i)).gross p f) store

/-- No gain in coverage or work in any continuation. -/
def Dominated (row : Z → Ledger) : Prop :=
  ∀ z, (row z).extra ≤ 0 ∧ (row z).saved ≤ 0

private theorem Dominated.nonpos {row : Z → Ledger} (h : Dominated row)
    {p f : ℚ} (hp : 0 ≤ p) (hf : 0 ≤ f) (z : Z) : (row z).gross p f ≤ 0 :=
  sub_nonpos.mpr ((add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp (h z).1)
    (h z).2).trans (mul_nonneg hf (Nat.cast_nonneg _)))

theorem not_dominated_iff (row : Z → Ledger) :
    ¬ Dominated row ↔ ∃ z p, 0 ≤ p ∧ 0 < (row z).gross p 0 := by
  constructor
  · unfold Dominated
    push Not
    rintro ⟨z, hz⟩
    by_cases loss : (row z).extra ≤ 0
    · exact ⟨z, 0, le_rfl, by simpa [Ledger.gross] using hz loss⟩
    · let p := max 0 (-(row z).saved / (row z).extra + 1)
      have h : -(row z).saved / (row z).extra < p :=
        (lt_add_one _).trans_le (le_max_right _ _)
      exact ⟨z, p, le_max_left _ _, by
        simp only [Ledger.gross, zero_mul, sub_zero]
        linarith [(div_lt_iff₀ (lt_of_not_ge loss)).mp h]⟩
  · rintro ⟨z, p, hp, good⟩ h
    exact good.not_ge (h.nonpos hp le_rfl z)

/-- Restrict the decision test to mixtures of two batches. Repeating the
same batch also covers lotteries supported on a single continuation. -/
def Binary (profile : X → Z → Ledger) (store : X → M) : Prop :=
  ∀ (μ : ProbDist Bool ℚ) (z : Bool → Z) (p f : ℚ),
    0 ≤ p → 0 ≤ f → Decides (fun x => μ.expect fun i => (profile x (z i)).gross p f) store

namespace Binary

variable {profile : X → Z → Ledger} {store : X → M}

/-- A positive anchor batch can subsidize a small probability of any other
batch. One- and two-point lotteries already force equal gross gains. -/
theorem gross_eq (ok : Binary profile store) {x y : X} (same : store x = store y)
    {p f : ℚ} (hp : 0 ≤ p) (hf : 0 ≤ f) {a : Z}
    (ha : 0 < (profile x a).gross p f) (z : Z) :
    (profile x z).gross p f = (profile y z).gross p f := by
  have anchor : (profile x a).gross p f = (profile y a).gross p f := by
    have h := ok (.dirac false) (fun _ => a) p f hp hf
    simp only [ProbDist.expect_const] at h
    exact h.equal same ha
  obtain ⟨t, ht, ht', gain⟩ := exists_positive_mix ha ((profile x z).gross p f)
  let μ := ProbDist.mix t ht.le ht' (ProbDist.dirac false) (ProbDist.dirac true)
  have h := ok μ (fun b => if b then z else a) p f hp hf
  simp only [μ, ProbDist.expect_mix, ProbDist.expect_dirac, Bool.false_eq_true, ↓reduceIte] at h
  have eq := h.equal same gain
  rw [anchor] at eq
  exact mul_left_cancel₀ ht.ne' (add_left_cancel eq)

/-- A profitable anchor stays profitable for two small changes of tariff.
The resulting three price comparisons recover the entire ledger, even on
continuations for which the purchase would lose money at every tariff. -/
theorem row_eq (ok : Binary profile store) {x y : X} (same : store x = store y)
    (active : ¬ Dominated (profile x)) : profile x = profile y := by
  obtain ⟨a, p, hp, good⟩ := (not_dominated_iff _).mp active
  let r := profile x a
  let d := |r.extra| + r.uses + 1
  have hd : 0 < d := by unfold d; positivity
  let t := r.gross p 0 / d
  have ht : 0 < t := div_pos good hd
  have eq : t * (|r.extra| + r.uses + 1) = r.gross p 0 := div_mul_cancel₀ _ hd.ne'
  have up : 0 < r.gross (p+t) 0 := by
    unfold Ledger.gross at eq ⊢
    linarith [mul_nonneg ht.le (Nat.cast_nonneg (α := ℚ) r.uses),
      mul_le_mul_of_nonneg_left (neg_le_abs r.extra) ht.le]
  have fee : 0 < r.gross p t := by
    unfold Ledger.gross at eq ⊢
    linarith [mul_nonneg ht.le (abs_nonneg r.extra)]
  funext z
  have h0 := ok.gross_eq same hp le_rfl good z
  have h1 := ok.gross_eq same (add_nonneg hp ht.le) le_rfl (a := a) up z
  have h2 := ok.gross_eq same hp ht.le (a := a) fee z
  unfold Ledger.gross at h0 h1 h2
  have extra : (profile x z).extra = (profile y z).extra :=
    mul_left_cancel₀ ht.ne' (by linarith)
  have saved : (profile x z).saved = (profile y z).saved := by rw [extra] at h0; linarith
  have uses : (profile x z).uses = (profile y z).uses := by
    apply Nat.cast_injective (R := ℚ)
    exact mul_left_cancel₀ ht.ne' (by linarith)
  exact Ledger.ext extra saved uses

theorem necessary (ok : Binary profile store) (x y : X) (same : store x = store y) :
    profile x = profile y ∨ Dominated (profile x) ∧ Dominated (profile y) := by
  by_cases bad : Dominated (profile x)
  · by_cases bad' : Dominated (profile y)
    · exact Or.inr ⟨bad, bad'⟩
    · exact Or.inl (ok.row_eq same.symm bad').symm
  · exact Or.inl (ok.row_eq same bad)

end Binary

/-- Exact decision equivalence. Even a decoder allowed to break ties
arbitrarily must distinguish every different pair of rows except jointly
dominated ones. The converse uses a single decision per record. -/
theorem sufficient_iff (profile : X → Z → Ledger) (store : X → M) :
    Sufficient profile store ↔ ∀ x y, store x = store y →
      profile x = profile y ∨ Dominated (profile x) ∧ Dominated (profile y) := by
  constructor
  · exact fun ok => Binary.necessary (ok Bool)
  · intro h I _ μ z p f hp hf setup hs
    classical
    let v := fun x => μ.expect fun i => (profile x (z i)).gross p f
    let buy := fun m => decide (∃ x, store x = m ∧ setup < v x)
    refine ⟨buy, fun y => ?_⟩
    change Optimal (v y) setup (buy (store y))
    unfold Optimal
    split
    · rename_i purchased
      obtain ⟨x, same, gain⟩ := of_decide_eq_true purchased
      rcases h x y same with eq | ⟨bad, _⟩
      · unfold v at gain ⊢
        exact (eq ▸ gain : setup < μ.expect (fun i => (profile y (z i)).gross p f)).le
      · have lose : v x ≤ 0 := by
          simpa only [ProbDist.expect_const] using μ.expect_mono
            (fun i => bad.nonpos hp hf (z i))
        exact (gain.not_ge (lose.trans hs)).elim
    · rename_i denied
      exact le_of_not_gt fun gain => denied (decide_eq_true ⟨y, rfl, gain⟩)

/-- Every failure of decision sufficiency has a witness involving at most
two continuations, even if the set of continuations is infinite. -/
theorem two_suffice (profile : X → Z → Ledger) (store : X → M) :
    Sufficient profile store ↔ Binary profile store :=
  ⟨fun ok => ok Bool, fun ok => (sufficient_iff profile store).mpr ok.necessary⟩

/-- The canonical record retains the entire continuation ledger for a
viable investment and a single rejection state for all dominated ones. -/
noncomputable def key (profile : X → Z → Ledger) (x : X) : Option (Z → Ledger) := by
  classical
  exact if Dominated (profile x) then none else some (profile x)

theorem key_eq_iff (profile : X → Z → Ledger) (x y : X) :
    key profile x = key profile y ↔
      profile x = profile y ∨ Dominated (profile x) ∧ Dominated (profile y) := by
  classical
  unfold key
  split_ifs with hx hy <;> simp_all <;> grind

theorem key_iff (profile : X → Z → Ledger) (store : X → M) :
    Sufficient profile store ↔ Function.FactorsThrough (key profile) store := by
  rw [sufficient_iff]
  exact ⟨fun h x y same => (key_eq_iff ..).mpr (h x y same),
    fun h _ _ same => (key_eq_iff ..).mp (h same)⟩

section Concepts

open Rati.Condensation.ContextLearning

variable {A I : Type} (step : X → A → X) (out : X → Ledger) (rep : I → X)

/-- The most compressed sufficient distinctions survive any further
continuation. A decoder can update the key without the original state. -/
theorem key_update (a : A) :
    Function.FactorsThrough (fun x => key (future step out) (step x a))
      (key (future step out)) := by
  intro x y h
  apply (key_eq_iff ..).mpr
  rcases (key_eq_iff ..).mp h with eq | ⟨hx, hy⟩
  · exact Or.inl (funext fun z => congrFun eq (a :: z))
  · exact Or.inr ⟨fun z => hx (a :: z), fun z => hy (a :: z)⟩

/-- If every candidate has at least one potentially worthwhile future,
purchase decisions alone force full prediction of future ledgers. -/
theorem sufficient_iff_future (store : X → M)
    (live : ∀ x, ¬ Dominated (future step out x)) :
    Sufficient (future step out) store ↔ Function.FactorsThrough (future step out) store := by
  rw [sufficient_iff]
  exact ⟨fun h x y same => (h x y same).resolve_right (fun b => live x b.1),
    fun h _ _ same => Or.inl (h same)⟩

/-- The finite stability check from context learning is then exact for
purchases, under the same behavioral coverage assumption. -/
theorem stable_iff_sufficient (cover : Covers step out rep) {E : Finset (List A)} (base : [] ∈ E)
    (live : ∀ x, ¬ Dominated (future step out x)) :
    Stable step out rep E ↔ Sufficient (future step out) (row step out E) :=
  (stable_iff step out rep cover base).trans (sufficient_iff_future step out _ live).symm

/-- A memory lower bound from any finite test table. No coverage assumption
on the sample is needed for this direction. -/
theorem width_bound [Fintype I] [Fintype M] (E : Finset (List A)) (store : X → M)
    (live : ∀ x, ¬ Dominated (future step out x))
    (ok : Sufficient (future step out) store) :
    width step out rep E ≤ Fintype.card M :=
  width_le_memory step out rep E store ((sufficient_iff_future step out store live).mp ok)

end Concepts

namespace Investment

open ProgramChoice.Preparation

/-- Replacing a purchased probe by a proof in every encounter. The two
plans agree on coverage. The purchase saves each probe bill, then incurs
one proof charge per encounter and a single engine build charge. -/
def engine (p : Prices) (w : Workload) : Ledger :=
  ⟨0, ((w.regular + w.fresh : ℕ) : ℚ) * (3 + p.premium), w.regular + w.fresh⟩

def probes : Plan := ⟨{}, {}, false⟩
def retained : Plan := ⟨{}, {}, true⟩

theorem engine_net (p : Prices) (w : Workload) (prize : ℚ) :
    (engine p w).net prize 3 p.build =
      (probes.total p w : ℚ) - retained.total p w := by
  simp [engine, Ledger.net, Ledger.gross, probes, retained, Plan.total, bill, Kit.price,
    Mode.price, Plan.regular, Plan.fresh]
  ring

/-- The best one-slot plan may also save or calibrate an answer. The
binary decision gives a lower bound on that larger menu's savings. -/
theorem winner_saves {I : Type} [Fintype I] (p : Prices) (work : I → Workload)
    (μ : ProbDist I ℚ) (prize : ℚ) (winner : I → Plan)
    (win : ∀ i, winner i ∈ winners p (work i) 1) :
    announced μ (fun i => (engine p (work i)).net prize 3 p.build) ≤
      μ.expect (fun i => (probes.total p (work i) : ℚ) - (winner i).total p (work i)) := by
  apply μ.expect_mono
  intro i
  dsimp only
  rw [engine_net, p.oneSlot_eq (win i)]
  exact max_le (sub_nonneg.mpr (Nat.cast_le.mpr (p.lower _ (a := probes) (by decide))))
    (sub_le_sub_left (Nat.cast_le.mpr (p.lower _ (a := retained) (by decide))) _)

end Investment

end Rati.Bridge.LemmaReuse
