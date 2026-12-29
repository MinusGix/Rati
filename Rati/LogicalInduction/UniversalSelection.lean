/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Universal

/-!
# Selecting a safe market from countably many experts

A candidate names an expert, a start date and an integer net wealth cap.
On day `n+1`, test the current candidate through that day, including the
expert's prices before it was chosen. On failure advance one candidate
before publishing. A safe expert supplies some passing candidate. The
selector then locks onto the first candidate that passes every horizon.

The test uses only the observed dates, but quantifies over arbitrary
portfolios and live worlds. `run` takes an explicit Boolean checker.
The general selector uses classical decisions and asserts no computability.
Public information includes the whole sequence of evidence sets through
today. No surviving world or common bound across histories is assumed.
-/

namespace Rati.LogicalInduction.Universal.Selection

variable {Φ World R : Type*} [Field R] [LinearOrder R]
  {W V : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {E F : ℕ → Market Φ R} {m n j k b : ℕ}

/-- Enumerate triples in the order `Nat.pair j (Nat.pair m b)`. -/
def expert (k : ℕ) := (Nat.unpair k).1
def start (k : ℕ) := (Nat.unpair (Nat.unpair k).2).1
def budget (k : ℕ) := (Nat.unpair (Nat.unpair k).2).2

/-- The current prefix satisfies the candidate's unit-risk test at every
horizon seen so far. Trades before its proposed start must be zero. -/
def Check (W : WorldStream World) (eval : World → Φ → R) (E : ℕ → Market Φ R)
    (k n : ℕ) : Prop :=
  ∀ T : Trader Φ R, (∀ i < start k, T i = 0) → ∀ t ≤ n,
    (∀ i ≤ t, ∀ w ∈ W.atDay i, -1 ≤ worldProfit (E (expert k)) eval T w i) →
    ∀ w ∈ W.atDay t, worldProfit (E (expert k)) eval T w t ≤ (budget k : R)

omit [LinearOrder R] in
/-- Only trades that were actually placed need matching quotes. -/
private theorem profit_eq {T : Trader Φ R} (w : World)
    (same : ∀ i ≤ n, T i = 0 ∨ P i = Q i) :
    worldProfit P eval T w n = worldProfit Q eval T w n := by
  apply Finset.sum_congr rfl
  intro i hi
  rcases same i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) with zero | eq
  · simp [dayProfit, zero]
  · simp only [dayProfit, portfolioProfit, eq]

private theorem Check.transfer (ok : Check W eval E k n)
    (same : ∀ i ≤ n, W.atDay i = V.atDay i)
    (quotes : ∀ i ≤ n, E (expert k) i = F (expert k) i) : Check V eval F k n := by
  intro T wait t ht risk w hw
  have eq (i) (hi : i ≤ n) (v : World) : worldProfit (E (expert k)) eval T v i =
      worldProfit (F (expert k)) eval T v i :=
    profit_eq v fun j hj => Or.inr (quotes j (hj.trans hi))
  rw [← eq t ht]
  apply ok T wait t ht _ w (by rwa [same t ht])
  intro i hi v hv
  rw [eq i (hi.trans ht)]
  exact risk i hi v (by rwa [← same i (hi.trans ht)])

theorem check_congr (same : ∀ i ≤ n, W.atDay i = V.atDay i)
    (quotes : ∀ i ≤ n, E (expert k) i = F (expert k) i) :
    Check W eval E k n ↔ Check V eval F k n :=
  ⟨fun h => h.transfer same quotes,
    fun h => h.transfer (fun i hi => (same i hi).symm) (fun i hi => (quotes i hi).symm)⟩

/-- A checker takes a candidate number and an inclusive horizon. -/
def run (accept : ℕ → ℕ → Bool) : ℕ → ℕ :=
  Nat.rec 0 fun n k => if accept k (n+1) then k else k+1

noncomputable def index (W : WorldStream World) (eval : World → Φ → R)
    (E : ℕ → Market Φ R) : ℕ → ℕ := by
  classical
  exact run fun k n => decide (Check W eval E k n)

noncomputable def market (W : WorldStream World) (eval : World → Φ → R)
    (E : ℕ → Market Φ R) : Market Φ R :=
  fun n => E (expert (index W eval E n)) n

theorem index_eq_run {accept : ℕ → ℕ → Bool}
    (correct : ∀ k n, accept k n = true ↔ Check W eval E k n) :
    index W eval E = run accept := by
  classical
  unfold index
  apply congrArg run
  funext k n
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (correct k n).symm)

open Classical in
theorem index_succ (W : WorldStream World) (eval : World → Φ → R)
    (E : ℕ → Market Φ R) (n : ℕ) :
    index W eval E (n+1) = if Check W eval E (index W eval E n) (n+1)
      then index W eval E n else index W eval E n + 1 := by
  change (if decide (Check W eval E (index W eval E n) (n+1)) = true
    then index W eval E n else index W eval E n + 1) = _
  simp only [decide_eq_true_iff]

theorem index_mono (W : WorldStream World) (eval : World → Φ → R) (E : ℕ → Market Φ R) :
    Monotone (index W eval E) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [index_succ]
  split <;> omega

theorem index_le_time (W : WorldStream World) (eval : World → Φ → R) (E : ℕ → Market Φ R)
    (n : ℕ) : index W eval E n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [index_succ]
    split <;> omega

theorem expert_le_time (W : WorldStream World) (eval : World → Φ → R) (E : ℕ → Market Φ R)
    (n : ℕ) : expert (index W eval E n) ≤ n :=
  (Nat.unpair_left_le _).trans (index_le_time W eval E n)

theorem index_congr (same : ∀ i ≤ n, W.atDay i = V.atDay i)
    (quotes : ∀ j ≤ n, ∀ i ≤ n, E j i = F j i) :
    index W eval E n = index V eval F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have pre := ih (fun i hi => same i (Nat.le_succ_of_le hi))
      fun j hj i hi => quotes j (Nat.le_succ_of_le hj) i (Nat.le_succ_of_le hi)
    have seen := quotes _ (Nat.le_succ_of_le (expert_le_time W eval E n))
    rw [index_succ, index_succ, ← pre, propext (check_congr (eval := eval) same seen)]

/-- No change in later evidence or prices, or in experts beyond number
`n`, affects today's published quote. -/
theorem market_congr (same : ∀ i ≤ n, W.atDay i = V.atDay i)
    (quotes : ∀ j ≤ n, ∀ i ≤ n, E j i = F j i) :
    market W eval E n = market V eval F n := by
  unfold market
  rw [← index_congr (eval := eval) same quotes]
  exact quotes _ (expert_le_time W eval E n) n le_rfl

/-- A candidate passes if its cap holds at every horizon. -/
def Passes (W : WorldStream World) (eval : World → Φ → R) (E : ℕ → Market Φ R)
    (k : ℕ) : Prop :=
  WealthAt W eval (E (expert k)) (start k) (budget k : R)

def Settles (W : WorldStream World) (eval : World → Φ → R) (E : ℕ → Market Φ R)
    (k : ℕ) : Prop :=
  ∃ m, ∀ n ≥ m, index W eval E n = k

theorem passes_iff : Passes W eval E k ↔ ∀ n, Check W eval E k n :=
  ⟨fun h _ T wait t _ => h T wait t, fun h T wait t => h t T wait t le_rfl⟩

theorem Passes.bound (pass : Passes W eval E k) (n : ℕ) : index W eval E n ≤ k := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [index_succ]
    rcases ih.eq_or_lt with eq | lt
    · rw [eq, ite_eq_left (passes_iff.mp pass _)]
    · split <;> omega

/-- A tail wealth certificate bounds the number of rejections. -/
theorem index_le (cap : WealthAt W eval (E j) m (b : R)) (n : ℕ) :
    index W eval E n ≤ Nat.pair j (Nat.pair m b) :=
  Passes.bound (by simpa [Passes, expert, start, budget] using cap) n

private theorem settles_of_bound (cap : ∀ n, index W eval E n ≤ k) :
    ∃ i, Settles W eval E i := by
  induction k with
  | zero => exact ⟨0, 0, fun n _ => Nat.eq_zero_of_le_zero (cap n)⟩
  | succ k ih =>
    by_cases hit : ∃ n, index W eval E n = k + 1
    · obtain ⟨m, eq⟩ := hit
      exact ⟨k+1, m, fun n hn => le_antisymm (cap n)
        (eq.ge.trans (index_mono W eval E hn))⟩
    · exact ih fun n => Nat.le_of_lt_succ ((cap n).lt_of_ne fun eq => hit ⟨n, eq⟩)

/-- A violation at any earlier date would still be visible after lock-in. -/
theorem Settles.passes (h : Settles W eval E k) : Passes W eval E k := by
  obtain ⟨m, frozen⟩ := h
  intro T wait n
  have step := index_succ W eval E (m+n)
  rw [frozen (m+n) (by omega), frozen _ (by omega)] at step
  split at step
  · next ok => exact ok T wait n (by omega)
  · omega

/-- The stable choice is the first passing triple, ordered by its code. -/
theorem settles_iff :
    Settles W eval E k ↔ Passes W eval E k ∧ ∀ i < k, ¬ Passes W eval E i := by
  constructor
  · intro h
    refine ⟨h.passes, fun i lt earlier => ?_⟩
    obtain ⟨m, frozen⟩ := h
    exact lt.not_ge ((frozen m le_rfl).ge.trans (earlier.bound m))
  · rintro ⟨pass, first⟩
    obtain ⟨i, final⟩ := settles_of_bound pass.bound
    have low := le_of_not_gt fun lt => first i lt final.passes
    obtain ⟨m, frozen⟩ := final
    have hi := (frozen m le_rfl).ge.trans (pass.bound m)
    exact ⟨m, fun n hn => (frozen n hn).trans (le_antisymm hi low)⟩

theorem Settles.agrees (h : Settles W eval E k) :
    ∃ m, ∀ n ≥ m, market W eval E n = E (expert k) n := by
  obtain ⟨m, frozen⟩ := h
  exact ⟨m, fun n hn => by rw [market, frozen n hn]⟩

/-- Orders placed after stabilization have exactly the certified expert's
payoffs. The certificate bounds the tail, with no charge for past switches. -/
theorem Settles.wealth (h : Settles W eval E k) :
    ∃ s, WealthAt W eval (market W eval E) s (budget k : R) := by
  obtain ⟨m, agree⟩ := h.agrees
  refine ⟨max (start k) m, fun T wait n risk w hw => ?_⟩
  have eq (i : ℕ) (v : World) : worldProfit (market W eval E) eval T v i =
      worldProfit (E (expert k)) eval T v i := by
    apply profit_eq
    intro t _
    rcases lt_or_ge t m with lt | le
    · exact Or.inl (wait t (lt.trans_le (le_max_right ..)))
    · exact Or.inr (agree t le)
  rw [eq]
  apply h.passes T (fun t lt => wait t (lt.trans_le (le_max_left ..))) n _ w hw
  intro i hi v hv
  rw [← eq]
  exact risk i hi v hv

/-- Public histories include the evidence on the day of the quote. -/
def Online (M : WorldStream World → Market Φ R) : Prop :=
  ∀ W V n, (∀ i ≤ n, W.atDay i = V.atDay i) → M W n = M V n

def Learnable (S : Set (WorldStream World)) (eval : World → Φ → R) : Prop :=
  ∃ M, Online M ∧ ∀ W ∈ S, IsLogicalInductorStream W eval Set.univ (M W)

noncomputable def combine (eval : World → Φ → R)
    (M : ℕ → WorldStream World → Market Φ R) (W : WorldStream World) : Market Φ R :=
  market W eval (fun j => M j W)

variable {M : ℕ → WorldStream World → Market Φ R} {S : Set (WorldStream World)}

theorem combine_online (eval : World → Φ → R) (online : ∀ j, Online (M j)) :
    Online (combine eval M) := by
  intro W V n same
  exact market_congr (E := fun j => M j W) (F := fun j => M j V) same
    fun j _ i hi => online j W V i (fun t ht => same t (ht.trans hi))

variable [IsStrictOrderedRing R]

theorem Settles.expert_safe (h : Settles W eval E k)
    (localCap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) :
    IsLogicalInductorStream W eval Set.univ (E (expert k)) :=
  WealthAt.protects h.passes localCap

theorem Settles.safe (h : Settles W eval E k)
    (localCap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) :
    IsLogicalInductorStream W eval Set.univ (market W eval E) := by
  obtain ⟨_, cap⟩ := h.wealth
  exact cap.protects localCap

variable [Archimedean R]

/-- If the evidence passes the price-independent local test, stabilization
is equivalent to the existence of a safe expert on this stream. -/
theorem stabilizes_iff (localCap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) :
    (∃ k, Settles W eval E k) ↔
      ∃ j, IsLogicalInductorStream W eval Set.univ (E j) := by
  refine ⟨fun ⟨_, h⟩ => ⟨_, h.expert_safe localCap⟩, ?_⟩
  rintro ⟨j, good⟩
  obtain ⟨m, B, _, cap⟩ := tail_bound (allowed := fun _ => Set.univ)
    (W := W) (eval := eval) (P := E j) (fun _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun T _ => good T trivial)
  obtain ⟨b, big⟩ := exists_nat_gt B
  have raised : WealthAt W eval (E j) m (b : R) :=
    fun T wait n risk w hw => (cap T (fun _ => trivial) wait n risk w hw).trans big.le
  exact settles_of_bound (index_le raised)

/-- No extra hypothesis on initial payoffs is needed when some expert is safe. -/
theorem safe_of_expert (good : IsLogicalInductorStream W eval Set.univ (E j)) :
    IsLogicalInductorStream W eval Set.univ (market W eval E) := by
  have localCap := (unrestricted_iff.mp good).1
  obtain ⟨_, locked⟩ := (stabilizes_iff (E := E) localCap).mpr ⟨j, good⟩
  exact locked.safe localCap

/-- One online rule succeeds on the union of the experts' safe sets.
The expert, start date and budget are all allowed to depend on the stream. -/
theorem selection (eval : World → Φ → R) (online : ∀ j, Online (M j)) :
    Online (combine eval M) ∧ ∀ W,
      (∃ j, IsLogicalInductorStream W eval Set.univ (M j W)) →
        IsLogicalInductorStream W eval Set.univ (combine eval M W) :=
  ⟨combine_online eval online, fun W ⟨_, good⟩ => safe_of_expert (E := fun j => M j W) good⟩

/-- Any countable cover by online experts gives a single online learner. -/
theorem learnable_of_cover {ι : Type*} [Countable ι]
    (rules : ι → WorldStream World → Market Φ R) (online : ∀ j, Online (rules j))
    (cover : ∀ W ∈ S, ∃ j, IsLogicalInductorStream W eval Set.univ (rules j W)) :
    Learnable S eval := by
  cases isEmpty_or_nonempty ι with
  | inl empty =>
    refine ⟨fun _ => 0, fun _ _ _ _ => rfl, fun W hW => ?_⟩
    exact (empty.false (cover W hW).choose).elim
  | inr inhabited =>
    obtain ⟨f, onto⟩ := exists_surjective_nat ι
    obtain ⟨on, safe⟩ := selection (M := fun j => rules (f j)) eval (fun j => online (f j))
    refine ⟨_, on, fun W hW => safe W ?_⟩
    obtain ⟨j, good⟩ := cover W hW
    obtain ⟨k, rfl⟩ := onto j
    exact ⟨k, good⟩

theorem Learnable.iUnion {ι : Type*} [Countable ι] {sets : ι → Set (WorldStream World)}
    (learn : ∀ i, Learnable (sets i) eval) : Learnable (⋃ i, sets i) eval := by
  choose rules online safe using learn
  refine learnable_of_cover rules online fun W hW => ?_
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hW
  exact ⟨j, safe j W hj⟩

/-- On countable families the only obstruction is failure on one stream.
Each offline price sequence can be used as a rule that ignores the evidence. -/
theorem countable_iff (small : Countable S) :
    Learnable S eval ↔ ∀ W ∈ S, ∃ P, IsLogicalInductorStream W eval Set.univ P := by
  refine ⟨fun ⟨_, _, safe⟩ W hW => ⟨_, safe W hW⟩, fun each => ?_⟩
  choose P good using (fun W : S => each W W.property)
  exact learnable_of_cover (fun (X : S) _ => P X) (fun _ _ _ _ _ => rfl)
    fun W hW => ⟨⟨W, hW⟩, good ⟨W, hW⟩⟩

end Rati.LogicalInduction.Universal.Selection
