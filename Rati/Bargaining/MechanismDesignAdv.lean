/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.MechanismDesign

/-!
# Advanced Mechanism Design: Gibbard–Satterthwaite, Myerson, Bilateral Trade, & VCG Collusion

This module builds four flagship results of **Mechanism Design & Social Choice Theory** completely
`ℝ`-free over an arbitrary linearly ordered field `R` (e.g., `ℚ`), extending
`Rati.Bargaining.MechanismDesign` and contrasting strategic vulnerability against open-source modal
coalition stability (`Rati.Modal.BargainingBridge`):

## Architecture & Main Results

1. **§1 Gibbard–Satterthwaite Impossibility Theorem (Direct Reduction to `arrow_impossibility`)**:
   * Social Choice Functions `SCF n A`, Strategy-Proofness (`IsStrategyProof`), Surjectivity
     (`IsSurjective`), and Dictatorship (`IsSCFDictator`).
   * **`strategyProof_monotonicity`**: Maskin monotonicity of every strategy-proof SCF.
   * **`inducedSWF`**: Top-pair lifting (`pushTopPred`) turns any strategy-proof, surjective SCF
     into a unanimous, IIA social welfare function (`SWF n A`).
   * **`gibbard_satterthwaite`**: Direct reduction to `MechanismDesign.arrow_impossibility` for
     ANY alternative set `A` with at least 3 distinct alternatives and ANY finite electorate
     `Fin n`!

2. **§2 Discrete Myerson Revenue-Optimal Auction & Revenue Equivalence over `R`**:
   * Upper tail probability `tailProb f k`, discrete **virtual valuation** `virtualVal v f k`,
     and revenue-maximizing truthful payment rule `myersonMaxPay v x k`.
   * **`myerson_expected_revenue_eq_virtual_welfare`**: Exact discrete summation-by-parts
     identity `∑ k, f k * myersonMaxPay v x k = ∑ k, f k * virtualVal v f k * x k`.
   * **`myerson_revenue_le_virtual_welfare`**: Universal upper bound on expected revenue for ANY
     truthful, IR-at-0 mechanism `(x, p)`.
   * **`myerson_discrete_revenue_equivalence_envelope`**: Exact discrete revenue sandwich between
     `myersonPay` (lower) and `myersonMaxPay` (upper) for every truthful mechanism with `p 0 = 0`
     and `x 0 = 0`.
   * **`myerson_optimal_reserve_regular`**: Under discrete regularity
     (`Monotone (virtualVal v f)`), the posted-reserve threshold rule
     `x^*(k) = if 0 ≤ virtualVal v f k then 1 else 0` is monotone, truthfully implementable,
     ex-post IR, and maximizes expected revenue over ALL truthful IR mechanisms with `x k ∈ [0, 1]`!
   * Concrete kernel-verified rational benchmarks over `ℚ` on 4-type grids (`{1, 2, 3, 4}` and
     `{1, 3, 5, 8}`).

3. **§3 Myerson–Satterthwaite Bilateral Trade Impossibility (Discrete Exact Proof over `R`)**:
   * Bilateral trade mechanisms `BilateralMech n R` with interim Bayesian Incentive Compatibility
     (`IsBilateralBIC`), Interim Individual Rationality (`IsBilateralIR`), Ex-Post Efficiency
     (`IsBilateralEfficient`), and Ex-Ante Budget Balance (`IsExAnteBudgetBalanced`).
   * **`myerson_satterthwaite_budget_deficit`**: On the uniform 6-type grid `{0, 1, 2, 3, 4, 5}`
     over ANY linearly ordered field `R`, EVERY BIC, interim-IR, ex-post efficient bilateral
     mechanism incurs an exact expected budget deficit `exAnteBudgetSurplus M ≤ -5 / 36`!
   * **`myerson_satterthwaite_impossibility`**: No bilateral trade mechanism on `Fin 6` can
     simultaneously satisfy BIC, interim IR, ex-post efficiency, and ex-ante budget balance!

4. **§4 VCG Collusion / Shill-Bidding Vulnerability vs. Modal Coalition Stability**:
   * Group strategy-proofness (`IsGroupDSIC`) for direct mechanisms.
   * **`vcg_vulnerable_to_shill_bidding`**: On the 2-item, 3-agent Ausubel–Milgrom combinatorial
     auction over ANY linearly ordered field `R`, EVERY welfare-maximizing VCG mechanism fails
     `IsGroupDSIC` (losing coalition `{1, 2}` jointly overbids to strictly improve BOTH members
     from utility `0` to `1` with zero side payments), collapses seller revenue from `2` to `0`,
     and rewards single-agent false-name shill splitting from utility `0` to `2`!
   * **`vcg_collusion_vs_modal_stability`**: Direct formal contrast juxtaposing VCG's
     collusion / shill-bidding vulnerability with
     `Rati.Modal.BargainingBridge.rose_modal_folk_realizable_and_achieved`, where open-source modal
     `MultiTargetBot`s achieve exact budget-balanced surplus maximization (`⊤`) AND provably punish
     deviators in every nontrivial `StandardModel`!
-/

namespace Rati.Bargaining.MechanismDesignAdv

open scoped BigOperators
open Rati.Math Rati.Bargaining.MechanismDesign

/-! ## §1 Gibbard–Satterthwaite Impossibility Theorem -/

section GibbardSatterthwaite

/-- A Social Choice Function maps a profile of `n` voters' strict preferences to a single winning
alternative. -/
abbrev SCF (n : ℕ) (A : Type*) := (Fin n → StrictPref A) → A

/-- **Strategy-Proofness (`IsStrategyProof`)**: no voter `i` can strictly improve the chosen
alternative (according to their true preference `P i`) by misreporting `P'`. -/
def IsStrategyProof {n : ℕ} {A : Type*} (f : SCF n A) : Prop :=
  ∀ (P : Fin n → StrictPref A) (i : Fin n) (P' : StrictPref A),
    ¬ (P i).lt (f P) (f (Function.update P i P'))

/-- **Surjectivity / Citizen Sovereignty (`IsSurjective`)**: every alternative in `A` is chosen
under some preference profile. -/
def IsSurjective {n : ℕ} {A : Type*} (f : SCF n A) : Prop :=
  Function.Surjective f

/-- Voter `d` is a **Dictator** for `f`: the chosen alternative `f P` is always voter `d`'s unique
strictly top-ranked alternative. -/
def IsSCFDictator {n : ℕ} {A : Type*} (f : SCF n A) (d : Fin n) : Prop :=
  ∀ (P : Fin n → StrictPref A) (x : A), x ≠ f P → (P d).lt x (f P)

/-- Extensionality for `StrictPref A`: two strict preferences with identical `lt` relations are
equal. -/
theorem strictPref_ext {A : Type*} {P Q : StrictPref A}
    (h : ∀ x y, P.lt x y ↔ Q.lt x y) : P = Q := by
  cases P; cases Q
  congr
  funext x y
  exact propext (h x y)

/-- Push all alternatives satisfying predicate `S` to the top of `P`, preserving the relative order
of `P` inside `S` and outside `S`. -/
def pushTopPred {A : Type*} (P : StrictPref A) (S : A → Prop) : StrictPref A where
  lt u v := (¬ S u ∧ S v) ∨ ((S u ↔ S v) ∧ P.lt u v)
  irrefl x h := by
    rcases h with ⟨hnu, hu⟩ | ⟨_, hlt⟩
    · exact hnu hu
    · exact P.irrefl x hlt
  trans {x y z} hxy hyz := by
    rcases hxy with ⟨hnx, hy⟩ | ⟨hxy_iff, hxy_lt⟩
    · rcases hyz with ⟨hny, _⟩ | ⟨hyz_iff, _⟩
      · exact absurd hy hny
      · exact Or.inl ⟨hnx, hyz_iff.mp hy⟩
    · rcases hyz with ⟨hny, hz⟩ | ⟨hyz_iff, hyz_lt⟩
      · exact Or.inl ⟨fun hx => hny (hxy_iff.mp hx), hz⟩
      · exact Or.inr ⟨hxy_iff.trans hyz_iff, P.trans hxy_lt hyz_lt⟩
  total {x y} hne := by
    by_cases hx : S x <;> by_cases hy : S y
    · rcases P.total hne with h | h
      · exact Or.inl (Or.inr ⟨⟨fun _ => hy, fun _ => hx⟩, h⟩)
      · exact Or.inr (Or.inr ⟨⟨fun _ => hx, fun _ => hy⟩, h⟩)
    · exact Or.inr (Or.inl ⟨hy, hx⟩)
    · exact Or.inl (Or.inl ⟨hx, hy⟩)
    · rcases P.total hne with h | h
      · exact Or.inl (Or.inr ⟨⟨fun h' => absurd h' hx, fun h' => absurd h' hy⟩, h⟩)
      · exact Or.inr (Or.inr ⟨⟨fun h' => absurd h' hy, fun h' => absurd h' hx⟩, h⟩)

/-- Single-voter Maskin monotonicity: if voter `i` changes from `P i` to `P'` without demoting
`f P` below any alternative it previously beat, the outcome remains `f P`. -/
theorem strategyProof_single_step {n : ℕ} {A : Type*} {f : SCF n A}
    (hsp : IsStrategyProof f) (P : Fin n → StrictPref A) (i : Fin n) (P' : StrictPref A)
    (hmono : ∀ x, (P i).lt x (f P) → P'.lt x (f P)) :
    f (Function.update P i P') = f P := by
  by_contra hne
  have h1 : ¬ (P i).lt (f P) (f (Function.update P i P')) := hsp P i P'
  have hlt : (P i).lt (f (Function.update P i P')) (f P) :=
    ((P i).total hne).resolve_right h1
  have hlt' : P'.lt (f (Function.update P i P')) (f P) := hmono _ hlt
  have h2 := hsp (Function.update P i P') i (P i)
  rw [Function.update_idem, Function.update_eq_self] at h2
  simp only [Function.update_self] at h2
  exact h2 hlt'

/-- **Maskin Monotonicity (`strategyProof_monotonicity`)**: if `f` is strategy-proof and `Q` never
demotes `f P` relative to any alternative for any voter, then `f Q = f P`. -/
theorem strategyProof_monotonicity {n : ℕ} {A : Type*} {f : SCF n A}
    (hsp : IsStrategyProof f) (P Q : Fin n → StrictPref A)
    (hmono : ∀ i x, (P i).lt x (f P) → (Q i).lt x (f P)) :
    f Q = f P := by
  let mix : ℕ → Fin n → StrictPref A := fun k i => if i.val < k then Q i else P i
  have hmix : ∀ k ≤ n, f (mix k) = f P := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : mix 0 = P := funext fun i => by simp [mix]
      rw [heq]
    | succ k ih =>
      intro hk
      have hprev : f (mix k) = f P := ih (by omega)
      let idx : Fin n := ⟨k, by omega⟩
      have hupd : mix (k + 1) = Function.update (mix k) idx (Q idx) := by
        funext i
        by_cases hi : i = idx
        · subst hi; simp [mix, idx]
        · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
          have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
          simp [mix, hi, hiff]
      rw [hupd]
      have hstep : f (Function.update (mix k) idx (Q idx)) = f (mix k) := by
        refine strategyProof_single_step hsp (mix k) idx (Q idx) fun x hx => ?_
        rw [hprev] at hx ⊢
        have hmk : mix k idx = P idx := by simp [mix, idx]
        rw [hmk] at hx
        exact hmono idx x hx
      rw [hstep, hprev]
  have hfin : mix n = Q := funext fun i => by simp [mix, i.isLt]
  rw [← hfin]
  exact hmix n le_rfl

/-- **Unanimity of Strategy-Proof Surjective SCFs (`strategyProof_unanimous`)**: if every voter
places `a` at the strict top of their ranking, then `f P = a`. -/
theorem strategyProof_unanimous {n : ℕ} {A : Type*} {f : SCF n A}
    (hsp : IsStrategyProof f) (hsurj : IsSurjective f)
    (P : Fin n → StrictPref A) (a : A)
    (htop : ∀ i x, x ≠ a → (P i).lt x a) : f P = a := by
  obtain ⟨P₀, hP₀⟩ := hsurj a
  have h := strategyProof_monotonicity hsp P₀ P fun i x hx => by
    rw [hP₀] at hx ⊢
    exact htop i x (fun hxa => by subst hxa; exact (P₀ i).irrefl x hx)
  rw [h, hP₀]

/-- **Top-Subset Winner Lemma (`strategyProof_mem_of_topSet`)**: if every voter ranks every
alternative in a nonempty predicate `S` strictly above every alternative outside `S`, then `f P`
must satisfy `S`. -/
theorem strategyProof_mem_of_topSet {n : ℕ} {A : Type*} {f : SCF n A}
    (hsp : IsStrategyProof f) (hsurj : IsSurjective f)
    (P : Fin n → StrictPref A) (S : A → Prop) (hne : ∃ a, S a)
    (htop : ∀ i u v, ¬ S u → S v → (P i).lt u v) : S (f P) := by
  by_contra hnotS
  obtain ⟨a, ha⟩ := hne
  set b := f P
  have hba : ∀ i, (P i).lt b a := fun i => htop i b a hnotS ha
  let Q : Fin n → StrictPref A := fun i => StrictPref.pushTop (P i) a
  have hQ_b : f Q = b := by
    refine strategyProof_monotonicity hsp P Q fun i x hx => ?_
    have hxa : x ≠ a := fun h => by
      subst h
      exact (P i).asymm (hba i) hx
    have hba_ne : b ≠ a := fun h => hnotS (h.symm ▸ ha)
    exact Or.inr ⟨hxa, hba_ne, hx⟩
  have hQ_a : f Q = a :=
    strategyProof_unanimous hsp hsurj Q a fun i x hx => Or.inl ⟨rfl, hx⟩
  have hba_eq : b = a := hQ_b.symm.trans hQ_a
  exact hnotS (hba_eq.symm ▸ ha)

/-- Top-pair lifted profile: pushes `{x, y}` to the top of every voter's preference while preserving
each voter's relative ranking between `x` and `y`. -/
def pairProfile {n : ℕ} {A : Type*} (P : Fin n → StrictPref A) (x y : A) :
    Fin n → StrictPref A :=
  fun i => pushTopPred (P i) (fun z => z = x ∨ z = y)

private theorem pairProfile_comm {n : ℕ} {A : Type*} (P : Fin n → StrictPref A) (x y : A) :
    pairProfile P x y = pairProfile P y x := by
  funext i
  refine strictPref_ext fun u v => ?_
  simp only [pairProfile, pushTopPred, or_comm]

/-- **Induced Social Welfare Function (`inducedSWF`)**: lifts any strategy-proof, surjective SCF
`f` into a strict social preference order `inducedSWF f P` via top-pair lifting:
`x < y` iff `x ≠ y` and `f (pairProfile P x y) = y`. -/
def inducedSWF {n : ℕ} {A : Type*} (f : SCF n A)
    (hsp : IsStrategyProof f) (hsurj : IsSurjective f) : SWF n A :=
  fun P =>
    { lt := fun x y => x ≠ y ∧ f (pairProfile P x y) = y
      irrefl := fun x h => h.1 rfl
      trans := fun {x y z} hxy hyz => by
        have hxz : x ≠ z := by
          intro h
          subst h
          rw [pairProfile_comm] at hyz
          exact hxy.1 (hyz.2.symm.trans hxy.2)
        refine ⟨hxz, ?_⟩
        let T : Fin n → StrictPref A :=
          fun i => pushTopPred (P i) (fun w => w = x ∨ w = y ∨ w = z)
        have hT_mem : f T = x ∨ f T = y ∨ f T = z :=
          strategyProof_mem_of_topSet hsp hsurj T (fun w => w = x ∨ w = y ∨ w = z)
            ⟨x, Or.inl rfl⟩ fun i u v hu hv => Or.inl ⟨hu, hv⟩
        have hT_ne_x : f T ≠ x := by
          intro hTx
          have h := strategyProof_monotonicity hsp T (pairProfile P x y) fun i u hu => by
            rw [hTx] at hu ⊢
            by_cases huy : u = y
            · subst huy
              rcases hu with ⟨hnot, _⟩ | ⟨_, hlt⟩
              · exact absurd (Or.inr (Or.inl rfl)) hnot
              · exact Or.inr ⟨⟨fun _ => Or.inl rfl, fun _ => Or.inr rfl⟩, hlt⟩
            · have hux : u ≠ x := fun h => by rw [h] at hu; exact (T i).irrefl x hu
              exact Or.inl ⟨fun h => h.elim hux huy, Or.inl rfl⟩
          rw [hTx] at h
          exact hxy.1 (h.symm.trans hxy.2)
        have hT_ne_y : f T ≠ y := by
          intro hTy
          have h := strategyProof_monotonicity hsp T (pairProfile P y z) fun i u hu => by
            rw [hTy] at hu ⊢
            by_cases huz : u = z
            · subst huz
              rcases hu with ⟨hnot, _⟩ | ⟨_, hlt⟩
              · exact absurd (Or.inr (Or.inr rfl)) hnot
              · exact Or.inr ⟨⟨fun _ => Or.inl rfl, fun _ => Or.inr rfl⟩, hlt⟩
            · have huy : u ≠ y := fun h => by rw [h] at hu; exact (T i).irrefl y hu
              exact Or.inl ⟨fun h => h.elim huy huz, Or.inl rfl⟩
          rw [hTy] at h
          exact hyz.1 (h.symm.trans hyz.2)
        have hTz : f T = z := by
          rcases hT_mem with h | h | h
          · exact absurd h hT_ne_x
          · exact absurd h hT_ne_y
          · exact h
        have h := strategyProof_monotonicity hsp T (pairProfile P x z) fun i u hu => by
          rw [hTz] at hu ⊢
          by_cases hux : u = x
          · subst hux
            rcases hu with ⟨hnot, _⟩ | ⟨_, hlt⟩
            · exact absurd (Or.inl rfl) hnot
            · exact Or.inr ⟨⟨fun _ => Or.inr rfl, fun _ => Or.inl rfl⟩, hlt⟩
          · have huz : u ≠ z := fun h => by rw [h] at hu; exact (T i).irrefl z hu
            exact Or.inl ⟨fun h => h.elim hux huz, Or.inr rfl⟩
        rw [h, hTz]
      total := fun {x y} hne => by
        have hmem : f (pairProfile P x y) = x ∨ f (pairProfile P x y) = y :=
          strategyProof_mem_of_topSet hsp hsurj (pairProfile P x y) (fun z => z = x ∨ z = y)
            ⟨x, Or.inl rfl⟩ fun i u v hu hv => Or.inl ⟨hu, hv⟩
        rcases hmem with hx | hy
        · right
          refine ⟨Ne.symm hne, ?_⟩
          rw [pairProfile_comm]
          exact hx
        · exact Or.inl ⟨hne, hy⟩ }

/-- `inducedSWF f` satisfies Unanimity whenever `0 < n`. -/
theorem inducedSWF_unanimous {n : ℕ} (hn : 0 < n) {A : Type*} (f : SCF n A)
    (hsp : IsStrategyProof f) (hsurj : IsSurjective f) :
    IsUnanimous (inducedSWF f hsp hsurj) := by
  intro P x y hxy
  have hne : x ≠ y := fun h => by
    subst h
    exact (P ⟨0, hn⟩).irrefl x (hxy ⟨0, hn⟩)
  refine ⟨hne, ?_⟩
  refine strategyProof_unanimous hsp hsurj (pairProfile P x y) y fun i u huy => ?_
  by_cases hux : u = x
  · subst hux
    exact Or.inr ⟨⟨fun _ => Or.inr rfl, fun _ => Or.inl rfl⟩, hxy i⟩
  · exact Or.inl ⟨fun h => h.elim hux huy, Or.inr rfl⟩

/-- `inducedSWF f` satisfies Independence of Irrelevant Alternatives (IIA). -/
theorem inducedSWF_iia {n : ℕ} {A : Type*} (f : SCF n A)
    (hsp : IsStrategyProof f) (hsurj : IsSurjective f) :
    IsIIA (inducedSWF f hsp hsurj) := by
  have hdir : ∀ (P Q : Fin n → StrictPref A) (x y : A),
      (∀ i, (P i).lt x y ↔ (Q i).lt x y) →
      (inducedSWF f hsp hsurj P).lt x y → (inducedSWF f hsp hsurj Q).lt x y := by
    intro P Q x y hiff ⟨hne, hfP⟩
    refine ⟨hne, ?_⟩
    have h := strategyProof_monotonicity hsp (pairProfile P x y) (pairProfile Q x y)
      fun i u hu => by
        rw [hfP] at hu ⊢
        by_cases hux : u = x
        · subst hux
          rcases hu with ⟨hnot, _⟩ | ⟨_, hlt⟩
          · exact absurd (Or.inl rfl) hnot
          · exact Or.inr ⟨⟨fun _ => Or.inr rfl, fun _ => Or.inl rfl⟩, (hiff i).mp hlt⟩
        · have huy : u ≠ y := fun h => by rw [h] at hu; exact (pairProfile P x y i).irrefl y hu
          exact Or.inl ⟨fun h => h.elim hux huy, Or.inr rfl⟩
    rw [h, hfP]
  intro P Q x y hiff
  exact ⟨hdir P Q x y hiff, hdir Q P x y (fun i => (hiff i).symm)⟩

/-- **FLAGSHIP GIBBARD–SATTERTHWAITE IMPOSSIBILITY THEOREM (`gibbard_satterthwaite`)**:
Given ANY alternative type `A` with a baseline strict preference order `P₀` and at least three
pairwise distinct alternatives `a₀, b₀, c₀ : A`, and ANY finite electorate `Fin n`:
Every strategy-proof, surjective Social Choice Function `f : SCF n A` MUST be a **Dictatorship**
(`∃ d : Fin n, IsSCFDictator f d`)!
*(Proved by direct reduction to `MechanismDesign.arrow_impossibility`.)* -/
theorem gibbard_satterthwaite {n : ℕ} {A : Type*}
    (P₀ : StrictPref A) (a₀ b₀ c₀ : A)
    (hab₀ : a₀ ≠ b₀) (hbc₀ : b₀ ≠ c₀) (hac₀ : a₀ ≠ c₀)
    (f : SCF n A) (hsp : IsStrategyProof f) (hsurj : IsSurjective f) :
    ∃ d : Fin n, IsSCFDictator f d := by
  cases n with
  | zero =>
    obtain ⟨Pa, hPa⟩ := hsurj a₀
    obtain ⟨Pb, hPb⟩ := hsurj b₀
    have heq : Pa = Pb := funext fun i => i.elim0
    exact absurd (hPa.symm.trans (congrArg f heq |>.trans hPb)) hab₀
  | succ m =>
    have hn : 0 < m + 1 := Nat.succ_pos m
    obtain ⟨d, hd⟩ := arrow_impossibility P₀ a₀ b₀ c₀ hab₀ hbc₀ hac₀
      (inducedSWF f hsp hsurj)
      (inducedSWF_unanimous hn f hsp hsurj)
      (inducedSWF_iia f hsp hsurj)
    refine ⟨d, fun P x hne => ?_⟩
    by_contra hnot
    have hlt : (P d).lt (f P) x := ((P d).total hne).resolve_left hnot
    have hF : (inducedSWF f hsp hsurj P).lt (f P) x := (hd P (f P) x).mpr hlt
    have hmono : f (pairProfile P (f P) x) = f P := by
      refine strategyProof_monotonicity hsp P (pairProfile P (f P) x) fun i u hu => ?_
      by_cases hux : u = x
      · subst hux
        exact Or.inr ⟨⟨fun _ => Or.inl rfl, fun _ => Or.inr rfl⟩, hu⟩
      · have huf : u ≠ f P := fun h => by subst h; exact (P i).irrefl _ hu
        exact Or.inl ⟨fun h => h.elim huf hux, Or.inl rfl⟩
    exact hne (hF.2.symm.trans hmono)

end GibbardSatterthwaite

/-! ## §2 Discrete Myerson Revenue-Optimal Auction & Revenue Equivalence over `R` -/

section DiscreteMyerson

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Upper tail probability mass strictly above type `k`: `∑_{j > k} f j`. -/
def tailProb {m : ℕ} (f : Fin (m + 1) → R) (k : Fin (m + 1)) : R :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => k < j), f j

/-- **Discrete Virtual Valuation (`virtualVal`)**:
`φ(k) = v(k) - (v(k+1) - v(k)) * (∑_{j > k} f(j)) / f(k)` for `k < m`, and `v(m)` at top type `m`.
-/
def virtualVal {m : ℕ} (v f : Fin (m + 1) → R) (k : Fin (m + 1)) : R :=
  v k - if h : k.val + 1 < m + 1 then (v ⟨k.val + 1, h⟩ - v k) * (tailProb f k / f k) else 0

/-- **Revenue-Maximizing Discrete Myerson Payment Rule (`myersonMaxPay`)**:
upper step-integral payment `v 0 * x 0 + ∑_{r < k} v (r + 1) * (x (r + 1) - x r)`. -/
def myersonMaxPay {m : ℕ} (v x : Fin (m + 1) → R) (k : Fin (m + 1)) : R :=
  v 0 * x 0 + ∑ r ∈ Finset.range k.val,
    if h : r + 1 < m + 1 then
      v ⟨r + 1, h⟩ * (x ⟨r + 1, h⟩ - x ⟨r, by omega⟩)
    else 0

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem myersonMaxPay_zero {m : ℕ} (v x : Fin (m + 1) → R) :
    myersonMaxPay v x 0 = v 0 * x 0 := by
  simp [myersonMaxPay]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem myersonMaxPay_step {m : ℕ} (v x : Fin (m + 1) → R) (r : ℕ) (hr : r + 1 < m + 1) :
    myersonMaxPay v x ⟨r + 1, hr⟩ - myersonMaxPay v x ⟨r, by omega⟩ =
      v ⟨r + 1, hr⟩ * (x ⟨r + 1, hr⟩ - x ⟨r, by omega⟩) := by
  unfold myersonMaxPay
  rw [Finset.sum_range_succ]
  simp only [hr, ↓reduceDIte]
  ring

/-- Helper telescoping identity for `x b - x a` (`a ≤ b`). -/
private theorem fin_sub_eq_sum_Ico {m : ℕ} (x : Fin (m + 1) → R)
    (a b : Fin (m + 1)) (hab : a.val ≤ b.val) :
    x b - x a = ∑ r ∈ Finset.Ico a.val b.val,
      if h : r + 1 < m + 1 then x ⟨r + 1, h⟩ - x ⟨r, by omega⟩ else 0 := by
  have hind : ∀ d : ℕ, ∀ (ha : a.val + d < m + 1),
      x ⟨a.val + d, ha⟩ - x a =
        ∑ r ∈ Finset.Ico a.val (a.val + d),
          if h : r + 1 < m + 1 then x ⟨r + 1, h⟩ - x ⟨r, by omega⟩ else 0 := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro ha
      have hle : a.val ≤ a.val + d := by omega
      have hsucc : a.val + (d + 1) = (a.val + d) + 1 := by omega
      conv_rhs => rw [hsucc, Finset.sum_Ico_succ_top hle]
      have hprev := ih (by omega)
      have hlt : a.val + d + 1 < m + 1 := by omega
      simp only [hlt, ↓reduceDIte]
      have hfin : (⟨a.val + d + 1, hlt⟩ : Fin (m + 1)) = ⟨a.val + (d + 1), ha⟩ :=
        Fin.ext (by omega)
      rw [hfin]
      linarith
  have hd : a.val + (b.val - a.val) = b.val := by omega
  have hb_eq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (m + 1)) = b := Fin.ext hd
  have h := hind (b.val - a.val) (by omega)
  rw [hb_eq, hd] at h
  exact h

/-- `myersonMaxPay v x` implements ANY monotone allocation rule `x` truthfully (`IsTruthful1D`)! -/
theorem myersonMaxPay_truthful {m : ℕ} {v x : Fin (m + 1) → R}
    (hv : Monotone v) (hx : Monotone x) :
    IsTruthful1D v x (myersonMaxPay v x) := by
  have htel : ∀ (a b : Fin (m + 1)), a.val ≤ b.val →
      myersonMaxPay v x b - myersonMaxPay v x a =
        ∑ r ∈ Finset.Ico a.val b.val,
          if h : r + 1 < m + 1 then
            v ⟨r + 1, h⟩ * (x ⟨r + 1, h⟩ - x ⟨r, by omega⟩)
          else 0 := by
    intro a b hab
    unfold myersonMaxPay
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun r => if h : r + 1 < m + 1 then
        v ⟨r + 1, h⟩ * (x ⟨r + 1, h⟩ - x ⟨r, by omega⟩) else 0) hab
    linarith
  intro i j
  rcases le_total i.val j.val with hij | hji
  · have hdiff : v i * (x j - x i) ≤ myersonMaxPay v x j - myersonMaxPay v x i := by
      rw [fin_sub_eq_sum_Ico x i j hij, htel i j hij, Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hrmem := Finset.mem_Ico.mp hr
      have hrlt : r + 1 < m + 1 := by omega
      simp only [hrlt, ↓reduceDIte]
      have hvle : v i ≤ v ⟨r + 1, hrlt⟩ := hv (Fin.mk_le_mk.mpr (by omega))
      have hxnn : 0 ≤ x ⟨r + 1, hrlt⟩ - x ⟨r, by omega⟩ :=
        sub_nonneg.mpr (hx (Fin.mk_le_mk.mpr (by omega)))
      exact mul_le_mul_of_nonneg_right hvle hxnn
    linarith
  · have hdiff : myersonMaxPay v x i - myersonMaxPay v x j ≤ v i * (x i - x j) := by
      rw [fin_sub_eq_sum_Ico x j i hji, htel j i hji, Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hrmem := Finset.mem_Ico.mp hr
      have hrlt : r + 1 < m + 1 := by omega
      simp only [hrlt, ↓reduceDIte]
      have hvle : v ⟨r + 1, hrlt⟩ ≤ v i := hv (Fin.mk_le_mk.mpr (by omega))
      have hxnn : 0 ≤ x ⟨r + 1, hrlt⟩ - x ⟨r, by omega⟩ :=
        sub_nonneg.mpr (hx (Fin.mk_le_mk.mpr (by omega)))
      exact mul_le_mul_of_nonneg_right hvle hxnn
    linarith

/-- `myersonMaxPay v x` is ex-post individually rational whenever `v`, `x` are monotone and
`0 ≤ x 0`. -/
theorem myersonMaxPay_ir {m : ℕ} {v x : Fin (m + 1) → R}
    (hv : Monotone v) (hx : Monotone x) (hx0 : 0 ≤ x 0) (k : Fin (m + 1)) :
    0 ≤ v k * x k - myersonMaxPay v x k := by
  have ht := myersonMaxPay_truthful hv hx k 0
  rw [myersonMaxPay_zero] at ht
  have hvle : 0 ≤ v k - v 0 := sub_nonneg.mpr (hv (Fin.zero_le k))
  have hprod : 0 ≤ (v k - v 0) * x 0 := mul_nonneg hvle hx0
  linarith

/-- **Pointwise Payment Envelope (`myerson_pay_le_maxPay`)**:
For ANY truthful mechanism `(x, p)` that is individually rational at the lowest type
(`p 0 ≤ v 0 * x 0`), `p k ≤ myersonMaxPay v x k` for EVERY type `k`! -/
theorem myerson_pay_le_maxPay {m : ℕ} {v x p : Fin (m + 1) → R}
    (ht : IsTruthful1D v x p) (hir0 : p 0 ≤ v 0 * x 0) (k : Fin (m + 1)) :
    p k ≤ myersonMaxPay v x k := by
  suffices h : ∀ r : ℕ, ∀ (hr : r < m + 1),
      p ⟨r, hr⟩ ≤ myersonMaxPay v x ⟨r, hr⟩ from h k.val k.isLt
  intro r
  induction r with
  | zero =>
    intro _
    simpa [myersonMaxPay_zero] using hir0
  | succ r ih =>
    intro hr
    have hprev := ih (by omega)
    have hstep := myersonMaxPay_step v x r hr
    have hbound := (myerson_adjacent_payment_bounds ht ⟨r, by omega⟩).2
    dsimp only at hbound
    linarith

/-- **Lower Payment Envelope (`myersonPay_le_pay`)**:
For ANY truthful mechanism `(x, p)` with `0 ≤ p 0`, `myersonPay v x k ≤ p k` for EVERY type `k`! -/
theorem myersonPay_le_pay {m : ℕ} {v x p : Fin (m + 1) → R}
    (ht : IsTruthful1D v x p) (hp0 : 0 ≤ p 0) (k : Fin (m + 1)) :
    myersonPay v x k ≤ p k := by
  suffices h : ∀ r : ℕ, ∀ (hr : r < m + 1),
      myersonPay v x ⟨r, hr⟩ ≤ p ⟨r, hr⟩ from h k.val k.isLt
  intro r
  induction r with
  | zero =>
    intro _
    simpa [myersonPay] using hp0
  | succ r ih =>
    intro hr
    have hprev := ih (by omega)
    have hstep := myersonPay_step v x r hr
    have hbound := (myerson_adjacent_payment_bounds ht ⟨r, by omega⟩).1
    dsimp only at hbound
    linarith

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem tailProb_eq_sum_ite {m : ℕ} (f : Fin (m + 1) → R) (k : Fin (m + 1)) :
    tailProb f k = ∑ j : Fin (m + 1), if k.val < j.val then f j else 0 := by
  unfold tailProb
  rw [Finset.sum_filter]
  rfl

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem tailProb_step {m : ℕ} (f : Fin (m + 1) → R) (r : ℕ) (hr : r + 1 < m + 1) :
    tailProb f ⟨r, by omega⟩ = f ⟨r + 1, hr⟩ + tailProb f ⟨r + 1, hr⟩ := by
  rw [tailProb_eq_sum_ite, tailProb_eq_sum_ite]
  have hsplit : ∑ j : Fin (m + 1), (if r < j.val then f j else 0) =
      ∑ j : Fin (m + 1), ((if j = ⟨r + 1, hr⟩ then f j else 0) +
        (if r + 1 < j.val then f j else 0)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = ⟨r + 1, hr⟩
    · subst hj; simp
    · have hne : j.val ≠ r + 1 := fun h => hj (Fin.ext h)
      have hiff : (r < j.val) ↔ (r + 1 < j.val) := by omega
      simp [hj, hiff]
  rw [hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem tailProb_zero_add {m : ℕ} (f : Fin (m + 1) → R) :
    f 0 + tailProb f 0 = ∑ j : Fin (m + 1), f j := by
  rw [tailProb_eq_sum_ite]
  have h : ∑ j : Fin (m + 1), f j =
      ∑ j : Fin (m + 1), ((if j = 0 then f j else 0) +
        (if (0 : Fin (m + 1)).val < j.val then f j else 0)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = 0
    · subst hj; simp
    · have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
      simp [hj, hpos]
  rw [h, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem tailProb_last {m : ℕ} (f : Fin (m + 1) → R) :
    tailProb f ⟨m, Nat.lt_succ_self m⟩ = 0 := by
  rw [tailProb_eq_sum_ite]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : ¬ m < j.val := by omega
  simp [hj]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- **DISCRETE SUMMATION-BY-PARTS / MYERSON EXPECTED REVENUE IDENTITY
(`myerson_expected_revenue_eq_virtual_welfare`)**:
For ANY type grid `v`, ANY nonzero mass vector `f : Fin (m + 1) → R`, and ANY allocation rule `x`:
`∑ k, f k * myersonMaxPay v x k = ∑ k, f k * virtualVal v f k * x k`! -/
theorem myerson_expected_revenue_eq_virtual_welfare {m : ℕ} (v f x : Fin (m + 1) → R)
    (hf : ∀ k, f k ≠ 0) :
    ∑ k : Fin (m + 1), f k * myersonMaxPay v x k =
      ∑ k : Fin (m + 1), f k * virtualVal v f k * x k := by
  -- Step 1: Expand `myersonMaxPay` and swap double sum over `k : Fin (m + 1)` and `r ∈ range m`.
  have h1 : ∑ k : Fin (m + 1), f k * myersonMaxPay v x k =
      (∑ k : Fin (m + 1), f k) * (v 0 * x 0) +
        ∑ r ∈ Finset.range m,
          if h : r + 1 < m + 1 then
            tailProb f ⟨r, by omega⟩ * (v ⟨r + 1, h⟩ * (x ⟨r + 1, h⟩ - x ⟨r, by omega⟩))
          else 0 := by
    have hsplit : ∑ k : Fin (m + 1), f k * myersonMaxPay v x k =
        (∑ k : Fin (m + 1), f k) * (v 0 * x 0) +
          ∑ k : Fin (m + 1), ∑ r ∈ Finset.range k.val,
            if h : r + 1 < m + 1 then
              f k * (v ⟨r + 1, h⟩ * (x ⟨r + 1, h⟩ - x ⟨r, by omega⟩))
            else 0 := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold myersonMaxPay
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    congr 1
    have hpad : ∀ k : Fin (m + 1),
        (∑ r ∈ Finset.range k.val,
          if h : r + 1 < m + 1 then
            f k * (v ⟨r + 1, h⟩ * (x ⟨r + 1, h⟩ - x ⟨r, by omega⟩))
          else 0) =
        ∑ r ∈ Finset.range m,
          if r < k.val then
            (if h : r + 1 < m + 1 then
              f k * (v ⟨r + 1, h⟩ * (x ⟨r + 1, h⟩ - x ⟨r, by omega⟩))
            else 0)
          else 0 := by
      intro k
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    simp_rw [hpad]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r < m := Finset.mem_range.mp hr
    have hlt : r + 1 < m + 1 := by omega
    simp only [hlt, ↓reduceDIte]
    rw [tailProb_eq_sum_ite, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  -- Step 2: Apply exact discrete telescoping identity on `range m`!
  let Φ : ℕ → R := fun r =>
    if h : r < m + 1 then tailProb f ⟨r, h⟩ * v ⟨r, h⟩ * x ⟨r, h⟩ else 0
  have htel : ∑ r ∈ Finset.range m, (Φ (r + 1) - Φ r) = Φ m - Φ 0 :=
    Finset.sum_range_sub Φ m
  have hΦm : Φ m = 0 := by
    simp [Φ, tailProb_last]
  have hΦ0 : Φ 0 = tailProb f 0 * v 0 * x 0 := by
    simp [Φ]
  have hstep_sum :
      (∑ r ∈ Finset.range m,
        if h : r + 1 < m + 1 then
          tailProb f ⟨r, by omega⟩ * (v ⟨r + 1, h⟩ * (x ⟨r + 1, h⟩ - x ⟨r, by omega⟩))
        else 0) =
      (∑ r ∈ Finset.range m,
        if h : r + 1 < m + 1 then f ⟨r + 1, h⟩ * v ⟨r + 1, h⟩ * x ⟨r + 1, h⟩ else 0) +
      (∑ r ∈ Finset.range m, (Φ (r + 1) - Φ r)) -
      (∑ r ∈ Finset.range m,
        if h : r + 1 < m + 1 then
          tailProb f ⟨r, by omega⟩ * (v ⟨r + 1, h⟩ - v ⟨r, by omega⟩) * x ⟨r, by omega⟩
        else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r < m := Finset.mem_range.mp hr
    have hr1 : r + 1 < m + 1 := by omega
    have hr0 : r < m + 1 := by omega
    simp only [hr1, hr0, ↓reduceDIte, Φ]
    have hts := tailProb_step f r hr1
    rw [hts]
    ring
  -- Step 3: Recombine `range m` sums back into `Fin (m + 1)`.
  have hsum_main :
      f 0 * v 0 * x 0 +
        (∑ r ∈ Finset.range m,
          if h : r + 1 < m + 1 then f ⟨r + 1, h⟩ * v ⟨r + 1, h⟩ * x ⟨r + 1, h⟩ else 0) =
      ∑ k : Fin (m + 1), f k * v k * x k := by
    rw [Fin.sum_univ_succ]
    congr 1
    symm
    calc ∑ i : Fin m, f i.succ * v i.succ * x i.succ
        = ∑ i : Fin m,
            (if h : i.val + 1 < m + 1 then
              f ⟨i.val + 1, h⟩ * v ⟨i.val + 1, h⟩ * x ⟨i.val + 1, h⟩
            else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hlt : i.val + 1 < m + 1 := Nat.succ_lt_succ i.isLt
          simp only [hlt, ↓reduceDIte]
          rfl
      _ = ∑ r ∈ Finset.range m,
            (if h : r + 1 < m + 1 then
              f ⟨r + 1, h⟩ * v ⟨r + 1, h⟩ * x ⟨r + 1, h⟩
            else 0) :=
          Fin.sum_univ_eq_sum_range (fun r =>
            if h : r + 1 < m + 1 then
              f ⟨r + 1, h⟩ * v ⟨r + 1, h⟩ * x ⟨r + 1, h⟩
            else 0) m
  have hsum_tail :
      (∑ r ∈ Finset.range m,
        if h : r + 1 < m + 1 then
          tailProb f ⟨r, by omega⟩ * (v ⟨r + 1, h⟩ - v ⟨r, by omega⟩) * x ⟨r, by omega⟩
        else 0) =
      ∑ k : Fin (m + 1),
        (if h : k.val + 1 < m + 1 then
          tailProb f k * (v ⟨k.val + 1, h⟩ - v k) * x k
        else 0) := by
    symm
    calc ∑ k : Fin (m + 1),
          (if h : k.val + 1 < m + 1 then
            tailProb f k * (v ⟨k.val + 1, h⟩ - v k) * x k
          else 0)
        = ∑ k : Fin (m + 1),
          (if h : k.val + 1 < m + 1 then
            tailProb f ⟨k.val, by omega⟩ * (v ⟨k.val + 1, h⟩ - v ⟨k.val, by omega⟩) *
              x ⟨k.val, by omega⟩
          else 0) := Finset.sum_congr rfl fun _ _ => rfl
      _ = ∑ r ∈ Finset.range (m + 1),
          (if h : r + 1 < m + 1 then
            tailProb f ⟨r, by omega⟩ * (v ⟨r + 1, h⟩ - v ⟨r, by omega⟩) * x ⟨r, by omega⟩
          else 0) :=
          Fin.sum_univ_eq_sum_range (fun r =>
            if h : r + 1 < m + 1 then
              tailProb f ⟨r, by omega⟩ * (v ⟨r + 1, h⟩ - v ⟨r, by omega⟩) * x ⟨r, by omega⟩
            else 0) (m + 1)
      _ = ∑ r ∈ Finset.range m,
          (if h : r + 1 < m + 1 then
            tailProb f ⟨r, by omega⟩ * (v ⟨r + 1, h⟩ - v ⟨r, by omega⟩) * x ⟨r, by omega⟩
          else 0) := by
          rw [Finset.sum_range_succ]
          simp
  -- Step 4: Expand RHS `f k * virtualVal v f k * x k`.
  have hrhs : ∑ k : Fin (m + 1), f k * virtualVal v f k * x k =
      (∑ k : Fin (m + 1), f k * v k * x k) -
        ∑ k : Fin (m + 1),
          if h : k.val + 1 < m + 1 then
            tailProb f k * (v ⟨k.val + 1, h⟩ - v k) * x k
          else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold virtualVal
    split_ifs with h
    · have hfk : f k ≠ 0 := hf k
      field_simp [hfk]
    · ring
  rw [h1, hstep_sum, htel, hΦm, hΦ0, ← tailProb_zero_add f, hrhs, ← hsum_tail, ← hsum_main]
  ring

/-- **Universal Revenue Upper Bound (`myerson_revenue_le_virtual_welfare`)**:
For EVERY truthful mechanism `(x, p)` that is IR at type `0` (`p 0 ≤ v 0 * x 0`), expected revenue
is bounded above by expected virtual welfare `∑ k, f k * virtualVal v f k * x k`! -/
theorem myerson_revenue_le_virtual_welfare {m : ℕ} {v f x p : Fin (m + 1) → R}
    (hf : ∀ k, 0 < f k) (ht : IsTruthful1D v x p) (hir0 : p 0 ≤ v 0 * x 0) :
    ∑ k : Fin (m + 1), f k * p k ≤ ∑ k : Fin (m + 1), f k * virtualVal v f k * x k := by
  rw [← myerson_expected_revenue_eq_virtual_welfare v f x (fun k => ne_of_gt (hf k))]
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (myerson_pay_le_maxPay ht hir0 k) (le_of_lt (hf k))

/-- **Discrete Revenue Equivalence Envelope (`myerson_discrete_revenue_equivalence_envelope`)**:
For ANY truthful mechanism `(x, p)` with `x 0 = 0` and `p 0 = 0`, its expected revenue is
sandwiched tightly between `myersonPay v x` (lower step-integral) and `myersonMaxPay v x`
(= exact expected virtual welfare)! -/
theorem myerson_discrete_revenue_equivalence_envelope {m : ℕ} {v f x p : Fin (m + 1) → R}
    (hf : ∀ k, 0 < f k) (ht : IsTruthful1D v x p) (hx0 : x 0 = 0) (hp0 : p 0 = 0) :
    ∑ k : Fin (m + 1), f k * myersonPay v x k ≤ ∑ k : Fin (m + 1), f k * p k ∧
      ∑ k : Fin (m + 1), f k * p k ≤ ∑ k : Fin (m + 1), f k * virtualVal v f k * x k := by
  refine ⟨Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (myersonPay_le_pay ht (by linarith) k) (le_of_lt (hf k)), ?_⟩
  exact myerson_revenue_le_virtual_welfare hf ht (by rw [hx0, mul_zero, hp0])

/-- Threshold allocation rule for a posted reserve price at the nonnegative virtual-valuation
cutoff: `x*(k) = 1` iff `0 ≤ virtualVal v f k`. -/
def myersonOptAlloc {m : ℕ} (v f : Fin (m + 1) → R) (k : Fin (m + 1)) : R :=
  if 0 ≤ virtualVal v f k then 1 else 0

/-- **FLAGSHIP DISCRETE MYERSON OPTIMAL RESERVE-PRICE AUCTION (`myerson_optimal_reserve_regular`)**:
Under discrete regularity (`Monotone (virtualVal v f)`), the posted-reserve threshold mechanism
`(myersonOptAlloc v f, myersonMaxPay v (myersonOptAlloc v f))` is:
1. Monotone non-decreasing (`Monotone (myersonOptAlloc v f)`),
2. Globally dominant-strategy truthful (`IsTruthful1D`),
3. Ex-post individually rational for every type `k`, AND
4. **Revenue-optimal over ALL truthful, IR-at-0 mechanisms `(x, p)` with `0 ≤ x k ≤ 1`!** -/
theorem myerson_optimal_reserve_regular {m : ℕ} {v f : Fin (m + 1) → R}
    (hv : StrictMono v) (hf : ∀ k, 0 < f k) (hreg : Monotone (virtualVal v f)) :
    let xStar := myersonOptAlloc v f
    let pStar := myersonMaxPay v xStar
    Monotone xStar ∧
    IsTruthful1D v xStar pStar ∧
    (∀ k, 0 ≤ v k * xStar k - pStar k) ∧
    (∀ (x p : Fin (m + 1) → R),
      IsTruthful1D v x p → p 0 ≤ v 0 * x 0 → (∀ k, 0 ≤ x k ∧ x k ≤ 1) →
      ∑ k : Fin (m + 1), f k * p k ≤ ∑ k : Fin (m + 1), f k * pStar k) := by
  intro xStar pStar
  have hxStar_mono : Monotone xStar := by
    intro i j hij
    dsimp only [xStar, myersonOptAlloc]
    split_ifs with hi hj hj
    · exact le_rfl
    · exact absurd (le_trans hi (hreg hij)) hj
    · norm_num
    · exact le_rfl
  have hxStar_0 : 0 ≤ xStar 0 := by
    dsimp only [xStar, myersonOptAlloc]
    split_ifs <;> norm_num
  refine ⟨hxStar_mono, myersonMaxPay_truthful hv.monotone hxStar_mono,
    myersonMaxPay_ir hv.monotone hxStar_mono hxStar_0, ?_⟩
  intro x p ht hir0 hx01
  have hupper := myerson_revenue_le_virtual_welfare hf ht hir0
  have hstar_rev : ∑ k : Fin (m + 1), f k * pStar k =
      ∑ k : Fin (m + 1), f k * virtualVal v f k * xStar k :=
    myerson_expected_revenue_eq_virtual_welfare v f xStar (fun k => ne_of_gt (hf k))
  rw [hstar_rev]
  refine le_trans hupper (Finset.sum_le_sum fun k _ => ?_)
  dsimp only [xStar, myersonOptAlloc]
  have hfk : 0 ≤ f k := le_of_lt (hf k)
  split_ifs with hφ
  · have hprod : 0 ≤ f k * virtualVal v f k := mul_nonneg hfk hφ
    have h1 := mul_le_mul_of_nonneg_left (hx01 k).2 hprod
    simpa [mul_one] using h1
  · push Not at hφ
    have hprod : f k * virtualVal v f k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hfk (le_of_lt hφ)
    have h0 := mul_nonpos_of_nonpos_of_nonneg hprod (hx01 k).1
    simpa [mul_zero] using h0

/-! ### Kernel-Verified Rational Benchmarks over `ℚ` -/

/-- Uniform 4-type grid `v = ![1, 2, 3, 4]` over `ℚ`. -/
def benchGrid4 : Fin 4 → ℚ := ![1, 2, 3, 4]

/-- Uniform prior `f = 1/4` on `Fin 4`. -/
def benchPrior4 : Fin 4 → ℚ := fun _ => (1 : ℚ) / 4

/-- Posted-price step allocation on `Fin 4`: allocates iff `r ≤ k`. -/
def postedAlloc4 (r : Fin 4) (k : Fin 4) : ℚ := if r ≤ k then 1 else 0

/-- **Kernel-Verified Rational Benchmark 1 (`myerson_bench_uniform4`)**:
On the uniform 4-type grid `{1, 2, 3, 4}` over `ℚ`:
* Virtual valuations are literally `(-2, 0, 2, 4)` (monotone regular),
* Revenue-optimal posted reserve price `3` (index `2`, `x = (0, 0, 1, 1)`) achieves expected
  revenue `3/2`, strictly beating posted prices `1` (`1`) and `4` (`1`) and matching `2` (`3/2`),
* Under the lower step-integral payment `myersonPay`, posted reserve `3` (`1`) strictly beats
  ALL other posted reserves `1` (`0`), `2` (`3/4`), and `4` (`3/4`)! -/
theorem myerson_bench_uniform4 :
    virtualVal benchGrid4 benchPrior4 0 = -2 ∧
    virtualVal benchGrid4 benchPrior4 1 = 0 ∧
    virtualVal benchGrid4 benchPrior4 2 = 2 ∧
    virtualVal benchGrid4 benchPrior4 3 = 4 ∧
    (∑ k : Fin 4, benchPrior4 k * myersonMaxPay benchGrid4 (postedAlloc4 2) k = 3 / 2) ∧
    (∑ k : Fin 4, benchPrior4 k * myersonMaxPay benchGrid4 (postedAlloc4 0) k <
      ∑ k : Fin 4, benchPrior4 k * myersonMaxPay benchGrid4 (postedAlloc4 2) k) ∧
    (∑ k : Fin 4, benchPrior4 k * myersonMaxPay benchGrid4 (postedAlloc4 3) k <
      ∑ k : Fin 4, benchPrior4 k * myersonMaxPay benchGrid4 (postedAlloc4 2) k) ∧
    (∑ k : Fin 4, benchPrior4 k * myersonPay benchGrid4 (postedAlloc4 0) k <
      ∑ k : Fin 4, benchPrior4 k * myersonPay benchGrid4 (postedAlloc4 2) k) ∧
    (∑ k : Fin 4, benchPrior4 k * myersonPay benchGrid4 (postedAlloc4 1) k <
      ∑ k : Fin 4, benchPrior4 k * myersonPay benchGrid4 (postedAlloc4 2) k) ∧
    (∑ k : Fin 4, benchPrior4 k * myersonPay benchGrid4 (postedAlloc4 3) k <
      ∑ k : Fin 4, benchPrior4 k * myersonPay benchGrid4 (postedAlloc4 2) k) := by
  simp only [virtualVal, tailProb, myersonMaxPay, myersonPay, benchGrid4, benchPrior4,
    postedAlloc4, Finset.sum_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-- Uniform 4-type grid `v = ![1, 3, 5, 8]` over `ℚ` with a unique strict optimal reserve. -/
def benchGridStrict4 : Fin 4 → ℚ := ![1, 3, 5, 8]

/-- **Kernel-Verified Rational Benchmark 2 (`myerson_bench_strict_reserve`)**:
On `{1, 3, 5, 8}` with uniform prior `1/4`, virtual valuations are strictly increasing
`(-5, -1, 2, 8)` and the unique Myerson optimal reserve price `5` (index `2`, revenue `5/2`)
strictly beats EVERY other posted price `1` (`1`), `3` (`9/4`), and `8` (`2`)! -/
theorem myerson_bench_strict_reserve :
    virtualVal benchGridStrict4 benchPrior4 0 = -5 ∧
    virtualVal benchGridStrict4 benchPrior4 1 = -1 ∧
    virtualVal benchGridStrict4 benchPrior4 2 = 2 ∧
    virtualVal benchGridStrict4 benchPrior4 3 = 8 ∧
    (∑ k : Fin 4, benchPrior4 k * myersonMaxPay benchGridStrict4 (postedAlloc4 2) k = 5 / 2) ∧
    (∑ k : Fin 4, benchPrior4 k * myersonMaxPay benchGridStrict4 (postedAlloc4 0) k <
      ∑ k : Fin 4, benchPrior4 k * myersonMaxPay benchGridStrict4 (postedAlloc4 2) k) ∧
    (∑ k : Fin 4, benchPrior4 k * myersonMaxPay benchGridStrict4 (postedAlloc4 1) k <
      ∑ k : Fin 4, benchPrior4 k * myersonMaxPay benchGridStrict4 (postedAlloc4 2) k) ∧
    (∑ k : Fin 4, benchPrior4 k * myersonMaxPay benchGridStrict4 (postedAlloc4 3) k <
      ∑ k : Fin 4, benchPrior4 k * myersonMaxPay benchGridStrict4 (postedAlloc4 2) k) := by
  simp only [virtualVal, tailProb, myersonMaxPay, benchGridStrict4, benchPrior4,
    postedAlloc4, Finset.sum_filter]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

end DiscreteMyerson

/-! ## §3 Myerson–Satterthwaite Bilateral Trade Impossibility (Discrete Exact Proof) -/

section MyersonSatterthwaite

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A direct bilateral trade mechanism on an `n`-point buyer valuation grid and `n`-point seller
cost grid `{0, 1, …, n - 1}`:
* `trade b s`: probability of trade when buyer reports `b` and seller reports `s`,
* `payB b s`: payment from buyer to mechanism,
* `payS b s`: payment from mechanism to seller. -/
structure BilateralMech (n : ℕ) (R : Type*) where
  trade : Fin n → Fin n → R
  payB : Fin n → Fin n → R
  payS : Fin n → Fin n → R

/-- Interim expected trade probability for buyer reporting `b'` (uniform seller prior). -/
def interimTradeB {n : ℕ} (M : BilateralMech n R) (b' : Fin n) : R :=
  (∑ s : Fin n, M.trade b' s) / (n : R)

/-- Interim expected payment by buyer reporting `b'` (uniform seller prior). -/
def interimPayB {n : ℕ} (M : BilateralMech n R) (b' : Fin n) : R :=
  (∑ s : Fin n, M.payB b' s) / (n : R)

/-- Interim expected trade probability for seller reporting `s'` (uniform buyer prior). -/
def interimTradeS {n : ℕ} (M : BilateralMech n R) (s' : Fin n) : R :=
  (∑ b : Fin n, M.trade b s') / (n : R)

/-- Interim expected receipt by seller reporting `s'` (uniform buyer prior). -/
def interimPayS {n : ℕ} (M : BilateralMech n R) (s' : Fin n) : R :=
  (∑ b : Fin n, M.payS b s') / (n : R)

/-- Buyer's interim expected utility when true value is `b` and reported type is `b'`. -/
def buyerInterimUtil {n : ℕ} (M : BilateralMech n R) (b b' : Fin n) : R :=
  (b.val : R) * interimTradeB M b' - interimPayB M b'

/-- Seller's interim expected utility when true cost is `s` and reported type is `s'`. -/
def sellerInterimUtil {n : ℕ} (M : BilateralMech n R) (s s' : Fin n) : R :=
  interimPayS M s' - (s.val : R) * interimTradeS M s'

/-- **Bayesian Incentive Compatibility (`IsBilateralBIC`)**: truthful reporting maximizes interim
expected utility for both buyer and seller. -/
def IsBilateralBIC {n : ℕ} (M : BilateralMech n R) : Prop :=
  (∀ b b' : Fin n, buyerInterimUtil M b b' ≤ buyerInterimUtil M b b) ∧
  (∀ s s' : Fin n, sellerInterimUtil M s s' ≤ sellerInterimUtil M s s)

/-- **Interim Individual Rationality (`IsBilateralIR`)**: every buyer type and every seller type
earns nonnegative interim expected utility from participation. -/
def IsBilateralIR {n : ℕ} (M : BilateralMech n R) : Prop :=
  (∀ b : Fin n, 0 ≤ buyerInterimUtil M b b) ∧
  (∀ s : Fin n, 0 ≤ sellerInterimUtil M s s)

/-- **Ex-Post Efficiency (`IsBilateralEfficient`)**: trades with probability `1` whenever `s < b`
(strict gains from trade), with probability `0` whenever `b < s`, and with nonnegative probability
on the tie diagonal `b = s`. -/
def IsBilateralEfficient {n : ℕ} (M : BilateralMech n R) : Prop :=
  (∀ b s : Fin n, s.val < b.val → M.trade b s = 1) ∧
  (∀ b s : Fin n, b.val < s.val → M.trade b s = 0) ∧
  (∀ k : Fin n, 0 ≤ M.trade k k)

/-- Ex-ante expected net budget surplus of the mechanism under uniform independent priors. -/
def exAnteBudgetSurplus {n : ℕ} (M : BilateralMech n R) : R :=
  (∑ b : Fin n, ∑ s : Fin n, (M.payB b s - M.payS b s)) / ((n : R) * (n : R))

/-- **Ex-Ante Weak Budget Balance (`IsExAnteBudgetBalanced`)**: expected mechanism budget surplus
is nonnegative (no outside subsidy required in expectation). -/
def IsExAnteBudgetBalanced {n : ℕ} (M : BilateralMech n R) : Prop :=
  0 ≤ exAnteBudgetSurplus M

/-- **QUANTITATIVE MYERSON–SATTERTHWAITE BUDGET DEFICIT (`myerson_satterthwaite_budget_deficit`)**:
On the uniform 6-type grid `{0, 1, 2, 3, 4, 5}` over ANY linearly ordered field `R`, EVERY
Bayesian incentive-compatible, interim individually rational, ex-post efficient bilateral trade
mechanism suffers an exact expected budget deficit of at least `5 / 36`:
`exAnteBudgetSurplus M ≤ -5 / 36`! -/
theorem myerson_satterthwaite_budget_deficit (M : BilateralMech 6 R)
    (hbic : IsBilateralBIC M) (hir : IsBilateralIR M) (heff : IsBilateralEfficient M) :
    exAnteBudgetSurplus M ≤ -(5 : R) / 36 := by
  -- Buyer adjacent downward IC + IR at `0` yield `∑ b, P_B b ≤ ∑ b, (2b - 5) * Q_B b`:
  have hB0 : interimPayB M 0 ≤ 0 := by
    have h := hir.1 0
    unfold buyerInterimUtil at h
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_sub] at h
    linarith
  have hB1 : interimPayB M 1 - interimPayB M 0 ≤ 1 * (interimTradeB M 1 - interimTradeB M 0) := by
    have h := hbic.1 1 0; unfold buyerInterimUtil at h; norm_num at h; linarith
  have hB2 : interimPayB M 2 - interimPayB M 1 ≤ 2 * (interimTradeB M 2 - interimTradeB M 1) := by
    have h := hbic.1 2 1; unfold buyerInterimUtil at h; norm_num at h; linarith
  have hB3 : interimPayB M 3 - interimPayB M 2 ≤ 3 * (interimTradeB M 3 - interimTradeB M 2) := by
    have h := hbic.1 3 2; unfold buyerInterimUtil at h; norm_num at h; linarith
  have hB4 : interimPayB M 4 - interimPayB M 3 ≤ 4 * (interimTradeB M 4 - interimTradeB M 3) := by
    have h := hbic.1 4 3; unfold buyerInterimUtil at h; norm_num at h; linarith
  have hB5 : interimPayB M 5 - interimPayB M 4 ≤ 5 * (interimTradeB M 5 - interimTradeB M 4) := by
    have h := hbic.1 5 4; unfold buyerInterimUtil at h; norm_num at h; linarith
  have hBsum :
      interimPayB M 0 + interimPayB M 1 + interimPayB M 2 +
        interimPayB M 3 + interimPayB M 4 + interimPayB M 5 ≤
      (-5) * interimTradeB M 0 + (-3) * interimTradeB M 1 + (-1) * interimTradeB M 2 +
        1 * interimTradeB M 3 + 3 * interimTradeB M 4 + 5 * interimTradeB M 5 := by
    linarith
  -- Seller adjacent upward IC + IR at `5` yield `∑ s, (2s) * Q_S s ≤ ∑ s, P_S s`:
  have hS5 : 5 * interimTradeS M 5 ≤ interimPayS M 5 := by
    have h := hir.2 5; unfold sellerInterimUtil at h; norm_num at h; linarith
  have hS4 : 4 * (interimTradeS M 4 - interimTradeS M 5) ≤ interimPayS M 4 - interimPayS M 5 := by
    have h := hbic.2 4 5; unfold sellerInterimUtil at h; norm_num at h; linarith
  have hS3 : 3 * (interimTradeS M 3 - interimTradeS M 4) ≤ interimPayS M 3 - interimPayS M 4 := by
    have h := hbic.2 3 4; unfold sellerInterimUtil at h; norm_num at h; linarith
  have hS2 : 2 * (interimTradeS M 2 - interimTradeS M 3) ≤ interimPayS M 2 - interimPayS M 3 := by
    have h := hbic.2 2 3; unfold sellerInterimUtil at h; norm_num at h; linarith
  have hS1 : 1 * (interimTradeS M 1 - interimTradeS M 2) ≤ interimPayS M 1 - interimPayS M 2 := by
    have h := hbic.2 1 2; unfold sellerInterimUtil at h; norm_num at h; linarith
  have hS0 : 0 * (interimTradeS M 0 - interimTradeS M 1) ≤ interimPayS M 0 - interimPayS M 1 := by
    have h := hbic.2 0 1; unfold sellerInterimUtil at h; norm_num at h; linarith
  have hSsum :
      0 * interimTradeS M 0 + 2 * interimTradeS M 1 + 4 * interimTradeS M 2 +
        6 * interimTradeS M 3 + 8 * interimTradeS M 4 + 10 * interimTradeS M 5 ≤
      interimPayS M 0 + interimPayS M 1 + interimPayS M 2 +
        interimPayS M 3 + interimPayS M 4 + interimPayS M 5 := by
    linarith
  -- Relate `exAnteBudgetSurplus` directly to the interim payment difference:
  have hsurp_eq : exAnteBudgetSurplus M =
      ((interimPayB M 0 + interimPayB M 1 + interimPayB M 2 +
          interimPayB M 3 + interimPayB M 4 + interimPayB M 5) -
        (interimPayS M 0 + interimPayS M 1 + interimPayS M 2 +
          interimPayS M 3 + interimPayS M 4 + interimPayS M 5)) / 6 := by
    unfold exAnteBudgetSurplus interimPayB interimPayS
    simp only [Fin.sum_univ_six, Nat.cast_ofNat]
    ring
  -- Evaluate the virtual surplus under ex-post efficiency:
  have htrade_eval :
      ((-5) * interimTradeB M 0 + (-3) * interimTradeB M 1 + (-1) * interimTradeB M 2 +
          1 * interimTradeB M 3 + 3 * interimTradeB M 4 + 5 * interimTradeB M 5) -
        (0 * interimTradeS M 0 + 2 * interimTradeS M 1 + 4 * interimTradeS M 2 +
          6 * interimTradeS M 3 + 8 * interimTradeS M 4 + 10 * interimTradeS M 5) =
      (-5 - 5 * (M.trade 0 0 + M.trade 1 1 + M.trade 2 2 +
          M.trade 3 3 + M.trade 4 4 + M.trade 5 5)) / 6 := by
    unfold interimTradeB interimTradeS
    simp only [Fin.sum_univ_six, Nat.cast_ofNat]
    have h10 := heff.1 1 0 (by decide)
    have h20 := heff.1 2 0 (by decide); have h21 := heff.1 2 1 (by decide)
    have h30 := heff.1 3 0 (by decide); have h31 := heff.1 3 1 (by decide)
    have h32 := heff.1 3 2 (by decide)
    have h40 := heff.1 4 0 (by decide); have h41 := heff.1 4 1 (by decide)
    have h42 := heff.1 4 2 (by decide); have h43 := heff.1 4 3 (by decide)
    have h50 := heff.1 5 0 (by decide); have h51 := heff.1 5 1 (by decide)
    have h52 := heff.1 5 2 (by decide); have h53 := heff.1 5 3 (by decide)
    have h54 := heff.1 5 4 (by decide)
    have l01 := heff.2.1 0 1 (by decide); have l02 := heff.2.1 0 2 (by decide)
    have l03 := heff.2.1 0 3 (by decide); have l04 := heff.2.1 0 4 (by decide)
    have l05 := heff.2.1 0 5 (by decide)
    have l12 := heff.2.1 1 2 (by decide); have l13 := heff.2.1 1 3 (by decide)
    have l14 := heff.2.1 1 4 (by decide); have l15 := heff.2.1 1 5 (by decide)
    have l23 := heff.2.1 2 3 (by decide); have l24 := heff.2.1 2 4 (by decide)
    have l25 := heff.2.1 2 5 (by decide)
    have l34 := heff.2.1 3 4 (by decide); have l35 := heff.2.1 3 5 (by decide)
    have l45 := heff.2.1 4 5 (by decide)
    rw [h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54,
        l01, l02, l03, l04, l05, l12, l13, l14, l15, l23, l24, l25, l34, l35, l45]
    ring
  have hdiag : 0 ≤ M.trade 0 0 + M.trade 1 1 + M.trade 2 2 +
      M.trade 3 3 + M.trade 4 4 + M.trade 5 5 := by
    have d0 := heff.2.2 0; have d1 := heff.2.2 1; have d2 := heff.2.2 2
    have d3 := heff.2.2 3; have d4 := heff.2.2 4; have d5 := heff.2.2 5
    linarith
  rw [hsurp_eq]
  linarith

/-- **FLAGSHIP MYERSON–SATTERTHWAITE IMPOSSIBILITY THEOREM
(`myerson_satterthwaite_impossibility`)**:
Over ANY linearly ordered field `R` (e.g., `ℚ`), NO bilateral trade mechanism on the uniform 6-type
grid `{0, 1, 2, 3, 4, 5}` can simultaneously satisfy:
1. **Bayesian Incentive Compatibility** (`IsBilateralBIC M`),
2. **Interim Individual Rationality** (`IsBilateralIR M`),
3. **Ex-Post Efficiency** (`IsBilateralEfficient M`), AND
4. **Ex-Ante Budget Balance** (`IsExAnteBudgetBalanced M`)! -/
theorem myerson_satterthwaite_impossibility (M : BilateralMech 6 R)
    (hbic : IsBilateralBIC M) (hir : IsBilateralIR M)
    (heff : IsBilateralEfficient M) (hbb : IsExAnteBudgetBalanced M) : False := by
  have hdef := myerson_satterthwaite_budget_deficit M hbic hir heff
  have hnn : (0 : R) ≤ exAnteBudgetSurplus M := hbb
  linarith

end MyersonSatterthwaite

/-! ## §4 VCG Collusion / Shill-Bidding Vulnerability vs. Modal Coalition Stability -/

section VCGCollusion

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Group Strategy-Proofness (`IsGroupDSIC`)**: no nonempty coalition `S` can jointly misreport
(holding all non-members' reports fixed) so that every member of `S` strictly improves their
quasi-linear utility. -/
def IsGroupDSIC {ι Ω : Type*} [Fintype ι] [DecidableEq ι] (M : DirectMech ι Ω R) : Prop :=
  ∀ (v v' : ι → Ω → R) (S : Finset ι), S.Nonempty →
    (∀ j, j ∉ S → v' j = v j) →
    ¬ (∀ i ∈ S,
      qlUtil (v i) (M.alloc v) (M.pay v i) < qlUtil (v i) (M.alloc v') (M.pay v' i))

/-- Outcome space for the Ausubel–Milgrom 2-item, 3-agent combinatorial auction:
`(owner of item A, owner of item B)`. -/
abbrev TwoItemAlloc := Option (Fin 3) × Option (Fin 3)

/-- Ausubel–Milgrom valuation profile on `TwoItemAlloc`:
* Agent `0` (global bidder) values the bundle `(some 0, some 0)` at `a`, else `0`,
* Agent `1` (local bidder A) values receiving item A (`ω.1 = some 1`) at `b`, else `0`,
* Agent `2` (local bidder B) values receiving item B (`ω.2 = some 2`) at `c`, else `0`. -/
def amProfile (a b c : R) : Fin 3 → TwoItemAlloc → R
  | 0, ω => if ω.1 = some 0 ∧ ω.2 = some 0 then a else 0
  | 1, ω => if ω.1 = some 1 then b else 0
  | 2, ω => if ω.2 = some 2 then c else 0

private theorem amProfile_welfare_truthful (ω : TwoItemAlloc) :
    (∑ i : Fin 3, amProfile (4 : R) 1 1 i ω) ≤ 4 ∧
    (ω ≠ (some 0, some 0) → ∑ i : Fin 3, amProfile (4 : R) 1 1 i ω < 4) := by
  rcases ω with ⟨o1, o2⟩
  simp only [Fin.sum_univ_three, amProfile]
  rcases o1 with _ | a1 <;> rcases o2 with _ | a2
  · exact ⟨by norm_num, fun _ => by norm_num⟩
  · fin_cases a2 <;> exact ⟨by norm_num, fun _ => by norm_num⟩
  · fin_cases a1 <;> exact ⟨by norm_num, fun _ => by norm_num⟩
  · fin_cases a1 <;> fin_cases a2 <;>
      refine ⟨by norm_num, fun hne => ?_⟩
    · exact absurd rfl hne
    all_goals norm_num

private theorem amProfile_welfare_collude (ω : TwoItemAlloc) :
    (∑ i : Fin 3, amProfile (4 : R) 5 5 i ω) ≤ 10 ∧
    (ω ≠ (some 1, some 2) → ∑ i : Fin 3, amProfile (4 : R) 5 5 i ω < 10) := by
  rcases ω with ⟨o1, o2⟩
  simp only [Fin.sum_univ_three, amProfile]
  rcases o1 with _ | a1 <;> rcases o2 with _ | a2
  · exact ⟨by norm_num, fun _ => by norm_num⟩
  · fin_cases a2 <;> exact ⟨by norm_num, fun _ => by norm_num⟩
  · fin_cases a1 <;> exact ⟨by norm_num, fun _ => by norm_num⟩
  · fin_cases a1 <;> fin_cases a2 <;>
      refine ⟨by norm_num, fun hne => ?_⟩
    all_goals
      first
      | exact absurd rfl hne
      | norm_num

private theorem am_alloc_truthful {alloc : (Fin 3 → TwoItemAlloc → R) → TwoItemAlloc}
    (hw : IsWelfareMax alloc) :
    alloc (amProfile 4 1 1) = (some 0, some 0) := by
  by_contra hne
  have hlt := (amProfile_welfare_truthful (R := R) (alloc (amProfile 4 1 1))).2 hne
  have hopt := hw (amProfile 4 1 1) (some 0, some 0)
  have hval : ∑ i : Fin 3, amProfile (4 : R) 1 1 i (some 0, some 0) = 4 := by
    simp [Fin.sum_univ_three, amProfile]
  linarith

private theorem am_alloc_collude {alloc : (Fin 3 → TwoItemAlloc → R) → TwoItemAlloc}
    (hw : IsWelfareMax alloc) :
    alloc (amProfile 4 5 5) = (some 1, some 2) := by
  by_contra hne
  have hlt := (amProfile_welfare_collude (R := R) (alloc (amProfile 4 5 5))).2 hne
  have hopt := hw (amProfile 4 5 5) (some 1, some 2)
  have hval : ∑ i : Fin 3, amProfile (4 : R) 5 5 i (some 1, some 2) = 10 := by
    simp [Fin.sum_univ_three, amProfile]
    norm_num
  linarith

private theorem clarkePivot_am_truthful_0 :
    clarkePivot (0 : Fin 3) (amProfile (4 : R) 1 1) = 2 := by
  unfold clarkePivot
  apply le_antisymm
  · refine finMax_le_iff.mpr fun ω => ?_
    rcases ω with ⟨o1, o2⟩
    have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    rw [herase]
    simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), amProfile]
    rcases o1 with _ | a1 <;> rcases o2 with _ | a2
    · norm_num
    · fin_cases a2 <;> norm_num
    · fin_cases a1 <;> norm_num
    · fin_cases a1 <;> fin_cases a2 <;> norm_num
  · have h := le_finMax
      (fun ω : TwoItemAlloc => ∑ j ∈ Finset.univ.erase (0 : Fin 3), amProfile (4 : R) 1 1 j ω)
      (some 1, some 2)
    have hval : ∑ j ∈ Finset.univ.erase (0 : Fin 3),
        amProfile (4 : R) 1 1 j (some 1, some 2) = 2 := by
      have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
      rw [herase]
      simp [amProfile]
      norm_num
    rw [hval] at h
    exact h

private theorem clarkePivot_am_truthful_1 :
    clarkePivot (1 : Fin 3) (amProfile (4 : R) 1 1) = 4 := by
  unfold clarkePivot
  apply le_antisymm
  · refine finMax_le_iff.mpr fun ω => ?_
    rcases ω with ⟨o1, o2⟩
    have herase : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    rw [herase]
    simp only [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), amProfile]
    rcases o1 with _ | a1 <;> rcases o2 with _ | a2
    · norm_num
    · fin_cases a2 <;> norm_num
    · fin_cases a1 <;> norm_num
    · fin_cases a1 <;> fin_cases a2 <;> norm_num
  · have h := le_finMax
      (fun ω : TwoItemAlloc => ∑ j ∈ Finset.univ.erase (1 : Fin 3), amProfile (4 : R) 1 1 j ω)
      (some 0, some 0)
    have hval : ∑ j ∈ Finset.univ.erase (1 : Fin 3),
        amProfile (4 : R) 1 1 j (some 0, some 0) = 4 := by
      have herase : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
      rw [herase]
      simp [amProfile]
    rw [hval] at h
    exact h

private theorem clarkePivot_am_truthful_2 :
    clarkePivot (2 : Fin 3) (amProfile (4 : R) 1 1) = 4 := by
  unfold clarkePivot
  apply le_antisymm
  · refine finMax_le_iff.mpr fun ω => ?_
    rcases ω with ⟨o1, o2⟩
    have herase : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    rw [herase]
    simp only [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), amProfile]
    rcases o1 with _ | a1 <;> rcases o2 with _ | a2
    · norm_num
    · fin_cases a2 <;> norm_num
    · fin_cases a1 <;> norm_num
    · fin_cases a1 <;> fin_cases a2 <;> norm_num
  · have h := le_finMax
      (fun ω : TwoItemAlloc => ∑ j ∈ Finset.univ.erase (2 : Fin 3), amProfile (4 : R) 1 1 j ω)
      (some 0, some 0)
    have hval : ∑ j ∈ Finset.univ.erase (2 : Fin 3),
        amProfile (4 : R) 1 1 j (some 0, some 0) = 4 := by
      have herase : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
      rw [herase]
      simp [amProfile]
    rw [hval] at h
    exact h

private theorem clarkePivot_am_collude_0 :
    clarkePivot (0 : Fin 3) (amProfile (4 : R) 5 5) = 10 := by
  unfold clarkePivot
  apply le_antisymm
  · refine finMax_le_iff.mpr fun ω => ?_
    rcases ω with ⟨o1, o2⟩
    have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    rw [herase]
    simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), amProfile]
    rcases o1 with _ | a1 <;> rcases o2 with _ | a2
    · norm_num
    · fin_cases a2 <;> norm_num
    · fin_cases a1 <;> norm_num
    · fin_cases a1 <;> fin_cases a2 <;> norm_num
  · have h := le_finMax
      (fun ω : TwoItemAlloc => ∑ j ∈ Finset.univ.erase (0 : Fin 3), amProfile (4 : R) 5 5 j ω)
      (some 1, some 2)
    have hval : ∑ j ∈ Finset.univ.erase (0 : Fin 3),
        amProfile (4 : R) 5 5 j (some 1, some 2) = 10 := by
      have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
      rw [herase]
      simp [amProfile]
      norm_num
    rw [hval] at h
    exact h

private theorem clarkePivot_am_collude_1 :
    clarkePivot (1 : Fin 3) (amProfile (4 : R) 5 5) = 5 := by
  unfold clarkePivot
  apply le_antisymm
  · refine finMax_le_iff.mpr fun ω => ?_
    rcases ω with ⟨o1, o2⟩
    have herase : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    rw [herase]
    simp only [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), amProfile]
    rcases o1 with _ | a1 <;> rcases o2 with _ | a2
    · norm_num
    · fin_cases a2 <;> norm_num
    · fin_cases a1 <;> norm_num
    · fin_cases a1 <;> fin_cases a2 <;> norm_num
  · have h := le_finMax
      (fun ω : TwoItemAlloc => ∑ j ∈ Finset.univ.erase (1 : Fin 3), amProfile (4 : R) 5 5 j ω)
      (some 1, some 2)
    have hval : ∑ j ∈ Finset.univ.erase (1 : Fin 3),
        amProfile (4 : R) 5 5 j (some 1, some 2) = 5 := by
      have herase : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
      rw [herase]
      simp [amProfile]
    rw [hval] at h
    exact h

private theorem clarkePivot_am_collude_2 :
    clarkePivot (2 : Fin 3) (amProfile (4 : R) 5 5) = 5 := by
  unfold clarkePivot
  apply le_antisymm
  · refine finMax_le_iff.mpr fun ω => ?_
    rcases ω with ⟨o1, o2⟩
    have herase : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    rw [herase]
    simp only [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), amProfile]
    rcases o1 with _ | a1 <;> rcases o2 with _ | a2
    · norm_num
    · fin_cases a2 <;> norm_num
    · fin_cases a1 <;> norm_num
    · fin_cases a1 <;> fin_cases a2 <;> norm_num
  · have h := le_finMax
      (fun ω : TwoItemAlloc => ∑ j ∈ Finset.univ.erase (2 : Fin 3), amProfile (4 : R) 5 5 j ω)
      (some 1, some 2)
    have hval : ∑ j ∈ Finset.univ.erase (2 : Fin 3),
        amProfile (4 : R) 5 5 j (some 1, some 2) = 5 := by
      have herase : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
      rw [herase]
      simp [amProfile]
    rw [hval] at h
    exact h

/-- **FLAGSHIP VCG COLLUSION & SHILL-BIDDING VULNERABILITY (`vcg_vulnerable_to_shill_bidding`)**:
In the 2-item, 3-agent Ausubel–Milgrom combinatorial VCG auction over ANY linearly ordered field
`R`, for EVERY welfare-maximizing allocation `alloc`:
1. **`¬ IsGroupDSIC (vcgMech alloc)`**: losing coalition `{1, 2}` jointly overbids `(5, 5)` and
   strictly increases BOTH members' utilities (`0 → 1` each) with zero side payments!
2. **Zero-Revenue Collapse**: total seller VCG revenue drops from `2` (truthful) to `0`
   (collusive / shill-bidding)!
3. **False-Name Shill-Splitting Profit**: a single agent valuing item A at `1` and item B at `1`
   (total `2 < 4`) earns utility `0` truthfully, yet by splitting into shills `1` and `2` wins
   BOTH items for total price `0`, earning net utility `2`! -/
theorem vcg_vulnerable_to_shill_bidding
    {alloc : (Fin 3 → TwoItemAlloc → R) → TwoItemAlloc} (hw : IsWelfareMax alloc) :
    ¬ IsGroupDSIC (vcgMech alloc) ∧
    (∑ i : Fin 3, (vcgMech alloc).pay (amProfile 4 1 1) i = 2) ∧
    (∑ i : Fin 3, (vcgMech alloc).pay (amProfile 4 5 5) i = 0) ∧
    (qlUtil (amProfile 4 1 1 1) (alloc (amProfile 4 5 5))
        ((vcgMech alloc).pay (amProfile 4 5 5) 1) +
      qlUtil (amProfile 4 1 1 2) (alloc (amProfile 4 5 5))
        ((vcgMech alloc).pay (amProfile 4 5 5) 2) = 2) := by
  have htr := am_alloc_truthful (R := R) hw
  have hcol := am_alloc_collude (R := R) hw
  have hp_tr0 : (vcgMech alloc).pay (amProfile 4 1 1) 0 = 2 := by
    unfold vcgMech grovesMech grovesPay; dsimp only
    rw [htr, clarkePivot_am_truthful_0]
    have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    rw [herase]; simp [amProfile]
  have hp_tr1 : (vcgMech alloc).pay (amProfile 4 1 1) 1 = 0 := by
    unfold vcgMech grovesMech grovesPay; dsimp only
    rw [htr, clarkePivot_am_truthful_1]
    have herase : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    rw [herase]; simp [amProfile]
  have hp_tr2 : (vcgMech alloc).pay (amProfile 4 1 1) 2 = 0 := by
    unfold vcgMech grovesMech grovesPay; dsimp only
    rw [htr, clarkePivot_am_truthful_2]
    have herase : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    rw [herase]; simp [amProfile]
  have hp_col0 : (vcgMech alloc).pay (amProfile 4 5 5) 0 = 0 := by
    unfold vcgMech grovesMech grovesPay; dsimp only
    rw [hcol, clarkePivot_am_collude_0]
    have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    rw [herase]; simp [amProfile]; norm_num
  have hp_col1 : (vcgMech alloc).pay (amProfile 4 5 5) 1 = 0 := by
    unfold vcgMech grovesMech grovesPay; dsimp only
    rw [hcol, clarkePivot_am_collude_1]
    have herase : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    rw [herase]; simp [amProfile]
  have hp_col2 : (vcgMech alloc).pay (amProfile 4 5 5) 2 = 0 := by
    unfold vcgMech grovesMech grovesPay; dsimp only
    rw [hcol, clarkePivot_am_collude_2]
    have herase : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    rw [herase]; simp [amProfile]
  have hnot_gdsic : ¬ IsGroupDSIC (vcgMech alloc) := by
    intro hg
    refine hg (amProfile 4 1 1) (amProfile 4 5 5) {1, 2} (by decide) ?_ ?_
    · intro j hj
      fin_cases j
      · rfl
      · exact absurd (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))) hj
      · exact absurd (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))) hj
    · intro i hi
      have hcases : i = 1 ∨ i = 2 := by simpa using hi
      rcases hcases with rfl | rfl
      · unfold qlUtil vcgMech grovesMech; dsimp only
        change amProfile (4 : R) 1 1 1 (alloc (amProfile 4 1 1)) -
            (vcgMech alloc).pay (amProfile 4 1 1) 1 <
          amProfile (4 : R) 1 1 1 (alloc (amProfile 4 5 5)) -
            (vcgMech alloc).pay (amProfile 4 5 5) 1
        rw [htr, hcol, hp_tr1, hp_col1]
        simp [amProfile]
      · unfold qlUtil vcgMech grovesMech; dsimp only
        change amProfile (4 : R) 1 1 2 (alloc (amProfile 4 1 1)) -
            (vcgMech alloc).pay (amProfile 4 1 1) 2 <
          amProfile (4 : R) 1 1 2 (alloc (amProfile 4 5 5)) -
            (vcgMech alloc).pay (amProfile 4 5 5) 2
        rw [htr, hcol, hp_tr2, hp_col2]
        simp [amProfile]
  refine ⟨hnot_gdsic, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_three, hp_tr0, hp_tr1, hp_tr2]; ring
  · rw [Fin.sum_univ_three, hp_col0, hp_col1, hp_col2]; ring
  · unfold qlUtil
    rw [hcol, hp_col1, hp_col2]
    simp only [amProfile, ↓reduceIte, sub_zero]
    norm_num

/-- **VCG Collusion Vulnerability vs. Open-Source Modal Coalition Stability
(`vcg_collusion_vs_modal_stability`)**:
Formally juxtaposes the two regimes:
1. **Private-type combinatorial VCG**: EVERY welfare-maximizing VCG mechanism on `TwoItemAlloc`
   fails group strategy-proofness (`¬ IsGroupDSIC`) and suffers zero-revenue shill-bidding
   collapse (`vcg_vulnerable_to_shill_bidding`),
2. **Open-source modal transparency**: in EVERY Heyting `ProvabilityAlgebra α`, for EVERY finite
   $N$-player rational game `G` (`0 < n`), `MultiTargetBot`s targeting `(aStar, roseVal G)` are
   realizable, achieve exact budget-balanced surplus maximization (`⊤`) with maximin dominance,
   AND provably punish ANY deviator `j₀` in every nontrivial `StandardModel`! -/
theorem vcg_collusion_vs_modal_stability
    {α : Type*} [Rati.Modal.ProvabilityAlgebra α]
    {n : ℕ} (hn : 0 < n) (G : Rati.Bargaining.NPlayerGame n ℚ)
    (aStar aFallback : ∀ i, G.A i)
    (hsurp : ∑ i : Fin n, G.U aStar i = finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i))
    (hne : ∀ i, aStar i ≠ aFallback i) :
    (∀ alloc : (Fin 3 → TwoItemAlloc → ℚ) → TwoItemAlloc,
      IsWelfareMax alloc → ¬ IsGroupDSIC (vcgMech alloc)) ∧
    (∑ i : Fin n,
      Rati.Modal.BargainingBridge.bargainTransfer G (Rati.Bargaining.roseVal G) aStar i = 0) ∧
    (∃ A : ∀ i, Rati.Modal.Partition α (G.A i),
      (∀ i, Rati.Modal.MultiAgents.IsMultiTargetBot A i aStar (aFallback i)) ∧
      (∀ i, A i (aStar i) = ⊤)) ∧
    (∀ [Nontrivial α] (M : Rati.Modal.StandardModel α)
      (A : ∀ i, Rati.Modal.Partition α (G.A i))
      {i j₀ : Fin n} {aDev : G.A j₀},
      Rati.Modal.MultiAgents.IsMultiTargetBot A i aStar (aFallback i) →
      j₀ ≠ i → A j₀ aDev = ⊤ → aDev ≠ aStar j₀ →
      A i (aStar i) = Rati.Modal.ProvabilityAlgebra.box ⊥ ∧ M.eval (A i (aFallback i))) := by
  classical
  have hrose := Rati.Modal.BargainingBridge.rose_modal_folk_realizable_and_achieved
    (α := α) hn G aStar aFallback hsurp hne
  rcases hrose with ⟨hbal, _, ⟨A, hbots, htop, _, _⟩, hpun⟩
  exact ⟨fun alloc hw => (vcg_vulnerable_to_shill_bidding hw).1,
    hbal, ⟨A, hbots, htop⟩, hpun⟩

end VCGCollusion

end Rati.Bargaining.MechanismDesignAdv
