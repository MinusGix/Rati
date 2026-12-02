# Modal Agents, Logical Induction, & Bridge Directions

This document records concrete next-step formalization targets for `Rati/Modal/`, `Rati/LogicalInduction/`, and the bridge between them—complementing the high-level roadmap in [VISION.md](./VISION.md) (kept in a separate file to avoid merge friction with active `Rati/Bargaining/` work).

---

## 1. `Rati/Modal/` Directions

### 1.1 Multi-Variable & Arbitrary-Nesting Sambin–De Jongh Fixed-Point Theory *(Completed!)*
- **Implemented in `Rati/Modal/MultiFixedPoint.lean`, `Rati/Modal/MultiAgents.lean`, & `Rati/Modal/ComputableFixedPoint.lean`:**
  1. **Algebraic Engine (`MultiFixedPoint.lean`, over any Heyting `ProvabilityAlgebra`, i.e., both iGL and GL):**
     - Strong necessity `⊡a := a ⊓ □a`, tuple equivalence `tupEq`, and `BoxdotLip` / `BoxdotLipFun` / `BoxdotLipSys` / `ModalizedFun` / `ModalizedSys`.
     - **Uniform & Simultaneous Multi-Variable Bernardi Uniqueness** (`modalizedSys_uniform_unique`, `modalizedSys_unique_fix`) over any `Fintype ι`.
     - **Deep 1-Variable Explicit Fixed Point (`box_comp_fix_boxdotLip`)**: `□(h (□(h ⊤))) = □(h ⊤)` for arbitrary `BoxdotLip h` (arbitrary `□`-nesting depth).
     - **Multi-Variable Boxed-System Solver (`boxedSysFixFin`, `boxedSysFix`)**, **Parametric Regularity** (`paramFix_boxdotLip`, `paramBoxedFix_modalized`), **Bekić's Lemma** (`bekic_boxedSys`), and **Factorized Systems** (`factorizedSysFix`).
  2. **Syntactic & Computable `Fin`-Indexed Sambin–De Jongh–Smoryński Theorem (`MultiFixedPoint.lean` & `ComputableFixedPoint.lean`):**
     - `ModalExpr α V` AST + `GuardedRight` (all target variables under `□`, free parameters unguarded).
     - Computable `boxCount`, `boxIdxEquiv`, `finAddEquiv`, `finSigmaEquiv`, `finBoxEquiv`, `unitBoxEquiv`, generic driver `sambinDeJonghCore`, box-order independence (`eval_sambinDeJonghWithEquiv_indep`), computable `sambinDeJonghFin` & `sambinDeJonghSingle`, and general `Fintype` `sambinDeJonghMulti`.
     - **Verified Heyting-Sound Symbolic Simplifier (`ComputableFixedPoint.lean`)**: `ModalExpr.simplify` (`eval_simplify`), universal collapse `box_compl_box : □(□a)ᶜ = □⊥`, step-simplified compiler `sambinDeJonghFinOpt` / `sambinDeJonghSingleOpt`, and pure constant-free `ModalExpr Empty` universal soundness (`evalPure_sambinDeJonghFinOpt`).
     - **Bare-`rfl` Kernel-Compiled Benchmarks**: 2-box equation `x = (□x)ᶜ ⊓ □(xᶜ)`, `FairBot` vs `FairBot`, `MasochistBot` vs `FairBot`, 3-player cyclic `FairBot` ring, 4-var `PrudentBot` vs `MasochistBot` vs `DefectBot`, plus the full computable 36-variable, 30-box `CanonicalBot` arena compiler (`canonicalCoopExprOpt`, `evalPure_canonicalCoopExprOpt_eq`).
  3. **Game-Theoretic Payoffs (`MultiAgents.lean`):**
     - Automatic constructive realizability & uniqueness of arbitrary finite guarded bot arenas (`AgentSpec`, `realizeAgentArena_exists_unique`), recovering `canonicalCoop` automatically from 6 lines (`realizeAgentArena_canonical_eq`, `canonicalCoop_unique`).
     - Arbitrary-network `LevelFairBot` universal cooperation (`IsNetworkFairBot`, `networkFairBot_all_cooperate`, `networkFairBot_exists_unique`, `cyclicFairBot_all_cooperate`).
     - **$N$-Player Joint Partitions (`partitionPi`) & $N$-Player Modal Folk Theorem** (`NPlayerGame`, `IsMultiTargetBot`, `multiTargetBot_all_achieve_target`, `multiTargetBot_punishes_deviator`, `multiTargetBot_realizable`, `mixedMultiTargetBot_realizable`), plus concrete `NatKripke` verification (`natKripke_twoBox_eq`: `x = ⟨{1}⟩`).

### 1.2 Genuine Intensional / Syntactic Bounded Provability (Critch's Parametric Bounded Löb) *(Completed!)*
- **Implemented in `Rati/Modal/IntensionalBoundedLob.lean` & `Rati/Modal/EffectiveDiagonal.lean`:**
  - **Unquotiented Resource-Graded Systems (`IntensionalBoundedSystem`)**: Tracks exact costs for Modus Ponens (`mpCost`), proof verification (`verif k`), SK combinators (`kAxCost`, `sAxCost`, `prov_id`, `prov_sApp`, `prov_comp`), budget monotonicity (`monoCost`), internalized bounded K (`boxMpCost`), and internalized bounded Axiom 4 (`boxFourCost`) — with zero `HeytingAlgebra` quotienting.
  - **Exact Intensional & Critch Parametric Bounded Löb**:
    - Exact closed-form thresholds (`lobInnerBudget`, `lobDiagThreshold`, `lobConclusionCost`) and **`intensional_bounded_lob`**.
    - Pointwise & asymptotic **`parametric_bounded_lob_at`**, **`parametric_bounded_lob_eventually`**, constant-schema **`parametric_bounded_lob_const_schema`**, linear **`O(log n)`** **`parametric_bounded_lob_log_schema`**, and **full arbitrary-polynomial verification `verif n ≤ V * (n + 1)^p` + polynomial `f k ≤ F * (N k + 1)^q` (`parametric_bounded_lob_poly`)**.
  - **Intensional Bounded `FairBot` Cooperation (2-Agent & `(m + 2)`-Player Rings)**:
    - **`intensional_boundedFairBot_coop`**, **`parametric_boundedFairBot_coop`**, **`parametric_boundedFairBot_coop_log`** (full `O(log n)` schema overhead + polynomial `verif`/`M`), and **`intensional_bounded_cyclic3_coop` / `intensional_bounded_ring_coop`** proving arbitrary `(m + 2)`-player bounded rings cooperate using only a **single verification level** (`verif (N 0) + overhead`).
  - **Concrete Unquotiented Hilbert Proof-Tree Model (`SynForm`, `SynProof`)**:
    - Soundness (`SynProof.sound`), consistency (`SynProof.consistent`), **genuine intensional non-collapse** (`intensional_non_collapse`: `⊤` cost `1` vs. `atom 0 ⟶ atom 0` exact min cost `5`), **sharp phase transition at `N = 5`** (`selfFairBot_phase_transition`), and numeric thresholds (`synProof_boundedFairBot_coop`).
  - **Concrete Self-Referential Model & Effective Bounded Diagonal Lemma (`EffectiveDiagonal.lean`)**:
    - Guarded mutual self-referential syntax (`DiagForm`, `OpenTmpl`, `GuardedTmpl`, `DiagProof`) with well-founded reflective semantics (`DiagForm.eval`), **Soundness** (`DiagProof.sound`), and **Consistency** (`DiagProof.consistent`).
    - **Constructive Effective Bounded Diagonal Lemma (`lobDiag`, `effective_bounded_diagonal_lemma`)** + **Hypothesis-Free Bounded Löb & Parametric Bounded Löb (`diagProof_bounded_lob`, `diagProof_parametric_bounded_lob`)**.
    - **Constructive Realization of 2-Agent & 3-Player Bounded FairBots** (`boundedFairBotA`, `boundedFairBotB`, `boundedCyclic3Sys`, `diagProof_boundedFairBot_coop`, `diagProof_boundedCyclic3_coop`) and **Sharp 2-Agent Cooperation vs. Defection Phase Separation** (`diagProof_boundedFairBot_A_defects_below_five`, `diagProof_boundedFairBot_mutual_defection_below_five`, `diagProof_boundedFairBot_phase_separation`: `(4, 4)` mutually defect while `(40, 50)` mutually cooperate in the exact same consistent system!).

### 1.3 General Kripke Semantics, Non-Boolean `iGL`, Boolos/Solovay Completeness, Finite Countermodels, & Quotient Bridge *(Completed!)*
- **Implemented in `Rati/Modal/Semantics.lean`, `Rati/Modal/QuotientBridge.lean`, `Rati/Modal/BoolosNormalForm.lean`, `Rati/Modal/BoundedDecision.lean`, `Rati/Modal/FiniteKripke.lean`, & `Rati/Modal/ConstructiveAgents.lean`:**
  - **General Converse-Well-Founded Transitive Kripke Frames (`Semantics.lean`)**: `KripkeFrame W` (`rel`, `trans`, `wf`) and `KripkeProp F` yielding `ProvabilityAlgebra (KripkeProp F)` (including `natFrame` recovering `NatKripke`), plus `ProvabilityHom α β` preserving `ModalExpr.eval`, `evalPure`, `boxLevel`, and Sambin–De Jongh fixed points (`map_eval`, `map_evalPure`, `map_boxLevel`, `map_sambinDeJonghFin`).
  - **Concrete Non-Boolean `iGL` Model (`NatSeq H` & `Sierp`, `Semantics.lean`)**: Universal Heyting lifting `ProvabilityAlgebra (NatSeq H)` for any `HeytingAlgebra H` via `(□a) n := (Finset.range n).inf a.val`; instantiated at the 3-element chain `Sierp` proving `sierpSeq_not_boolean` (`∃ x, x ⊔ xᶜ ≠ ⊤`) and strict `iGL ≠ GL` separation beneath `□` (`sierpSeq_box_dne_ne`: `(□a)ᶜᶜ ≠ □a ∧ □((□a)ᶜᶜ) ≠ □(□a)`).
  - **Consistency Hierarchy (`boxLevel`) Theorems (`Semantics.lean`)**: `boxLevelAlgebra n`, `boxLevel_le_succ`, `boxLevel_mono_level`, exact `natKripke_box_iterate_bot`, `natKripke_boxLevel_bot`, and strict separation `natKripke_boxLevel_strictMono` (`m < n → boxLevel m ⊥ < boxLevel n ⊥`).
  - **Choice-Free `StandardModel`, Initiality, & Boolos/Solovay Letterless Completeness (`Semantics.lean`, `BoolosNormalForm.lean`)**:
    - Computable `ProvabilityAlgebra FinCofin` with `DecidableEq`, injective `FinCofin.toNatKripke`, and **choice-free `StandardModel FinCofin`** (`finCofinStandardModel`: `eval s := s.cofin = true`, zero ultrafilters).
    - **Unique Initiality (`FinCofin.initialHom`, `FinCofin.initialHom_unique`)**: `FinCofin` is the unique initial object in the category of Boolean `ProvabilityAlgebra`s.
    - **Boolos's Letterless Normal Form & `GL` Completeness (`toModalExpr`, `boolos_normal_form`, `boolos_gl_completeness`)** and **Solovay's Letterless `GLS` Completeness (`solovay_gls_letterless_completeness`)**, with `decide`-verified universal applications (`twoBox_universal_boolean_gl`, `twoBox_universal_gls_false`, `prudentVsMasochist_universal_gls_false`).
  - **Computable Finite Kripke Frames & `decide` Countermodel Refutations (`FiniteKripke.lean`)**:
    - `FinKripkeFrame n` with automatic converse-well-foundedness (`FinKripkeFrame.wf` via out-degree descent), computable `ProvabilityAlgebra (FinKripkeProp F)`, `toKripkeProp`, exact finite chain depth (`chainFrame_boxPow_eq_top_iff`), and 6 `decide` refutations for open `GL` formulas (`gl_not_reflexive`, `gl_not_serial`, `gl_not_box_box_le_box`, `gl_not_weak_lob`, `gl_not_box_sup_distrib`, `gl_not_unboxed_lob`).
  - **Constructive (`iGL`) vs. Classical (`GL`) Modal Combat (`ConstructiveAgents.lean`)**:
    - `IsDoubleNegFairBot` (`doubleNegFairBot_iff_fairBot_of_boolean`, `doubleNegFairBot_vs_fairBot`), concrete 6-agent non-Boolean `NatSeq Sierp` arena (`constructiveArena_separation`: `DNFB` constructively cooperates with `MidBot` while `FB` strictly fails despite `(coop FB Mid)ᶜᶜ = ⊤`), parametric fixed-point separation (`igl_vs_gl_fixedPoint_separation`), and Partition Booleanity contrast (`sierpSeq_partition_no_mid`).
  - **Resource-Bounded 5-and-10 Phase Transition & Capability Inversion (`BoundedDecision.lean`)**:
    - Constructive bounded 5-and-10 inside `DiagProof` (`boundedTake5`, `guardedBoundedTake5`): guarded agent wins `$10` for all `N` (`guardedBoundedTake5_always_takes_ten`); naive agent escapes the Spurious Proof Paradox for `N < 5` (`boundedTake5_escapes_below_five`) and falls into `$5` for `N ≥ 128` (`boundedTake5_falls_into_paradox`); **Capability Inversion (`capability_inversion_fairBot_vs_fiveTen`)** showing raising budget `4 → 150` flips `FairBot` `(D, D) → (C, C)` while dropping naive 5-and-10 `$10 → $5`.
  - **Lindenbaum–Tarski Quotient Bridge (`QuotientBridge.lean`)**:
    - Unbounded union `ProvU φ := ∃ k, Prov k φ` and `Lindenbaum Form := Quotient (provSetoid Form)` over any `IntensionalBoundedSystem Form`.
    - `HeytingHilbertSystem Form` ↦ `HeytingAlgebra (Lindenbaum Form)` and `GLHilbertSystem Form` ↦ `ProvabilityAlgebra (Lindenbaum Form)`, plus bounded-to-unbounded embedding `mk_box_le_ubox`.
    - Concrete full Hilbert system (`FullSynForm`, `FullSynProof`) with universal soundness in *every* `ProvabilityAlgebra α` (`FullSynProof.sound`), consistency (`FullSynProof.consistent`), Universal Property (`lindenbaumEvalHom`), and the **Quotient Collapse Theorem (`quotient_collapses_proof_cost`)**: `.top` (cost `1`) vs. `atom 0 ⟶ atom 0` (exact min cost `5`) collapse to `⟦.top⟧ = ⟦atom 0 ⟶ atom 0⟧` after quotienting.
- **Remaining minor follow-up:** `DecidableEq`-driven general rewrites (`e ⇨ e ↦ ⊤`, `e ⊓ e ↦ e`, `□(□e ⇨ e) ↦ □e`) in `ModalExpr.simplify`, plus Japaridze's polymodal `GLP` (reflection-strength modal agents).

### 1.4 Cartesian Frames / Chu Spaces (`A × E → W`) & Embedded Boundaries
- **Gap in `Decision.lean`:** Decision environments currently hardcode the agent/environment split (`Action` partition vs. `Omega`/`Driver` partition).
- **Target:**
  - Formalize Garrabrant-style **Cartesian frames** `(A, E, eval : A × E → W)` with morphisms, tensor/par products, **subagents** (`A₁ × A₂`), forking, and emergent agent/environment boundaries.
  - Connect to `Rati/Modal/Partition.lean` (propositional partitions over `W`) and prepare ground for detached anthropics / replicated computation blobs.

### 1.5 Additional Classic Modal Decision Scenarios & Bargaining Equilibrium Selection
- **Counterfactual Mugging** (requiring probabilistic/lottery modal outcomes), **Troll Bridge**, and **Smoking Lesion** in `Rati/Modal/Decision.lean`.
- Connecting `IsMultiTargetBot`'s Folk Theorem in `MultiAgents.lean` directly to `Rati/Bargaining/` (`ROSE` / `CoCo` / `Nash`) as the equilibrium target selector.

---

## 2. `Rati/LogicalInduction/` Directions

### 2.1 End-to-End `ℝ`-Free Constructive Existence of `LIA` over `ℚ` (Sperner + Finite `Budgeter`)
- **Gap in `Construction.lean` & `Features.lean`:** `lia_is_logical_inductor` and `lia_is_logical_inductor_of_efficiencyClass_clean` prove that any `MarketMaker` satisfying `dayProfit ≤ (1/2)^(n+1)` against a budgeted `TradingFirm` is a Logical Inductor, but do not yet construct the `MarketMaker` and `Budgeter` end-to-end.
- **Target:**
  - Implement an explicit **finite-support `Budgeter`** instantiating `IsBudgeted` over the `2^{|supp|}` truth assignments on each day's finite claim support.
  - Prove **finite rational-grid Sperner's Lemma** (100% constructive, `ℝ`-free, zero Brouwer!) to produce the ε-approximate fixed-point price vector achieving `dayProfit ≤ (1/2)^(n+1)` on day `n`.
  - Combine into a headline constructive theorem: `∃ P : Market Φ ℚ, IsLogicalInductorStream ...` over `ℚ` with zero classical `ℝ`.

### 2.2 Executable `ℚ`-Native Online Market Maker (`Rati/LogicalInduction/Online.lean`)
- **Motivation:** Fixed-point / Sperner market makers prove existence, whereas online learning algorithms (Multiplicative Weights / Hedge / Blackwell approachability) are actually executable and learnable.
- **Target:**
  - Reuse the `ℝ`-free algebraic Bernoulli–Kelly inequalities in `Rati/Math/OrderedField.lean` (`one_add_zpow_le_one_add`, `prod_one_add_unbounded_of_sum_unbounded`) to build a log-free Multiplicative Weights / Hedge / Blackwell approachability market maker over `ℚ`.

### 2.3 Full Imprecise / Bid-Ask `Construction` & Infra-LI Suite
- **Gap in `Imprecise.lean`:** Currently defines `BidAskMarket`, proves coherent lower/upper prevision bounds, the Walley Credal Envelope Theorem, and Maximin vs. Hurwicz LI-UDT tiebreaking.
- **Target:**
  - Extend to a bid-ask `TradingFirm` / `MarketMaker` construction, conditional lower/upper previsions, and bid-ask calibration / introspection / self-trust theorems.

### 2.4 Stateful Causal Transducers in `Features.lean`
- Add algebraic cone closure and causal fold/recurrence combinators to `ExprStrategy` so stateful §4 witness traders (`kellyTrader`, `oscillationTrader`) live natively inside `ExprStrategy` without needing an explicit `reveal : ℕ → ℕ` parameter.

---

## 3. Direct Bridge: `Rati/Modal/` ↔ `Rati/LogicalInduction/` *(Completed!)*

- **Implemented in `Rati/Modal/LogicalInductionBridge.lean` & `Rati/Modal/DecidableBoundedBridge.lean`:**
  - **Two Concrete Modal `WorldStream` Instantiations (`LogicalInductionBridge.lean`)**:
    - `natKripkeCompactStream` (`Option ℕ`, `none` = `NatKripke.standardModel`, `some n` = rank-`n` world, `atDay d := {none} ∪ {some n | d ≤ n}`): models `PC(D_n)` along the Gödel consistency hierarchy (`limit = {none}`).
    - `DiagPropWorld` & `diagDeductiveStream`: literal `PC(D_n)` of our concrete unquotiented self-referential `DiagProof` system, containing both `trueDiagWorld v` (standard reflective world) and `allBoxTrueWorld` (rank-0 / all-boxes-true world) in `diagDeductiveStream.limit`.
  - **Agreement Theorems (`Modal / Bounded Löb ⟹ LIA`, `ℝ`-free over any Archimedean ordered field `R`)**:
    - `li_converges_of_diagProof`, `li_timely_parametric_bounded_lob` (LIA timely anticipates parametric Bounded Löb before `r + 2 * N n + 26`), `li_boundedFairBot_coop`, `li_timely_boundedFairBot_coop`, `li_boundedTake5_spurious_persistence`, `li_natKripke_timely_consistency`, and `li_natKripke_twoBox_disproof`.
  - **Separation & Phase-Transition Theorems (`Modal vs. LIA`)**:
    - `diagProof_dogmatism_exploitation` & `li_lowBudget_cannot_dogmatically_reject` (**Gödelian Non-Dogmatism** under `Σ₁`-only `DiagProof`), `twoWorld_diagProof_continuum_vs_forcing` (arbitrary `p ∈ (0, 1)` below threshold vs. unique `1` above threshold), and `natKripke_finite_day_plausibility`.
  - **`Δ₁`-Decidable Bounded Provability & Exhaustive Refutation (`DecidableBoundedBridge.lean`)**:
    - `DiagDecProof`: well-founded recursion on budget `n : ℕ` extending `DiagProof` with bounded exhaustive refutation `¬ DiagDecProof k ψ → DiagDecProof (2 ^ (k + 3)) (□⟨k⟩ ψ ⟶ ⊥)`, with `DiagDecProof.sound`, `DiagDecProof.consistent`, and exact small-budget agreement (`iff_diagProof_of_lt_eight`).
    - `allBoxTrueWorld_survives_before_eight_eliminated_at_eight`: `allBoxTrueWorld` survives during the pre-refutation window `n < 8` and is permanently eliminated at day `8`.
    - `li_diagDec_capability_inversion`: Over `diagDecStream`, **every** Logical Inductor is uniquely forced on both sides (`FairBot (4, 4) → 0`, `FairBot (40, 50) → 1`, `take10 4 → 1`, `take5 150 → 1`).
    - `li_timely_bounded_consistency_outpaces_search`: Every LIA timely prices `□⟨n⟩ ⊥ < ε` on day `n`, outpacing the exponential `2 ^ (n + 3)` exhaustive proof search!
  - **Probabilistic Anti-Löb & Modal vs. LIA Self-Reference Split (`DecidableBoundedBridge.lean`)**:
    - `modal_self_reference_triptych` (`x = □x ⇒ ⊤`, `x = (□x)ᶜ ⇒ (□⊥)ᶜ`, `x = □(xᶜ) ⇒ □⊥`).
    - `probabilistic_anti_lob`: Market unexploitable against `Set.univ` with `P_n(refl) = 1` forever yet `P_n(phi) = 0` forever (breaking Löb for `P_n ≥ p`).
    - `probabilistic_direct_fairBot_non_unique`, `probabilistic_cond_fairBot_non_unique`, and `probabilistic_material_fairBot_no_defect_trap`: both direct and conditional-probability LIA `FairBot`s admit unexploitable `(D, D)` and `(C, C)` markets against `Set.univ`, whereas material-implication `FairBot` rules out `(D, D)` via the exact same vacuous explosion (`0 → 0 = 1`) that triggers naive 5-and-10!
  - **Payor's Lemma, Bounded Payor Speedup, & Probabilistic Payor Analysis (`Payor.lean`)**:
    - `MonotoneModalOp` (`op ⊤ = ⊤` + `Monotone op`, zero K/4/Löb/diagonal), `payor_lemma`, Critch's heterogeneous `payor_group_coop`, and `payorBot_vs_defectBot_gl` (showing proof-based `PayorBot` safety against `DefectBot` relies on Gödel II).
    - `diagProof_bounded_payor` & `diagProof_boundedPayorBot_coop` (`M ≥ max (N + 2) 18`, cost `23`—~3.6× cheaper than Bounded Löb, zero `boxFour`/`lobDiag`), `boundedPayorVsDefect_safe_in_diagProof`, and 1-step sharp `DefectBot` capability inversion in `DiagDecProof` (`boundedPayor_defectBot_capability_inversion`: `M = 7` safe vs. `M = 8` exploited).
    - Demski's `ProbBeliefSystem` & `probabilistic_payor_lemma` (`prob_modus_ponens_threshold_drop`), `lia_probabilistic_payor_unique_one` (escaping `probabilistic_anti_lob` with unique fixed point `1`), **and** both deductive (`probabilistic_payor_exploited_by_defectBot` under Axiom 0) and pure-LIA (`lia_probabilistic_payor_exploited_by_defectBot`) `DefectBot` exploitation proofs!
