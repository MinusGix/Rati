import Rati.Cartesian.Subagents
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Concrete Matrix Frames, Sub-Tensors, Counterexamples, and Multi-Step Sequential Frames

This module complements Branch A (`Frames`, `Operations`, `Subagents`) with:

1. **Finite Matrix Constructor** (`CartesianFrame.ofMatrix`) and **Sub-Sums / Sub-Tensors**
   (`subSum`, `subTensor` — Post 8 of Garrabrant's *Cartesian Frames* sequence).
2. **Rectangular Frame Preservation**: `IsRectangular` is preserved by `restrictAgent`,
   `restrictEnv`, disjoint `sumFrame`, and disjoint `prodFrame`.
3. **Garrabrant's Three Landmark Matrix Examples**:
   - **Handshake Matrix** (`handshake_mutual_hom_not_equiv`): two frames with morphisms in *both*
     directions that are nevertheless *not* homotopy equivalent (`¬(C₁ ≃ᶜ D₁)`).
   - **3-Voter Team Theorem & Coarse-Tensor Non-Commutation** (`threeVoter_tensor_iso_dual`,
     `coarse_tensor_not_equiv`): Jack & Kate's tensor is isomorphic to Luke's dual
     (`C_J ⊗ᶜ C_K ≅ C_L*`), yet under majority-rule coarsening `maj`,
     `coarse maj (C_J ⊗ᶜ C_K) ≄ᶜ coarse maj C_J ⊗ᶜ coarse maj C_K`.
   - **Yosef–Zoe–Yosef Partial Observability Over Time** (`yosef_bit2_not_obs_initially`,
     `yosef_bit2_obs_after_bit1`): Zoe's second digit is *not* observable initially in `yosefFrame`,
     but *becomes* observable after externalizing Yosef's first digit (`External_{bit1}`).
4. **Multi-Step Sequential Frames (`seqFrame O Act n`)**:
   - Full `n`-step policy-reading extensive-form interaction (`SeqPolicy O Act n`,
     `SeqEnv O Act n`, matching Diffractor's `UDT 1.01` history-tree formalism).
   - Canonical nested time-partitions `seqTimePrefix t` (`t : Fin (n + 1)`) satisfying
     `seqTimePrefix_refines`, automatically yielding nested multiplicative subagents, decreasing
     controllables, and increasing observables over all `n` steps!
-/

namespace Rati.Cartesian

open scoped Rati.Cartesian
open scoped Rati.Cartesian.CartesianFrame

namespace CartesianFrame

variable {W : Type}

/-! ## Finite Matrix Constructor, Sub-Sums, and Sub-Tensors -/

/-- Construct a finite Cartesian frame from an `m × n` matrix `M : Fin m → Fin n → W`. -/
@[reducible]
def ofMatrix {m n : ℕ} (M : Fin m → Fin n → W) : CartesianFrame W where
  Agent := Fin m
  Env := Fin n
  eval := M

/-- **Sub-Sum** (Garrabrant, Post 8 *Sub-Sums and Sub-Tensors*): restricts the environment of
`C ⊕ᶜ D` to a subset `T ⊆ C.Env × D.Env`, eliminating spurious cross-game environment pairings. -/
def subSum (C D : CartesianFrame W) (T : Set (C.Env × D.Env)) : CartesianFrame W :=
  (C ⊕ᶜ D).restrictEnv (· ∈ T)

/-- **Sub-Tensor** (Garrabrant, Post 8 *Sub-Sums and Sub-Tensors*): restricts the environment of
`C ⊗ᶜ D` to a subset `T ⊆ ChuHom C D.dual`, eliminating spurious embeddings (such as the
constant-`false` environment appearing after majority coarsening!). -/
def subTensor (C D : CartesianFrame W) (T : Set (ChuHom C D.dual)) : CartesianFrame W :=
  (C ⊗ᶜ D).restrictEnv (· ∈ T)

theorem subSum_dual_isAddSubagent (C D : CartesianFrame W) (T : Set (C.Env × D.Env)) :
    (subSum C D T).dual ◁₊ (C ⊕ᶜ D).dual :=
  (C ⊕ᶜ D).dual.restrictAgent_isAddSubagent T

theorem subTensor_dual_isAddSubagent (C D : CartesianFrame W) (T : Set (ChuHom C D.dual)) :
    (subTensor C D T).dual ◁₊ (C ⊗ᶜ D).dual :=
  (C ⊗ᶜ D).dual.restrictAgent_isAddSubagent T

/-! ## Closure Properties of Rectangular Frames (`IsRectangular`) -/

theorem isRectangular_restrictAgent {C : CartesianFrame W} (h : C.IsRectangular)
    (S : Set C.Agent) : (C.restrictAgent S).IsRectangular :=
  fun a₀ a₁ e₀ e₁ heq => h a₀.1 a₁.1 e₀ e₁ heq

theorem isRectangular_restrictEnv {C : CartesianFrame W} (h : C.IsRectangular)
    (P : C.Env → Prop) : (C.restrictEnv P).IsRectangular :=
  fun a₀ a₁ e₀ e₁ heq => h a₀ a₁ e₀.1 e₁.1 heq

theorem isRectangular_sum_of_disjoint {C D : CartesianFrame W}
    (hC : C.IsRectangular) (hD : D.IsRectangular) (hdisj : Disjoint C.image D.image) :
    (C ⊕ᶜ D).IsRectangular := by
  intro a₀ a₁ e₀ e₁ heq
  cases a₀ with
  | inl a₀ =>
    cases a₁ with
    | inl a₁ => exact hC a₀ a₁ e₀.1 e₁.1 heq
    | inr b₁ =>
      exfalso
      exact Set.disjoint_left.mp hdisj ⟨a₀, e₀.1, rfl⟩ ⟨b₁, e₁.2, heq.symm⟩
  | inr b₀ =>
    cases a₁ with
    | inl a₁ =>
      exfalso
      exact Set.disjoint_left.mp hdisj ⟨a₁, e₁.1, heq.symm⟩ ⟨b₀, e₀.2, rfl⟩
    | inr b₁ => exact hD b₀ b₁ e₀.2 e₁.2 heq

theorem isRectangular_prod_of_disjoint {C D : CartesianFrame W}
    (hC : C.IsRectangular) (hD : D.IsRectangular) (hdisj : Disjoint C.image D.image) :
    (C &ᶜ D).IsRectangular := by
  have h : ((C.dual ⊕ᶜ D.dual).dual).IsRectangular :=
    isRectangular_dual (isRectangular_sum_of_disjoint (isRectangular_dual hC)
      (isRectangular_dual hD) (by simpa [image_dual] using hdisj))
  simpa [sumFrame_dual] using h

end CartesianFrame

/-! ## Counterexample 1: Mutual Morphisms Without Equivalence (Handshake Matrix) -/

namespace Examples

/-- Handshake frame `C₁ = [[false, false], [false, true]]`: default outcome `false`,
with an optional handshake `(1, 1) ↦ true`. -/
@[reducible]
def handshakeFrame : CartesianFrame Bool :=
  CartesianFrame.ofMatrix (m := 2) (n := 2) fun i j => decide (i = 1 ∧ j = 1)

/-- Trivial constant-`false` frame `D₁ = [[false]]`. -/
@[reducible]
def trivialFalseFrame : CartesianFrame Bool :=
  CartesianFrame.ofMatrix (m := 1) (n := 1) fun _ _ => false

/-- **Garrabrant Counterexample 1**: there exist morphisms in *both* directions
(`handshakeFrame → trivialFalseFrame` and `trivialFalseFrame → handshakeFrame`),
yet the two frames are **not** homotopy equivalent! -/
theorem handshake_mutual_hom_not_equiv :
    Nonempty (ChuHom handshakeFrame trivialFalseFrame) ∧
    Nonempty (ChuHom trivialFalseFrame handshakeFrame) ∧
    ¬(handshakeFrame ≃ᶜ trivialFalseFrame) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨⟨fun _ => (0 : Fin 1), fun _ => (0 : Fin 2), fun _ _ => by simp⟩⟩
  · exact ⟨⟨fun _ => (0 : Fin 2), fun _ => (0 : Fin 1), fun _ _ => by simp⟩⟩
  · intro heq
    have himg := heq.image_eq
    have hmem : true ∈ handshakeFrame.image := ⟨(1 : Fin 2), (1 : Fin 2), rfl⟩
    rw [himg] at hmem
    rcases hmem with ⟨a, e, h⟩
    exact Bool.false_ne_true h

/-! ## Counterexample 2: 3-Voter Team (`C_J ⊗ᶜ C_K ≅ C_L*`) & Coarse-Tensor Non-Commutation -/

/-- Jack's perspective over 3-voter profiles `Bool × Bool × Bool`: chooses Jack's vote. -/
def jackFrame : CartesianFrame (Bool × Bool × Bool) where
  Agent := Bool
  Env := Bool × Bool
  eval j kl := (j, kl.1, kl.2)

/-- Kate's perspective: chooses Kate's vote. -/
def kateFrame : CartesianFrame (Bool × Bool × Bool) where
  Agent := Bool
  Env := Bool × Bool
  eval k jl := (jl.1, k, jl.2)

/-- Luke's perspective: chooses Luke's vote. -/
def lukeFrame : CartesianFrame (Bool × Bool × Bool) where
  Agent := Bool
  Env := Bool × Bool
  eval l jk := (jk.1, jk.2, l)

/-- **Garrabrant 3-Voter Team Theorem**: Jack and Kate acting as a team `jackFrame ⊗ᶜ kateFrame`
are *exactly isomorphic* to Luke's environment `lukeFrame.dual`! -/
def threeVoterTensorIsoDual : ChuIso (jackFrame ⊗ᶜ kateFrame) lukeFrame.dual :=
  ChuIso.ofEquivs (Equiv.refl (Bool × Bool))
    ⟨fun l =>
      { g := fun j => (j, l)
        h := fun k => (k, l)
        comm := fun _ _ => rfl },
     fun φ => (φ.g false).2,
     fun _ => rfl,
     fun φ => by
       have hcomm : ∀ j k, (j, (φ.h k).1, (φ.h k).2) = ((φ.g j).1, k, (φ.g j).2) :=
         fun j k => φ.comm j k
       apply ChuHom.ext
       · funext j
         have h1 : j = (φ.g j).1 := congrArg Prod.fst (hcomm j false)
         have h2 : (φ.g false).2 = (φ.h false).2 :=
           (congrArg (fun x => x.2.2) (hcomm false false)).symm
         have h3 : (φ.h false).2 = (φ.g j).2 := congrArg (fun x => x.2.2) (hcomm j false)
         exact Prod.ext h1 (h2.trans h3)
       · funext k
         have h1 : k = (φ.h k).1 := (congrArg (fun x => x.2.1) (hcomm false k)).symm
         have h2 : (φ.g false).2 = (φ.h k).2 := (congrArg (fun x => x.2.2) (hcomm false k)).symm
         exact Prod.ext h1 h2⟩
    fun ⟨_, _⟩ _ => rfl

/-- Majority-vote coarsening `maj : Bool × Bool × Bool → Bool`. -/
def majorityVote (w : Bool × Bool × Bool) : Bool :=
  (w.1 && w.2.1) || (w.1 && w.2.2) || (w.2.1 && w.2.2)

/-- **Garrabrant Counterexample 2 (Coarse Worlds Do NOT Commute With Tensor `⊗ᶜ`)**:
Under majority-rule coarsening, `coarse maj (C_J ⊗ᶜ C_K)` is **not** homotopy equivalent to
`coarse maj C_J ⊗ᶜ coarse maj C_K`!
Proof idea: the coarsened tensor admits a spurious constant-`false` environment (`φ_false`),
whereas in `coarse maj (C_J ⊗ᶜ C_K)` choosing `(true, true)` always forces `maj = true`. -/
theorem coarse_tensor_not_equiv :
    ¬(CartesianFrame.coarse majorityVote (jackFrame ⊗ᶜ kateFrame) ≃ᶜ
      (CartesianFrame.coarse majorityVote jackFrame ⊗ᶜ
       CartesianFrame.coarse majorityVote kateFrame)) := by
  intro heq
  let LHS := CartesianFrame.coarse majorityVote (jackFrame ⊗ᶜ kateFrame)
  let RHS := CartesianFrame.coarse majorityVote jackFrame ⊗ᶜ
    CartesianFrame.coarse majorityVote kateFrame
  have hens : ({false} : Set Bool) ∈ RHS.dual.Ensure := by
    rw [CartesianFrame.mem_ensure_iff]
    let φFalse : ChuHom (CartesianFrame.coarse majorityVote jackFrame)
        (CartesianFrame.coarse majorityVote kateFrame).dual :=
      { g := fun _ => (false, false)
        h := fun _ => (false, false)
        comm := fun j k => by cases j <;> cases k <;> rfl }
    refine ⟨φFalse, fun ⟨j, k⟩ => ?_⟩
    change majorityVote (j, false, false) = false
    cases j <;> rfl
  have hensL : ({false} : Set Bool) ∈ LHS.dual.Ensure :=
    (Set.ext_iff.mp (CartesianFrame.ensure_eq_of_equiv heq.dual) {false}).mp hens
  rw [CartesianFrame.mem_ensure_iff] at hensL
  rcases hensL with ⟨φ, hφ⟩
  have htt := hφ (true, true)
  have h1 : (φ.h true).1 = true := congrArg (fun x => x.2.1) (φ.comm true true)
  have hmaj : majorityVote (true, (φ.h true).1, (φ.h true).2) = true := by
    rw [h1]; unfold majorityVote; simp
  change majorityVote (true, (φ.h true).1, (φ.h true).2) = false at htt
  rw [hmaj] at htt
  exact Bool.noConfusion htt

/-! ## Counterexample 3: Yosef–Zoe–Yosef Partial Observability Over Time -/

/-- **Yosef–Zoe–Yosef 3-Bit Protocol** (Garrabrant, *Time in Cartesian Frames*):
Yosef picks digit 1 (`d₁`), Zoe picks digit 2 as a function of `d₁` (`z d₁`), and Yosef picks
digit 3 as a function of `d₂` (`f (z d₁)`). -/
def yosefFrame : CartesianFrame (Bool × Bool × Bool) where
  Agent := Bool × (Bool → Bool)
  Env := Bool → Bool
  eval a z := (a.1, z a.1, a.2 (z a.1))

/-- The event `S_bit2`: Zoe's second digit is `true`. -/
def bit2True : Set (Bool × Bool × Bool) := {w | w.2.1 = true}

/-- **Initially Unobservable**: Zoe's second digit is NOT observable in `yosefFrame` at `t = 0`,
because Zoe can copy Yosef's first digit (`z = id`), so column `id` spans both `bit2True` and
its complement! -/
theorem yosef_bit2_not_obs_initially : bit2True ∉ yosefFrame.Obs := by
  rw [CartesianFrame.obs_eq_obsMatrix]
  intro hobs
  rcases CartesianFrame.obsMatrix_col_pure hobs id with hall | hnone
  · have h := hall (false, fun _ => false)
    exact Bool.false_ne_true h
  · exact hnone (true, fun _ => false) rfl

/-- **Observable After Externalizing Digit 1**: in `External_{Prod.fst}(yosefFrame)`, Zoe's
second digit BECOMES observable (`bit2True ∈ Obs (externalWorld yosefFrame Prod.fst)`),
illustrating partial observability over multiplicative time! -/
theorem yosef_bit2_obs_after_bit1 :
    bit2True ∈ (yosefFrame.externalWorld Prod.fst).Obs := by
  rw [CartesianFrame.obs_eq_obsMatrix]
  let P := yosefFrame.worldAgentSetoid Prod.fst
  intro q₀ q₁
  -- Within each `P`-class `b`, `q₀.1 b` and `q₁.1 b` share the exact same first digit `d₁`!
  have hd1 : ∀ b : Quotient P, (q₀.1 b).1 = (q₁.1 b).1 := fun b => by
    have hrel : P.r (q₀.1 b) (q₁.1 b) := Quotient.exact ((q₀.2 b).trans (q₁.2 b).symm)
    exact hrel id
  let q₂ : yosefFrame.AgentSection P :=
    ⟨fun b => ((q₀.1 b).1, fun d₂ => if d₂ then (q₀.1 b).2 true else (q₁.1 b).2 false),
     fun b => by
       have hrel : P.r ((q₀.1 b).1, fun d₂ => if d₂ then (q₀.1 b).2 true else (q₁.1 b).2 false)
           (q₀.1 b) := fun _ => rfl
       exact (Quotient.sound hrel).trans (q₀.2 b)⟩
  refine ⟨q₂, fun ⟨b, z⟩ => ?_⟩
  change (z (q₀.1 b).1 = true →
      ((q₀.1 b).1, z (q₀.1 b).1,
        (if z (q₀.1 b).1 then (q₀.1 b).2 true else (q₁.1 b).2 false)) =
      ((q₀.1 b).1, z (q₀.1 b).1, (q₀.1 b).2 (z (q₀.1 b).1))) ∧
    (z (q₀.1 b).1 ≠ true →
      ((q₀.1 b).1, z (q₀.1 b).1,
        (if z (q₀.1 b).1 then (q₀.1 b).2 true else (q₁.1 b).2 false)) =
      ((q₁.1 b).1, z (q₁.1 b).1, (q₁.1 b).2 (z (q₁.1 b).1)))
  constructor
  · intro hz
    simp [hz]
  · intro hz
    have hzf : z (q₀.1 b).1 = false := Bool.eq_false_iff.mpr hz
    rw [← hd1 b]
    simp [hzf]

/-! ## Multi-Step Sequential Frames (`SeqFrame O Act n`) -/

/-- An `n`-step sequential policy: at step `k : Fin n`, chooses an action given the `k` prior
observations `Fin k → O`. -/
def SeqPolicy (O Act : Type) (n : ℕ) : Type :=
  ∀ k : Fin n, (Fin k → O) → Act

/-- An `n`-step (possibly policy-reading!) environment: at step `k : Fin n`, outputs the next
observation given the agent's full policy `π` and the `k` prior observations. -/
def SeqEnv (O Act : Type) (n : ℕ) : Type :=
  ∀ k : Fin n, SeqPolicy O Act n → (Fin k → O) → O

/-- Execute a sequential policy `π` against environment `e` up to step `k ≤ n`, returning the
length-`k` observation history `Fin k → O`. -/
def runSeqObs {O Act : Type} {n : ℕ} (π : SeqPolicy O Act n) (e : SeqEnv O Act n) :
    (k : ℕ) → k ≤ n → (Fin k → O)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := runSeqObs π e k (Nat.le_of_succ_le hk)
    Fin.snoc prev (e ⟨k, hk⟩ π prev)

/-- Full `n`-step world history `Fin n → O × Act` generated by `(π, e)`. -/
def runSeqWorld {O Act : Type} {n : ℕ} (π : SeqPolicy O Act n) (e : SeqEnv O Act n) :
    Fin n → O × Act :=
  fun k =>
    let hist := runSeqObs π e k.1 (Nat.le_of_lt k.2)
    (e k π hist, π k hist)

/-- The **Multi-Step Sequential Cartesian Frame** `seqFrame O Act n` over `n`-step histories
`Fin n → O × Act`. -/
def seqFrame (O Act : Type) (n : ℕ) : CartesianFrame (Fin n → O × Act) where
  Agent := SeqPolicy O Act n
  Env := SeqEnv O Act n
  eval := runSeqWorld

/-- The time-`t` history partition (`t ≤ n`), projecting a full `n`-step world history to its
first `t` steps `Fin t → O × Act`. -/
def seqTimePrefix {O Act : Type} {n : ℕ} (t : Fin (n + 1))
    (w : Fin n → O × Act) : Fin t.1 → O × Act :=
  fun i => w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ t.2)⟩

/-- Later time prefixes strictly refine earlier time prefixes (`t₁ ≤ t₂ → Refines t₂ t₁`). -/
theorem seqTimePrefix_refines {O Act : Type} {n : ℕ} {t₁ t₂ : Fin (n + 1)} (hle : t₁ ≤ t₂) :
    CartesianFrame.Refines (seqTimePrefix (O := O) (Act := Act) t₂)
      (seqTimePrefix (O := O) (Act := Act) t₁) :=
  ⟨fun h i => h ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩, fun _ => rfl⟩

/-- **Automatic Sequential Time Monotonicity**:
In *every* `n`-step sequential frame (even with arbitrary policy-reading predictors!), as time
advances from `t₁` to `t₂` (`t₁ ≤ t₂`):
1. `External_{t₂}(C) ◁ₓ External_{t₁}(C)` (nested multiplicative subagents),
2. `Ctrl(External_{t₂}(C)) ⊆ Ctrl(External_{t₁}(C))` (controllables decrease),
3. `Obs(External_{t₁}(C)) ⊆ Obs(External_{t₂}(C))` (observables increase)! -/
theorem seqFrame_time_monotonicity (O Act : Type) (n : ℕ) {t₁ t₂ : Fin (n + 1)} (hle : t₁ ≤ t₂) :
    ((seqFrame O Act n).externalWorld (seqTimePrefix t₂) ◁ₓ
      (seqFrame O Act n).externalWorld (seqTimePrefix t₁)) ∧
    ((seqFrame O Act n).externalWorld (seqTimePrefix t₂)).Ctrl ⊆
      ((seqFrame O Act n).externalWorld (seqTimePrefix t₁)).Ctrl ∧
    ((seqFrame O Act n).externalWorld (seqTimePrefix t₁)).Obs ⊆
      ((seqFrame O Act n).externalWorld (seqTimePrefix t₂)).Obs :=
  ⟨CartesianFrame.externalWorld_isMulSubagent_of_refines _ (seqTimePrefix_refines hle),
   CartesianFrame.ctrl_externalWorld_anti _ (seqTimePrefix_refines hle),
   CartesianFrame.obs_externalWorld_mono _ (seqTimePrefix_refines hle)⟩

end Examples

end Rati.Cartesian
