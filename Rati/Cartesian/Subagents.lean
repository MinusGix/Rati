import Rati.Cartesian.Operations

/-!
# Coarse Worlds, Currying, Subagents, Decomposition Theorem, and Time in Cartesian Frames

This module formalizes the second half of Garrabrant–Herrmann–Lopez-Wild (`arXiv:2109.10996`)
and *Time in Cartesian Frames* (Post 12 of the LessWrong sequence):

- **Coarse World Functor** `coarse p C` (`p°`): translating frames along a coarsening `p : W → V`,
  preserving `dual`, `⊕ᶜ`, `&ᶜ`, and homotopy equivalence `≃ᶜ`.
- **Currying Functor** `curry D M` (`D°(M)`): lifting a frame `M` over `D.Agent` to `W`.
- **Subagent Relations & Characterizations**:
  - General subagent `C ◁ᶜ D`: equivalence of **Covering**, **Categorical**, and **Currying** defs.
  - Additive subagent `C ◁₊ D`: equivalence of **Committing**, **Currying**, and **Categorical**.
  - Multiplicative subagent `C ◁ₓ D`: equivalence of **Sub-environment**, **Categorical**,
    **Externalizing**, and **Currying** definitions (including all empty-agent edge cases).
- **Decomposition Theorem (`subagent_iff_exists_mul_add`)**:
  `C ◁ᶜ D ↔ ∃ M, C ◁ₓ M ∧ M ◁₊ D`.
- **Commit, Assume, External, Internal, and Multiplicative Time Monotonicity**:
  - `externalPart C P ◁ₓ C`, `C ◁ₓ internalPart C Q`.
  - For any refinement of world-partitions `Refines u v`:
    - `externalWorld C u ◁ₓ externalWorld C v` (nested multiplicative subagents over time),
    - `Ensure (externalWorld C u) ⊆ Ensure (externalWorld C v)` &
      `Ctrl (externalWorld C u) ⊆ Ctrl (externalWorld C v)` (**controllables decrease over time**),
    - `Obs (externalWorld C v) ⊆ Obs (externalWorld C u)` (**observables increase over time**).
-/

namespace Rati.Cartesian

open scoped Rati.Cartesian

namespace CartesianFrame

variable {W V U : Type}

/-! ## Coarse World Functor (`p°`) -/

/-- Push a Cartesian frame along a coarsening map `p : W → V`. -/
def coarse (p : W → V) (C : CartesianFrame W) : CartesianFrame V where
  Agent := C.Agent
  Env := C.Env
  eval a e := p (C.eval a e)

/-- Functorial action of `coarse p` on morphisms. -/
def coarseHom (p : W → V) {C D : CartesianFrame W} (φ : ChuHom C D) :
    ChuHom (coarse p C) (coarse p D) where
  g := φ.g
  h := φ.h
  comm a f := congrArg p (φ.comm a f)

@[simp] theorem coarse_id (C : CartesianFrame W) : coarse id C = C := rfl

@[simp] theorem coarse_comp (q : V → U) (p : W → V) (C : CartesianFrame W) :
    coarse q (coarse p C) = coarse (q ∘ p) C := rfl

@[simp] theorem coarse_dual (p : W → V) (C : CartesianFrame W) :
    (coarse p C).dual = coarse p C.dual := rfl

@[simp] theorem coarse_sum (p : W → V) (C D : CartesianFrame W) :
    coarse p (C ⊕ᶜ D) = coarse p C ⊕ᶜ coarse p D := by
  unfold coarse sumFrame
  congr 1; funext a ef
  cases a <;> rfl

@[simp] theorem coarse_prod (p : W → V) (C D : CartesianFrame W) :
    coarse p (C &ᶜ D) = coarse p C &ᶜ coarse p D := by
  unfold coarse prodFrame
  congr 1; funext ab e
  cases e <;> rfl

theorem coarse_equiv (p : W → V) {C D : CartesianFrame W} (h : C ≃ᶜ D) :
    coarse p C ≃ᶜ coarse p D := by
  rcases h with ⟨e⟩
  refine ⟨⟨coarseHom p e.toHom, coarseHom p e.invHom, ?_, ?_⟩⟩
  · intro a x; exact congrArg p (e.left_homotopy a x)
  · intro b y; exact congrArg p (e.right_homotopy b y)

/-! ## Agent Restriction (`Commit`) and Currying Functor (`D°`) -/

/-- Restrict a frame's agent set to a subset `S : Set C.Agent` (`Commit_S(C)`). -/
def restrictAgent (C : CartesianFrame W) (S : Set C.Agent) : CartesianFrame W where
  Agent := S
  Env := C.Env
  eval a e := C.eval a.1 e

/-- Restricting the environment (`Assume_T(C)`) is dual to restricting the agent. -/
theorem restrictEnv_eq_dual_restrictAgent (C : CartesianFrame W) (T : Set C.Env) :
    C.restrictEnv (· ∈ T) = (C.dual.restrictAgent T).dual := rfl

/-- The **currying functor** `D°(M)`: given `D : CartesianFrame W` and a meta-frame
`M : CartesianFrame D.Agent` whose worlds are agents of `D`, yields a frame over `W`
whose agent is `M.Agent` and whose environment is `M.Env × D.Env`. -/
def curry (D : CartesianFrame W) (M : CartesianFrame D.Agent) : CartesianFrame W where
  Agent := M.Agent
  Env := M.Env × D.Env
  eval x yf := D.eval (M.eval x yf.1) yf.2

/-- Functorial action of `curry D` on morphisms `M → N` over `D.Agent`. -/
def curryHom (D : CartesianFrame W) {M N : CartesianFrame D.Agent} (φ : ChuHom M N) :
    ChuHom (curry D M) (curry D N) where
  g := φ.g
  h yf := (φ.h yf.1, yf.2)
  comm x yf := congrArg (fun b => D.eval b yf.2) (φ.comm x yf.1)

theorem curry_equiv_congr (D : CartesianFrame W) {M N : CartesianFrame D.Agent} (h : M ≃ᶜ N) :
    curry D M ≃ᶜ curry D N := by
  rcases h with ⟨e⟩
  refine ⟨⟨curryHom D e.toHom, curryHom D e.invHom, ?_, ?_⟩⟩
  · intro x yf; exact congrArg (fun b => D.eval b yf.2) (e.left_homotopy x yf.1)
  · intro y zf; exact congrArg (fun b => D.eval b zf.2) (e.right_homotopy y zf.1)

/-- `D°(⊥_S) ≅ D.restrictAgent S`. -/
def curryBotSetIso (D : CartesianFrame W) (S : Set D.Agent) :
    ChuIso (curry D (botSet S)) (D.restrictAgent S) :=
  ChuIso.ofEquivs (Equiv.refl _)
    ⟨fun f => (PUnit.unit, f), Prod.snd, fun _ => rfl, fun ⟨u, _⟩ => by cases u; rfl⟩
    fun _ _ => rfl

/-! ## General Subagent (`◁ᶜ`) -/

/-- **General subagent** (`C ◁ᶜ D`, covering definition): every environment of `C` is hit by
some morphism `C → D`. -/
def IsSubagent (C D : CartesianFrame W) : Prop :=
  ∀ e : C.Env, ∃ (φ : ChuHom C D) (f : D.Env), φ.h f = e

scoped infix:50 " ◁ᶜ " => CartesianFrame.IsSubagent

/-- Categorical definition of subagent: every morphism `C → ⊥` factors through `D`. -/
def IsSubagentCat (C D : CartesianFrame W) : Prop :=
  ∀ φ : ChuHom C (botFrame W), ∃ (ξ : ChuHom C D) (ψ : ChuHom D (botFrame W)),
    φ = ψ.comp ξ

/-- Currying definition of subagent: `C ≃ᶜ D°(M)` for some `M : CartesianFrame D.Agent`. -/
def IsSubagentCurry (C D : CartesianFrame W) : Prop :=
  ∃ M : CartesianFrame D.Agent, C ≃ᶜ curry D M

theorem IsSubagent.refl (C : CartesianFrame W) : C ◁ᶜ C :=
  fun e => ⟨ChuHom.id C, e, rfl⟩

theorem IsSubagent.trans {C₀ C₁ C₂ : CartesianFrame W}
    (h₁ : C₀ ◁ᶜ C₁) (h₂ : C₁ ◁ᶜ C₂) : C₀ ◁ᶜ C₂ := by
  intro e₀
  rcases h₁ e₀ with ⟨φ₁, e₁, rfl⟩
  rcases h₂ e₁ with ⟨φ₂, e₂, rfl⟩
  exact ⟨φ₂.comp φ₁, e₂, rfl⟩

/-- Homotopy-equivalent frames are subagents of each other. -/
theorem IsSubagent.of_equiv {C D : CartesianFrame W} (h : C ≃ᶜ D) : C ◁ᶜ D := by
  classical
  rcases h with ⟨e⟩
  intro c
  let f := e.invHom.h c
  refine ⟨{ g := e.toHom.g
            h := fun f' => if f' = f then c else e.toHom.h f'
            comm := fun a f' => by
              split_ifs with hf
              · subst hf
                have hleft := ChuHom.homotopic_id_iff_h.mp e.left_homotopy a c
                change C.eval a (e.toHom.h (e.invHom.h c)) = C.eval a c at hleft
                rw [← hleft, e.toHom.comm]
              · exact e.toHom.comm a f' }, f, ?_⟩
  simp

theorem IsSubagent.congr {C₀ C₁ D₀ D₁ : CartesianFrame W}
    (hC : C₀ ≃ᶜ C₁) (hD : D₀ ≃ᶜ D₁) (h : C₀ ◁ᶜ D₀) : C₁ ◁ᶜ D₁ :=
  (IsSubagent.of_equiv hC.symm).trans (h.trans (IsSubagent.of_equiv hD))

/-- Equivalence of covering and categorical subagent definitions. -/
theorem isSubagent_iff_cat {C D : CartesianFrame W} :
    (C ◁ᶜ D) ↔ IsSubagentCat C D := by
  constructor
  · intro h φ
    rcases h (φ.h PUnit.unit) with ⟨ξ, f, hf⟩
    refine ⟨ξ, ChuHom.toBot f, ?_⟩
    apply (ChuHom.toBotEquiv C).injective
    exact hf.symm
  · intro h e
    rcases h (ChuHom.toBot e) with ⟨ξ, ψ, hcomp⟩
    exact ⟨ξ, ψ.h PUnit.unit, (congrFun (congrArg ChuHom.h hcomp) PUnit.unit).symm⟩

/-- Equivalence of covering and currying subagent definitions. -/
theorem isSubagent_iff_curry {C D : CartesianFrame W} :
    (C ◁ᶜ D) ↔ IsSubagentCurry C D := by
  constructor
  · intro hcov
    classical
    let M : CartesianFrame D.Agent :=
      { Agent := C.Agent
        Env := ChuHom C D
        eval := fun a φ => φ.g a }
    refine ⟨M, ?_⟩
    let φ₀ : ChuHom C (curry D M) :=
      { g := id
        h := fun ⟨ξ, f⟩ => ξ.h f
        comm := fun a ⟨ξ, f⟩ => ξ.comm a f }
    let choosePair : C.Env → ChuHom C D × D.Env := fun e =>
      (Classical.choose (hcov e), Classical.choose (Classical.choose_spec (hcov e)))
    have hchoose : ∀ e, (choosePair e).1.h (choosePair e).2 = e := fun e =>
      Classical.choose_spec (Classical.choose_spec (hcov e))
    let φ₁ : ChuHom (curry D M) C :=
      { g := id
        h := choosePair
        comm := fun a e => by
          change D.eval ((choosePair e).1.g a) (choosePair e).2 = C.eval a e
          rw [← (choosePair e).1.comm a (choosePair e).2, hchoose e] }
    exact ⟨HomotopyEquiv.ofAgentInv φ₀ φ₁ (fun _ => rfl) (fun _ => rfl)⟩
  · rintro ⟨M, heq⟩
    have hstep : curry D M ◁ᶜ D := fun ⟨y, f⟩ =>
      ⟨{ g := fun x => M.eval x y
         h := fun f' => (y, f')
         comm := fun _ _ => rfl }, f, rfl⟩
    exact (IsSubagent.of_equiv heq).trans hstep

/-! ## Additive Subagent (`◁₊`) -/

/-- **Additive subagent** (`C ◁₊ D`, committing definition): up to homotopy equivalence,
`C` is obtained from `D` by restricting the agent set to a subset `S ⊆ Y`. -/
def IsAddSubagent (C D : CartesianFrame W) : Prop :=
  ∃ (Y Z : Type) (S : Set Y) (p : Y → Z → W),
    (C ≃ᶜ ⟨S, Z, fun x z => p x.1 z⟩) ∧ (D ≃ᶜ ⟨Y, Z, p⟩)

scoped infix:50 " ◁₊ " => CartesianFrame.IsAddSubagent

/-- Currying definition of additive subagent: `C ≃ᶜ D°(M)` with `|Env(M)| = 1`. -/
def IsAddSubagentCurry (C D : CartesianFrame W) : Prop :=
  ∃ M : CartesianFrame D.Agent, Nonempty (M.Env ≃ Unit) ∧ (C ≃ᶜ curry D M)

/-- Categorical definition of additive subagent: there is a *single* morphism `φ₀ : C → D`
through which every morphism `C → ⊥` factors up to homotopy. -/
def IsAddSubagentCat (C D : CartesianFrame W) : Prop :=
  ∃ φ₀ : ChuHom C D, ∀ φ : ChuHom C (botFrame W),
    ∃ φ₁ : ChuHom D (botFrame W), φ.Homotopic (φ₁.comp φ₀)

theorem restrictAgent_isAddSubagent (C : CartesianFrame W) (S : Set C.Agent) :
    C.restrictAgent S ◁₊ C :=
  ⟨C.Agent, C.Env, S, C.eval, FrameEquiv.refl _, FrameEquiv.refl _⟩

theorem IsAddSubagent.congr {C₀ C₁ D₀ D₁ : CartesianFrame W}
    (hC : C₀ ≃ᶜ C₁) (hD : D₀ ≃ᶜ D₁) (h : C₀ ◁₊ D₀) : C₁ ◁₊ D₁ := by
  rcases h with ⟨Y, Z, S, p, h₀, h₁⟩
  exact ⟨Y, Z, S, p, hC.symm.trans h₀, hD.symm.trans h₁⟩

theorem IsAddSubagent.refl (C : CartesianFrame W) : C ◁₊ C :=
  ⟨C.Agent, C.Env, Set.univ, C.eval,
   FrameEquiv.ofIso (ChuIso.ofEquivs
     ⟨fun a => ⟨a, trivial⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
     (Equiv.refl _) fun _ _ => rfl),
   FrameEquiv.refl C⟩

/-- Equivalence of committing and currying definitions of additive subagent. -/
theorem isAddSubagent_iff_curry {C D : CartesianFrame W} :
    (C ◁₊ D) ↔ IsAddSubagentCurry C D := by
  constructor
  · rintro ⟨Y, Z, S, p, hC, ⟨eD⟩⟩
    let M : CartesianFrame D.Agent :=
      { Agent := S
        Env := Unit
        eval := fun x _ => eD.invHom.g x.1 }
    refine ⟨M, ⟨Equiv.refl Unit⟩, hC.trans ?_⟩
    let CX : CartesianFrame W := ⟨S, Z, fun x z => p x.1 z⟩
    let φ : ChuHom CX (curry D M) :=
      { g := id
        h := fun ⟨_, f⟩ => eD.invHom.h f
        comm := fun x ⟨_, f⟩ => eD.invHom.comm x.1 f }
    let ψ : ChuHom (curry D M) CX :=
      { g := id
        h := fun z => ((), eD.toHom.h z)
        comm := fun x z => by
          have hr := ChuHom.homotopic_id_iff_h.mp eD.right_homotopy x.1 z
          exact (eD.invHom.comm x.1 (eD.toHom.h z)).symm.trans hr }
    exact ⟨HomotopyEquiv.ofAgentInv φ ψ (fun _ => rfl) (fun _ => rfl)⟩
  · rintro ⟨M, ⟨eM⟩, hC⟩
    let S : Set D.Agent := M.image
    have hM : M ≃ᶜ botSet S := by
      let u0 : M.Env := eM.symm ()
      have hu : ∀ y : M.Env, y = u0 := fun y => eM.injective (Subsingleton.elim _ _)
      let φ : ChuHom M (botSet S) :=
        { g := fun x => ⟨M.eval x u0, x, u0, rfl⟩
          h := fun _ => u0
          comm := fun _ _ => rfl }
      classical
      let ψ : ChuHom (botSet S) M :=
        { g := fun s => Classical.choose s.2
          h := fun _ => PUnit.unit
          comm := fun s y => by
            rw [hu y]
            have hspec := Classical.choose_spec s.2
            rcases hspec with ⟨y', hy'⟩
            rw [hu y'] at hy'
            exact hy'.symm }
      exact ⟨HomotopyEquiv.ofEnvInv φ ψ (fun y => (hu y).symm) (fun u => by cases u; rfl)⟩
    have hC' : C ≃ᶜ D.restrictAgent S :=
      (hC.trans (curry_equiv_congr D hM)).trans (FrameEquiv.ofIso (curryBotSetIso D S))
    exact ⟨D.Agent, D.Env, S, D.eval, hC', FrameEquiv.refl D⟩

/-- Equivalence of committing and categorical definitions of additive subagent. -/
theorem isAddSubagent_iff_cat {C D : CartesianFrame W} :
    (C ◁₊ D) ↔ IsAddSubagentCat C D := by
  constructor
  · rintro ⟨Y, Z, S, p, ⟨eC⟩, ⟨eD⟩⟩
    let inc : ChuHom ⟨S, Z, fun x z => p x.1 z⟩ ⟨Y, Z, p⟩ :=
      { g := Subtype.val
        h := id
        comm := fun _ _ => rfl }
    let φ₀ : ChuHom C D := (eD.invHom.comp inc).comp eC.toHom
    refine ⟨φ₀, fun φ => ?_⟩
    let f : D.Env := eD.toHom.h (eC.invHom.h (φ.h PUnit.unit))
    refine ⟨ChuHom.toBot f, ?_⟩
    intro a u
    cases u
    change C.eval a (eC.toHom.h (eD.invHom.h f)) = φ.g a
    have h1 : φ.g a = C.eval a (φ.h PUnit.unit) := (φ.comm a PUnit.unit).symm
    have hC_l := ChuHom.homotopic_id_iff_h.mp eC.left_homotopy a (φ.h PUnit.unit)
    change C.eval a (eC.toHom.h (eC.invHom.h (φ.h PUnit.unit))) = C.eval a (φ.h PUnit.unit) at hC_l
    have hD_r := ChuHom.homotopic_id_iff_h.mp eD.right_homotopy
      (eC.toHom.g a).1 (eC.invHom.h (φ.h PUnit.unit))
    change p (eC.toHom.g a).1 (eD.invHom.h f) = p (eC.toHom.g a).1 (eC.invHom.h (φ.h PUnit.unit))
      at hD_r
    rw [h1, ← hC_l, eC.toHom.comm, eC.toHom.comm]
    exact hD_r
  · rintro ⟨φ₀, hcat⟩
    classical
    let S : Set D.Agent := Set.range φ₀.g
    let DX := D.restrictAgent S
    have hC : C ≃ᶜ DX := by
      let φ₁ : ChuHom C DX :=
        { g := fun a => ⟨φ₀.g a, a, rfl⟩
          h := φ₀.h
          comm := fun a f => φ₀.comm a f }
      let g₂ : S → C.Agent := fun s => Classical.choose s.2
      have hg₂ : ∀ s : S, φ₀.g (g₂ s) = s.1 := fun s => Classical.choose_spec s.2
      let h₂ : C.Env → D.Env := fun e =>
        (Classical.choose (hcat (ChuHom.toBot e))).h PUnit.unit
      have hh₂ : ∀ (a : C.Agent) (e : C.Env),
          C.eval a (φ₀.h (h₂ e)) = C.eval a e := fun a e => by
        exact Classical.choose_spec (hcat (ChuHom.toBot e)) a PUnit.unit
      let φ₂ : ChuHom DX C :=
        { g := g₂
          h := h₂
          comm := fun s e => by
            change D.eval s.1 (h₂ e) = C.eval (g₂ s) e
            rw [← hg₂ s, ← φ₀.comm (g₂ s) (h₂ e), hh₂ (g₂ s) e] }
      refine ⟨⟨φ₁, φ₂, ?_, ?_⟩⟩
      · exact ChuHom.homotopic_id_iff_g.mpr fun a e => by
          change C.eval (g₂ ⟨φ₀.g a, a, rfl⟩) e = C.eval a e
          rw [← hh₂ (g₂ ⟨φ₀.g a, a, rfl⟩) e, φ₀.comm, hg₂ ⟨φ₀.g a, a, rfl⟩, ← φ₀.comm, hh₂ a e]
      · exact ChuHom.homotopic_id_iff_g.mpr fun s f => by
          change D.eval (φ₀.g (g₂ s)) f = D.eval s.1 f
          rw [hg₂ s]
    exact ⟨D.Agent, D.Env, S, D.eval, hC, FrameEquiv.refl D⟩

theorem IsAddSubagent.toSubagent {C D : CartesianFrame W} (h : C ◁₊ D) : C ◁ᶜ D := by
  rcases isAddSubagent_iff_curry.mp h with ⟨M, _, hC⟩
  exact isSubagent_iff_curry.mpr ⟨M, hC⟩

theorem IsAddSubagent.trans {C₀ C₁ C₂ : CartesianFrame W}
    (h₁ : C₀ ◁₊ C₁) (h₂ : C₁ ◁₊ C₂) : C₀ ◁₊ C₂ := by
  rw [isAddSubagent_iff_cat] at h₁ h₂ ⊢
  rcases h₁ with ⟨φ₀, hφ₀⟩
  rcases h₂ with ⟨ψ₀, hψ₀⟩
  refine ⟨ψ₀.comp φ₀, fun φ => ?_⟩
  rcases hφ₀ φ with ⟨φ₁, hhom₁⟩
  rcases hψ₀ φ₁ with ⟨φ₂, hhom₂⟩
  exact ⟨φ₂, hhom₁.trans (ChuHom.Homotopic.comp hhom₂ (ChuHom.Homotopic.refl φ₀))⟩

/-! ## Multiplicative Subagent (`◁ₓ`) -/

/-- **Multiplicative subagent** (`C ◁ₓ D`, sub-environment definition): `C` is a subagent of `D`
and `D*` is a subagent of `C*` (`C ◁ᶜ D ∧ D* ◁ᶜ C*`). -/
def IsMulSubagent (C D : CartesianFrame W) : Prop :=
  (C ◁ᶜ D) ∧ (D.dual ◁ᶜ C.dual)

scoped infix:50 " ◁ₓ " => CartesianFrame.IsMulSubagent

/-- Categorical definition of multiplicative subagent. -/
def IsMulSubagentCat (C D : CartesianFrame W) : Prop :=
  IsSubagentCat C D ∧
  ∀ ψ : ChuHom (oneFrame W) D, ∃ (ψ₀ : ChuHom (oneFrame W) C) (ψ₁ : ChuHom C D),
    ψ = ψ₁.comp ψ₀

/-- Externalizing definition of multiplicative subagent: `C ≃ᶜ (X, Y × Z, p)` and
`D ≃ᶜ (X × Y, Z, p)` for some `p : X → Y → Z → W`. -/
def IsMulSubagentExt (C D : CartesianFrame W) : Prop :=
  ∃ (X Y Z : Type) (p : X → Y → Z → W),
    (C ≃ᶜ ⟨X, Y × Z, fun x yz => p x yz.1 yz.2⟩) ∧
    (D ≃ᶜ ⟨X × Y, Z, fun xy z => p xy.1 xy.2 z⟩)

/-- Currying definition of multiplicative subagent: `C ≃ᶜ D°(M)` with `M.image = Set.univ`. -/
def IsMulSubagentCurry (C D : CartesianFrame W) : Prop :=
  ∃ M : CartesianFrame D.Agent, M.image = Set.univ ∧ (C ≃ᶜ curry D M)

theorem IsMulSubagent.refl (C : CartesianFrame W) : C ◁ₓ C :=
  ⟨IsSubagent.refl C, IsSubagent.refl C.dual⟩

theorem IsMulSubagent.trans {C₀ C₁ C₂ : CartesianFrame W}
    (h₁ : C₀ ◁ₓ C₁) (h₂ : C₁ ◁ₓ C₂) : C₀ ◁ₓ C₂ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

theorem IsMulSubagent.dual {C D : CartesianFrame W} (h : C ◁ₓ D) : D.dual ◁ₓ C.dual := by
  refine ⟨h.2, ?_⟩
  rw [dual_dual, dual_dual]
  exact h.1

theorem IsMulSubagent.congr {C₀ C₁ D₀ D₁ : CartesianFrame W}
    (hC : C₀ ≃ᶜ C₁) (hD : D₀ ≃ᶜ D₁) (h : C₀ ◁ₓ D₀) : C₁ ◁ₓ D₁ :=
  ⟨h.1.congr hC hD, h.2.congr hD.dual.symm hC.dual.symm⟩

/-- Equivalence of sub-environment and categorical definitions of multiplicative subagent. -/
theorem isMulSubagent_iff_cat {C D : CartesianFrame W} :
    (C ◁ₓ D) ↔ IsMulSubagentCat C D := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨isSubagent_iff_cat.mp h1, fun ψ => ?_⟩
    rcases isSubagent_iff_cat.mp h2 ψ.dual with ⟨ξ, χ, hcomp⟩
    refine ⟨χ.dual, ξ.dual, ?_⟩
    ext x
    · exact congrFun (congrArg ChuHom.h hcomp) x
    · exact congrFun (congrArg ChuHom.g hcomp) x
  · rintro ⟨h1, h2⟩
    refine ⟨isSubagent_iff_cat.mpr h1, isSubagent_iff_cat.mpr fun φ => ?_⟩
    rcases h2 φ.dual with ⟨ψ₀, ψ₁, hcomp⟩
    refine ⟨ψ₁.dual, ψ₀.dual, ?_⟩
    ext x
    · exact congrFun (congrArg ChuHom.h hcomp) x
    · exact congrFun (congrArg ChuHom.g hcomp) x

/-- Equivalence of sub-environment and externalizing definitions of multiplicative subagent. -/
theorem isMulSubagent_iff_ext {C D : CartesianFrame W} :
    (C ◁ₓ D) ↔ IsMulSubagentExt C D := by
  constructor
  · rintro ⟨hC, hD⟩
    classical
    let p : C.Agent → ChuHom C D → D.Env → W := fun a φ f => D.eval (φ.g a) f
    let CX : CartesianFrame W := ⟨C.Agent, ChuHom C D × D.Env, fun a φf => p a φf.1 φf.2⟩
    let DY : CartesianFrame W := ⟨C.Agent × ChuHom C D, D.Env, fun aφ f => p aφ.1 aφ.2 f⟩
    refine ⟨C.Agent, ChuHom C D, D.Env, p, ?_, ?_⟩
    · -- `C ≃ᶜ CX` using `hC : C ◁ᶜ D`
      let φ₀ : ChuHom C CX :=
        { g := id
          h := fun ⟨ξ, f⟩ => ξ.h f
          comm := fun a ⟨ξ, f⟩ => ξ.comm a f }
      let pickE : C.Env → ChuHom C D × D.Env := fun e =>
        (Classical.choose (hC e), Classical.choose (Classical.choose_spec (hC e)))
      have hpickE : ∀ e, (pickE e).1.h (pickE e).2 = e := fun e =>
        Classical.choose_spec (Classical.choose_spec (hC e))
      let φ₁ : ChuHom CX C :=
        { g := id
          h := pickE
          comm := fun a e => by
            change D.eval ((pickE e).1.g a) (pickE e).2 = C.eval a e
            rw [← (pickE e).1.comm a (pickE e).2, hpickE e] }
      exact ⟨HomotopyEquiv.ofAgentInv φ₀ φ₁ (fun _ => rfl) (fun _ => rfl)⟩
    · -- `D ≃ᶜ DY` using `hD : D* ◁ᶜ C*`
      let pickA : D.Agent → C.Agent × ChuHom C D := fun b =>
        (Classical.choose (Classical.choose_spec (hD b)), (Classical.choose (hD b)).dual)
      have hpickA : ∀ b, (pickA b).2.g (pickA b).1 = b := fun b =>
        Classical.choose_spec (Classical.choose_spec (hD b))
      let ψ₀ : ChuHom D DY :=
        { g := pickA
          h := id
          comm := fun b f => by
            change D.eval b f = D.eval ((pickA b).2.g (pickA b).1) f
            rw [hpickA b] }
      let ψ₁ : ChuHom DY D :=
        { g := fun ⟨a, ξ⟩ => ξ.g a
          h := id
          comm := fun _ _ => rfl }
      exact ⟨HomotopyEquiv.ofEnvInv ψ₀ ψ₁ (fun _ => rfl) (fun _ => rfl)⟩
  · rintro ⟨X, Y, Z, p, hC, hD⟩
    let CX : CartesianFrame W := ⟨X, Y × Z, fun x yz => p x yz.1 yz.2⟩
    let DY : CartesianFrame W := ⟨X × Y, Z, fun xy z => p xy.1 xy.2 z⟩
    have hbase : CX ◁ₓ DY := by
      refine ⟨fun ⟨y, z⟩ => ?_, fun ⟨x, y⟩ => ?_⟩
      · exact ⟨{ g := fun x => (x, y), h := fun z' => (y, z'), comm := fun _ _ => rfl }, z, rfl⟩
      · exact ⟨{ g := fun z => (y, z), h := fun x' => (x', y), comm := fun _ _ => rfl }, x, rfl⟩
    exact hbase.congr hC.symm hD.symm

/-- Equivalence of externalizing and currying definitions of multiplicative subagent
(including all degenerate empty-agent frames). -/
theorem isMulSubagent_iff_curry {C D : CartesianFrame W} :
    (C ◁ₓ D) ↔ IsMulSubagentCurry C D := by
  rw [isMulSubagent_iff_ext]
  constructor
  · rintro ⟨X, Y, Z, p, hC, ⟨eD⟩⟩
    classical
    by_cases hB : Nonempty D.Agent
    · rcases hB with ⟨b₀⟩
      let M : CartesianFrame D.Agent :=
        { Agent := X
          Env := Y × D.Agent
          eval := fun x ⟨y, b⟩ => if eD.toHom.g b = (x, y) then b else eD.invHom.g (x, y) }
      refine ⟨M, ?_, hC.trans ?_⟩
      · ext b
        simp only [Set.mem_univ, iff_true]
        refine ⟨(eD.toHom.g b).1, ((eD.toHom.g b).2, b), ?_⟩
        simp [M]
      · have hMeval : ∀ x y b f, D.eval (M.eval x (y, b)) f = p x y (eD.invHom.h f) := by
          intro x y b f
          simp only [M]
          split_ifs with heq
          · have hl := ChuHom.homotopic_id_iff_g.mp eD.left_homotopy b f
            change D.eval (eD.invHom.g (eD.toHom.g b)) f = D.eval b f at hl
            rw [← hl, heq, ← eD.invHom.comm]
          · exact (eD.invHom.comm (x, y) f).symm
        let CX : CartesianFrame W := ⟨X, Y × Z, fun x yz => p x yz.1 yz.2⟩
        let φ : ChuHom CX (curry D M) :=
          { g := id
            h := fun ⟨⟨y, _⟩, f⟩ => (y, eD.invHom.h f)
            comm := fun x ⟨⟨y, b⟩, f⟩ => (hMeval x y b f).symm }
        let ψ : ChuHom (curry D M) CX :=
          { g := id
            h := fun ⟨y, z⟩ => ((y, b₀), eD.toHom.h z)
            comm := fun x ⟨y, z⟩ =>
              (hMeval x y b₀ (eD.toHom.h z)).trans
                (ChuHom.homotopic_id_iff_h.mp eD.right_homotopy (x, y) z) }
        exact ⟨HomotopyEquiv.ofAgentInv φ ψ (fun _ => rfl) (fun _ => rfl)⟩
    · -- Degenerate case: `D.Agent` is empty, so `X × Y` is also empty (via `eD.invHom.g`).
      have hBe : IsEmpty D.Agent := not_nonempty_iff.mp hB
      have hXY : IsEmpty (X × Y) := ⟨fun xy => hBe.elim (eD.invHom.g xy)⟩
      let M : CartesianFrame D.Agent :=
        { Agent := X
          Env := Y
          eval := fun x y => hXY.elim (x, y) }
      refine ⟨M, ?_, hC.trans ?_⟩
      · ext b; exact hBe.elim b
      · let CX : CartesianFrame W := ⟨X, Y × Z, fun x yz => p x yz.1 yz.2⟩
        let φ : ChuHom CX (curry D M) :=
          { g := id
            h := fun ⟨y, f⟩ => (y, eD.invHom.h f)
            comm := fun x ⟨y, _⟩ => hXY.elim (x, y) }
        let ψ : ChuHom (curry D M) CX :=
          { g := id
            h := fun ⟨y, z⟩ => (y, eD.toHom.h z)
            comm := fun x ⟨y, _⟩ => hXY.elim (x, y) }
        exact ⟨HomotopyEquiv.ofAgentInv φ ψ (fun _ => rfl) (fun _ => rfl)⟩
  · rintro ⟨M, hMimg, hC⟩
    classical
    refine ⟨M.Agent, M.Env, D.Env, fun x y f => D.eval (M.eval x y) f, hC, ?_⟩
    let DY : CartesianFrame W := ⟨M.Agent × M.Env, D.Env, fun xy f => D.eval (M.eval xy.1 xy.2) f⟩
    have hsurj : ∀ b : D.Agent, ∃ xy : M.Agent × M.Env, M.eval xy.1 xy.2 = b := fun b => by
      have hb : b ∈ M.image := hMimg.symm ▸ Set.mem_univ b
      rcases hb with ⟨x, y, hxy⟩
      exact ⟨(x, y), hxy⟩
    let φ : ChuHom D DY :=
      { g := fun b => Classical.choose (hsurj b)
        h := id
        comm := fun b f => by
          change D.eval b f = D.eval (M.eval (Classical.choose (hsurj b)).1
            (Classical.choose (hsurj b)).2) f
          rw [Classical.choose_spec (hsurj b)] }
    let ψ : ChuHom DY D :=
      { g := fun xy => M.eval xy.1 xy.2
        h := id
        comm := fun _ _ => rfl }
    exact ⟨HomotopyEquiv.ofEnvInv φ ψ (fun _ => rfl) (fun _ => rfl)⟩

/-! ## The Subagent Decomposition Theorem -/

/-- **Subagent Decomposition Theorem** (Garrabrant–Herrmann–Lopez-Wild, arXiv:2109.10996):
`C` is a subagent of `D` if and only if there exists an intermediate frame `M` such that
`C ◁ₓ M ◁₊ D` (every subagent factors into a multiplicative externalization followed by
an additive commitment). -/
theorem subagent_iff_exists_mul_add {C D : CartesianFrame W} :
    (C ◁ᶜ D) ↔ ∃ M : CartesianFrame W, (C ◁ₓ M) ∧ (M ◁₊ D) := by
  constructor
  · intro hsub
    rcases isSubagent_iff_curry.mp hsub with ⟨Z, hZ⟩
    let S : Set D.Agent := Z.image
    let M : CartesianFrame W := D.restrictAgent S
    refine ⟨M, ?_, D.restrictAgent_isAddSubagent S⟩
    rw [isMulSubagent_iff_curry]
    let Z' : CartesianFrame M.Agent :=
      { Agent := Z.Agent
        Env := Z.Env
        eval := fun x y => ⟨Z.eval x y, x, y, rfl⟩ }
    refine ⟨Z', ?_, hZ⟩
    ext b
    constructor
    · intro _; trivial
    · intro _
      rcases b.2 with ⟨x, y, hxy⟩
      exact ⟨x, y, Subtype.ext hxy⟩
  · rintro ⟨M, hmul, hadd⟩
    exact hmul.1.trans hadd.toSubagent

/-! ## Externalization, Internalization, and Time Monotonicity -/

/-- The quotient section type `A / B` of choice functions selecting one agent from each
equivalence class of a partition `P : Setoid C.Agent`. -/
def AgentSection (C : CartesianFrame W) (P : Setoid C.Agent) : Type :=
  {q : Quotient P → C.Agent // ∀ b : Quotient P, Quotient.mk P (q b) = b}

/-- **Externalization** `External^P(C)`: moves the choice of `P`-equivalence class across the
Cartesian boundary into the environment, leaving the agent to choose within each class. -/
def externalPart (C : CartesianFrame W) (P : Setoid C.Agent) : CartesianFrame W where
  Agent := AgentSection C P
  Env := Quotient P × C.Env
  eval q be := C.eval (q.1 be.1) be.2

/-- **Internalization** `Internal^Q(C)`: dual of externalization, moving a partition of the
environment into the agent. -/
def internalPart (C : CartesianFrame W) (Q : Setoid C.Env) : CartesianFrame W :=
  (externalPart C.dual Q).dual

/-- `External^P(C) ◁ₓ C` for every partition `P` of `C.Agent`. -/
theorem externalPart_isMulSubagent (C : CartesianFrame W) (P : Setoid C.Agent) :
    externalPart C P ◁ₓ C := by
  classical
  rw [isMulSubagent_iff_ext]
  refine ⟨AgentSection C P, Quotient P, C.Env, fun q b e => C.eval (q.1 b) e,
    FrameEquiv.refl _, ?_⟩
  let DY : CartesianFrame W :=
    ⟨AgentSection C P × Quotient P, C.Env, fun qb e => C.eval (qb.1.1 qb.2) e⟩
  let pickSec : C.Agent → AgentSection C P := fun a =>
    ⟨fun b => if h : b = Quotient.mk P a then a else b.out, fun b => by
      dsimp only
      split_ifs with h
      · exact h.symm
      · exact Quotient.out_eq b⟩
  let φ : ChuHom C DY :=
    { g := fun a => (pickSec a, Quotient.mk P a)
      h := id
      comm := fun a e => by
        change C.eval a e = C.eval ((pickSec a).1 (Quotient.mk P a)) e
        simp [pickSec] }
  let ψ : ChuHom DY C :=
    { g := fun qb => qb.1.1 qb.2
      h := id
      comm := fun _ _ => rfl }
  exact ⟨HomotopyEquiv.ofEnvInv φ ψ (fun _ => rfl) (fun _ => rfl)⟩

/-- `C ◁ₓ Internal^Q(C)` for every partition `Q` of `C.Env`. -/
theorem internalPart_isMulSubagent (C : CartesianFrame W) (Q : Setoid C.Env) :
    C ◁ₓ internalPart C Q := by
  have h := (externalPart_isMulSubagent C.dual Q).dual
  simpa only [internalPart, dual_dual] using h

/-- Equivalence relation on `C.Agent` induced by a world-partition `u : W → U`:
two agents are equivalent iff they produce the same `u`-cell against every environment. -/
def worldAgentSetoid (C : CartesianFrame W) (u : W → U) : Setoid C.Agent where
  r a₁ a₂ := ∀ e : C.Env, u (C.eval a₁ e) = u (C.eval a₂ e)
  iseqv :=
    ⟨fun _ _ => rfl,
     fun h e => (h e).symm,
     fun h₁ h₂ e => (h₁ e).trans (h₂ e)⟩

/-- **World Externalization** `External_u(C)` (Garrabrant's multiplicative time operator):
externalizes the agent's control over the world-partition `u : W → U`. -/
def externalWorld (C : CartesianFrame W) (u : W → U) : CartesianFrame W :=
  externalPart C (worldAgentSetoid C u)

/-- World partition `u : W → U` **refines** `v : W → V` (later time vs. earlier time)
if `v` factors through `u`. -/
def Refines (u : W → U) (v : W → V) : Prop :=
  ∃ f : U → V, ∀ w : W, f (u w) = v w

/-- **Multiplicative Time Nesting Lemma** (Garrabrant, *Time in Cartesian Frames*):
if partition `u` refines partition `v`, then `External_u(C) ◁ₓ External_v(C)`. -/
theorem externalWorld_isMulSubagent_of_refines (C : CartesianFrame W)
    {u : W → U} {v : W → V} (href : Refines u v) :
    externalWorld C u ◁ₓ externalWorld C v := by
  classical
  rcases href with ⟨f, hf⟩
  let PU := worldAgentSetoid C u
  let PV := worldAgentSetoid C v
  have hsub : ∀ {a₁ a₂}, PU.r a₁ a₂ → PV.r a₁ a₂ := fun ha e => by
    rw [← hf, ← hf, ha e]
  let proj : Quotient PU → Quotient PV :=
    Quotient.lift (Quotient.mk PV) fun _ _ h => Quotient.sound (hsub h)
  let Y : Type := {y : Quotient PV → Quotient PU // ∀ b, proj (y b) = b}
  let p : AgentSection C PU → Y → (Quotient PV × C.Env) → W :=
    fun x y be => C.eval (x.1 (y.1 be.1)) be.2
  rw [isMulSubagent_iff_ext]
  refine ⟨AgentSection C PU, Y, Quotient PV × C.Env, p, ?_, ?_⟩
  · -- Show `External_u(C) ≃ᶜ (X, Y × Z, p)`
    let RHS : CartesianFrame W :=
      ⟨AgentSection C PU, Y × (Quotient PV × C.Env), fun x yz => p x yz.1 yz.2⟩
    have hproj_surj : ∀ b : Quotient PV, ∃ bu : Quotient PU, proj bu = b := fun b =>
      Quotient.inductionOn b fun a => ⟨Quotient.mk PU a, rfl⟩
    let φ : ChuHom (externalWorld C u) RHS :=
      { g := id
        h := fun ⟨y, ⟨b, e⟩⟩ => (y.1 b, e)
        comm := fun _ _ => rfl }
    let mkY : Quotient PU → Y := fun bu =>
      ⟨fun b => if b = proj bu then bu else Classical.choose (hproj_surj b), fun b => by
        dsimp only
        split_ifs with hb
        · exact hb.symm
        · exact Classical.choose_spec (hproj_surj b)⟩
    let ψ : ChuHom RHS (externalWorld C u) :=
      { g := id
        h := fun ⟨bu, e⟩ => (mkY bu, (proj bu, e))
        comm := fun x ⟨bu, e⟩ => by
          change C.eval (x.1 ((mkY bu).1 (proj bu))) e = C.eval (x.1 bu) e
          simp [mkY] }
    exact ⟨HomotopyEquiv.ofAgentInv φ ψ (fun _ => rfl) (fun _ => rfl)⟩
  · -- Show `External_v(C) ≃ᶜ (X × Y, Z, p)`
    let RHS : CartesianFrame W :=
      ⟨AgentSection C PU × Y, Quotient PV × C.Env, fun xy be => p xy.1 xy.2 be⟩
    let mkSec : AgentSection C PV → AgentSection C PU := fun q =>
      ⟨fun bu => if h : Quotient.mk PU (q.1 (proj bu)) = bu then q.1 (proj bu) else bu.out,
       fun bu => by
        dsimp only
        split_ifs with h
        · exact h
        · exact Quotient.out_eq bu⟩
    let mkYFromQ : AgentSection C PV → Y := fun q =>
      ⟨fun b => Quotient.mk PU (q.1 b), fun b => by
        change Quotient.mk PV (q.1 b) = b
        exact q.2 b⟩
    let φ : ChuHom (externalWorld C v) RHS :=
      { g := fun q => (mkSec q, mkYFromQ q)
        h := id
        comm := fun q ⟨b, e⟩ => by
          change C.eval (q.1 b) e = C.eval ((mkSec q).1 (Quotient.mk PU (q.1 b))) e
          have hp : proj (Quotient.mk PU (q.1 b)) = b := q.2 b
          simp [mkSec, hp] }
    let ψ : ChuHom RHS (externalWorld C v) :=
      { g := fun ⟨x, y⟩ => ⟨fun b => x.1 (y.1 b), fun b => by
          have hx : Quotient.mk PU (x.1 (y.1 b)) = y.1 b := x.2 (y.1 b)
          have hpx : proj (Quotient.mk PU (x.1 (y.1 b))) = proj (y.1 b) := congrArg proj hx
          exact hpx.trans (y.2 b)⟩
        h := id
        comm := fun _ _ => rfl }
    exact ⟨HomotopyEquiv.ofEnvInv φ ψ (fun _ => rfl) (fun _ => rfl)⟩

/-- Helper: whenever `C ≃ᶜ (X, Y × Z, p)` and `D ≃ᶜ (X × Y, Z, p)` with `Y` nonempty,
`Ensure C ⊆ Ensure D`. -/
theorem ensure_subset_of_ext {C D : CartesianFrame W} {X Y Z : Type} {p : X → Y → Z → W}
    (hY : Nonempty Y)
    (hC : C ≃ᶜ ⟨X, Y × Z, fun x yz => p x yz.1 yz.2⟩)
    (hD : D ≃ᶜ ⟨X × Y, Z, fun xy z => p xy.1 xy.2 z⟩) :
    Ensure C ⊆ Ensure D := by
  rw [ensure_eq_of_equiv hC, ensure_eq_of_equiv hD]
  rintro S hS
  rcases mem_ensure_iff.mp hS with ⟨x, hx⟩
  rcases hY with ⟨y₀⟩
  exact mem_ensure_iff.mpr ⟨(x, y₀), fun z => hx (y₀, z)⟩

/-- **Controllables Decrease Over Time (Ensurables)** (Garrabrant, *Time in Cartesian Frames*):
if world-partition `u` refines `v`, then `Ensure (External_u C) ⊆ Ensure (External_v C)`. -/
theorem ensure_externalWorld_anti (C : CartesianFrame W)
    {u : W → U} {v : W → V} (href : Refines u v) :
    Ensure (externalWorld C u) ⊆ Ensure (externalWorld C v) := by
  classical
  rcases href with ⟨f, hf⟩
  let PU := worldAgentSetoid C u
  let PV := worldAgentSetoid C v
  have hsub : ∀ {a₁ a₂}, PU.r a₁ a₂ → PV.r a₁ a₂ := fun ha e => by
    rw [← hf, ← hf, ha e]
  let proj : Quotient PU → Quotient PV :=
    Quotient.lift (Quotient.mk PV) fun _ _ h => Quotient.sound (hsub h)
  have hproj_surj : ∀ b : Quotient PV, ∃ bu : Quotient PU, proj bu = b := fun b =>
    Quotient.inductionOn b fun a => ⟨Quotient.mk PU a, rfl⟩
  let y₀ : Quotient PV → Quotient PU := fun b => Classical.choose (hproj_surj b)
  have hy₀ : ∀ b, proj (y₀ b) = b := fun b => Classical.choose_spec (hproj_surj b)
  intro S hS
  rcases mem_ensure_iff.mp hS with ⟨qU, hqU⟩
  refine mem_ensure_iff.mpr ⟨⟨fun b => qU.1 (y₀ b), fun b => ?_⟩, fun ⟨b, e⟩ => hqU (y₀ b, e)⟩
  have h1 : Quotient.mk PU (qU.1 (y₀ b)) = y₀ b := qU.2 (y₀ b)
  have h2 : proj (Quotient.mk PU (qU.1 (y₀ b))) = proj (y₀ b) := congrArg proj h1
  exact h2.trans (hy₀ b)

/-- **Controllables Decrease Over Time** (Garrabrant, *Time in Cartesian Frames*):
if world-partition `u` refines `v`, then `Ctrl (External_u C) ⊆ Ctrl (External_v C)`. -/
theorem ctrl_externalWorld_anti (C : CartesianFrame W)
    {u : W → U} {v : W → V} (href : Refines u v) :
    Ctrl (externalWorld C u) ⊆ Ctrl (externalWorld C v) := by
  intro S hS
  rcases mem_ctrl_iff.mp hS with ⟨hE, hP⟩
  exact mem_ctrl_iff.mpr ⟨ensure_externalWorld_anti C href hE, ensure_externalWorld_anti C href hP⟩

/-- **Observables Increase Over Time** (Garrabrant, *Time in Cartesian Frames*):
if world-partition `u` refines `v`, then `Obs (External_v C) ⊆ Obs (External_u C)`. -/
theorem obs_externalWorld_mono (C : CartesianFrame W)
    {u : W → U} {v : W → V} (href : Refines u v) :
    Obs (externalWorld C v) ⊆ Obs (externalWorld C u) := by
  classical
  rw [obs_eq_obsMatrix, obs_eq_obsMatrix]
  rcases href with ⟨f, hf⟩
  let PU := worldAgentSetoid C u
  let PV := worldAgentSetoid C v
  have hsub : ∀ {a₁ a₂}, PU.r a₁ a₂ → PV.r a₁ a₂ := fun ha e => by
    rw [← hf, ← hf, ha e]
  let proj : Quotient PU → Quotient PV :=
    Quotient.lift (Quotient.mk PV) fun _ _ h => Quotient.sound (hsub h)
  intro S hS q₀ q₁
  -- For each `bu : Quotient PU`, lift `q₀.1 bu` and `q₁.1 bu` into sections of `PV`
  let liftV (a : C.Agent) : AgentSection C PV :=
    ⟨fun b => if h : b = Quotient.mk PV a then a else b.out, fun b => by
      dsimp only
      split_ifs with h
      · exact h.symm
      · exact Quotient.out_eq b⟩
  let chooseV (bu : Quotient PU) : AgentSection C PV :=
    Classical.choose (hS (liftV (q₀.1 bu)) (liftV (q₁.1 bu)))
  have hchooseV (bu : Quotient PU) :
      ∀ be : Quotient PV × C.Env,
        ((externalWorld C v).eval (chooseV bu) be ∈ S →
          (externalWorld C v).eval (chooseV bu) be =
            (externalWorld C v).eval (liftV (q₀.1 bu)) be) ∧
        ((externalWorld C v).eval (chooseV bu) be ∉ S →
          (externalWorld C v).eval (chooseV bu) be =
            (externalWorld C v).eval (liftV (q₁.1 bu)) be) :=
    Classical.choose_spec (hS (liftV (q₀.1 bu)) (liftV (q₁.1 bu)))
  have hlift0 (bu : Quotient PU) : (liftV (q₀.1 bu)).1 (proj bu) = q₀.1 bu := by
    have hq : Quotient.mk PV (q₀.1 bu) = proj bu := by
      have h1 : Quotient.mk PU (q₀.1 bu) = bu := q₀.2 bu
      exact (congrArg proj h1)
    simp [liftV, hq]
  have hlift1 (bu : Quotient PU) : (liftV (q₁.1 bu)).1 (proj bu) = q₁.1 bu := by
    have hq : Quotient.mk PV (q₁.1 bu) = proj bu := by
      have h1 : Quotient.mk PU (q₁.1 bu) = bu := q₁.2 bu
      exact (congrArg proj h1)
    simp [liftV, hq]
  let q₂ : AgentSection C PU :=
    ⟨fun bu => (chooseV bu).1 (proj bu), fun bu => by
      have h01 : PU.r (q₁.1 bu) (q₀.1 bu) := Quotient.exact ((q₁.2 bu).trans (q₀.2 bu).symm)
      have h20 : PU.r ((chooseV bu).1 (proj bu)) (q₀.1 bu) := fun e => by
        have hspec := hchooseV bu (proj bu, e)
        by_cases hmem : C.eval ((chooseV bu).1 (proj bu)) e ∈ S
        · have heq := hspec.1 hmem
          change C.eval ((chooseV bu).1 (proj bu)) e = C.eval ((liftV (q₀.1 bu)).1 (proj bu)) e
            at heq
          rw [heq, hlift0 bu]
        · have heq := hspec.2 hmem
          change C.eval ((chooseV bu).1 (proj bu)) e = C.eval ((liftV (q₁.1 bu)).1 (proj bu)) e
            at heq
          rw [heq, hlift1 bu, h01 e]
      exact (Quotient.sound h20).trans (q₀.2 bu)⟩
  refine ⟨q₂, fun ⟨bu, e⟩ => ?_⟩
  have hspec := hchooseV bu (proj bu, e)
  constructor
  · intro hmem
    have heq := hspec.1 hmem
    change C.eval ((chooseV bu).1 (proj bu)) e = C.eval ((liftV (q₀.1 bu)).1 (proj bu)) e at heq
    exact heq.trans (congrArg (fun a => C.eval a e) (hlift0 bu))
  · intro hnot
    have heq := hspec.2 hnot
    change C.eval ((chooseV bu).1 (proj bu)) e = C.eval ((liftV (q₁.1 bu)).1 (proj bu)) e at heq
    exact heq.trans (congrArg (fun a => C.eval a e) (hlift1 bu))

end CartesianFrame

end Rati.Cartesian
