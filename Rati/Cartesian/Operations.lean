import Rati.Cartesian.Frames
import Mathlib.Logic.Equiv.Basic

/-!
# Linear Logic Operations, Controllables, and Observables on Cartesian Frames

This module formalizes the star-autonomous (`Chu(W)`) algebra and controllability/observability
theory from Garrabrant's *Cartesian Frames* sequence:

- **Additive operations**:
  - Coproduct `sumFrame` (`C ⊕ᶜ D`) with initial unit `0` (`zeroFrame`).
  - Product `prodFrame` (`C &ᶜ D`) with terminal unit `⊤` (`topFrame`).
  - Exact De Morgan duality `(C ⊕ᶜ D).dual = C.dual &ᶜ D.dual`.
- **Multiplicative operations**:
  - Tensor `tensorFrame` (`C ⊗ᶜ D`) with unit `1` (`oneFrame`): commutativity, associativity,
    distributivity over `⊕ᶜ`, congruence under `≃ᶜ`, and disjointness (`Ensure C ∩ Prevent D ≠ ∅ →
    C ⊗ᶜ D ≃ᶜ ⊤`).
  - Par `parFrame` (`C ⅋ᶜ D := (C* ⊗ᶜ D*)*`) with unit `⊥` (`botFrame`).
  - Lollipop `lollipop` (`C ⊸ᶜ D`): internal hom / "role with a `C`-shaped hole", with
    `C ⊸ᶜ D ≅ C* ⅋ᶜ D`, `1 ⊸ᶜ C ≅ C`, and `C ⊸ᶜ ⊥ ≅ C*`.
- **Controllables & Observables**:
  - `Ensure`, `Prevent`, `Ctrl` (categorical & matrix characterizations, monotonicity, `&ᶜ`/`⊕ᶜ`).
  - `Obs` (categorical `C ≃ᶜ C₀ &ᶜ C₁` definition) & `ObsMatrix` (conditional policy `if(S, a₀, a₁)`
    definition) with full equivalence theorem `obs_eq_obsMatrix`.
  - **Incompatibility Theorem**: `¬(C ≃ᶜ ⊤) → Ctrl C ∩ Obs C = ∅`.
-/

namespace Rati.Cartesian

open scoped Rati.Cartesian

namespace CartesianFrame

variable {W : Type}

/-! ## Additive Operations (`⊕ᶜ` and `&ᶜ`) -/

/-- Additive sum (categorical coproduct) `C ⊕ᶜ D`: the agent chooses whether to play in `C` or `D`,
while the environment prepares a response for both. -/
def sumFrame (C D : CartesianFrame W) : CartesianFrame W where
  Agent := C.Agent ⊕ D.Agent
  Env := C.Env × D.Env
  eval
    | Sum.inl a, (e, _) => C.eval a e
    | Sum.inr b, (_, f) => D.eval b f

/-- Additive product (categorical product) `C &ᶜ D`: the environment chooses whether to play in
`C` or `D`, while the agent prepares a policy for both. -/
def prodFrame (C D : CartesianFrame W) : CartesianFrame W where
  Agent := C.Agent × D.Agent
  Env := C.Env ⊕ D.Env
  eval
    | (a, _), Sum.inl e => C.eval a e
    | (_, b), Sum.inr f => D.eval b f

scoped infixl:65 " ⊕ᶜ " => CartesianFrame.sumFrame
scoped infixl:65 " &ᶜ " => CartesianFrame.prodFrame

@[simp] theorem sumFrame_dual (C D : CartesianFrame W) :
    (C ⊕ᶜ D).dual = C.dual &ᶜ D.dual := by
  unfold sumFrame prodFrame dual
  congr 1; funext x y
  cases y <;> rfl

@[simp] theorem prodFrame_dual (C D : CartesianFrame W) :
    (C &ᶜ D).dual = C.dual ⊕ᶜ D.dual := by
  unfold sumFrame prodFrame dual
  congr 1; funext x y
  cases x <;> rfl

/-- Left coproduct injection `C → C ⊕ᶜ D`. -/
def inlHom (C D : CartesianFrame W) : ChuHom C (C ⊕ᶜ D) where
  g := Sum.inl
  h := Prod.fst
  comm _ _ := rfl

/-- Right coproduct injection `D → C ⊕ᶜ D`. -/
def inrHom (C D : CartesianFrame W) : ChuHom D (C ⊕ᶜ D) where
  g := Sum.inr
  h := Prod.snd
  comm _ _ := rfl

/-- Universal copairing `C ⊕ᶜ D → X` from `φ : C → X` and `ψ : D → X`. -/
def sumDesc {C D X : CartesianFrame W} (φ : ChuHom C X) (ψ : ChuHom D X) :
    ChuHom (C ⊕ᶜ D) X where
  g := Sum.elim φ.g ψ.g
  h x := (φ.h x, ψ.h x)
  comm a x := by
    cases a with
    | inl a => exact φ.comm a x
    | inr b => exact ψ.comm b x

@[simp] theorem sumDesc_inl {C D X : CartesianFrame W} (φ : ChuHom C X) (ψ : ChuHom D X) :
    (sumDesc φ ψ).comp (inlHom C D) = φ := rfl

@[simp] theorem sumDesc_inr {C D X : CartesianFrame W} (φ : ChuHom C X) (ψ : ChuHom D X) :
    (sumDesc φ ψ).comp (inrHom C D) = ψ := rfl

theorem sumDesc_unique {C D X : CartesianFrame W} {φ : ChuHom C X} {ψ : ChuHom D X}
    {χ : ChuHom (C ⊕ᶜ D) X}
    (hL : χ.comp (inlHom C D) = φ) (hR : χ.comp (inrHom C D) = ψ) :
    χ = sumDesc φ ψ := by
  ext x
  · cases x with
    | inl a => exact congrFun (congrArg ChuHom.g hL) a
    | inr b => exact congrFun (congrArg ChuHom.g hR) b
  · apply Prod.ext
    · exact congrFun (congrArg ChuHom.h hL) x
    · exact congrFun (congrArg ChuHom.h hR) x

/-- First product projection `C &ᶜ D → C`. -/
def fstHom (C D : CartesianFrame W) : ChuHom (C &ᶜ D) C where
  g := Prod.fst
  h := Sum.inl
  comm _ _ := rfl

/-- Second product projection `C &ᶜ D → D`. -/
def sndHom (C D : CartesianFrame W) : ChuHom (C &ᶜ D) D where
  g := Prod.snd
  h := Sum.inr
  comm _ _ := rfl

/-- Universal pairing `X → C &ᶜ D` from `φ : X → C` and `ψ : X → D`. -/
def prodLift {X C D : CartesianFrame W} (φ : ChuHom X C) (ψ : ChuHom X D) :
    ChuHom X (C &ᶜ D) where
  g x := (φ.g x, ψ.g x)
  h := Sum.elim φ.h ψ.h
  comm x e := by
    cases e with
    | inl e => exact φ.comm x e
    | inr f => exact ψ.comm x f

@[simp] theorem fst_prodLift {X C D : CartesianFrame W} (φ : ChuHom X C) (ψ : ChuHom X D) :
    (fstHom C D).comp (prodLift φ ψ) = φ := rfl

@[simp] theorem snd_prodLift {X C D : CartesianFrame W} (φ : ChuHom X C) (ψ : ChuHom X D) :
    (sndHom C D).comp (prodLift φ ψ) = ψ := rfl

theorem prodLift_unique {X C D : CartesianFrame W} {φ : ChuHom X C} {ψ : ChuHom X D}
    {χ : ChuHom X (C &ᶜ D)}
    (hL : (fstHom C D).comp χ = φ) (hR : (sndHom C D).comp χ = ψ) :
    χ = prodLift φ ψ := by
  ext x
  · apply Prod.ext
    · exact congrFun (congrArg ChuHom.g hL) x
    · exact congrFun (congrArg ChuHom.g hR) x
  · cases x with
    | inl e => exact congrFun (congrArg ChuHom.h hL) e
    | inr f => exact congrFun (congrArg ChuHom.h hR) f

/-- Functoriality of `⊕ᶜ` on morphisms. -/
def sumMap {C₀ C₁ D₀ D₁ : CartesianFrame W} (φ : ChuHom C₀ C₁) (ψ : ChuHom D₀ D₁) :
    ChuHom (C₀ ⊕ᶜ D₀) (C₁ ⊕ᶜ D₁) :=
  sumDesc ((inlHom C₁ D₁).comp φ) ((inrHom C₁ D₁).comp ψ)

/-- Functoriality of `&ᶜ` on morphisms. -/
def prodMap {C₀ C₁ D₀ D₁ : CartesianFrame W} (φ : ChuHom C₀ C₁) (ψ : ChuHom D₀ D₁) :
    ChuHom (C₀ &ᶜ D₀) (C₁ &ᶜ D₁) :=
  prodLift (φ.comp (fstHom C₀ D₀)) (ψ.comp (sndHom C₀ D₀))

theorem sumCongr {C₀ C₁ D₀ D₁ : CartesianFrame W} (hC : C₀ ≃ᶜ C₁) (hD : D₀ ≃ᶜ D₁) :
    (C₀ ⊕ᶜ D₀) ≃ᶜ (C₁ ⊕ᶜ D₁) := by
  rcases hC with ⟨eC⟩
  rcases hD with ⟨eD⟩
  refine ⟨⟨sumMap eC.toHom eD.toHom, sumMap eC.invHom eD.invHom, ?_, ?_⟩⟩
  · intro a e
    cases a with
    | inl a => exact eC.left_homotopy a e.1
    | inr b => exact eD.left_homotopy b e.2
  · intro a e
    cases a with
    | inl a => exact eC.right_homotopy a e.1
    | inr b => exact eD.right_homotopy b e.2

theorem prodCongr {C₀ C₁ D₀ D₁ : CartesianFrame W} (hC : C₀ ≃ᶜ C₁) (hD : D₀ ≃ᶜ D₁) :
    (C₀ &ᶜ D₀) ≃ᶜ (C₁ &ᶜ D₁) := by
  have h := (sumCongr hC.dual hD.dual).dual
  simpa only [sumFrame_dual, dual_dual] using h

/-- Commutativity of `⊕ᶜ`. -/
def sumComm (C D : CartesianFrame W) : ChuIso (C ⊕ᶜ D) (D ⊕ᶜ C) :=
  ChuIso.ofEquivs (Equiv.sumComm C.Agent D.Agent) (Equiv.prodComm D.Env C.Env) fun a ef => by
    cases a <;> rfl

/-- Commutativity of `&ᶜ`. -/
def prodComm (C D : CartesianFrame W) : ChuIso (C &ᶜ D) (D &ᶜ C) :=
  ChuIso.ofEquivs (Equiv.prodComm C.Agent D.Agent) (Equiv.sumComm D.Env C.Env) fun ab e => by
    cases e <;> rfl

/-- Right identity `C ⊕ᶜ 0 ≅ C`. -/
def sumZeroIso (C : CartesianFrame W) : ChuIso (C ⊕ᶜ zeroFrame W) C :=
  ChuIso.ofEquivs (Equiv.sumEmpty C.Agent PEmpty)
    ⟨fun e => (e, PUnit.unit), Prod.fst, fun _ => rfl, fun ⟨_, u⟩ => by cases u; rfl⟩
    fun a e => by cases a with | inl a => rfl | inr b => exact PEmpty.elim b

/-- Right identity `C &ᶜ ⊤ ≅ C`. -/
def prodTopIso (C : CartesianFrame W) : ChuIso (C &ᶜ topFrame W) C :=
  ChuIso.ofEquivs
    ⟨Prod.fst, fun a => (a, PUnit.unit), fun ⟨_, u⟩ => by cases u; rfl, fun _ => rfl⟩
    (Equiv.sumEmpty C.Env PEmpty).symm
    fun _ _ => rfl

/-- Left identity `⊤ &ᶜ C ≅ C`. -/
def topProdIso (C : CartesianFrame W) : ChuIso (topFrame W &ᶜ C) C :=
  (prodComm (topFrame W) C).trans (prodTopIso C)

/-- `⊤ &ᶜ ⊤ ≅ ⊤`. -/
def topProdTopIso : ChuIso (topFrame W &ᶜ topFrame W) (topFrame W) :=
  prodTopIso (topFrame W)

/-! ## Multiplicative Operations (`⊗ᶜ`, `⅋ᶜ`, and `⊸ᶜ`) -/

/-- Multiplicative tensor `C ⊗ᶜ D`: disjoint agents `C` and `D` working together as a team.
`Agent(C ⊗ D) = A × B`, `Env(C ⊗ D) = hom(C, D*)`. -/
def tensorFrame (C D : CartesianFrame W) : CartesianFrame W where
  Agent := C.Agent × D.Agent
  Env := ChuHom C D.dual
  eval ab φ := C.eval ab.1 (φ.h ab.2)

scoped infixl:70 " ⊗ᶜ " => CartesianFrame.tensorFrame

theorem tensorFrame_eval_right {C D : CartesianFrame W} (a : C.Agent) (b : D.Agent)
    (φ : ChuHom C D.dual) :
    (C ⊗ᶜ D).eval (a, b) φ = D.eval b (φ.g a) :=
  φ.comm a b

/-- Multiplicative par `C ⅋ᶜ D := (C* ⊗ᶜ D*)*` (De Morgan dual of tensor). -/
def parFrame (C D : CartesianFrame W) : CartesianFrame W :=
  (C.dual ⊗ᶜ D.dual).dual

scoped infixl:70 " ⅋ᶜ " => CartesianFrame.parFrame

@[simp] theorem parFrame_dual (C D : CartesianFrame W) :
    (C ⅋ᶜ D).dual = C.dual ⊗ᶜ D.dual :=
  dual_dual _

@[simp] theorem tensorFrame_dual (C D : CartesianFrame W) :
    (C ⊗ᶜ D).dual = C.dual ⅋ᶜ D.dual := by
  unfold parFrame; rw [dual_dual, dual_dual]

/-- Linear implication / lollipop `C ⊸ᶜ D`: "`D` with a `C`-shaped hole in it."
`Agent(C ⊸ D) = hom(C, D)`, `Env(C ⊸ D) = C.Agent × D.Env`. -/
def lollipop (C D : CartesianFrame W) : CartesianFrame W where
  Agent := ChuHom C D
  Env := C.Agent × D.Env
  eval φ af := C.eval af.1 (φ.h af.2)

scoped infixr:60 " ⊸ᶜ " => CartesianFrame.lollipop

/-- Commutativity of tensor: `C ⊗ᶜ D ≅ D ⊗ᶜ C`. -/
def tensorComm (C D : CartesianFrame W) : ChuIso (C ⊗ᶜ D) (D ⊗ᶜ C) :=
  ChuIso.ofEquivs (Equiv.prodComm C.Agent D.Agent)
    ⟨fun φ => ⟨φ.h, φ.g, fun a b => (φ.comm b a).symm⟩,
     fun ψ => ⟨ψ.h, ψ.g, fun b a => (ψ.comm a b).symm⟩,
     fun _ => rfl, fun _ => rfl⟩
    fun ⟨a, b⟩ φ => (φ.comm b a).symm

/-- Right unit of tensor: `C ⊗ᶜ 1 ≅ C`. -/
def tensorOneIso (C : CartesianFrame W) : ChuIso (C ⊗ᶜ oneFrame W) C :=
  ChuIso.ofEquivs
    ⟨Prod.fst, fun a => (a, PUnit.unit), fun ⟨_, u⟩ => by cases u; rfl, fun _ => rfl⟩
    ⟨fun e => ⟨fun a => C.eval a e, fun _ => e, fun _ _ => rfl⟩,
     fun φ => φ.h PUnit.unit,
     fun _ => rfl,
     fun φ => by
       apply ChuHom.ext
       · funext x; exact φ.comm x PUnit.unit
       · funext x; cases x; rfl⟩
    fun _ _ => rfl

/-- Left unit of tensor: `1 ⊗ᶜ C ≅ C`. -/
def oneTensorIso (C : CartesianFrame W) : ChuIso (oneFrame W ⊗ᶜ C) C :=
  (tensorComm (oneFrame W) C).trans (tensorOneIso C)

/-- Associativity of tensor: `(C₀ ⊗ᶜ C₁) ⊗ᶜ C₂ ≅ C₀ ⊗ᶜ (C₁ ⊗ᶜ C₂)`. -/
def tensorAssoc (C₀ C₁ C₂ : CartesianFrame W) :
    ChuIso ((C₀ ⊗ᶜ C₁) ⊗ᶜ C₂) (C₀ ⊗ᶜ (C₁ ⊗ᶜ C₂)) :=
  ChuIso.ofEquivs (Equiv.prodAssoc C₀.Agent C₁.Agent C₂.Agent)
    ⟨fun φ =>
      { g := fun ⟨a₀, a₁⟩ => (φ.g a₀).g a₁
        h := fun a₂ =>
          { g := fun a₀ => (φ.g a₀).h a₂
            h := fun a₁ => φ.h (a₁, a₂)
            comm := fun a₀ a₁ => φ.comm a₀ (a₁, a₂) }
        comm := fun ⟨a₀, a₁⟩ a₂ => (φ.comm a₀ (a₁, a₂)).trans ((φ.g a₀).comm a₁ a₂) },
     fun ψ =>
      { g := fun a₀ =>
          { g := fun a₁ => ψ.g (a₀, a₁)
            h := fun a₂ => (ψ.h a₂).g a₀
            comm := fun a₁ a₂ => ((ψ.h a₂).comm a₀ a₁).symm.trans (ψ.comm (a₀, a₁) a₂) }
        h := fun ⟨a₁, a₂⟩ => (ψ.h a₂).h a₁
        comm := fun a₀ ⟨a₁, a₂⟩ => (ψ.h a₂).comm a₀ a₁ },
     fun φ => by
       apply ChuHom.ext
       · funext a₀
         apply ChuHom.ext <;> rfl
       · funext ⟨a₁, a₂⟩; rfl,
     fun ψ => by
       apply ChuHom.ext
       · funext ⟨a₀, a₁⟩; rfl
       · funext a₂
         apply ChuHom.ext <;> rfl⟩
    fun ⟨⟨a₀, a₁⟩, a₂⟩ φ => rfl

/-- Tensor preserves homotopy equivalence in the left argument. -/
theorem tensorCongrLeft {C₀ C₁ : CartesianFrame W} (D : CartesianFrame W) (hC : C₀ ≃ᶜ C₁) :
    (C₀ ⊗ᶜ D) ≃ᶜ (C₁ ⊗ᶜ D) := by
  rcases hC with ⟨eC⟩
  let φ : ChuHom (C₀ ⊗ᶜ D) (C₁ ⊗ᶜ D) :=
    { g := fun ⟨a, b⟩ => (eC.toHom.g a, b)
      h := fun ψ => ψ.comp eC.toHom
      comm := fun ⟨a, b⟩ ψ => by
        change C₀.eval a (eC.toHom.h (ψ.h b)) = C₁.eval (eC.toHom.g a) (ψ.h b)
        exact eC.toHom.comm a (ψ.h b) }
  let χ : ChuHom (C₁ ⊗ᶜ D) (C₀ ⊗ᶜ D) :=
    { g := fun ⟨a, b⟩ => (eC.invHom.g a, b)
      h := fun ψ => ψ.comp eC.invHom
      comm := fun ⟨a, b⟩ ψ => by
        change C₁.eval a (eC.invHom.h (ψ.h b)) = C₀.eval (eC.invHom.g a) (ψ.h b)
        exact eC.invHom.comm a (ψ.h b) }
  refine ⟨⟨φ, χ, ?_, ?_⟩⟩
  · exact ChuHom.homotopic_id_iff_g.mpr fun ⟨a, b⟩ ψ =>
      ChuHom.homotopic_id_iff_g.mp eC.left_homotopy a (ψ.h b)
  · exact ChuHom.homotopic_id_iff_g.mpr fun ⟨a, b⟩ ψ =>
      ChuHom.homotopic_id_iff_g.mp eC.right_homotopy a (ψ.h b)

/-- Tensor preserves homotopy equivalence in both arguments. -/
theorem tensorCongr {C₀ C₁ D₀ D₁ : CartesianFrame W} (hC : C₀ ≃ᶜ C₁) (hD : D₀ ≃ᶜ D₁) :
    (C₀ ⊗ᶜ D₀) ≃ᶜ (C₁ ⊗ᶜ D₁) := by
  have h1 : (C₀ ⊗ᶜ D₀) ≃ᶜ (C₁ ⊗ᶜ D₀) := tensorCongrLeft D₀ hC
  have h2 : (C₁ ⊗ᶜ D₀) ≃ᶜ (D₀ ⊗ᶜ C₁) := FrameEquiv.ofIso (tensorComm C₁ D₀)
  have h3 : (D₀ ⊗ᶜ C₁) ≃ᶜ (D₁ ⊗ᶜ C₁) := tensorCongrLeft C₁ hD
  have h4 : (D₁ ⊗ᶜ C₁) ≃ᶜ (C₁ ⊗ᶜ D₁) := FrameEquiv.ofIso (tensorComm D₁ C₁)
  exact ((h1.trans h2).trans h3).trans h4

/-- Distributivity of tensor over additive sum: `(C₀ ⊕ᶜ C₁) ⊗ᶜ D ≅ (C₀ ⊗ᶜ D) ⊕ᶜ (C₁ ⊗ᶜ D)`. -/
def tensorDistribSum (C₀ C₁ D : CartesianFrame W) :
    ChuIso ((C₀ ⊗ᶜ D) ⊕ᶜ (C₁ ⊗ᶜ D)) ((C₀ ⊕ᶜ C₁) ⊗ᶜ D) :=
  ChuIso.ofEquivs (Equiv.sumProdDistrib C₀.Agent C₁.Agent D.Agent).symm
    ⟨fun φ => (φ.comp (inlHom C₀ C₁), φ.comp (inrHom C₀ C₁)),
     fun ⟨φ₀, φ₁⟩ => sumDesc φ₀ φ₁,
     fun φ => (sumDesc_unique rfl rfl).symm,
     fun ⟨_, _⟩ => rfl⟩
    fun x φ => by cases x <;> rfl

/-- Lollipop equals `(C ⊗ᶜ D*)*` up to exact isomorphism. -/
def lollipopIsoDualTensor (C D : CartesianFrame W) :
    ChuIso (C ⊸ᶜ D) (C ⊗ᶜ D.dual).dual :=
  ChuIso.ofEquivs
    ⟨fun φ => ⟨φ.g, φ.h, φ.comm⟩, fun φ => ⟨φ.g, φ.h, φ.comm⟩, fun _ => rfl, fun _ => rfl⟩
    (Equiv.refl _)
    fun _ _ => rfl

/-- Lollipop equals `C* ⅋ᶜ D` up to exact isomorphism. -/
def lollipopIsoPar (C D : CartesianFrame W) :
    ChuIso (C ⊸ᶜ D) (C.dual ⅋ᶜ D) :=
  (lollipopIsoDualTensor C D).trans (by
    unfold parFrame; rw [dual_dual]; exact ChuIso.refl _)

/-- `1 ⊸ᶜ C ≅ C`. -/
def oneLollipopIso (C : CartesianFrame W) : ChuIso (oneFrame W ⊸ᶜ C) C :=
  (lollipopIsoDualTensor (oneFrame W) C).trans
    (by
      have i := (oneTensorIso C.dual).dual
      rw [dual_dual] at i
      exact i.symm)

/-- `C ⊸ᶜ ⊥ ≅ C*`. -/
def lollipopBotIso (C : CartesianFrame W) : ChuIso (C ⊸ᶜ botFrame W) C.dual :=
  (lollipopIsoDualTensor C (botFrame W)).trans
    (by
      rw [botFrame_dual]
      exact (tensorOneIso C).dual.symm)

/-! ## Ensurables, Preventables, and Controllables -/

/-- `Ensure C`: sets `S ⊆ W` such that there exists a morphism `1_S → C`. -/
def Ensure (C : CartesianFrame W) : Set (Set W) :=
  {S | Nonempty (ChuHom (oneSet S) C)}

/-- `Prevent C`: sets `S ⊆ W` such that there exists a morphism `1_{Sᶜ} → C`. -/
def Prevent (C : CartesianFrame W) : Set (Set W) :=
  {S | Nonempty (ChuHom (oneSet Sᶜ) C)}

/-- The binary choice frame `2_S = 1_S ⊕ᶜ 1_{Sᶜ}`. -/
def twoSet (S : Set W) : CartesianFrame W :=
  oneSet S ⊕ᶜ oneSet Sᶜ

/-- `Ctrl C`: sets `S ⊆ W` such that there exists a morphism `2_S → C`. -/
def Ctrl (C : CartesianFrame W) : Set (Set W) :=
  {S | Nonempty (ChuHom (twoSet S) C)}

/-- Matrix characterization of `Ensure`: `S ∈ Ensure C ↔ ∃ a, ∀ e, C.eval a e ∈ S`. -/
theorem mem_ensure_iff {C : CartesianFrame W} {S : Set W} :
    S ∈ Ensure C ↔ ∃ a : C.Agent, ∀ e : C.Env, C.eval a e ∈ S := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨φ.g PUnit.unit, fun e => ?_⟩
    rw [← φ.comm PUnit.unit e]
    exact (φ.h e).2
  · rintro ⟨a, ha⟩
    exact ⟨⟨fun _ => a, fun e => ⟨C.eval a e, ha e⟩, fun _ _ => rfl⟩⟩

/-- Matrix characterization of `Prevent`: `S ∈ Prevent C ↔ ∃ a, ∀ e, C.eval a e ∉ S`. -/
theorem mem_prevent_iff {C : CartesianFrame W} {S : Set W} :
    S ∈ Prevent C ↔ ∃ a : C.Agent, ∀ e : C.Env, C.eval a e ∉ S :=
  mem_ensure_iff

/-- `Ctrl C = Ensure C ∩ Prevent C`. -/
theorem mem_ctrl_iff {C : CartesianFrame W} {S : Set W} :
    S ∈ Ctrl C ↔ S ∈ Ensure C ∧ S ∈ Prevent C := by
  constructor
  · rintro ⟨φ⟩
    exact ⟨⟨φ.comp (inlHom _ _)⟩, ⟨φ.comp (inrHom _ _)⟩⟩
  · rintro ⟨⟨φ₀⟩, ⟨φ₁⟩⟩
    exact ⟨sumDesc φ₀ φ₁⟩

/-- Ensurables are monotone along morphisms (justifying "D is at least as strong as C"). -/
theorem ensure_mono {C D : CartesianFrame W} (φ : ChuHom C D) : Ensure C ⊆ Ensure D := by
  rintro S ⟨ψ⟩
  exact ⟨φ.comp ψ⟩

theorem prevent_mono {C D : CartesianFrame W} (φ : ChuHom C D) : Prevent C ⊆ Prevent D := by
  rintro S ⟨ψ⟩
  exact ⟨φ.comp ψ⟩

theorem ctrl_mono {C D : CartesianFrame W} (φ : ChuHom C D) : Ctrl C ⊆ Ctrl D := by
  rintro S ⟨ψ⟩
  exact ⟨φ.comp ψ⟩

theorem ensure_eq_of_equiv {C D : CartesianFrame W} (h : C ≃ᶜ D) : Ensure C = Ensure D := by
  rcases h with ⟨e⟩
  exact Set.Subset.antisymm (ensure_mono e.toHom) (ensure_mono e.invHom)

theorem prevent_eq_of_equiv {C D : CartesianFrame W} (h : C ≃ᶜ D) : Prevent C = Prevent D := by
  rcases h with ⟨e⟩
  exact Set.Subset.antisymm (prevent_mono e.toHom) (prevent_mono e.invHom)

theorem ctrl_eq_of_equiv {C D : CartesianFrame W} (h : C ≃ᶜ D) : Ctrl C = Ctrl D := by
  rcases h with ⟨e⟩
  exact Set.Subset.antisymm (ctrl_mono e.toHom) (ctrl_mono e.invHom)

/-- `Ensure (C &ᶜ D) = Ensure C ∩ Ensure D`. -/
theorem ensure_prod (C D : CartesianFrame W) : Ensure (C &ᶜ D) = Ensure C ∩ Ensure D := by
  ext S
  constructor
  · intro hS
    exact ⟨ensure_mono (fstHom C D) hS, ensure_mono (sndHom C D) hS⟩
  · rintro ⟨⟨φ⟩, ⟨ψ⟩⟩
    exact ⟨prodLift φ ψ⟩

/-- `Ctrl (C &ᶜ D) = Ctrl C ∩ Ctrl D`. -/
theorem ctrl_prod (C D : CartesianFrame W) : Ctrl (C &ᶜ D) = Ctrl C ∩ Ctrl D := by
  ext S
  simp only [Set.mem_inter_iff, mem_ctrl_iff]
  have h1 := Set.ext_iff.mp (ensure_prod C D) S
  have h2 := Set.ext_iff.mp (ensure_prod C D) Sᶜ
  simp only [Set.mem_inter_iff] at h1 h2
  change S ∈ Ensure (C &ᶜ D) ∧ Sᶜ ∈ Ensure (C &ᶜ D) ↔
    (S ∈ Ensure C ∧ Sᶜ ∈ Ensure C) ∧ (S ∈ Ensure D ∧ Sᶜ ∈ Ensure D)
  rw [h1, h2]
  exact ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => ⟨⟨a, c⟩, ⟨b, d⟩⟩,
         fun ⟨⟨a, c⟩, ⟨b, d⟩⟩ => ⟨⟨a, b⟩, ⟨c, d⟩⟩⟩

/-- If neither `C` nor `D` is `null` (each has a nonempty agent or environment), then
`Ensure (C ⊕ᶜ D) = Ensure C ∪ Ensure D`. -/
theorem ensure_sum {C D : CartesianFrame W}
    (hC : Nonempty C.Agent ∨ Nonempty C.Env) (hD : Nonempty D.Agent ∨ Nonempty D.Env) :
    Ensure (C ⊕ᶜ D) = Ensure C ∪ Ensure D := by
  ext S
  constructor
  · rintro ⟨φ⟩
    by_cases hCE : Nonempty C.Env
    · by_cases hDE : Nonempty D.Env
      · rcases hCE with ⟨e₀⟩
        rcases hDE with ⟨f₀⟩
        cases hg : φ.g PUnit.unit with
        | inl a =>
          left
          refine mem_ensure_iff.mpr ⟨a, fun e => ?_⟩
          have h := φ.comm PUnit.unit (e, f₀)
          rw [hg] at h
          change (oneSet S).eval PUnit.unit (φ.h (e, f₀)) = C.eval a e at h
          rw [← h]; exact (φ.h (e, f₀)).2
        | inr b =>
          right
          refine mem_ensure_iff.mpr ⟨b, fun f => ?_⟩
          have h := φ.comm PUnit.unit (e₀, f)
          rw [hg] at h
          change (oneSet S).eval PUnit.unit (φ.h (e₀, f)) = D.eval b f at h
          rw [← h]; exact (φ.h (e₀, f)).2
      · right
        have hDA : Nonempty D.Agent := hD.resolve_right hDE
        rcases hDA with ⟨b⟩
        exact mem_ensure_iff.mpr ⟨b, fun f => (hDE ⟨f⟩).elim⟩
    · left
      have hCA : Nonempty C.Agent := hC.resolve_right hCE
      rcases hCA with ⟨a⟩
      exact mem_ensure_iff.mpr ⟨a, fun e => (hCE ⟨e⟩).elim⟩
  · rintro (h | h)
    · exact ensure_mono (inlHom C D) h
    · exact ensure_mono (inrHom C D) h

/-- An agent cannot ensure what its dual (environment) can prevent:
`Ensure C ∩ Prevent C* = ∅`. -/
theorem ensure_inter_prevent_dual_empty (C : CartesianFrame W) :
    Ensure C ∩ Prevent C.dual = ∅ := by
  ext S
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hE hP
  rcases mem_ensure_iff.mp hE with ⟨a, ha⟩
  rcases mem_prevent_iff.mp hP with ⟨e, he⟩
  exact he a (ha e)

/-- **Tensor is for Disjoint Agents**: if `Ensure C ∩ Prevent D` is nonempty, then `C` and `D`
overlap in control and `C ⊗ᶜ D ≃ᶜ ⊤` (contradiction: nonempty agent, empty environment). -/
theorem tensor_equiv_top_of_overlap {C D : CartesianFrame W}
    (h : (Ensure C ∩ Prevent D).Nonempty) :
    (C ⊗ᶜ D) ≃ᶜ topFrame W := by
  rcases h with ⟨S, hEC, hPD⟩
  rcases mem_ensure_iff.mp hEC with ⟨a, ha⟩
  rcases mem_prevent_iff.mp hPD with ⟨b, hb⟩
  refine FrameEquiv.equiv_top_of_empty_env (a, b) ⟨fun φ => ?_⟩
  have h1 : C.eval a (φ.h b) ∈ S := ha (φ.h b)
  have h2 : D.eval b (φ.g a) ∉ S := hb (φ.g a)
  exact h2 (φ.comm a b ▸ h1)

/-- Corollary: if `C` has any controllable set, then `C ⊗ᶜ C ≃ᶜ ⊤`. -/
theorem tensor_self_equiv_top_of_ctrl {C : CartesianFrame W} (h : (Ctrl C).Nonempty) :
    (C ⊗ᶜ C) ≃ᶜ topFrame W := by
  rcases h with ⟨S, hS⟩
  exact tensor_equiv_top_of_overlap ⟨S, (mem_ctrl_iff.mp hS).1, (mem_ctrl_iff.mp hS).2⟩

/-! ## Observables and the Incompatibility Theorem -/

/-- Categorical definition of **Observables**: `S ∈ Obs C` iff `C` splits (up to homotopy) as
`C₀ &ᶜ C₁` with `image C₀ ⊆ S` and `image C₁ ⊆ Sᶜ`. -/
def Obs (C : CartesianFrame W) : Set (Set W) :=
  {S | ∃ C₀ C₁ : CartesianFrame W, C₀.image ⊆ S ∧ C₁.image ⊆ Sᶜ ∧ (C ≃ᶜ (C₀ &ᶜ C₁))}

/-- Matrix / conditional-policy definition of **Observables**: for every pair of policies
`a₀, a₁`, there exists a conditional policy `a = if(S, a₀, a₁)` matching `a₀` inside `S`
and `a₁` outside `S`. -/
def ObsMatrix (C : CartesianFrame W) : Set (Set W) :=
  {S | ∀ a₀ a₁ : C.Agent, ∃ a : C.Agent, ∀ e : C.Env,
    (C.eval a e ∈ S → C.eval a e = C.eval a₀ e) ∧
    (C.eval a e ∉ S → C.eval a e = C.eval a₁ e)}

theorem obs_eq_of_equiv {C D : CartesianFrame W} (h : C ≃ᶜ D) : Obs C = Obs D := by
  ext S
  constructor
  · rintro ⟨C₀, C₁, h₀, h₁, heq⟩
    exact ⟨C₀, C₁, h₀, h₁, h.symm.trans heq⟩
  · rintro ⟨C₀, C₁, h₀, h₁, heq⟩
    exact ⟨C₀, C₁, h₀, h₁, h.trans heq⟩

theorem obsMatrix_eq_of_equiv {C D : CartesianFrame W} (h : C ≃ᶜ D) :
    ObsMatrix C = ObsMatrix D := by
  have sub : ∀ {X Y : CartesianFrame W}, (X ≃ᶜ Y) → ObsMatrix X ⊆ ObsMatrix Y := by
    intro X Y hXY S hS b₀ b₁
    rcases hXY with ⟨e⟩
    rcases hS (e.invHom.g b₀) (e.invHom.g b₁) with ⟨a, ha⟩
    refine ⟨e.toHom.g a, fun f => ?_⟩
    have hcomm : Y.eval (e.toHom.g a) f = X.eval a (e.toHom.h f) := (e.toHom.comm a f).symm
    have hbi : ∀ b : Y.Agent, Y.eval b f = X.eval (e.invHom.g b) (e.toHom.h f) := fun b => by
      have hr := ChuHom.homotopic_id_iff_g.mp e.right_homotopy b f
      change Y.eval (e.toHom.g (e.invHom.g b)) f = Y.eval b f at hr
      rw [← hr, ← e.toHom.comm]
    rw [hcomm, hbi b₀, hbi b₁]
    exact ha (e.toHom.h f)
  exact Set.Subset.antisymm (sub h) (sub h.symm)

/-- In an observable set `S ∈ ObsMatrix C`, every environment column lies entirely inside `S`
or entirely outside `S`. -/
theorem obsMatrix_col_pure {C : CartesianFrame W} {S : Set W} (hS : S ∈ ObsMatrix C) (e : C.Env) :
    (∀ a, C.eval a e ∈ S) ∨ (∀ a, C.eval a e ∉ S) := by
  by_contra h
  push Not at h
  rcases h with ⟨⟨a₁, h₁⟩, ⟨a₀, h₀⟩⟩
  -- Apply conditional policy with swapped arguments `(a₁, a₀)` to obtain a contradiction
  rcases hS a₁ a₀ with ⟨a, ha⟩
  by_cases hmem : C.eval a e ∈ S
  · exact h₁ ((ha e).1 hmem ▸ hmem)
  · exact hmem ((ha e).2 hmem ▸ h₀)

/-- Restrict a frame's environments to a predicate `P : C.Env → Prop`. -/
def restrictEnv (C : CartesianFrame W) (P : C.Env → Prop) : CartesianFrame W where
  Agent := C.Agent
  Env := {e : C.Env // P e}
  eval a e := C.eval a e.1

/-- **Equivalence of Categorical and Matrix Observables** (`Obs C = ObsMatrix C`). -/
theorem obs_eq_obsMatrix (C : CartesianFrame W) : Obs C = ObsMatrix C := by
  ext S
  constructor
  · rintro ⟨C₀, C₁, h₀, h₁, heq⟩
    rw [obsMatrix_eq_of_equiv heq]
    intro ⟨a₀, b₀⟩ ⟨a₁, b₁⟩
    refine ⟨(a₀, b₁), fun e => ?_⟩
    cases e with
    | inl e₀ =>
      have hin : C₀.eval a₀ e₀ ∈ S := h₀ ⟨a₀, e₀, rfl⟩
      exact ⟨fun _ => rfl, fun hnot => (hnot hin).elim⟩
    | inr e₁ =>
      have hout : C₁.eval b₁ e₁ ∉ S := h₁ ⟨b₁, e₁, rfl⟩
      exact ⟨fun hin => (hout hin).elim, fun _ => rfl⟩
  · intro hS
    by_cases hA : Nonempty C.Agent
    · classical
      let C₀ := C.restrictEnv (fun e => ∀ a, C.eval a e ∈ S)
      let C₁ := C.restrictEnv (fun e => ∀ a, C.eval a e ∉ S)
      refine ⟨C₀, C₁, ?_, ?_, ?_⟩
      · rintro _ ⟨a, ⟨e, he⟩, rfl⟩; exact he a
      · rintro _ ⟨a, ⟨e, he⟩, rfl⟩; exact he a
      · -- Construct homotopy equivalence `C ≃ᶜ C₀ &ᶜ C₁`
        let splitEnv : C.Env → C₀.Env ⊕ C₁.Env := fun e =>
          if h : ∀ a, C.eval a e ∈ S then Sum.inl ⟨e, h⟩
          else Sum.inr ⟨e, (obsMatrix_col_pure hS e).resolve_left h⟩
        let unsplitEnv : C₀.Env ⊕ C₁.Env → C.Env
          | Sum.inl e => e.1
          | Sum.inr e => e.1
        have h_unsplit_split : ∀ e, unsplitEnv (splitEnv e) = e := fun e => by
          simp only [splitEnv]
          split_ifs <;> rfl
        have h_split_unsplit : ∀ x, splitEnv (unsplitEnv x) = x := fun x => by
          rcases hA with ⟨a₀⟩
          cases x with
          | inl e₀ =>
            simp only [splitEnv, unsplitEnv]
            split_ifs with h
            · rfl
            · exact (h e₀.2).elim
          | inr e₁ =>
            simp only [splitEnv, unsplitEnv]
            split_ifs with h
            · exact (e₁.2 a₀ (h a₀)).elim
            · rfl
        let φ : ChuHom C (C₀ &ᶜ C₁) :=
          { g := fun a => (a, a)
            h := unsplitEnv
            comm := fun a x => by cases x <;> rfl }
        let g₁ : C.Agent × C.Agent → C.Agent := fun ⟨a₀, a₁⟩ =>
          Classical.choose (hS a₀ a₁)
        let ψ : ChuHom (C₀ &ᶜ C₁) C :=
          { g := g₁
            h := splitEnv
            comm := fun ⟨a₀, a₁⟩ e => by
              have hspec := Classical.choose_spec (hS a₀ a₁) e
              simp only [splitEnv, g₁]
              split_ifs with hin
              · exact ((hspec.1 (hin _)).symm)
              · have hout := (obsMatrix_col_pure hS e).resolve_left hin
                exact ((hspec.2 (hout _)).symm) }
        exact ⟨HomotopyEquiv.ofEnvInv φ ψ h_unsplit_split h_split_unsplit⟩
    · -- Degenerate case: `C.Agent` is empty
      have hAe : IsEmpty C.Agent := not_nonempty_iff.mp hA
      by_cases hE : Nonempty C.Env
      · rcases hE with ⟨e₀⟩
        refine ⟨zeroFrame W, zeroFrame W, ?_, ?_, ?_⟩
        · rintro _ ⟨a, _⟩; exact PEmpty.elim a
        · rintro _ ⟨a, _⟩; exact PEmpty.elim a
        · exact (FrameEquiv.equiv_zero_of_empty_agent hAe e₀).trans
            (FrameEquiv.equiv_zero_of_empty_agent (C := zeroFrame W &ᶜ zeroFrame W)
              ⟨fun x => PEmpty.elim x.1⟩ (Sum.inl PUnit.unit)).symm
      · have hEe : IsEmpty C.Env := not_nonempty_iff.mp hE
        refine ⟨nullFrame W, nullFrame W, ?_, ?_, ?_⟩
        · rintro _ ⟨a, _⟩; exact PEmpty.elim a
        · rintro _ ⟨a, _⟩; exact PEmpty.elim a
        · exact (FrameEquiv.equiv_null_of_empty hAe hEe).trans
            (FrameEquiv.equiv_null_of_empty (C := nullFrame W &ᶜ nullFrame W)
              ⟨fun x => PEmpty.elim x.1⟩
              ⟨fun e => by
                cases e with
                | inl e => exact PEmpty.elim e
                | inr e => exact PEmpty.elim e⟩).symm

/-- Key helper for Incompatibility: if `C ≃ᶜ C₀ &ᶜ C₁` separates `S` from `Sᶜ` and `S ∈ Ensure C`,
then `C₁ ≃ᶜ ⊤`. -/
theorem prod_right_equiv_top_of_ensure {C C₀ C₁ : CartesianFrame W} {S : Set W}
    (heq : C ≃ᶜ (C₀ &ᶜ C₁)) (h₁ : C₁.image ⊆ Sᶜ) (hE : S ∈ Ensure C) :
    C₁ ≃ᶜ topFrame W := by
  have hE' : S ∈ Ensure (C₀ &ᶜ C₁) := ensure_eq_of_equiv heq ▸ hE
  have hE1 : S ∈ Ensure C₁ := (Set.ext_iff.mp (ensure_prod C₀ C₁) S).mp hE' |>.2
  rcases mem_ensure_iff.mp hE1 with ⟨a₁, ha₁⟩
  refine FrameEquiv.equiv_top_of_empty_env a₁ ⟨fun e₁ => ?_⟩
  exact h₁ ⟨a₁, e₁, rfl⟩ (ha₁ e₁)

/-- Symmetric helper: if `S ∈ Prevent C`, then `C₀ ≃ᶜ ⊤`. -/
theorem prod_left_equiv_top_of_prevent {C C₀ C₁ : CartesianFrame W} {S : Set W}
    (heq : C ≃ᶜ (C₀ &ᶜ C₁)) (h₀ : C₀.image ⊆ S) (hP : S ∈ Prevent C) :
    C₀ ≃ᶜ topFrame W := by
  have hP' : S ∈ Prevent (C₀ &ᶜ C₁) := prevent_eq_of_equiv heq ▸ hP
  have hP0 : S ∈ Prevent C₀ := prevent_mono (fstHom C₀ C₁) hP'
  rcases mem_prevent_iff.mp hP0 with ⟨a₀, ha₀⟩
  refine FrameEquiv.equiv_top_of_empty_env a₀ ⟨fun e₀ => ?_⟩
  exact ha₀ e₀ (h₀ ⟨a₀, e₀, rfl⟩)

/-- **Incompatibility Theorem** (Garrabrant): for any non-degenerate frame `C ≄ᶜ ⊤`, no subset
of worlds can be simultaneously controllable and observable (`Ctrl C ∩ Obs C = ∅`). -/
theorem ctrl_inter_obs_empty {C : CartesianFrame W} (hC : ¬(C ≃ᶜ topFrame W)) :
    Ctrl C ∩ Obs C = ∅ := by
  ext S
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hCtrl hObs
  rcases mem_ctrl_iff.mp hCtrl with ⟨hE, hP⟩
  rcases hObs with ⟨C₀, C₁, h₀, h₁, heq⟩
  have h0top : C₀ ≃ᶜ topFrame W := prod_left_equiv_top_of_prevent heq h₀ hP
  have h1top : C₁ ≃ᶜ topFrame W := prod_right_equiv_top_of_ensure heq h₁ hE
  exact hC ((heq.trans (prodCongr h0top h1top)).trans (FrameEquiv.ofIso topProdTopIso))

/-- **One-Sided Incompatibility**: if `S ∈ Ensure C ∩ Obs C`, then `image C ⊆ S` (the agent can
only both ensure and observe an event if that event already holds in every reachable world!). -/
theorem image_subset_of_ensure_inter_obs {C : CartesianFrame W} {S : Set W}
    (hE : S ∈ Ensure C) (hObs : S ∈ Obs C) : C.image ⊆ S := by
  rcases hObs with ⟨C₀, C₁, h₀, h₁, heq⟩
  have h1top : C₁ ≃ᶜ topFrame W := prod_right_equiv_top_of_ensure heq h₁ hE
  have hC0 : C ≃ᶜ C₀ := (heq.trans (prodCongr (FrameEquiv.refl C₀) h1top)).trans
    (FrameEquiv.ofIso (prodTopIso C₀))
  rw [hC0.image_eq]
  exact h₀

end CartesianFrame

end Rati.Cartesian
