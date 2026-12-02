import Mathlib.Data.Set.Basic
import Mathlib.Data.Quot

/-!
# Cartesian Frames (`Chu(W)`): Core Category, Duality, Homotopy, and Biextensionality

This module formalizes the foundational objects of **Cartesian Frames** (Garrabrant, Herrmann,
Lopez-Wild, arXiv:2109.10996), also known mathematically as Chu spaces over a set `W` of complete
world histories:

- `CartesianFrame W`: a triple `(Agent, Env, eval : Agent → Env → W)`.
- `ChuHom C D`: morphisms `(g : C.Agent → D.Agent, h : D.Env → C.Env)` satisfying the adjointness
  law `C.eval a (h f) = D.eval (g a) f`, forming the self-dual category `Chu(W)`.
- `ChuIso C D`: isomorphisms in `Chu(W)`.
- `CartesianFrame.dual` (`C*`): exact involutive self-duality swapping agent and environment.
- Canonical frames: `nullFrame`, `zeroFrame` (initial `0`), `topFrame` (terminal `⊤`),
  `oneSet S` (`1_S`), `oneFrame` (`1`), `botSet S` (`⊥_S`), `botFrame` (`⊥`).
- `ChuHom.Homotopic` & `HomotopyEquiv` (`C ≃ᶜ D`): homotopy equivalence of Cartesian frames.
- `biextCollapse C` (`Ĉ`) & **Main Equivalence Theorem (`equiv_iff_biextCollapse_iso`)**:
  two Cartesian frames are homotopy equivalent if and only if their biextensional collapses are
  isomorphic.
- `IsRectangular C`: Garrabrant's "partition into rectangles" condition, preserved under duality
  and biextensional collapse.
-/

namespace Rati.Cartesian

/-- A **Cartesian frame** over a set `W` of possible complete world histories:
a factorization of worlds into an `Agent` choice, an `Env` (environment) state, and an
evaluation map `eval : Agent → Env → W`. -/
structure CartesianFrame (W : Type) where
  Agent : Type
  Env : Type
  eval : Agent → Env → W

namespace CartesianFrame

variable {W : Type}

/-- The set of worlds reachable in a Cartesian frame. -/
def image (C : CartesianFrame W) : Set W :=
  {w | ∃ a e, C.eval a e = w}

/-- The **dual** (transpose) Cartesian frame `C*`, swapping agent and environment. -/
def dual (C : CartesianFrame W) : CartesianFrame W where
  Agent := C.Env
  Env := C.Agent
  eval e a := C.eval a e

@[simp]
theorem dual_dual (C : CartesianFrame W) : C.dual.dual = C := by
  cases C; rfl

theorem image_dual (C : CartesianFrame W) : C.dual.image = C.image := by
  ext w
  constructor
  · rintro ⟨e, a, h⟩; exact ⟨a, e, h⟩
  · rintro ⟨a, e, h⟩; exact ⟨e, a, h⟩

/-- The degenerate empty frame `null = (∅, ∅, ·)`. -/
def nullFrame (W : Type) : CartesianFrame W where
  Agent := PEmpty
  Env := PEmpty
  eval a _ := PEmpty.elim a

/-- The initial Cartesian frame `0 = (∅, {*}, ·)`. -/
def zeroFrame (W : Type) : CartesianFrame W where
  Agent := PEmpty
  Env := PUnit
  eval a _ := PEmpty.elim a

/-- The terminal Cartesian frame `⊤ = ({*}, ∅, ·)`. -/
def topFrame (W : Type) : CartesianFrame W where
  Agent := PUnit
  Env := PEmpty
  eval _ e := PEmpty.elim e

/-- The bystander frame `1_S = ({*}, S, (·, s) ↦ s)` promised that the world lies in `S`. -/
def oneSet (S : Set W) : CartesianFrame W where
  Agent := PUnit
  Env := S
  eval _ s := s.1

/-- The multiplicative identity frame `1 = 1_W = ({*}, W, (·, w) ↦ w)`. -/
def oneFrame (W : Type) : CartesianFrame W where
  Agent := PUnit
  Env := W
  eval _ w := w

/-- The omnipotent-over-`S` frame `⊥_S = (S, {*}, (s, ·) ↦ s)`. -/
def botSet (S : Set W) : CartesianFrame W where
  Agent := S
  Env := PUnit
  eval s _ := s.1

/-- The dual identity frame `⊥ = ⊥_W = (W, {*}, (w, ·) ↦ w)`. -/
def botFrame (W : Type) : CartesianFrame W where
  Agent := W
  Env := PUnit
  eval w _ := w

@[simp] theorem zeroFrame_dual : (zeroFrame W).dual = topFrame W := by
  unfold zeroFrame topFrame dual
  congr 1

@[simp] theorem topFrame_dual : (topFrame W).dual = zeroFrame W := by
  unfold zeroFrame topFrame dual
  congr 1

@[simp] theorem oneSet_dual (S : Set W) : (oneSet S).dual = botSet S := rfl
@[simp] theorem botSet_dual (S : Set W) : (botSet S).dual = oneSet S := rfl
@[simp] theorem oneFrame_dual : (oneFrame W).dual = botFrame W := rfl
@[simp] theorem botFrame_dual : (botFrame W).dual = oneFrame W := rfl

theorem image_oneSet (S : Set W) : (oneSet S).image = S := by
  ext w; constructor
  · rintro ⟨_, ⟨s, hs⟩, rfl⟩; exact hs
  · intro hw; exact ⟨PUnit.unit, ⟨w, hw⟩, rfl⟩

theorem image_botSet (S : Set W) : (botSet S).image = S := by
  rw [← oneSet_dual, image_dual, image_oneSet]

end CartesianFrame

/-! ## Morphisms (`ChuHom`) and Isomorphisms (`ChuIso`) -/

/-- A **Chu morphism** from `C` to `D`: an interface `(g : C.Agent → D.Agent, h : D.Env → C.Env)`
preserving world evaluation (`C.eval a (h f) = D.eval (g a) f`). -/
@[ext]
structure ChuHom {W : Type} (C D : CartesianFrame W) where
  g : C.Agent → D.Agent
  h : D.Env → C.Env
  comm : ∀ a f, C.eval a (h f) = D.eval (g a) f

namespace ChuHom

variable {W : Type}

/-- Identity morphism on a Cartesian frame. -/
def id (C : CartesianFrame W) : ChuHom C C where
  g := _root_.id
  h := _root_.id
  comm _ _ := rfl

/-- Composition of morphisms `(g₁, h₁) ∘ (g₀, h₀) = (g₁ ∘ g₀, h₀ ∘ h₁)`. -/
def comp {C₀ C₁ C₂ : CartesianFrame W} (ψ : ChuHom C₁ C₂) (φ : ChuHom C₀ C₁) : ChuHom C₀ C₂ where
  g := ψ.g ∘ φ.g
  h := φ.h ∘ ψ.h
  comm a e := by
    change C₀.eval a (φ.h (ψ.h e)) = C₂.eval (ψ.g (φ.g a)) e
    rw [φ.comm, ψ.comm]

@[simp] theorem id_comp {C D : CartesianFrame W} (φ : ChuHom C D) :
    comp (id D) φ = φ := rfl

@[simp] theorem comp_id {C D : CartesianFrame W} (φ : ChuHom C D) :
    comp φ (id C) = φ := rfl

theorem comp_assoc {C₀ C₁ C₂ C₃ : CartesianFrame W}
    (χ : ChuHom C₂ C₃) (ψ : ChuHom C₁ C₂) (φ : ChuHom C₀ C₁) :
    comp χ (comp ψ φ) = comp (comp χ ψ) φ := rfl

/-- Contravariant self-duality functor on morphisms: `(g, h)* = (h, g)`. -/
def dual {C D : CartesianFrame W} (φ : ChuHom C D) : ChuHom D.dual C.dual where
  g := φ.h
  h := φ.g
  comm f a := (φ.comm a f).symm

@[simp] theorem dual_id (C : CartesianFrame W) : (id C).dual = id C.dual := rfl

@[simp] theorem dual_comp {C₀ C₁ C₂ : CartesianFrame W}
    (ψ : ChuHom C₁ C₂) (φ : ChuHom C₀ C₁) :
    (comp ψ φ).dual = comp φ.dual ψ.dual := rfl

/-- `0` is initial in `Chu(W)`. -/
def fromZero (C : CartesianFrame W) : ChuHom (CartesianFrame.zeroFrame W) C where
  g a := PEmpty.elim a
  h _ := PUnit.unit
  comm a _ := PEmpty.elim a

theorem fromZero_unique (C : CartesianFrame W) (φ : ChuHom (CartesianFrame.zeroFrame W) C) :
    φ = fromZero C := by
  ext a
  · exact PEmpty.elim a
  · cases φ.h a; rfl

/-- `⊤` is terminal in `Chu(W)`. -/
def toTop (C : CartesianFrame W) : ChuHom C (CartesianFrame.topFrame W) where
  g _ := PUnit.unit
  h e := PEmpty.elim e
  comm _ e := PEmpty.elim e

theorem toTop_unique (C : CartesianFrame W) (φ : ChuHom C (CartesianFrame.topFrame W)) :
    φ = toTop C := by
  ext x
  · cases φ.g x; rfl
  · exact PEmpty.elim x

/-- Every environment `e : C.Env` defines a morphism `C → ⊥`. -/
def toBot {C : CartesianFrame W} (e : C.Env) : ChuHom C (CartesianFrame.botFrame W) where
  g a := C.eval a e
  h _ := e
  comm _ _ := rfl

/-- Morphisms `C → ⊥` are in exact bijection with `C.Env`. -/
def toBotEquiv (C : CartesianFrame W) : ChuHom C (CartesianFrame.botFrame W) ≃ C.Env where
  toFun φ := φ.h PUnit.unit
  invFun := toBot
  left_inv φ := by
    ext x
    · exact φ.comm x PUnit.unit
    · cases x; rfl
  right_inv _ := rfl

/-- Every agent `a : C.Agent` defines a morphism `1 → C`. -/
def fromOne {C : CartesianFrame W} (a : C.Agent) : ChuHom (CartesianFrame.oneFrame W) C where
  g _ := a
  h e := C.eval a e
  comm _ _ := rfl

/-- Morphisms `1 → C` are in exact bijection with `C.Agent`. -/
def fromOneEquiv (C : CartesianFrame W) : ChuHom (CartesianFrame.oneFrame W) C ≃ C.Agent where
  toFun φ := φ.g PUnit.unit
  invFun := fromOne
  left_inv φ := by
    ext x
    · cases x; rfl
    · exact (φ.comm PUnit.unit x).symm
  right_inv _ := rfl

end ChuHom

/-- An isomorphism in `Chu(W)`. -/
structure ChuIso {W : Type} (C D : CartesianFrame W) where
  toHom : ChuHom C D
  invHom : ChuHom D C
  left_inv : invHom.comp toHom = ChuHom.id C
  right_inv : toHom.comp invHom = ChuHom.id D

namespace ChuIso

variable {W : Type}

def refl (C : CartesianFrame W) : ChuIso C C where
  toHom := ChuHom.id C
  invHom := ChuHom.id C
  left_inv := rfl
  right_inv := rfl

def symm {C D : CartesianFrame W} (i : ChuIso C D) : ChuIso D C where
  toHom := i.invHom
  invHom := i.toHom
  left_inv := i.right_inv
  right_inv := i.left_inv

def trans {C₀ C₁ C₂ : CartesianFrame W} (i : ChuIso C₀ C₁) (j : ChuIso C₁ C₂) : ChuIso C₀ C₂ where
  toHom := j.toHom.comp i.toHom
  invHom := i.invHom.comp j.invHom
  left_inv := by
    ext x
    · exact congrFun (congrArg ChuHom.g i.left_inv) x ▸
        congrArg i.invHom.g (congrFun (congrArg ChuHom.g j.left_inv) (i.toHom.g x))
    · exact congrFun (congrArg ChuHom.h i.left_inv) x ▸
        congrArg i.toHom.h (congrFun (congrArg ChuHom.h j.left_inv) (i.invHom.h x))
  right_inv := by
    ext x
    · exact congrFun (congrArg ChuHom.g j.right_inv) x ▸
        congrArg j.toHom.g (congrFun (congrArg ChuHom.g i.right_inv) (j.invHom.g x))
    · exact congrFun (congrArg ChuHom.h j.right_inv) x ▸
        congrArg j.invHom.h (congrFun (congrArg ChuHom.h i.right_inv) (j.toHom.h x))

def dual {C D : CartesianFrame W} (i : ChuIso C D) : ChuIso D.dual C.dual where
  toHom := i.toHom.dual
  invHom := i.invHom.dual
  left_inv := by rw [← ChuHom.dual_comp, i.right_inv, ChuHom.dual_id]
  right_inv := by rw [← ChuHom.dual_comp, i.left_inv, ChuHom.dual_id]

/-- Construct a `ChuIso` from equivalences `eA : C.Agent ≃ D.Agent` and `eE : D.Env ≃ C.Env`
respecting evaluation. -/
def ofEquivs {C D : CartesianFrame W} (eA : C.Agent ≃ D.Agent) (eE : D.Env ≃ C.Env)
    (hcomm : ∀ a f, C.eval a (eE f) = D.eval (eA a) f) : ChuIso C D where
  toHom := ⟨eA, eE, hcomm⟩
  invHom := ⟨eA.symm, eE.symm, fun b e => by
    have h := hcomm (eA.symm b) (eE.symm e)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm⟩
  left_inv := by
    ext x
    · exact eA.symm_apply_apply x
    · exact eE.apply_symm_apply x
  right_inv := by
    ext x
    · exact eA.apply_symm_apply x
    · exact eE.symm_apply_apply x

end ChuIso

/-! ## Homotopy and Homotopy Equivalence -/

namespace ChuHom

variable {W : Type}

/-- Two morphisms `φ, ψ : C → D` are **homotopic** (`φ ~ ψ`) if `(φ.g, ψ.h)` is also a morphism,
i.e., `C.eval a (ψ.h f) = D.eval (φ.g a) f` for all `a, f`. -/
def Homotopic {C D : CartesianFrame W} (φ ψ : ChuHom C D) : Prop :=
  ∀ a f, C.eval a (ψ.h f) = D.eval (φ.g a) f

theorem homotopic_iff_eval_g {C D : CartesianFrame W} {φ ψ : ChuHom C D} :
    Homotopic φ ψ ↔ ∀ a f, D.eval (φ.g a) f = D.eval (ψ.g a) f := by
  constructor
  · intro h a f; rw [← h a f, ψ.comm]
  · intro h a f; rw [ψ.comm, h a f]

theorem homotopic_iff_eval_h {C D : CartesianFrame W} {φ ψ : ChuHom C D} :
    Homotopic φ ψ ↔ ∀ a f, C.eval a (φ.h f) = C.eval a (ψ.h f) := by
  constructor
  · intro h a f; rw [φ.comm, ← h a f]
  · intro h a f; rw [← h a f, φ.comm]

theorem Homotopic.refl {C D : CartesianFrame W} (φ : ChuHom C D) : Homotopic φ φ :=
  φ.comm

theorem Homotopic.symm {C D : CartesianFrame W} {φ ψ : ChuHom C D}
    (h : Homotopic φ ψ) : Homotopic ψ φ :=
  homotopic_iff_eval_g.mpr fun a f => (homotopic_iff_eval_g.mp h a f).symm

theorem Homotopic.trans {C D : CartesianFrame W} {φ ψ χ : ChuHom C D}
    (h₁ : Homotopic φ ψ) (h₂ : Homotopic ψ χ) : Homotopic φ χ :=
  homotopic_iff_eval_g.mpr fun a f =>
    (homotopic_iff_eval_g.mp h₁ a f).trans (homotopic_iff_eval_g.mp h₂ a f)

theorem Homotopic.comp {C₀ C₁ C₂ : CartesianFrame W}
    {ψ₁ ψ₂ : ChuHom C₁ C₂} {φ₁ φ₂ : ChuHom C₀ C₁}
    (hψ : Homotopic ψ₁ ψ₂) (hφ : Homotopic φ₁ φ₂) :
    Homotopic (ψ₁.comp φ₁) (ψ₂.comp φ₂) := by
  rw [homotopic_iff_eval_g] at hψ hφ ⊢
  intro a f
  calc C₂.eval (ψ₁.g (φ₁.g a)) f
      = C₂.eval (ψ₂.g (φ₁.g a)) f := hψ (φ₁.g a) f
    _ = C₁.eval (φ₁.g a) (ψ₂.h f) := (ψ₂.comm _ _).symm
    _ = C₁.eval (φ₂.g a) (ψ₂.h f) := hφ a (ψ₂.h f)
    _ = C₂.eval (ψ₂.g (φ₂.g a)) f := ψ₂.comm _ _

theorem Homotopic.dual {C D : CartesianFrame W} {φ ψ : ChuHom C D}
    (h : Homotopic φ ψ) : Homotopic φ.dual ψ.dual := by
  intro f a
  change D.eval (ψ.g a) f = C.eval a (φ.h f)
  rw [← ψ.comm a f, (homotopic_iff_eval_h.mp h a f).symm]

/-- `φ : C → C` is homotopic to `id C` iff `C.eval (φ.g a) e = C.eval a e`. -/
theorem homotopic_id_iff_g {C : CartesianFrame W} {φ : ChuHom C C} :
    Homotopic φ (ChuHom.id C) ↔ ∀ a e, C.eval (φ.g a) e = C.eval a e :=
  homotopic_iff_eval_g

/-- `φ : C → C` is homotopic to `id C` iff `C.eval a (φ.h e) = C.eval a e`. -/
theorem homotopic_id_iff_h {C : CartesianFrame W} {φ : ChuHom C C} :
    Homotopic φ (ChuHom.id C) ↔ ∀ a e, C.eval a (φ.h e) = C.eval a e :=
  homotopic_iff_eval_h

end ChuHom

/-- A **homotopy equivalence** between two Cartesian frames `C` and `D`: morphisms back and forth
whose compositions are homotopic to the identities. -/
structure HomotopyEquiv {W : Type} (C D : CartesianFrame W) where
  toHom : ChuHom C D
  invHom : ChuHom D C
  left_homotopy : (invHom.comp toHom).Homotopic (ChuHom.id C)
  right_homotopy : (toHom.comp invHom).Homotopic (ChuHom.id D)

/-- Propositional homotopy equivalence `C ≃ᶜ D`. -/
def FrameEquiv {W : Type} (C D : CartesianFrame W) : Prop :=
  Nonempty (HomotopyEquiv C D)

scoped notation:50 C " ≃ᶜ " D => FrameEquiv C D

namespace HomotopyEquiv

variable {W : Type}

def refl (C : CartesianFrame W) : HomotopyEquiv C C where
  toHom := ChuHom.id C
  invHom := ChuHom.id C
  left_homotopy := ChuHom.Homotopic.refl _
  right_homotopy := ChuHom.Homotopic.refl _

def symm {C D : CartesianFrame W} (e : HomotopyEquiv C D) : HomotopyEquiv D C where
  toHom := e.invHom
  invHom := e.toHom
  left_homotopy := e.right_homotopy
  right_homotopy := e.left_homotopy

def trans {C₀ C₁ C₂ : CartesianFrame W}
    (e₁ : HomotopyEquiv C₀ C₁) (e₂ : HomotopyEquiv C₁ C₂) : HomotopyEquiv C₀ C₂ where
  toHom := e₂.toHom.comp e₁.toHom
  invHom := e₁.invHom.comp e₂.invHom
  left_homotopy := by
    have h₁ : (e₁.invHom.comp (e₂.invHom.comp e₂.toHom)).comp e₁.toHom =
        (e₁.invHom.comp e₂.invHom).comp (e₂.toHom.comp e₁.toHom) := rfl
    rw [← h₁]
    have hmid : (e₁.invHom.comp (e₂.invHom.comp e₂.toHom)).Homotopic
        (e₁.invHom.comp (ChuHom.id C₁)) :=
      ChuHom.Homotopic.comp (ChuHom.Homotopic.refl _) e₂.left_homotopy
    exact (ChuHom.Homotopic.comp hmid (ChuHom.Homotopic.refl _)).trans e₁.left_homotopy
  right_homotopy := by
    have h₁ : (e₂.toHom.comp (e₁.toHom.comp e₁.invHom)).comp e₂.invHom =
        (e₂.toHom.comp e₁.toHom).comp (e₁.invHom.comp e₂.invHom) := rfl
    rw [← h₁]
    have hmid : (e₂.toHom.comp (e₁.toHom.comp e₁.invHom)).Homotopic
        (e₂.toHom.comp (ChuHom.id C₁)) :=
      ChuHom.Homotopic.comp (ChuHom.Homotopic.refl _) e₁.right_homotopy
    exact (ChuHom.Homotopic.comp hmid (ChuHom.Homotopic.refl _)).trans e₂.right_homotopy

def ofIso {C D : CartesianFrame W} (i : ChuIso C D) : HomotopyEquiv C D where
  toHom := i.toHom
  invHom := i.invHom
  left_homotopy := by rw [i.left_inv]; exact ChuHom.Homotopic.refl _
  right_homotopy := by rw [i.right_inv]; exact ChuHom.Homotopic.refl _

def dual {C D : CartesianFrame W} (e : HomotopyEquiv C D) : HomotopyEquiv D.dual C.dual where
  toHom := e.toHom.dual
  invHom := e.invHom.dual
  left_homotopy := by rw [← ChuHom.dual_comp, ← ChuHom.dual_id]; exact e.right_homotopy.dual
  right_homotopy := by rw [← ChuHom.dual_comp, ← ChuHom.dual_id]; exact e.left_homotopy.dual

/-- Convenience builder when the agent maps are exact inverses. -/
def ofAgentInv {C D : CartesianFrame W} (φ : ChuHom C D) (ψ : ChuHom D C)
    (hL : ∀ a, ψ.g (φ.g a) = a) (hR : ∀ b, φ.g (ψ.g b) = b) : HomotopyEquiv C D where
  toHom := φ
  invHom := ψ
  left_homotopy := ChuHom.homotopic_id_iff_g.mpr fun a e => by simp [ChuHom.comp, hL]
  right_homotopy := ChuHom.homotopic_id_iff_g.mpr fun b f => by simp [ChuHom.comp, hR]

/-- Convenience builder when the environment maps are exact inverses. -/
def ofEnvInv {C D : CartesianFrame W} (φ : ChuHom C D) (ψ : ChuHom D C)
    (hL : ∀ e, φ.h (ψ.h e) = e) (hR : ∀ f, ψ.h (φ.h f) = f) : HomotopyEquiv C D where
  toHom := φ
  invHom := ψ
  left_homotopy := ChuHom.homotopic_id_iff_h.mpr fun a e => by simp [ChuHom.comp, hL]
  right_homotopy := ChuHom.homotopic_id_iff_h.mpr fun b f => by simp [ChuHom.comp, hR]

theorem image_eq {C D : CartesianFrame W} (e : HomotopyEquiv C D) :
    C.image = D.image := by
  ext w
  constructor
  · rintro ⟨a, x, rfl⟩
    refine ⟨e.toHom.g a, e.invHom.h x, ?_⟩
    have h := ChuHom.homotopic_id_iff_h.mp e.left_homotopy a x
    simp only [ChuHom.comp, Function.comp_apply] at h
    rw [← e.toHom.comm, h]
  · rintro ⟨b, y, rfl⟩
    refine ⟨e.invHom.g b, e.toHom.h y, ?_⟩
    have h := ChuHom.homotopic_id_iff_h.mp e.right_homotopy b y
    simp only [ChuHom.comp, Function.comp_apply] at h
    rw [← e.invHom.comm, h]

end HomotopyEquiv

namespace FrameEquiv

variable {W : Type}

theorem refl (C : CartesianFrame W) : C ≃ᶜ C := ⟨HomotopyEquiv.refl C⟩
theorem symm {C D : CartesianFrame W} (h : C ≃ᶜ D) : D ≃ᶜ C := h.map HomotopyEquiv.symm
theorem trans {C₀ C₁ C₂ : CartesianFrame W} (h₁ : C₀ ≃ᶜ C₁) (h₂ : C₁ ≃ᶜ C₂) : C₀ ≃ᶜ C₂ :=
  h₁.elim fun e₁ => h₂.elim fun e₂ => ⟨e₁.trans e₂⟩
theorem ofIso {C D : CartesianFrame W} (i : ChuIso C D) : C ≃ᶜ D := ⟨HomotopyEquiv.ofIso i⟩
theorem dual {C D : CartesianFrame W} (h : C ≃ᶜ D) : D.dual ≃ᶜ C.dual := h.map HomotopyEquiv.dual
theorem image_eq {C D : CartesianFrame W} (h : C ≃ᶜ D) : C.image = D.image :=
  h.elim HomotopyEquiv.image_eq

/-- Any frame with nonempty agent and empty environment is homotopy equivalent to `⊤`. -/
theorem equiv_top_of_empty_env {C : CartesianFrame W} (a₀ : C.Agent) (hE : IsEmpty C.Env) :
    C ≃ᶜ CartesianFrame.topFrame W := by
  refine ⟨⟨ChuHom.toTop C, ⟨fun _ => a₀, fun e => hE.elim e, fun _ e => hE.elim e⟩, ?_, ?_⟩⟩
  · intro a e; exact hE.elim e
  · intro _ e; exact PEmpty.elim e

/-- Any frame with empty agent and nonempty environment is homotopy equivalent to `0`. -/
theorem equiv_zero_of_empty_agent {C : CartesianFrame W} (hA : IsEmpty C.Agent) (e₀ : C.Env) :
    C ≃ᶜ CartesianFrame.zeroFrame W := by
  refine ⟨⟨⟨fun a => hA.elim a, fun _ => e₀, fun a _ => hA.elim a⟩, ChuHom.fromZero C, ?_, ?_⟩⟩
  · intro a _; exact hA.elim a
  · intro a _; exact PEmpty.elim a

/-- Any frame with empty agent and empty environment is isomorphic (hence equivalent) to `null`. -/
theorem equiv_null_of_empty {C : CartesianFrame W} (hA : IsEmpty C.Agent) (hE : IsEmpty C.Env) :
    C ≃ᶜ CartesianFrame.nullFrame W :=
  ofIso ⟨⟨fun a => hA.elim a, fun e => PEmpty.elim e, fun a _ => hA.elim a⟩,
    ⟨fun a => PEmpty.elim a, fun e => hE.elim e, fun a _ => PEmpty.elim a⟩,
    by
      ext x
      · exact hA.elim x
      · exact hE.elim x,
    by
      ext x
      · exact PEmpty.elim x
      · exact PEmpty.elim x⟩

end FrameEquiv

/-! ## Biextensionality and Biextensional Collapse (`Ĉ`) -/

namespace CartesianFrame

variable {W : Type}

/-- Two agents are extensionally equal if they yield the same world against every environment. -/
def agentEqv (C : CartesianFrame W) (a₁ a₂ : C.Agent) : Prop :=
  ∀ e, C.eval a₁ e = C.eval a₂ e

/-- Two environments are extensionally equal if they yield the same world against every agent. -/
def envEqv (C : CartesianFrame W) (e₁ e₂ : C.Env) : Prop :=
  ∀ a, C.eval a e₁ = C.eval a e₂

def agentSetoid (C : CartesianFrame W) : Setoid C.Agent where
  r := C.agentEqv
  iseqv :=
    ⟨fun _ _ => rfl,
     fun h e => (h e).symm,
     fun h₁ h₂ e => (h₁ e).trans (h₂ e)⟩

def envSetoid (C : CartesianFrame W) : Setoid C.Env where
  r := C.envEqv
  iseqv :=
    ⟨fun _ _ => rfl,
     fun h a => (h a).symm,
     fun h₁ h₂ a => (h₁ a).trans (h₂ a)⟩

/-- A Cartesian frame is **biextensional** (separated and extensional) if duplicate rows and
duplicate columns have been collapsed. -/
def IsBiextensional (C : CartesianFrame W) : Prop :=
  (∀ a₁ a₂, C.agentEqv a₁ a₂ → a₁ = a₂) ∧ (∀ e₁ e₂, C.envEqv e₁ e₂ → e₁ = e₂)

theorem isBiextensional_dual {C : CartesianFrame W} (h : C.IsBiextensional) :
    C.dual.IsBiextensional :=
  ⟨h.2, h.1⟩

/-- The **biextensional collapse** `Ĉ` of a Cartesian frame `C`, obtained by quotienting out
duplicate rows (`agentSetoid`) and duplicate columns (`envSetoid`). -/
def biextCollapse (C : CartesianFrame W) : CartesianFrame W where
  Agent := Quotient (agentSetoid C)
  Env := Quotient (envSetoid C)
  eval := Quotient.lift₂ C.eval fun _ _ _ _ ha he => (ha _).trans (he _)

/-- The biextensional collapse `Ĉ` is always biextensional. -/
theorem biextCollapse_isBiextensional (C : CartesianFrame W) :
    C.biextCollapse.IsBiextensional := by
  constructor
  · intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with | h a₁ =>
    induction q₂ using Quotient.inductionOn with | h a₂ =>
    exact Quotient.sound fun e => hq ⟦e⟧
  · intro r₁ r₂ hr
    induction r₁ using Quotient.inductionOn with | h e₁ =>
    induction r₂ using Quotient.inductionOn with | h e₂ =>
    exact Quotient.sound fun a => hr ⟦a⟧

/-- Every Cartesian frame `C` is canonically homotopy equivalent to its biextensional collapse. -/
noncomputable def homotopyEquivBiextCollapse (C : CartesianFrame W) :
    HomotopyEquiv C C.biextCollapse where
  toHom :=
    { g := fun a => ⟦a⟧
      h := fun q => q.out
      comm := fun a q => by
        induction q using Quotient.inductionOn with | h e =>
        change C.eval a (Quotient.out (s := envSetoid C) ⟦e⟧) = C.eval a e
        exact Quotient.exact (Quotient.out_eq (s := envSetoid C) ⟦e⟧) a }
  invHom :=
    { g := fun q => q.out
      h := fun e => ⟦e⟧
      comm := fun q e => by
        induction q using Quotient.inductionOn with | h a =>
        change C.eval a e = C.eval (Quotient.out (s := agentSetoid C) ⟦a⟧) e
        exact (Quotient.exact (Quotient.out_eq (s := agentSetoid C) ⟦a⟧) e).symm }
  left_homotopy := ChuHom.homotopic_id_iff_g.mpr fun a e => by
    change C.eval (Quotient.out (s := agentSetoid C) ⟦a⟧) e = C.eval a e
    exact Quotient.exact (Quotient.out_eq (s := agentSetoid C) ⟦a⟧) e
  right_homotopy := ChuHom.homotopic_id_iff_g.mpr fun q r => by
    induction q using Quotient.inductionOn with | h a =>
    induction r using Quotient.inductionOn with | h e =>
    change C.eval (Quotient.out (s := agentSetoid C) ⟦a⟧) e = C.eval a e
    exact Quotient.exact (Quotient.out_eq (s := agentSetoid C) ⟦a⟧) e

theorem equiv_biextCollapse (C : CartesianFrame W) : C ≃ᶜ C.biextCollapse :=
  ⟨C.homotopyEquivBiextCollapse⟩

/-- Between biextensional frames, homotopic morphisms are strictly equal! -/
theorem eq_of_homotopic_of_isBiextensional {C D : CartesianFrame W}
    (hC : C.IsBiextensional) (hD : D.IsBiextensional)
    {φ ψ : ChuHom C D} (h : φ.Homotopic ψ) : φ = ψ := by
  ext a
  · exact hD.1 _ _ (ChuHom.homotopic_iff_eval_g.mp h a)
  · exact hC.2 _ _ fun x => ChuHom.homotopic_iff_eval_h.mp h x a

/-- Between biextensional frames, any homotopy equivalence is an exact isomorphism! -/
def isoOfHomotopyEquivOfBiextensional {C D : CartesianFrame W}
    (hC : C.IsBiextensional) (hD : D.IsBiextensional)
    (e : HomotopyEquiv C D) : ChuIso C D where
  toHom := e.toHom
  invHom := e.invHom
  left_inv := eq_of_homotopic_of_isBiextensional hC hC e.left_homotopy
  right_inv := eq_of_homotopic_of_isBiextensional hD hD e.right_homotopy

/-- **Main Biextensionality Theorem** (Garrabrant–Herrmann–Lopez-Wild, arXiv:2109.10996):
two Cartesian frames are homotopy equivalent if and only if their biextensional collapses are
isomorphic. -/
theorem equiv_iff_biextCollapse_iso (C D : CartesianFrame W) :
    (C ≃ᶜ D) ↔ Nonempty (ChuIso C.biextCollapse D.biextCollapse) := by
  constructor
  · rintro ⟨e⟩
    have e' : HomotopyEquiv C.biextCollapse D.biextCollapse :=
      (C.homotopyEquivBiextCollapse.symm.trans e).trans D.homotopyEquivBiextCollapse
    exact ⟨isoOfHomotopyEquivOfBiextensional
      C.biextCollapse_isBiextensional D.biextCollapse_isBiextensional e'⟩
  · rintro ⟨i⟩
    exact (C.equiv_biextCollapse.trans (FrameEquiv.ofIso i)).trans D.equiv_biextCollapse.symm

/-! ## Rectangular Frames (Garrabrant's "Partition into Rectangles") -/

/-- A Cartesian frame is a **partition into rectangles** if whenever two cells produce the same
world `a₀ · e₀ = a₁ · e₁`, the off-diagonal cell `a₀ · e₁` also produces that world.
Intuitively, the world description `W` is fine enough to factor cleanly across the Cartesian
boundary (every world `w ∈ image C` occupies a single combinatorial rectangle `A_w × E_w`). -/
def IsRectangular (C : CartesianFrame W) : Prop :=
  ∀ a₀ a₁ e₀ e₁, C.eval a₀ e₀ = C.eval a₁ e₁ → C.eval a₀ e₀ = C.eval a₀ e₁

theorem isRectangular_dual {C : CartesianFrame W} (h : C.IsRectangular) :
    C.dual.IsRectangular := by
  intro e₀ e₁ a₀ a₁ heq
  have h1 := h a₀ a₁ e₀ e₁ heq
  have h2 := h a₁ a₀ e₁ e₀ heq.symm
  exact heq.trans h2

theorem isRectangular_biextCollapse {C : CartesianFrame W} (h : C.IsRectangular) :
    C.biextCollapse.IsRectangular := by
  intro qa₀ qa₁ qe₀ qe₁ heq
  induction qa₀ using Quotient.inductionOn with | h a₀ =>
  induction qa₁ using Quotient.inductionOn with | h a₁ =>
  induction qe₀ using Quotient.inductionOn with | h e₀ =>
  induction qe₁ using Quotient.inductionOn with | h e₁ =>
  exact h a₀ a₁ e₀ e₁ heq

end CartesianFrame

end Rati.Cartesian
