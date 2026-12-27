/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ActiveProbing

/-!
# Comparing two-stage experiments branch by branch
-/

noncomputable section
namespace Rati.Learning.Channel

variable {X Y I J Z R : Type*} [Fintype I] [Fintype J] [Fintype Z] [Field R]
  [LinearOrder R] [IsStrictOrderedRing R] (A : Channel X I R) (B : I → Channel Y J R)
  (C : I → Channel Y Z R)

/-- Statistical completeness. Two functions of the observation with
identical expectations in every state agree at every output. For a
finite matrix this is independence of the columns. -/
def Complete : Prop :=
  ∀ u v : I → R, (∀ x, (A x).expect u = (A x).expect v) → ∀ i, u i = v i

/-- Draw a label from the first experiment, then run the indicated
experiment on the second parameter and retain only its answer. -/
def mixture : Channel (X × Y) Z R where
  kernel w := (A w.1).bind fun i => C i w.2

@[simp]
theorem mixture_apply (w : X × Y) (z : Z) :
    A.mixture C w z = ∑ i, A w.1 i * C i w.2 z := rfl

/-- Retain both the first label and the answer. -/
def tagged : Channel (X × Y) (I × J) R :=
  adaptiveChannel ⟨fun w => A w.1⟩ fun i => ⟨fun w => B i w.2⟩

@[simp]
theorem tagged_apply (w : X × Y) (a : I × J) :
    A.tagged B w a = A w.1 a.1 * B a.1 w.2 a.2 := rfl

theorem comp_tagged (G : I → Channel J Z R) (x : X) (y : Y) (z : Z) :
    (Channel.mk fun a : I × J => G a.1 a.2).comp (A.tagged B) (x, y) z =
      ∑ i, A x i * (G i).comp (B i) y z := by
  simp [Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

/-- A garbling of a tagged experiment can simulate a given mixture
exactly when it can simulate each component. Completeness is needed
only for necessity. -/
theorem tagged_mixture_iff (h : A.Complete) :
    (A.tagged B).BlackwellDominates (A.mixture C) ↔
      ∀ i, (B i).BlackwellDominates (C i) := by
  constructor
  · rintro ⟨G,e⟩
    let g : I → Channel J Z R := fun i => ⟨fun j => G (i, j)⟩
    refine fun i => ⟨g i,?_⟩
    ext y z
    apply h (fun k => (g k).comp (B k) y z) (fun k => C k y z) _ i
    intro x
    exact (comp_tagged A B g x y z).symm.trans
      (show G.comp (A.tagged B) (x, y) z = A.mixture C (x, y) z by rw [e])
  intro d
  choose g e using d
  refine ⟨⟨fun a => g a.1 a.2⟩,?_⟩
  ext ⟨x,y⟩ z
  rw [comp_tagged A B g]
  simp only [e,mixture_apply]

private theorem append_tag (K : Channel Y Z R) (i : I) [DecidableEq I] [DecidableEq Z] :
    ((ofDet (Prod.mk i)).comp K).BlackwellDominates K := by
  refine ⟨ofDet Prod.snd,?_⟩
  rw [← comp_assoc]
  have e : (ofDet (R := R) (Prod.snd : I × Z → Z)).comp (ofDet (Prod.mk i)) = id := by
    ext x z
    change ((ProbDist.dirac (i, x)).bind (fun a => ProbDist.dirac a.2)) z = _
    rw [ProbDist.dirac_bind]
    rfl
  rw [e,id_comp]

/-- For the same complete opening experiment the order of entire
transcripts is exactly the pointwise order of the reply channels. -/
theorem tagged_iff (h : A.Complete) :
    (A.tagged B).BlackwellDominates (A.tagged C) ↔
      ∀ i, (B i).BlackwellDominates (C i) := by
  classical
  have e : A.tagged C = A.mixture (fun i => (ofDet (Prod.mk i)).comp (C i)) := by
    ext ⟨x,y⟩ ⟨a,z⟩
    simp [mul_ite,ite_and,Finset.sum_ite_irrel]
  rw [e,tagged_mixture_iff _ _ _ h]
  exact forall_congr' fun i => ⟨fun d => d.trans (append_tag _ _),
    fun d => d.trans ⟨ofDet (Prod.mk i),rfl⟩⟩

/-- Simulating an experiment about the second parameter alone
requires being able to simulate it after every opening label. -/
theorem tagged_snd_iff (h : A.Complete) (K : Channel Y Z R) :
    (A.tagged B).BlackwellDominates (Channel.mk fun w : X × Y => K w.2) ↔
      ∀ i, (B i).BlackwellDominates K := by
  have e : (Channel.mk fun w : X × Y => K w.2) = A.mixture (fun _ => K) := by
    ext w z
    simp [← Finset.sum_mul,ProbDist.sum_eq_one]
  rw [e,tagged_mixture_iff _ _ _ h]

end Rati.Learning.Channel
