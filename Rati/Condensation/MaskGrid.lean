/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MaskCoupling

/-!
# A compact set of attainable costs and tests on two small masks
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Private
open Real Set Rati.Learning Law

variable {E D X U V S J A : Type} [Fintype E] [Fintype D] [Fintype U] [Fintype V] [Fintype J]
  (m : E → ℝ) (μ : Law D) (p : D → E) (x : Bool → E → X) (loss : J → X × X → A → ℝ)

/-- Two private masks supported on m+3 points each for m tests. -/
abbrev Key (J : Type) [Fintype J] := Fin (Fintype.card J + 3)
abbrev Grid (E J : Type) [Fintype J] := E × Key J × Key J
abbrev Weights (J : Type) [Fintype J] := (Key J → ℝ) × (Key J → ℝ)

/-- Attach the decoder's action to a name for the cell of the shared
partition. Equal labels must give the same action. -/
abbrev Plan (E J A : Type) [Fintype J] := Grid E J → A × Grid E J

/-- All source and mask masses may be zero. Later, restrict the
source to its positive support or split a cell into many worlds. -/
abbrev Parameters (E J : Type) [Fintype J] := (E → ℝ) × Weights J

def prob (w : Weights J) (z : Grid E J) := m z.1 * (w.1 z.2.1 * w.2 z.2.2)

def H {Y : Type} (f : Grid E J → Y) (w : Weights J) := Weighted.entropy (prob m w) f

def term (s : Grid E J → S) (i : Bool) (w : Weights J) :=
  H m (fun z => (s z,masked x i z)) w - H m (masked x i) w

def sharedInfo :=
  Weighted.entropy m (x false) + Weighted.entropy m (x true) - Weighted.entropy m (reports x)

def cost (s : Grid E J → S) (w : Weights J) :=
  let a := term m x s false w
  let b := term m x s true w
  max (max a b) (sharedInfo m x + a + b - H m s w)

def profile (c : Plan E J A) (w : Weights J) : ℝ × (J → ℝ) :=
  (cost m x c w,fun j => ∑ z, prob m w z * loss j (reports x z.1) (c z).1)

omit [Fintype E] in
theorem continuous_prob :
    Continuous (fun z : Parameters E J => prob z.1 z.2) := by
  unfold prob
  fun_prop

theorem continuous_H {Y : Type} (f : Grid E J → Y) :
    Continuous (fun z : Parameters E J => H z.1 f z.2) :=
  (Weighted.continuous_entropy f).comp continuous_prob

theorem continuous_profile (c : Plan E J A) :
    Continuous (fun z : Parameters E J => profile z.1 x loss c z.2) := by
  have h (i) : Continuous (fun z : Parameters E J => term z.1 x c i z.2) :=
    (continuous_H _).sub (continuous_H _)
  have a : Continuous (fun z : Parameters E J => sharedInfo z.1 x) :=
    (((Weighted.continuous_entropy _).add (Weighted.continuous_entropy _)).sub
      (Weighted.continuous_entropy _)).comp continuous_fst
  refine Continuous.prodMk ((h false |>.max (h true)).max
    (((a.add (h false)).add (h true)).sub (continuous_H c))) ?_
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro z _
  exact ((continuous_apply z).comp continuous_prob).mul continuous_const

def profilesAt : Set (ℝ × (J → ℝ)) :=
  ⋃ c : Plan E J A, profile m x loss c '' (Seed.weights (Key J) ×ˢ Seed.weights (Key J))

abbrev profiles (ρ : Law E) (y : Bool → E → X) (g : J → X × X → A → ℝ) :=
  profilesAt (ρ.mass id) y g

theorem continuous_profile_at (c : Plan E J A) : Continuous (profile m x loss c) := by
  have h := (continuous_profile x loss c).comp
    (show Continuous fun w : Weights J => (m,w) from continuous_const.prodMk continuous_id)
  exact h

theorem compact_profiles [Finite A] (ρ : Law E) (x : Bool → E → X)
    (loss : J → X × X → A → ℝ) : IsCompact (profiles ρ x loss) := by
  unfold profiles profilesAt
  apply isCompact_iUnion
  intro c
  exact ((Seed.weights_compact _).prod (Seed.weights_compact _)).image
    (continuous_profile_at _ _ _ c)

theorem info_eq : sharedInfo (μ.mass p) x = info μ (fun i => x i ∘ p) := by
  have e {Y : Type} (g : E → Y) : Weighted.entropy (μ.mass p) g = μ.H (g ∘ p) :=
    Weighted.entropy_eq (e := p) (ρ := μ) (fun _ => rfl) _
  rw [sharedInfo,e,e,e,info,joint_reports]
  rfl

variable (α : Law U) (β : Law V) (e : U ↪ Key J) (f : V ↪ Key J)

def place : D × U × V → Grid E J := Prod.map p (Prod.map e f)

omit [Fintype E] in
theorem prob_eq (z : Grid E J) :
    (μ.prod (α.prod β)).mass (place p e f) z = prob (μ.mass p) (α.mass e,β.mass f) z := by
  rw [place,prod_mass,prod_mass]
  rfl

theorem term_eq (s : Grid E J → S) (i : Bool) :
    term (μ.mass p) x s i (α.mass e,β.mass f) =
      (μ.prod (α.prod β)).given (s ∘ place p e f) (masked (fun j => x j ∘ p) i) := by
  unfold term H
  rw [Weighted.entropy_eq (prob_eq μ p α β e f),Weighted.entropy_eq (prob_eq μ p α β e f)]
  apply Law.given_congr
  intro u v
  cases i <;> simp [masked,place]

theorem cost_eq (s : Grid E J → S) :
    cost (μ.mass p) x s (α.mass e,β.mass f) =
      objective (μ.prod (α.prod β)) (masked (fun j => x j ∘ p)) (s ∘ place p e f) := by
  unfold cost objective H
  rw [term_eq,term_eq,Weighted.entropy_eq (prob_eq μ p α β e f),info_masked,info_eq]

theorem profile_eq (c : Plan E J A) :
    profile (μ.mass p) x loss c (α.mass e,β.mass f) =
      (objective (μ.prod (α.prod β)) (masked (fun j => x j ∘ p)) (c ∘ place p e f),
       fun j => (μ.prod (α.prod β)).p.expect
         (fun w => loss j (reports x (p w.1)) (c (place p e f w)).1)) := by
  refine Prod.ext (cost_eq μ p x α β e f c) (funext fun j => ?_)
  have eq := (μ.prod (α.prod β)).group_on (place p e f)
    Finset.univ (fun _ => Finset.mem_univ _)
    (fun z => loss j (reports x z.1) (c z).1)
  simp_rw [prob_eq] at eq
  exact eq

end Rati.Condensation.TwoReader.Private
