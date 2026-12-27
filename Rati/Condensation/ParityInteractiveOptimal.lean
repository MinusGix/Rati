/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveModel
import Rati.Condensation.ParityParallelComparison
import Rati.Condensation.SupportBound

/-!
# When can any finite public conversation attain the joint optimum?
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority TwoReader

variable {d : ℕ}
variable {U V E S : Type} [Fintype U] [Fintype V] [Fintype E]
  {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
  {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D}

omit [Fintype E] [Fintype U] [Fintype V] in
/-- The disagreement corners get the same answer. Crossing them
gives an agreement that must get a different answer. -/
theorem gate_obstruction {f : World U V → S} (u : U) (v : V) (h : Rectangular f)
    (b : Bool) (e : ∀ w z, f w = f z ↔ gate b (bits w) = gate b (bits z)) : False := by
  let w : World U V := ((b,u),(!b,v))
  let z : World U V := ((!b,u),(b,v))
  have eq := h w z ((e w z).mpr (by cases b <;> simp [w,z,bits,gate]))
  have bad := (e w (w.1,z.2)).mp eq
  cases b <;> simp [w,z,bits,gate] at bad

theorem Public.no_gate {s : E → S} (h : Public d proj s)
    (push : ρ.Push (law n μ ν) proj) : ¬ GateShared proj s := by
  obtain ⟨T,f,k,l⟩ := h
  rintro ⟨b,g⟩
  obtain ⟨u⟩ := μ.nonempty
  obtain ⟨v⟩ := ν.nonempty
  refine gate_obstruction u v k.rectangular b (fun w z => ?_)
  obtain ⟨w,rfl⟩ := push.surjective w
  obtain ⟨z,rfl⟩ := push.surjective z
  exact (l w z).symm.trans (g w z)

theorem pinned_table {f : World U V → S}
    (h : Weak.PinnedTable n (Axis.ofMask μ) (Axis.ofMask ν) f) : Transcript 2 f := by
  rcases h with l|r
  · exact marked l
  exact (marked r).swap

omit [Fintype E] in
theorem pinned_shared {s : E → S} (h : Weak.PinnedShared n μ ν proj s) : Public 2 proj s := by
  obtain ⟨f,k,rfl⟩ := h
  exact ⟨_,f,pinned_table k,fun _ _ => Iff.rfl⟩

/-- A complete transcript attaining the joint encoder optimum can
always be implemented with two messages on the same reports. -/
theorem compress (push : ρ.Push (law n μ ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a)
    (h : Public d proj (a Finset.univ)) (opt : worst ρ (fun i => obs i ∘ proj) a = optimum n) :
    star.p ≤ n.p ∧ Weak.PinnedShared n μ ν proj (a Finset.univ) ∧
      Public 2 proj (a Finset.univ) := by
  have f := (((fullSolution n).2 push dec).mp opt).1
  rcases f with ⟨_,g⟩|⟨hi,k⟩
  · exact (h.no_gate push g).elim
  exact ⟨hi,k,pinned_shared k⟩

theorem strict_before (push : ρ.Push (law n μ ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a)
    (h : Public d proj (a Finset.univ)) (lo : n.p < star.p) :
    optimum n < worst ρ (fun i => obs i ∘ proj) a :=
  (optimum_le push dec).lt_of_ne fun e => lo.not_ge (compress push dec h e.symm).1

theorem depth (push : ρ.Push (law n μ ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a)
    (h : Public d proj (a Finset.univ)) (opt : worst ρ (fun i => obs i ∘ proj) a = optimum n) :
    2 ≤ d := by
  by_contra! small
  have ok : excesses ρ (fun i => obs i ∘ proj) a ∈ Parallel.available n μ ν :=
    ⟨_,inferInstance,ρ,proj,_,a,push,dec,h.single (by omega),rfl⟩
  have b := Parallel.lower n (Parallel.of_available n ok)
  exact (Parallel.joint_advantage n).not_ge (b.trans_eq opt)

def Attains (n : Noise) (μ : Law U) (ν : Law V) (d : ℕ) :=
  ∃ z ∈ (protocol d).available n μ ν, maxExcess z = optimum n

/-- This also characterizes unlimited finite interaction for fixed
private laws. The two required rates may be supplied in either order. -/
theorem fixed_iff :
    Attains n μ ν d ↔ 2 ≤ d ∧ star.p ≤ n.p ∧ Weak.Fits n μ ν := by
  constructor
  · rintro ⟨_,⟨_,_,_,_,_,_,push,dec,h,rfl⟩,e⟩
    obtain ⟨hi,k,_⟩ := compress push dec h e
    exact ⟨depth push dec h e,hi,k.fits⟩
  rintro ⟨le,hi,fit⟩
  obtain ⟨s,k⟩ := fit.table
  have h : Public d id s := ⟨_,s,(pinned_table k).mono le,fun _ _ => Iff.rfl⟩
  have p := (law n μ ν).push_id
  refine ⟨_,(protocol d).sent n μ ν s h,?_⟩
  rw [← Local.sharedCosts_eq p (s := s) (f := s) (fun _ _ => Iff.rfl),← objective_eq_maxExcess,
    optimum_eq_pinScore]
  exact (TiesOnFour.shared_iff (tiesOnFour n) p).mpr (Or.inr ⟨hi,s,k,rfl⟩)

/-- A single reply suffices exactly when *any* finite number of
public messages suffices. This is an attainment statement. -/
theorem rounds_iff (n : Noise) (d : ℕ) :
    (∃ z ∈ (protocol d).attainable n, maxExcess z = optimum n) ↔
      2 ≤ d ∧ star.p ≤ n.p := by
  constructor
  · rintro ⟨z,⟨U,V,_,_,μ,ν,h⟩,e⟩
    have a := fixed_iff.mp (show Attains n μ ν d from ⟨z,h,e⟩)
    exact ⟨a.1,a.2.1⟩
  rintro ⟨le,hi⟩
  obtain ⟨μ,k⟩ := Weak.fits_ternary (pinScore_pinned n hi)
  obtain ⟨z,h,e⟩ := (fixed_iff (d := d)).mpr ⟨le,hi,k⟩
  exact ⟨z,(protocol d).of_available h,e⟩

end Rati.Condensation.NoisyParity.Masks.Interactive
