/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySquareEquality
import Rati.Condensation.ParityProjection

/-!
# Exact recovery from the two parity bits

On either line of the noisy square the two atom masses are positive
and different. A label distribution on that line determines the label
at each endpoint. Equality of the charges therefore deletes all private
masks and all hidden randomization at once.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set TwoReader

namespace Sections
open Rati.Learning

variable {U V E S K : Type} [Fintype U] [Fintype V] [Fintype E] [Fintype K]
    {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {κ : Law K} {proj : E → World U V}
    {read : World U V × K → E} {s : E → S}

private def axis (i : Bool) : Bool × Bool → Bool := if i then Prod.snd else Prod.fst

/-- A row or column distribution specifies both entries uniquely. -/
private theorem recover (n : Noise) (i : Bool) (f g : Bool × Bool → S) (w : Bool × Bool)
    (eq : (square n).mass (fun z => (f z, axis i z)) (f w, axis i w) =
      (square n).mass (fun z => (g z, axis i z)) (f w, axis i w)) : f w = g w := by
  classical
  by_contra ne
  cases i <;> rcases w with ⟨_|_,_|_⟩ <;>
    simp [square,Law.mass,Fintype.sum_prod_type,axis,cell,Ne.symm ne] at eq <;>
    split_ifs at eq <;> linarith only [eq,n.pos,n.small]

variable (h : Sample n μ ν ρ proj κ read)
    (a : ∀ w, binEntropy n.p < -log (ρ.mass s (s w)))
    (b : ρ.given s (obs false ∘ proj) + ρ.given s (obs true ∘ proj) ≤ binEntropy n.p)
include h a b

theorem Sample.line (m r : Index U V K) (i : Bool)
    (fixed : if i then m.1.2 = r.1.2 else m.1.1 = r.1.1) (w : Bool × Bool) :
    s (pick read m w) = s (pick read r w) := by
  let x := obs i ∘ proj
  let e := pick read
  have same : x ∘ e m = x ∘ e r := by
    funext z
    cases i <;> simp_all only [x,e,Function.comp_apply,pick,obs,h.base,↓reduceIte,
      Bool.false_eq_true]
  have key (z : Bool × Bool) : x (e m z) = x (e m w) ↔ axis i z = axis i w := by
    cases i <;> simp [x,e,pick,obs,h.base,axis]
  have mass (l : Index U V K) := (ρ.given_charge (square n) (e l) s x).2
    (h.charges a b l i) (e m w)
  have eq := (mass m).trans ((congrArg
    (fun y => (square n).mass y (x (e m w)) *
      ρ.mass (fun t => (s t,x t)) (s (e m w),x (e m w)) / ρ.mass x (x (e m w))) same).trans
    (mass r).symm)
  apply recover n i (s ∘ e m) (s ∘ e r) w
  have match_r (z : Bool × Bool) : x (e r z) = x (e m w) ↔ axis i z = axis i w := by
    rw [← show x (e m z) = x (e r z) from congrFun same z]
    exact key z
  classical
  simpa only [Law.mass,Prod.mk.injEq,key,match_r,Function.comp_apply] using eq

theorem Sample.fixed (m r : Index U V K) (w : Bool × Bool) :
    s (pick read m w) = s (pick read r w) := by
  let z : Index U V K := ((m.1.1,r.1.2),m.2)
  exact (h.line a b m z false rfl w).trans (h.line a b z r true rfl w)

/-- Given the two bits the shared record is deterministic, even on
a finite extension, with no bound on the number of labels. -/
theorem Sample.bits_only :
    ∃ f : Bool × Bool → S, s = f ∘ (bits ∘ proj) ∧
      ∀ m, s ∘ pick read m = f := by
  have ne : Nonempty (Index U V K) := by
    by_contra! empty
    simpa [Index] using ((μ.prod ν).prod κ).p.sum_eq_one
  obtain ⟨m⟩ := ne
  refine ⟨s ∘ pick read m,?_,fun r => funext (h.fixed a b r m)⟩
  funext w
  obtain ⟨r,z,rfl⟩ := h.onto w
  have base : bits (proj (pick read r z)) = z := by simp [bits,pick,h.base]
  exact (h.fixed a b r m z).trans (congrArg (s ∘ pick read m) base.symm)

end Sections

end Rati.Condensation.NoisyParity.Masks
