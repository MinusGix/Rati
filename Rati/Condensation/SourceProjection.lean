/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Replay
import Rati.Condensation.ExactAttainable

/-!
# The extra price of state information beyond a projection

Keep the two reports fixed while replacing the state Z by a
function R of Z. A forecast Q that reads out a label T pays
exactly two additional conditional mutual informations on Z.
Only the information about Z in T itself is unavoidable.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function

variable {E Z G F B X D : Type} [Fintype E] [Fintype Z] [Fintype G] [Fintype F] [Fintype D]
    {μ : Law E} {ρ : Law Z} {ω : Law G} {ν : Law F}
    {r : Z → E} {u : G → Z} {t : G → D} {x : Bool → E → X} {v : ℝ}

/-- Information about the original state in the label, given the
projected state. This depends only on their joint law. -/
def extra (ω : Law G) (u : G → Z) (r : Z → E) (t : G → D) :=
  ω.given t (r ∘ u) - ω.given t u

omit [Fintype Z] [Fintype E] [Fintype D] in
theorem extra_nonneg (ω : Law G) (u : G → Z) (r : Z → E) (t : G → D) :
    0 ≤ extra ω u r t :=
  sub_nonneg.mpr (ω.given_le _ (fun _ _ e => congrArg r e))

omit [Fintype D] in
theorem split_price (x : Bool → E → X) (p : ρ.Push μ r) (h : ω.Push ρ u)
    {q : G → B} (d : FactorsThrough t q) :
    price (fun i => x i ∘ r) h q =
      price x (h.comp p) q + extra ω u r t +
      (ω.given q (fun w => (t w,r (u w))) - ω.given q (fun w => (t w,u w))) := by
  simp only [price,extra,comp_assoc]
  rw [ω.given_split_of_factor d u,ω.given_split_of_factor d (r ∘ u)]
  simp only [comp_apply]
  ring

omit [Fintype D] in
theorem extra_lower (x : Bool → E → X) (p : ρ.Push μ r) (h : ω.Push ρ u)
    {q : G → B} (d : FactorsThrough t q) :
    price x (h.comp p) q + extra ω u r t ≤ price (fun i => x i ∘ r) h q := by
  rw [split_price x p h d]
  exact le_add_of_nonneg_right (sub_nonneg.mpr
    (ω.given_le _ (fun _ _ e => congrArg (Prod.map id r) e)))

theorem of_read {p : F → E} [Finite B] (h : ν.Push μ p) {q : F → B} {s : F → D}
    (b : price x h q ≤ v) (l : FactorsThrough s q) : Dominated μ x (h.observe s) v := by
  classical
  let _ := Fintype.ofFinite B
  have := ν.nonempty.map s
  obtain ⟨g,e⟩ := (factorsThrough_iff s).mp l
  exact ⟨F,B,_,_,ν,p,q,h,b,Channel.ofDet g,(h.observe_map q g).trans (congrArg _ e.symm)⟩

theorem Dominated.project (p : ρ.Push μ r) (h : ω.Push ρ u)
    (a : Dominated ρ (fun i => x i ∘ r) (h.observe t) v) :
    Dominated μ x ((h.comp p).observe t) (v - extra ω u r t) := by
  obtain ⟨F,B,i,j,ν,z,q,s,g,b,d,o⟩ := a.with_label
  have m := Push.joint_of_observe o
  have k : ν.SameLaw (fun w => (r (z w),s w)) ω (fun w => (r (u w),t w)) :=
    m.map (Prod.map r id)
  have c : extra ν z r s = extra ω u r t :=
    congrArg₂ (· - ·) (SameLaw.given (k.map Prod.swap)) (SameLaw.given (m.map Prod.swap))
  rw [← k.observe (g.comp p) (h.comp p),← c]
  exact of_read _ (le_sub_iff_add_le.mpr ((extra_lower x p g d).trans b)) d

/-- Reproduce the optimal coarse forecast conditional on the label
and the coarse state. It has no additional dependence on the fine
state once these two values are known. -/
theorem Dominated.lift (p : ρ.Push μ r) (h : ω.Push ρ u)
    (a : Dominated μ x ((h.comp p).observe t) v) :
    Dominated ρ (fun i => x i ∘ r) (h.observe t) (v + extra ω u r t) := by
  obtain ⟨F,B,i,j,ν,z,q,s,g,b,d,o⟩ := a.with_label
  have m : ω.SameLaw (fun w => (t w,r (u w))) ν (fun v => (s v,z v)) :=
    (Push.joint_of_observe o.symm).map Prod.swap
  obtain ⟨U,k,κ,f,c,l,y⟩ := m.replay
  let w := ω.prod κ
  let base := ω.prod_fst κ
  have z' : z ∘ f = r ∘ u ∘ Prod.fst := funext fun i => congrArg Prod.snd (l i)
  have s' : s ∘ f = t ∘ Prod.fst := funext fun i => congrArg Prod.fst (l i)
  have a' : FactorsThrough (t ∘ Prod.fst) (q ∘ f) := s' ▸ (show
      FactorsThrough (s ∘ f) (q ∘ f) from fun _ _ e => d e)
  have same : (base.comp h).observe (t ∘ Prod.fst) = h.observe t :=
    SameLaw.observe (fun i => base.mass (fun v => (u v,t v)) i) _ _
  rw [← same]
  apply of_read (base.comp h) _ a'
  have no : w.given (q ∘ f) (fun a => (t a.1,r (u a.1))) ≤
      w.given (q ∘ f) (fun a => (t a.1,u a.1)) := by
    have l' : (fun a => (t a.1,r (u a.1))) = (fun a => (s a,z a)) ∘ f :=
      funext fun i => (l i).symm
    rw [l',c.given,← y q]
    exact w.given_le _ fun _ _ e => congrArg (fun a => (t a,u a)) e
  have eq : price x ((base.comp h).comp p) (q ∘ f) = price x g q := by
    have k := objective_pull c (fun i => x i ∘ z) q
    simp only [comp_assoc,z'] at k
    have e : w.given (q ∘ f) (r ∘ u ∘ Prod.fst) = ν.given q z := z' ▸ c.given q z
    exact congrArg₂ (· - ·) k e
  have fee : extra w (u ∘ Prod.fst) r (t ∘ Prod.fst) = extra ω u r t :=
    congrArg₂ (· - ·) (base.given t (r ∘ u)) (base.given t u)
  rw [split_price _ p _ a',eq,fee]
  exact (add_le_of_nonpos_right (sub_nonpos.mpr no)).trans (add_le_add b le_rfl)

end Rati.Condensation.TwoReader.Experiment
