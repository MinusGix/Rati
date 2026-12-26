/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRare

/-!
# Recovering the full shared partition

A shared label under budget is constant, or some event of that label is
one agreeing rectangle. Tight conditional entropy then prevents the label
from splitting either side of that cut.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Converse
open Real

variable {E S : Type} [Fintype E] {μ : Law E} {n : Noise} {proj : E → World}
  {P : E → Prop} {X Y : E → Report}

/-- Accumulate labels until their total reaches the threshold. Only the
realized image needs to be finite. -/
private theorem dichotomy (μ : Law E) (s : E → S) (B : Bounds n) :
    (∃ A : S → Prop, B.d ≤ volume μ (A ∘ s) ∧ volume μ (A ∘ s) ≤ 2) ∨
      ∃ z, volume μ (fun e => s e ≠ z) < B.d := by
  classical
  by_cases large : ∃ A : S → Prop, B.d ≤ volume μ (A ∘ s) ∧ volume μ (A ∘ s) ≤ 2
  · exact Or.inl large
  right
  have tiny (A : S → Prop) (lo : volume μ (A ∘ s) ≤ 2) : volume μ (A ∘ s) < B.d :=
    lt_of_not_ge fun ge => large ⟨A, ge, lo⟩
  by_cases heavy : ∃ z, 2 ≤ volume μ (fun e => s e = z)
  · obtain ⟨z, hz⟩ := heavy
    exact ⟨z, tiny (fun i => i ≠ z) (by
      change volume μ (fun e => ¬ s e = z) ≤ 2
      rw [volume_compl]
      linarith)⟩
  have one (z : S) : volume μ (fun e => s e = z) < B.d :=
    tiny (fun i => i = z) (le_of_not_ge fun h => heavy ⟨z, h⟩)
  have all (u : Finset S) : volume μ (fun e => s e ∈ u) < B.d := by
    induction u using Finset.induction_on with
    | empty =>
      simpa [volume] using B.pos.trans_le B.kd
    | @insert z u hz ih =>
      apply tiny (fun i => i ∈ insert z u)
      simp only [Function.comp_def, Finset.mem_insert]
      rw [volume_or μ (P := fun e => s e = z) (Q := fun e => s e ∈ u)
        (fun _ h k => hz (h ▸ k))]
      linarith only [ih, one z, B.small]
  have bad := all (Finset.univ.image s)
  simp [volume, ← Finset.mul_sum, μ.p.sum_eq_one] at bad
  linarith [B.small]

variable {s : E → S}

/-- A coarsening that uses the entire conditional entropy budget leaves no
further freedom in the label at a fixed report. -/
private theorem coarsen (r : Rows μ P X) (hx : Uniform μ X)
    (read : Function.FactorsThrough (event P) s) (cost : μ.given s X ≤ n.target) :
    r.sum binEntropy ≤ 4 * n.target ∧
    (r.sum binEntropy = 4 * n.target →
      Function.FactorsThrough s (fun e => (event P e, X e))) := by
  have sub : Function.FactorsThrough (fun e => (event P e, X e)) (fun e => (s e, X e)) :=
    fun _ _ h => Prod.ext (read (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have le := μ.H_mono sub
  rw [r.entropy hx]
  unfold Law.given at cost ⊢
  refine ⟨by linarith, fun tight _ _ he => ?_⟩
  exact congrArg Prod.fst ((μ.H_eq_iff sub).mp (by linarith) he)

/-- In a rectangle or its complement, two points can be joined through
at least one of the two opposite corners of their report pairs. -/
private theorem connected (h : Table n μ X Y) (b : Bool)
    (cut : ∀ e, P e ↔ bit (X e) = b ∧ bit (Y e) = b)
    (l : Function.FactorsThrough s (fun e => (event P e, X e)))
    (r : Function.FactorsThrough s (fun e => (event P e, Y e))) :
    Function.FactorsThrough s (event P) := by
  intro u v he
  obtain ⟨w, wx, wy⟩ := h.realizes (X u) (Y v)
  obtain ⟨z, zx, zy⟩ := h.realizes (X v) (Y u)
  have corner : event P w = event P u ∨ event P z = event P u := by
    simp only [event, decide_eq_decide, cut, wx, wy, zx, zy] at he ⊢
    tauto
  rcases corner with hw | hz
  · exact (l (Prod.ext hw wx)).symm.trans (r (Prod.ext (hw.trans he) wy))
  · exact (r (Prod.ext hz zy)).symm.trans (l (Prod.ext (hz.trans he) zx))

private theorem tie_eq (b : Bool) (u v : World) :
    ((left u = b ∧ right u = b) ↔ (left v = b ∧ right v = b)) ↔
    tie u (!b) = tie v (!b) := by
  unfold tie
  cases b <;> cases left u <;> cases right u <;> cases left v <;> cases right v <;> decide

theorem shape (push : μ.Push n.law proj) (s : E → S)
    (hx : μ.given s (obs false ∘ proj) ≤ n.target)
    (hy : μ.given s (obs true ∘ proj) ≤ n.target)
    (joint : log 2 - binEntropy n.p + μ.given s (obs false ∘ proj) +
      μ.given s (obs true ∘ proj) - μ.H s ≤ n.target) :
    (∀ u v, s u = s v) ∨
      ∃ b, ∀ u v, s u = s v ↔ tie (proj u) b = tie (proj v) b := by
  obtain ⟨B⟩ := bounds n
  have h := table push
  rcases dichotomy μ s B with ⟨A, lo, hi⟩ | ⟨z, small⟩
  · right
    have read : Function.FactorsThrough (event (A ∘ s)) s := by
      intro u v he
      simp [event, he]
    obtain ⟨r⟩ := sorted (A ∘ s) h.first
    obtain ⟨u⟩ := sorted (A ∘ s) h.second
    obtain ⟨hr, er⟩ := coarsen r h.first read hx
    obtain ⟨hu, eu⟩ := coarsen u h.second read hy
    have mass := no_middle B r.toSide u.toSide lo (r.overlap_le u h B) hr hu
    obtain ⟨tr, tu⟩ := Side.large r.toSide u.toSide mass hi hr hu
      (r.capacity u h) (u.capacity r h.swap)
    obtain ⟨b, cut⟩ := r.agreement u h tr tu
    have back := connected h b cut (er tr.tight) (eu tu.tight)
    refine ⟨!b, fun x y => ?_⟩
    have eq : s x = s y ↔ event (A ∘ s) x = event (A ∘ s) y :=
      ⟨fun he => read he, fun he => back he⟩
    rw [eq, ← tie_eq]
    simp only [event, decide_eq_decide, cut]
    rfl
  · left
    have fixed (e : E) : s e = z := by
      by_contra ne
      exact joint.not_gt (rare s z h B (volume_pos μ (P := fun w => s w ≠ z) ne) small.le)
    exact fun u v => (fixed u).trans (fixed v).symm

end Rati.Condensation.NoisyParity.Converse
