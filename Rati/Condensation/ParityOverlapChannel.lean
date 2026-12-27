/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MarkedChannel
import Rati.Condensation.ParityOverlapPlan

/-!
# Extracting the common part of a strict readout

At each output use the smaller of the two bit probabilities as
a bit-independent part. The residual output can be attributed
to just one bit. This is done before looking at the source.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Overlap
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order Marginal Counts

variable (p : Noise) {D : Type} [Fintype D] (G : Channel Bool D ℝ)

def shared (d : D) := min (G false d) (G true d)

def split (d : D) : Option Bool → ℝ
  | none => shared G d
  | some b => (G b d - shared G d) / 2

theorem nonnegative (d : D) (j : Option Bool) : 0 ≤ split G d j := by
  cases j with
  | none => exact le_min ((G false).nonneg d) ((G true).nonneg d)
  | some b =>
    refine div_nonneg (sub_nonneg.mpr ?_) zero_le_two
    cases b
    · exact min_le_left _ _
    exact min_le_right _ _

theorem total : ∑ d, ∑ j, split G d j = 1 := by
  have h (d) : ∑ j, split G d j = (G true d + G false d) / 2 := by
    rw [Fintype.sum_option,Fintype.sum_bool]
    simp only [split]
    ring
  simp only [h,← Finset.sum_div,Finset.sum_add_distrib,ProbDist.sum_eq_one]
  norm_num

theorem shared_pos {E : Type} (K : Channel E Bool ℝ)
    (e : (G.comp K).decisions ≠ K.decisions) : 0 < ∑ d, shared G d := by
  by_contra! l
  have z (d : D) : shared G d ≤ 0 :=
    (Finset.single_le_sum (f := shared G) (fun i _ => nonnegative G i none)
      (Finset.mem_univ d)).trans l
  let f : D → Bool := fun d => decide (0 < G true d)
  have m (d) (b : Bool) (u : 0 < G b d) : f d = b := by
    cases b
    · have t : ¬0 < G true d := fun h => (z d).not_gt (lt_min u h)
      simp [f,t]
    simp [f,u]
  have a : (Channel.ofDet f).comp G = Channel.id := by
    ext i b
    rw [Channel.comp_apply]
    calc
      _ = ∑ d, G i d * Channel.id (R := ℝ) i b := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rcases ((G i).nonneg d).eq_or_lt with k|k
        · rw [← k,zero_mul,zero_mul]
        simp [Channel.id,m d i k]
      _ = _ := by rw [← Finset.sum_mul,ProbDist.sum_eq_one,one_mul]
  exact e (Channel.decisions_eq.mpr ⟨⟨Channel.ofDet f,by
    rw [← Channel.comp_assoc,a,Channel.id_comp]⟩,G,rfl⟩)

theorem joint_bit (x : State) (b : Bool) :
    (square p).p x * bitChannel p x b = (raised p b).p x / 2 := by
  rw [bitChannel,(triple_push p).observe_mass]
  refine ((uniform Bool).compound_pair (raised p) source x b).trans ?_
  rw [Counts.fair,show (raised p b).mass (fun a => source ⟨b,a⟩) x =
    (raised p b).p x from (raised p b).push_id x]
  ring

theorem reproduce (x : State) (d : D) :
    ∑ j, split G d j * (base p j).p x = (square p).p x * G.comp (bitChannel p) x d := by
  have a := raised_mixture p x
  rw [ProbDist.expect,Fintype.sum_bool,Counts.fair,Counts.fair] at a
  rw [Fintype.sum_option,Fintype.sum_bool,Channel.comp_apply,Fintype.sum_bool,mul_add,
    ← mul_assoc,joint_bit,← mul_assoc,joint_bit]
  simp only [split,base,← a]
  ring

theorem representation (e : (G.comp (bitChannel p)).decisions ≠ (bitChannel p).decisions) :
    ∃ (F : Type) (_ : Fintype F) (w : Law F) (t : F ↪ D)
      (U : Type) (_ : Fintype U) (κ : Law U) (v : F → U → Option Bool)
      (P : F → Law State) (m : Mixture w P (square p)),
      (∀ i, Mixture κ (localLaw p v i) (P i)) ∧
      m.push.observe (t ∘ Sigma.fst) = G.comp (bitChannel p) ∧
      w.p.expect (room p κ v) = (1 - p.p) * ∑ d, shared G d ∧ 0 < w.p.expect (room p κ v) := by
  obtain ⟨F,i,w,t,U,j,κ,v,a⟩ := Marked.present (nonnegative G) (total G)
  obtain ⟨P,m,h,b⟩ := a.realize (R := base p) (reproduce p G)
  have u : w.p.expect (room p κ v) = (1 - p.p) * ∑ d, shared G d := by
    let g := fun i : Option Bool => if i = none then 1 - p.p else 0
    refine (w.p.expect_congr (room_eq p κ v)).trans ((a.average g).trans ?_)
    simp [g,split,Finset.mul_sum,mul_comm]
  exact ⟨F,i,w,t,U,j,κ,v,P,m,h,b,u,u.symm ▸ mul_pos
    (by linarith only [p.small]) (shared_pos G _ e)⟩

end Rati.Condensation.NoisyParity.Words.Overlap
