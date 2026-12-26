/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySolution
import Rati.Condensation.ParityPeakCertificate

/-!
# Reading a parity from an optimal shared record

The optimal worst excess varies continuously through the crossing.
The residual entropy of either bit given only the shared record has
a gap. A gate and ordered flags can tie at the same noise despite
very different prediction losses.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

open Weak

variable {E U V S : Type} [Fintype E] [Fintype U] [Fintype V]
    {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V} {s : E → S}

/-- Uncertainty of either parity after reading the agreement gate. -/
def gateLoss (p : ℝ) := log 2 + binEntropy p / 2 - binEntropy ((1 - p) / 2)

theorem gateLoss_cap (lo : n.p ≤ star.p) : gateLoss n.p < 0.2325 := by
  have p : n.p ≤ 0.16 := by linarith only [lo,Trial.peak_short.2.2]
  let m : Noise := ⟨(1-n.p)/2,by linarith only [p],by linarith only [n.pos]⟩
  have c : corr m = n.p := by simp only [corr,m]; ring
  have h : High m := by unfold High; rw [c]; linarith only [p]
  have b := h.info
  rw [information,c] at b
  change log 2 - binEntropy ((1 - n.p) / 2) ≤ _ at b
  have u := binEntropy_strictMonoOn.monotoneOn
    ⟨n.pos.le,by linarith only [p]⟩
    ⟨n.pos.le.trans lo,by linarith only [Trial.peak_short.2.2]⟩ lo
  rw [gateLoss]
  linarith only [b,u,Trial.peak_short.1.2,mul_self_le_mul_self n.pos.le p]

theorem parity_floor (hi : star.p ≤ n.p) : 0.4379 < binEntropy n.p := by
  have u := binEntropy_strictMonoOn.monotoneOn
    ⟨by linarith only [Trial.peak_short.2.1],by linarith only [Trial.peak_short.2.2]⟩
    ⟨n.pos.le,by linarith only [n.small]⟩ hi
  linarith only [u,Trial.peak_short.1.1]

variable (push : ρ.Push (law n μ ν) proj)
include push

private theorem bit_entropy (i : Bool) : ρ.H (parity i ∘ proj) = log 2 := by
  rw [ρ.H_binary,parity_mass push,one_div,binEntropy_two_inv]

theorem GateShared.readout (g : GateShared proj s) (i : Bool) :
    ρ.given (parity i ∘ proj) s = gateLoss n.p := by
  have z : ρ.given s (bits ∘ proj) = 0 := by
    obtain ⟨b,h⟩ := g
    exact (ρ.given_zero_iff _ _).mpr (fun a d e => (h a d).mpr (congrArg (gate b) e))
  have y := (ρ.given_zero_iff _ _).mpr g.deterministic
  have m : maskInfo ρ proj s i = 0 := by
    have l := (mask_bounds push s).1
    rw [z,y] at l
    have b (j : Bool) : 0 ≤ maskInfo ρ proj s j := maskInfo_nonneg _
    cases i <;> linarith only [l,b false,b true]
  have r := ρ.given_swap s (parity i ∘ proj)
  rw [maskInfo,(g.budgets push).2] at m
  rw [gateLoss]
  linarith only [m,r,bit_entropy push i,(g.budgets push).1]

theorem Weak.PinnedShared.readout (hi : star.p ≤ n.p) (f : PinnedShared n μ ν proj s) (i : Bool) :
    ρ.given (parity i ∘ proj) s = binEntropy n.p + maskInfo ρ proj s i := by
  obtain ⟨b,c⟩ := f.budgets push (pinScore_pinned n hi)
  rw [maskInfo,c]
  rw [information] at b
  linarith only [b,bit_entropy push i,ρ.given_swap s (parity i ∘ proj)]

theorem OptimalShared.readout (h : OptimalShared n μ ν proj s) (i : Bool) :
    (n.p ≤ star.p ∧ ρ.given (parity i ∘ proj) s = gateLoss n.p ∧
      ρ.given (parity i ∘ proj) s < 0.2325) ∨
    (star.p ≤ n.p ∧ ρ.given (parity i ∘ proj) s = binEntropy n.p + maskInfo ρ proj s i ∧
      0.4379 < ρ.given (parity i ∘ proj) s) := by
  rcases h with ⟨lo,g⟩|⟨hi,f⟩
  · have e := g.readout push i
    exact Or.inl ⟨lo,e,e.trans_lt (gateLoss_cap lo)⟩
  have e := f.readout push hi i
  exact Or.inr ⟨hi,e,by rw [e]; exact lt_add_of_lt_of_nonneg (parity_floor hi) (maskInfo_nonneg _)⟩

variable {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}

/-- On either side of the crossing, the entropy bound holds for every
optimal system on every finite extension. Only the shared slot is read. -/
theorem optimal_parity_loss (dec : Decodes (fun i => obs i ∘ proj) a)
    (opt : worst ρ (fun i => obs i ∘ proj) a = optimum n) (i : Bool) :
    (n.p < star.p → ρ.given (parity i ∘ proj) (a Finset.univ) < 0.2325) ∧
    (star.p < n.p → 0.4379 < ρ.given (parity i ∘ proj) (a Finset.univ)) := by
  rcases (((fullSolution n).2 push dec).mp opt).1.readout push i with h|h
  · exact ⟨fun _ => h.2.2,fun l => False.elim (l.not_ge h.1)⟩
  exact ⟨fun l => False.elim (l.not_ge h.1),fun _ => h.2.2⟩

omit push in
/-- A gate and an ordered record on the same ternary mask law. -/
theorem crossing_pair :
    ∃ (α : Law (Option Bool)) (g : World (Option Bool) (Option Bool) → Bool)
      (s : World (Option Bool) (Option Bool) → Bool × Bool),
      let ρ₀ := law crossingNoise α α
      worst ρ₀ obs (raw obs g) = optimum crossingNoise ∧
      worst ρ₀ obs (raw obs s) = optimum crossingNoise ∧
      GateShared id g ∧ PinnedShared crossingNoise α α id s := by
  have root := pinScore_pinned crossingNoise le_rfl
  obtain ⟨α,fit⟩ := fits_ternary root
  obtain ⟨t,h⟩ := fit.table
  let g : World (Option Bool) (Option Bool) → Bool := gate true ∘ bits
  have G : GateShared id g := ⟨true,fun _ _ => Iff.rfl⟩
  have F : PinnedShared crossingNoise α α id t := ⟨t,h,rfl⟩
  have push := (law crossingNoise α α).push_id
  have u : OptimalShared crossingNoise α α id g := Or.inl ⟨le_rfl,G⟩
  have v : OptimalShared crossingNoise α α id t := Or.inr ⟨le_rfl,F⟩
  refine ⟨α,g,t,?_⟩
  dsimp only
  rw [raw_worst,raw_worst,optimum_eq_pinScore]
  exact ⟨(u.costs push).1,(v.costs push).1,G,F⟩

omit push in
/-- Even at a fixed law, the two optimal records at the crossing
can differ by over one fifth of a nat on both parity predictions. -/
theorem readout_tie :
    ∃ (α : Law (Option Bool)) (g : World (Option Bool) (Option Bool) → Bool)
      (s : World (Option Bool) (Option Bool) → Bool × Bool),
      let ρ₀ := law crossingNoise α α
      worst ρ₀ obs (raw obs g) = optimum crossingNoise ∧
      worst ρ₀ obs (raw obs s) = optimum crossingNoise ∧
      ∀ i, ρ₀.given (parity i) g + 0.205 < ρ₀.given (parity i) s := by
  obtain ⟨α,g,t,x,y,G,F⟩ := crossing_pair
  have push := (law crossingNoise α α).push_id
  refine ⟨α,g,t,x,y,fun i => ?_⟩
  have a := G.readout push i
  have b := F.readout push le_rfl i
  rw [Function.comp_id] at a b
  rw [a,b]
  linarith only [gateLoss_cap (n := crossingNoise) le_rfl,parity_floor (n := crossingNoise) le_rfl,
    (show 0 ≤ maskInfo (law crossingNoise α α) id t i from maskInfo_nonneg _)]

end Rati.Condensation.NoisyParity.Masks
