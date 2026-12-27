/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueReduction
import Rati.Condensation.ParityParallelRegion

/-!
# Exact reconstruction with a first message and one reply
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local TwoReader

variable {U V E S : Type} [Fintype U] [Fintype V] [Fintype E]
  {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
  {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D}

/-- The shared partition is that of a first message and its reply,
with both retained. Neither argument has a prescribed alphabet size. -/
def Exchange (proj : E → World U V) (s : E → S) : Prop :=
  ∃ (A B : Type) (_ : Finite A) (_ : Finite B)
    (f : Bool × U → A) (g : A → Bool × V → B),
      ∀ i j, s i = s j ↔ talk f g (proj i) = talk f g (proj j)

def protocol : Protocol where
  accepts := Exchange
  rename := by
    rintro _ _ _ _ _ _ _ _ ⟨A,B,i,j,f,g,h⟩ k
    exact ⟨A,B,i,j,f,g,fun a b => (k a b).trans (h a b)⟩

def available (n : Noise) (μ : Law U) (ν : Law V) := protocol.available n μ ν

/-- Ignoring the first label in the reply includes all separate codes. -/
theorem separate : Parallel.available n μ ν ⊆ available n μ ν := by
  apply Protocol.monotone (P := Parallel.protocol) (Q := protocol)
  rintro _ _ _ _ _ _ ⟨A,B,i,j,f,g,h⟩
  exact ⟨A,B,i,j,f,fun _ => g,h⟩

/-- Converse with a width drawn from each given law. -/
theorem compress (push : ρ.Push (law n μ ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a)
    (ok : Exchange proj (a Finset.univ)) :
    ∃ q, Parallel.Width (Axis.ofMask μ) q ∧ ∃ r, Parallel.Width (Axis.ofMask ν) r ∧
      prices n q r ≤ excesses ρ (fun i => obs i ∘ proj) a := by
  obtain ⟨A,B,_,_,f,g,h⟩ := ok
  obtain ⟨q,hq,r,hr,le⟩ := reduce_widths n (Axis.ofMask μ) (Axis.ofMask ν) f g
  exact ⟨q,hq,r,hr,le.trans (Protocol.table_le push dec h)⟩

/-- The priority construction uses just one bit from each sender.
Only three transcripts occur. -/
theorem marks (n : Noise) {q r : ℝ} (u : Weak.HasEvent μ q) (v : Weak.HasEvent ν r) :
    prices n q r ∈ available n μ ν := by
  obtain ⟨l,hl⟩ := u
  obtain ⟨k,hk⟩ := v
  let f := fun i : Bool × U => i.1 && l i.2
  let g := fun (a : Bool) (j : Bool × V) => !a && j.1 && k j.2
  let τ := law n μ ν
  have e : Exchange id (priority l k) :=
    ⟨Bool,Bool,inferInstance,inferInstance,f,g,fun _ _ => Iff.rfl⟩
  have a := protocol.sent n μ ν (priority l k) e
  rw [← sharedCosts_eq τ.push_id (s := priority l k) (f := priority l k)
    (fun _ _ => Iff.rfl)] at a
  change sharedCosts (law n μ ν) obs (priority l k) ∈ available n μ ν at a
  rw [sharedCosts,info_eq,Priority.given_left,Priority.given_right,Priority.H_eq,hl,hk] at a
  exact a

end Rati.Condensation.NoisyParity.Masks.Dialogue
