/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelAligned
import Rati.Condensation.ParityProtocol
import Rati.Condensation.ParityEventLaws

/-!
# Separate messages with arbitrary finite private masks

The lower bound applies to all exact encoders with the given shared
partition. The converse construction sends two marks and raw private reports.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local TwoReader

variable {U V E S : Type} [Fintype U] [Fintype V] [Fintype E]
  {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
  {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D}

/-- Each component is computed before seeing the other component.
The shared partition records exactly the two outputs, up to renaming. -/
def Separate (proj : E → World U V) (s : E → S) : Prop :=
  ∃ (A B : Type) (_ : Finite A) (_ : Finite B) (f : Bool × U → A) (g : Bool × V → B),
    ∀ i j, s i = s j ↔ send f g (proj i) = send f g (proj j)

omit [Fintype U] [Fintype V] [Fintype E] in
theorem separate_of {A B : Type} {f : Bool × U → A} {g : Bool × V → B} {s : E → S}
    (same : ∀ i j, s i = s j ↔ send f g (proj i) = send f g (proj j)) [Finite U] [Finite V] :
    Separate proj s := by
  refine ⟨Set.range f,Set.range g,inferInstance,inferInstance,rangeFactorization f,
    rangeFactorization g,fun i j => ?_⟩
  rw [same]
  simp [send,Set.rangeFactorization]

def protocol : Protocol where
  accepts := Separate
  rename := by
    rintro _ _ _ _ _ _ _ _ ⟨A,B,i,j,f,g,h⟩ k
    exact ⟨A,B,i,j,f,g,fun a b => (k a b).trans (h a b)⟩

/-- The cost vectors attainable for these two mask laws. The
extension, label types and decodable private slots are arbitrary. -/
def available (n : Noise) (μ : Law U) (ν : Law V) : Set (ℝ × ℝ × ℝ) :=
  protocol.available n μ ν

theorem compress_widths (push : ρ.Push (law n μ ν) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a) (sep : Separate proj (a Finset.univ)) :
    ∃ q, Width (Axis.ofMask μ) q ∧ ∃ r, Width (Axis.ofMask ν) r ∧
      markCosts n q r ≤ excesses ρ (fun i => obs i ∘ proj) a := by
  obtain ⟨A,B,_,_,f,g,same⟩ := sep
  obtain ⟨q,hq,r,hr,le⟩ := reduce_widths n (Axis.ofMask μ) (Axis.ofMask ν) f g
  exact ⟨q,hq,r,hr,le.trans (Protocol.table_le push dec same)⟩

theorem compress (push : ρ.Push (law n μ ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a)
    (sep : Separate proj (a Finset.univ)) :
    ∃ q ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1,
      markCosts n q r ≤ excesses ρ (fun i => obs i ∘ proj) a := by
  obtain ⟨q,hq,r,hr,le⟩ := compress_widths push dec sep
  exact ⟨q,hq.bounds _,r,hr.bounds _,le⟩

/-- Any fixed pair of local messages achieves its raw cost vector.
The target alphabets need not be enumerated. -/
theorem sent {A B : Type} (n : Noise) (μ : Law U) (ν : Law V)
    (f : Bool × U → A) (g : Bool × V → B) :
    tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) (send f g) ∈ available n μ ν :=
  protocol.sent n μ ν (send f g) (separate_of (f := f) (g := g) (fun _ _ => Iff.rfl))

theorem marks (n : Noise) {q r : ℝ} (u : Weak.HasEvent μ q) (v : Weak.HasEvent ν r) :
    markCosts n q r ∈ available n μ ν := by
  obtain ⟨l,hl⟩ := u
  obtain ⟨k,hk⟩ := v
  let f := fun i : Bool × U => i.1 && l i.2
  let g := fun j : Bool × V => j.1 && k j.2
  have ok := sent n μ ν f g
  suffices k : tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) (send f g) = markCosts n q r from
    k ▸ ok
  refine aligned n (Axis.ofMask μ) (Axis.ofMask ν) f g (Or.inl ?_)
  simp only [rate_ofMask,onBit,f,g,Bool.false_and,Bool.true_and,hl,hk]
  simp [Law.mass]

end Rati.Condensation.NoisyParity.Masks.Parallel
