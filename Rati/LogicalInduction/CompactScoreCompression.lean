/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactScoreBasis
import Rati.LogicalInduction.CompactScoreMarket

/-!
# Compressing countably many trading objectives

A finite replacement on a binary chart would give a finite ledger
representation of the score family. A finite basis is therefore
necessary. In the positive case one linear order reproduces safety
on the entire unit cube, using one price and no earlier history.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Universal

namespace Score

open Profile OpenFrontier Effective
open Diagonal (orders discount mark)

variable {f g : ℕ → ℚ} {w : ℕ → ℕ → ℚ} {i j k m n : ℕ}
  {u v : Bits} {P Q : Path}
variable {I : Type*} {T : I → Strategy} {γ : Bits → Path}

noncomputable def tests (w : ℕ → ℕ → ℚ) := fun i => trader (w i)

theorem reads (w : ℕ → ℕ → ℚ) : LocalOrders (tests w) :=
  fun _ => Syntax.local_orders _

theorem chart_basis [Finite I] (h : Weights w) (see : ∀ n j, Reads fun u => γ u n j)
    (read : LocalOrders T) (law : ∀ u, Protects bits bitPayoff T (γ u) ↔ u ∈ accepts w) :
    Basis w := by
  let L := records (fun _ : I => fun _ : Bits => bits) (fun _ => bitPayoff)
    (fun _ => γ) (fun i u => T i (γ u))
  have point : Pointwise L := by
    apply (records_daily (fun _ n j => see n j) _
      (fun _ n => Reads.const (bits.atDay n))).pointwise
    exact fun i n => (read i n).comp (u := fun u => Function.uncurry (γ u))
      (fun a => see a.1 a.2)
  exact finite_basis h point fun u => protects_iff.symm.trans (law u)

def binary (u : Bits) := quote (fun n => !u n)

theorem binary_error (u : Bits) : error (binary u) = mask ℚ u := by
  funext n
  cases eq : u n <;> simp [error, discount, binary, quote, mask, eq]

theorem binary_reads (n j : ℕ) : Reads fun u => binary u n j :=
  (Reads.get n).map fun z : Bool => if !z then (1 : ℚ) else 0

theorem necessary [Finite I] (h : Weights w) (read : LocalOrders T)
    (law : ∀ u, Protects bits bitPayoff T (binary u) ↔
      Protects bits bitPayoff (tests w) (binary u)) : Basis w := by
  apply chart_basis h binary_reads read
  intro u
  rw [law]
  unfold tests
  rw [family h, binary_error]
  rfl

theorem one (h : Weights w) (basis : Basis w) :
    ∃ k, ∀ P, Reader.UnitPrices P →
      (Protects bits bitPayoff (tests w) P ↔
        ¬ ExploitsStream bits bitPayoff P (trader (average w k) P)) := by
  obtain ⟨k, cover⟩ := basis
  refine ⟨k, fun P valid => ?_⟩
  exact (family h P).trans ((sufficient h cover (error_unit valid)).trans
    (safe (h.average k) P).symm)

def Compress (w : ℕ → ℕ → ℚ) (allowed : Set Path) :=
  ∃ n, ∃ T : Fin n → Strategy, LocalOrders T ∧
    ∀ P ∈ allowed, Protects bits bitPayoff T P ↔ Protects bits bitPayoff (tests w) P

theorem singleton {allowed : Set Path} {t : Strategy} (read : Local t)
    (law : ∀ P ∈ allowed, Protects bits bitPayoff (tests w) P ↔
      ¬ ExploitsStream bits bitPayoff P (t P)) : Compress w allowed := by
  refine ⟨1, fun _ => t, fun _ => read, fun P hp => ?_⟩
  rw [law P hp, protects_iff]
  exact ⟨fun yes => yes 0, fun yes _ => yes⟩

theorem compress_iff (h : Weights w) :
    Compress w {P | Reader.UnitPrices P} ↔ Basis w := by
  constructor
  · rintro ⟨_, _, read, yes⟩
    exact necessary h read fun u => yes _ (unit _)
  intro basis
  obtain ⟨k, ok⟩ := one h basis
  exact singleton (Syntax.local_orders (program (average w k))) ok

theorem consequence (h : Weights w) (valid : UnitRange g) :
    (∀ P, Reader.UnitPrices P → Protects bits bitPayoff (tests w) P →
      ¬ ExploitsStream bits bitPayoff P (trader g P)) ↔ ∃ k, Controls (pool w k) g := by
  constructor
  · intro yes
    refine (binary_iff h valid).mp fun u ok => ?_
    have law := yes (binary u) (unit _)
    unfold tests at law
    rw [family h, safe valid, binary_error] at law
    exact law ok
  intro cover P unit ok
  exact (safe valid P).mpr ((implication_iff h valid).mpr cover _
    (error_unit unit) ((family h P).mp ok))

end Score

end Rati.LogicalInduction.Compact
