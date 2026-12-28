/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LabelSpectrum
import Rati.Condensation.TestBlocks

/-!
# Evaluating product words on conjugate probability vectors
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus BitPoly
namespace Spectrum
variable {D K : Type} [Fintype D] {κ : Law D} (P : Spectrum κ K) {n m : ℕ}

def mass (k : K) (x : Fin n → D) := ∏ i, P.q k (x i)

theorem mass_eq (i : Aut) (x : Fin n → D) :
    P.mass (P.node i) x = act i ((κ.iid n).p x) := by
  simp only [mass,P.value,iid_apply,map_prod]

def avg (k : K) (f : (Fin n → D) → ℂ) := ∑ x, P.mass k x * f x

theorem avg_eq (i : Aut) (f : (Fin n → D) → ℂ) :
    P.avg (P.node i) f = av (κ.iid n) i f := by simp only [avg,av,mass_eq]

theorem avg_rep (k : K) (f : (Fin n → D) → ℂ) :
    P.avg k f = av (κ.iid n) (P.rep k) f := by rw [← avg_eq,node_rep]

theorem avg_const (k : K) (a : ℂ) : P.avg k (fun _ : Fin n → D => a) = a := by
  rw [avg_rep,av_const]

theorem avg_add (k : K) (f g : (Fin n → D) → ℂ) :
    P.avg k (fun x => f x + g x) = P.avg k f + P.avg k g := by
  rw [avg_rep,av_add,avg_rep,avg_rep]

theorem avg_sub (k : K) (f g : (Fin n → D) → ℂ) :
    P.avg k (fun x => f x - g x) = P.avg k f - P.avg k g := by
  rw [avg_rep,av_sub,avg_rep,avg_rep]

theorem avg_mul (k : K) (f : (Fin n → D) → ℂ) (a : ℂ) :
    P.avg k (fun x => f x * a) = P.avg k f * a := by rw [avg_rep,av_mul,avg_rep]

theorem avg_sum (k : K) {J : Type} (s : Finset J) (f : (Fin n → D) → J → ℂ) :
    P.avg k (fun x => ∑ j ∈ s, f x j) = ∑ j ∈ s, P.avg k (fun x => f x j) := by
  simp only [avg_rep,av_sum]

theorem avg_block (k : K) (f : (Fin n → D) → ℂ) (g : (Fin m → D) → ℂ) :
    P.avg k (fun x => f (x ∘ firstBlock n m) * g (x ∘ lastBlock n m)) =
      P.avg k f * P.avg k g := by
  rw [avg_rep,← av_push (κ.iid_append n m)]
  simp only [avg_rep,av,Fintype.sum_prod_type,prod_apply,
    append_first,append_last,map_mul,sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_mul_mul_comm ..

theorem avg_first (k : K) (f : (Fin n → D) → ℂ) (m : ℕ) :
    P.avg k (fun x => f (x ∘ firstBlock n m)) = P.avg k f := by
  simpa only [mul_one,P.avg_const] using P.avg_block k f (fun _ : Fin m → D => 1)

theorem avg_last (k : K) (n : ℕ) (g : (Fin m → D) → ℂ) :
    P.avg k (fun x => g (x ∘ lastBlock n m)) = P.avg k g := by
  simpa only [one_mul,P.avg_const] using P.avg_block k (fun _ : Fin n → D => 1) g

theorem avg_factor (k : K) (f : Fin n → D → ℂ) :
    P.avg k (fun x => ∏ j, f j (x j)) = ∏ j, ∑ d, P.q k d * f j d := by
  simp only [avg,mass,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun j d => P.q k d * f j d)).symm

end Spectrum

end Rati.Condensation.Law.Marginal.Arithmetic
