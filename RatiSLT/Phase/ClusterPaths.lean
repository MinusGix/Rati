/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Robustness

/-!
# Recurrent phases under vanishing step sizes

A relatively compact sequence with vanishing steps has a compact
connected set of limit points. Conversely every compact connected
set in a metric space occurs this way, even if the set has no
nonconstant continuous path. We join successively finer visits
by finite chains whose step sizes shrink to zero.

For mixtures on any finite label space we extend prescribed values
to uniformly continuous simplex-valued curves. Observing one of
these curves on a diverging clock with vanishing steps preserves
all its limit points. These deterministic results apply to
empirical posterior shares in the optional resolution target.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter Topology Set Real Function

namespace CompactTrace

variable {E : Type*} [MetricSpace E] {u v : ℕ → E} {S : Set E}

/-- The extraction property already forces compactness. -/
theorem compact (H : CompactTrace u S) : IsCompact S := by
  refine isCompact_iff_isSeqCompact.mpr ?_
  intro x hx
  have h (n : ℕ) : ∃ᶠ k in atTop, dist (u k) (x n) < 1 / (n + 1 : ℝ) :=
    mapClusterPt_iff_frequently.mp (H.cluster_iff.mpr (hx n)) _
      (Metric.ball_mem_nhds (x n) (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))
  obtain ⟨φ,hφ,hf⟩ := extraction_forall_of_frequently h
  obtain ⟨z,hz,ψ,hψ,hy⟩ := H.select φ hφ
  refine ⟨z,hz,ψ,hψ,hy.congr_dist ?_⟩
  exact (squeeze_zero (fun _ => dist_nonneg) (fun n => (hf n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat).comp hψ.tendsto_atTop

/-- Asymptotic agreement preserves the whole trace. -/
theorem transfer (H : CompactTrace u S)
    (h : Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0)) : CompactTrace v S := by
  rw [← image_id (s := S)]
  exact H.image fun z _ _ hφ ht => ht.congr_dist (h.comp hφ.tendsto_atTop)

/-- A connectedness obstruction for empirical mixtures at consecutive
times, including limits supported on lower-dimensional faces. -/
theorem connected (H : CompactTrace u S)
    (h : Tendsto (fun n => dist (u n) (u (n + 1))) atTop (𝓝 0)) : IsConnected S := by
  refine ⟨H.nonempty,(isPreconnected_iff_subset_of_fully_disjoint_closed H.compact.isClosed).mpr ?_⟩
  intro a b ha hb hs hab
  obtain ⟨U,V,hU,hV,ha',hb',hd⟩ := normal_separation ha hb hab
  have he : ∀ᶠ n in atTop, u n ∈ U → u (n + 1) ∈ U := by
    refine H.eventually fun z hz φ hφ ht => ?_
    rcases hs hz with h₁|h₁
    · have hh : Tendsto (fun n => u (φ n + 1)) atTop (𝓝 z) :=
        ht.congr_dist (h.comp hφ.tendsto_atTop)
      exact (hh.eventually (hU.mem_nhds (ha' h₁))).mono fun _ h _ => h
    filter_upwards [ht.eventually (hV.mem_nhds (hb' h₁))] with n hn hu
    exact (disjoint_left.mp hd hu hn).elim
  by_cases he' : ∃ᶠ n in atTop, u n ∈ U
  · obtain ⟨N,hN⟩ := eventually_atTop.1 he
    obtain ⟨M,hM,h₀⟩ := frequently_atTop.1 he' N
    have hu (n) (hn : M ≤ n) : u n ∈ U := by
      induction n, hn using Nat.le_induction with
      | base => exact h₀
      | succ n hn ih => exact hN n (hM.trans hn) ih
    left
    intro z hz
    refine (hs hz).resolve_right fun h' => ?_
    obtain ⟨m,hm,hv⟩ := frequently_atTop.mp (mapClusterPt_iff_frequently.mp
      (H.cluster_iff.mpr hz) _ (hV.mem_nhds (hb' h'))) M
    exact disjoint_left.mp hd (hu m hm) hv
  right
  exact fun z hz => (hs hz).resolve_left fun h' =>
    he' (mapClusterPt_iff_frequently.mp (H.cluster_iff.mpr hz) _ (hU.mem_nhds (ha' h')))

private def Link (S : Set E) (δ : ℝ) (x y : E) : Prop :=
  ∃ (m : ℕ) (p : ℕ → E), 0 < m ∧ p 0 = x ∧ p m = y ∧
    (∀ i, p i ∈ S) ∧ ∀ i < m, dist (p i) (p (i+1)) < δ

private theorem link {x y : E} {δ : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hd : dist x y < δ) : Link S δ x y := by
  refine ⟨1,fun i => if i = 0 then x else y,one_pos,rfl,rfl,fun i => ?_,fun i hi => ?_⟩
  · dsimp only
    split <;> assumption
  have : i = 0 := by omega
  simpa [this] using hd

private theorem link_trans {x y z : E} {δ : ℝ}
    (h₁ : Link S δ x y) (h₂ : Link S δ y z) : Link S δ x z := by
  obtain ⟨m,p,hm,hx,hy,hp,hd⟩ := h₁
  obtain ⟨n,q,hn,hy',hz,hq,he⟩ := h₂
  let w := fun i => if i < m then p i else q (i-m)
  have h (i : ℕ) (hi : i ≤ m) : w i = p i := by
    rcases hi.eq_or_lt with rfl|h
    · simp [w,hy,hy']
    simp [w,h]
  have h' (i : ℕ) (hi : m ≤ i) : w i = q (i-m) := ite_eq_right hi.not_gt
  refine ⟨m+n,w,by omega,(h _ hm.le).trans hx,?_,fun i => ?_,fun i hi => ?_⟩
  · rw [h' _ (by omega),Nat.add_sub_cancel_left,hz]
  · unfold w
    split
    · exact hp _
    exact hq _
  by_cases him : i < m
  · rw [h _ him.le,h _ him]
    exact hd i him
  rw [h' _ (by omega),h' _ (by omega),show i+1-m = i-m+1 by omega]
  exact he _ (by omega)

private theorem chain (hs : IsPreconnected S) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    {δ : ℝ} (hd : 0 < δ) : Link S δ x y := by
  refine hs.induction₂' (Link S δ) ?_ (fun _ _ _ _ _ _ => link_trans) hx hy
  intro z hz
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hd)]
    with t ht hd
  exact ⟨link hz ht ((dist_comm _ _).trans_lt hd),link ht hz hd⟩

/-- A prescribed sequence in a connected region admits a refinement
in the same region with vanishing steps. No convexity is required. -/
theorem refine_path (hs : IsPreconnected S) (hu : ∀ n, u n ∈ S) :
    ∃ (v : ℕ → E) (τ : ℕ → ℕ), StrictMono τ ∧ v ∘ τ = u ∧ (∀ n, v n ∈ S) ∧
      Tendsto (fun n => dist (v n) (v (n + 1))) atTop (𝓝 0) := by
  classical
  have hp (k : ℕ) := chain hs (hu k) (hu (k+1)) (by positivity : (0:ℝ) < 1 / (k+1 : ℝ))
  unfold Link at hp
  choose m p hm hl hr hS hd using hp
  let τ : ℕ → ℕ := Nat.rec 0 (fun k a => a + m k)
  have hτ (k) : τ (k+1) = τ k + m k := rfl
  have hmono : StrictMono τ := strictMono_nat_of_lt_succ fun k =>
    (Nat.lt_add_of_pos_right (hm k) : τ k < τ k + m k)
  have hx (n : ℕ) : ∃ j : ℕ, n < τ (j+1) := ⟨n,Nat.lt_succ_self n |>.trans_le (hmono.id_le _)⟩
  let b n := Nat.find (hx n)
  have upper n : n < τ (b n + 1) := Nat.find_spec (hx n)
  have lower n : τ (b n) ≤ n := by
    by_contra! h
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show b n ≠ 0 by
      intro he
      rw [he] at h
      exact (Nat.not_lt_zero _ h))
    rw [hk] at h
    have he : b n ≤ k := Nat.find_min' (hx n) h
    omega
  have block {n j} (h₁ : τ j ≤ n) (h₂ : n < τ (j+1)) : b n = j := by
    apply le_antisymm (Nat.find_min' (hx n) h₂)
    exact Nat.le_of_lt_succ (hmono.lt_iff_lt.mp (h₁.trans_lt (upper n)))
  let v n := p (b n) (n - τ (b n))
  have node k : v (τ k) = u k := by
    unfold v
    rw [block le_rfl (hmono (Nat.lt_succ_self k)),Nat.sub_self,hl]
  refine ⟨v,τ,hmono,funext node,fun _ => hS _ _,?_⟩
  have hb : Tendsto b atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (τ k)] with n hn
    exact Nat.le_of_lt_succ (hmono.lt_iff_lt.mp (hn.trans_lt (upper n)))
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hb)
  have h₁ := upper n
  have h₂ := lower n
  have hn := hτ (b n)
  have hw : v (n+1) = p (b n) (n - τ (b n) + 1) := by
    rcases (show n + 1 ≤ τ (b n + 1) from h₁).eq_or_lt with he|he
    · rw [he,show n - τ (b n) + 1 = m (b n) by omega,hr]
      exact node (b n + 1)
    unfold v
    rw [block (h₂.trans (Nat.le_succ n)) he,show n+1 - τ (b n) = n - τ (b n) + 1 by omega]
  rw [hw]
  exact (hd (b n) (n - τ (b n)) (by omega)).le

/-- Every compact connected metric set is the exact recurrent
set of an internal sequence with vanishing steps. -/
theorem walk (hc : IsCompact S) (hs : IsConnected S) :
    ∃ v : ℕ → E, (∀ n, v n ∈ S) ∧ CompactTrace v S ∧
      Tendsto (fun n => dist (v n) (v (n + 1))) atTop (𝓝 0) := by
  have hne : Nonempty S := hs.nonempty.to_subtype
  have hsep := hc.isSeparable.separableSpace
  let x n := (TopologicalSpace.denseSeq S (Nat.unpair n).1 : E)
  have hx (n) : x n ∈ S := Subtype.property _
  obtain ⟨v,τ,ht,he,hv,hd⟩ := refine_path hs.isPreconnected hx
  refine ⟨v,hv,⟨fun φ _ => hc.tendsto_subseq (fun j => hv (φ j)),?_⟩,hd⟩
  intro z hz
  have h : MapClusterPt z atTop x := by
    refine mapClusterPt_iff_frequently.mpr fun U hu => ?_
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hu
    obtain ⟨k,hk⟩ := (TopologicalSpace.denseRange_denseSeq S).exists_dist_lt ⟨z,hz⟩ hδ
    refine frequently_atTop.mpr fun n => ⟨Nat.pair k n,Nat.right_le_pair _ _,hd ?_⟩
    rw [Metric.mem_ball,dist_comm]
    unfold x
    rw [Nat.unpair_pair]
    exact hk
  rw [← he] at h
  exact (MapClusterPt.of_comp ht.tendsto_atTop h).tendsto_subseq

/-- The compactness and connectedness obstruction is exact. -/
theorem walk_iff :
    (∃ v : ℕ → E, CompactTrace v S ∧
      Tendsto (fun n => dist (v n) (v (n + 1))) atTop (𝓝 0)) ↔
    IsCompact S ∧ IsConnected S := by
  constructor
  · rintro ⟨_,h,hd⟩
    exact ⟨h.compact,h.connected hd⟩
  rintro ⟨hc,hs⟩
  obtain ⟨v,_,h,hd⟩ := walk hc hs
  exact ⟨v,h,hd⟩

end CompactTrace

/-- Separated phase values, for interpolation without a uniform
upper bound on the spacing. -/
structure Nodes where
  time : ℕ → ℝ
  gap : ∀ k, time k + 1 ≤ time (k+1)
  top : Tendsto time atTop atTop

namespace Nodes

/-- One deterministic calendar works for every target sequence. -/
theorem sample {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) :
    ∃ (s : Nodes) (N : ℕ → ℕ), StrictMono N ∧ s.time = x ∘ N := by
  have h (n : ℕ) : ∃ m, n < m ∧ x n + 1 ≤ x m :=
    ((eventually_gt_atTop n).and (hx.eventually_ge_atTop _)).exists
  choose f hf hg using h
  let N : ℕ → ℕ := Nat.rec 0 (fun _ a => f a)
  have hN : StrictMono N := strictMono_nat_of_lt_succ fun k => hf (N k)
  exact ⟨⟨x ∘ N,fun k => hg (N k),hx.comp hN.tendsto_atTop⟩,N,hN,rfl⟩

variable (s : Nodes)

theorem strict : StrictMono s.time :=
  strictMono_nat_of_lt_succ fun k => (lt_add_one _).trans_le (s.gap k)

private theorem beyond (x : ℝ) : ∃ j : ℕ, x < s.time (j+1) := by
  obtain ⟨n,hn⟩ := (s.top.eventually_gt_atTop x).exists
  exact ⟨n,hn.trans (s.strict (Nat.lt_succ_self _))⟩

def index (x : ℝ) := Nat.find (s.beyond x)

theorem upper (x : ℝ) : x < s.time (s.index x + 1) := Nat.find_spec (s.beyond x)

theorem lower {i : ℕ} {x : ℝ} (hi : i < s.index x) : s.time (i+1) ≤ x :=
  not_lt.mp (Nat.find_min (s.beyond x) hi)

theorem mono : Monotone s.index :=
  fun x y hxy => Nat.find_min' (s.beyond x) (hxy.trans_lt (s.upper y))

theorem index_at (k : ℕ) : s.index (s.time k) = k :=
  le_antisymm (Nat.find_min' (s.beyond _) (s.strict (Nat.lt_succ_self k)))
    (Nat.le_of_lt_succ (s.strict.lt_iff_lt.mp (s.upper _)))

theorem index_top : Tendsto s.index atTop atTop := by
  refine tendsto_atTop.mpr fun i => ?_
  filter_upwards [eventually_ge_atTop (s.time i)] with x hx
  exact (s.index_at i).ge.trans (s.mono hx)

private def mix (x : ℝ) := min 1 (max (x - s.time (s.index x)) 0)

private theorem mix_range (x : ℝ) : s.mix x ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_right _ _),min_le_left _ _⟩

variable {I : Type*} (a : ℕ → I → ℝ)

/-- Interpolate for one unit of time, then keep the next mixture
until its scheduled phase. -/
def path (x : ℝ) (i : I) :=
  (1 - s.mix x) * a (s.index x) i + s.mix x * a (s.index x + 1) i

theorem path_at (k : ℕ) : s.path a (s.time k) = a k := by
  ext i
  simp [path,mix,index_at]

theorem bound {i : I} {c : ℝ} (h : ∀ k, c ≤ a k i) (x : ℝ) : c ≤ s.path a x i := by
  unfold path
  have hr := s.mix_range x
  nlinarith [mul_le_mul_of_nonneg_left (h (s.index x)) (sub_nonneg.mpr hr.2),
    mul_le_mul_of_nonneg_left (h (s.index x+1)) hr.1]

variable [Fintype I] (ha : ∀ k, a k ∈ Gibbs.simplex univ)
include ha

theorem simplex (x : ℝ) : s.path a x ∈ Gibbs.simplex univ := by
  refine ⟨fun i => s.bound a (fun k => (ha k).1 i) x,?_,subset_univ _⟩
  unfold path
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,(ha _).2.1,(ha _).2.1]
  ring

omit ha in
theorem range {p : I → ℝ} (hp : p ∈ Gibbs.simplex univ) (i : I) : p i ∈ Icc 0 1 :=
  ⟨hp.1 i,(Finset.single_le_sum (f := p) (fun j _ => hp.1 j) (Finset.mem_univ i)).trans_eq
    hp.2.1⟩

private theorem diff (j k : ℕ) (i : I) : |a j i - a k i| ≤ 1 := by
  have h := range (ha j) i
  have h' := range (ha k) i
  exact abs_le.mpr ⟨by linarith [h.1,h'.2],by linarith [h.2,h'.1]⟩

private theorem path_le {x y : ℝ} (h : x ≤ y) (i : I) :
    |s.path a x i - s.path a y i| ≤ y - x := by
  have hd (j k) := diff a ha j k i
  rcases (s.mono h).eq_or_lt with he|he
  · have hm : |s.mix x - s.mix y| ≤ y - x := by
      unfold mix
      rw [he,min_comm 1,min_comm 1]
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
      · refine (abs_max_sub_max_le_abs _ _ _).trans ?_
        rw [sub_sub_sub_cancel_right,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
      rw [sub_self,abs_zero]
      exact sub_nonneg.mpr h
    rw [show s.path a x i - s.path a y i =
        (s.mix x - s.mix y) * (a (s.index y + 1) i - a (s.index y) i) by unfold path; rw [he]; ring,
      abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hd _ _)).trans hm
  have h₁ := s.upper x
  have h₂ := s.lower he
  rcases (show s.index x + 1 ≤ s.index y from he).eq_or_lt with h₃|h₃
  · have hu : 1 - s.mix x ≤ s.time (s.index x + 1) - x := by
      rw [sub_le_comm,mix]
      exact le_min (by linarith) (le_trans (by linarith [s.gap (s.index x)]) (le_max_left _ _))
    have hv : s.mix y ≤ y - s.time (s.index x + 1) := by
      unfold mix
      rw [← h₃,max_eq_left (sub_nonneg.mpr h₂)]
      exact min_le_right _ _
    refine (abs_sub_le _ (a (s.index x + 1) i) _).trans ?_
    rw [show s.path a x i - a (s.index x+1) i =
        (1 - s.mix x) * (a (s.index x) i - a (s.index x+1) i) by unfold path; ring,
      show a (s.index x+1) i - s.path a y i =
        s.mix y * (a (s.index y) i - a (s.index y+1) i) by unfold path; rw [h₃]; ring,
      abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (s.mix_range x).2),
      abs_of_nonneg (s.mix_range y).1]
    refine (add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr (s.mix_range x).2) (hd _ _))
      (mul_le_of_le_one_right (s.mix_range y).1 (hd _ _))).trans ?_
    linarith
  have hl : 1 ≤ y - x := by linarith [s.lower h₃,s.gap (s.index x + 1)]
  have h₄ := range (s.simplex a ha x) i
  have h₅ := range (s.simplex a ha y) i
  exact abs_le.mpr ⟨by linarith [h₄.1,h₅.2],by linarith [h₄.2,h₅.1]⟩

theorem nonexpanding (x y : ℝ) : dist (s.path a x) (s.path a y) ≤ dist x y := by
  refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
  rcases le_total x y with h|h
  · rw [Real.dist_eq,dist_comm x y,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact s.path_le a ha h i
  rw [dist_comm,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
  exact s.path_le a ha h i

theorem uniform : UniformContinuous (s.path a) :=
  Metric.uniformContinuous_iff.mpr fun ε he =>
    ⟨ε,he,fun _ _ h => (s.nonexpanding a ha _ _).trans_lt h⟩

omit ha in
theorem close (x : ℝ) :
    dist (a (s.index x)) (s.path a x) ≤ dist (a (s.index x)) (a (s.index x + 1)) := by
  refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
  refine le_trans ?_ (dist_le_pi_dist _ _ i)
  rw [Real.dist_eq,Real.dist_eq,
    show a (s.index x) i - s.path a x i =
      s.mix x * (a (s.index x) i - a (s.index x + 1) i) by unfold path; ring,
    abs_mul,abs_of_nonneg (s.mix_range x).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (s.mix_range x).2

omit ha in
/-- A diverging clock whose increments shrink visits every sequence
of prescribed phases to within o(1). The clock can move backwards. -/
theorem approach {x : ℕ → ℝ} (ht : Tendsto x atTop atTop)
    (hd : Tendsto (fun n => dist (x n) (x (n + 1))) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun k => dist (s.time k) (x (φ k))) atTop (𝓝 0) := by
  classical
  have h (k : ℕ) : ∃ n, s.time k ≤ x n := (ht.eventually_ge_atTop _).exists
  let φ k := Nat.find (h k)
  have hm k : s.time k ≤ x (φ k) := Nat.find_spec (h k)
  have hp : Tendsto φ atTop atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    have hb : ∀ᶠ k in atTop, ∀ i : Fin N, x i < s.time k :=
      eventually_all.mpr fun _ => s.top.eventually_gt_atTop _
    filter_upwards [hb] with k hk
    exact not_lt.mp fun h' => (hm k).not_gt (hk ⟨φ k,h'⟩)
  have hp' : Tendsto (fun k => φ k - 1) atTop atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    filter_upwards [hp.eventually_ge_atTop (N+1)] with k hk
    omega
  refine ⟨φ,hp,squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (hd.comp hp')⟩
  filter_upwards [hp.eventually_gt_atTop 0] with k hk
  have h₁ : x (φ k - 1) < s.time k :=
    lt_of_not_ge (Nat.find_min (h k) (show φ k - 1 < φ k by omega))
  simp only [comp_apply,show φ k - 1 + 1 = φ k by omega,Real.dist_eq]
  rw [abs_of_nonpos (sub_nonpos.mpr (hm k)),
    abs_of_nonpos (sub_nonpos.mpr (h₁.le.trans (hm k)))]
  linarith

/-- The full recurrent set of the interpolated mixtures on any
clock with diverging time and vanishing increments. -/
theorem trace {S : Set (I → ℝ)} (hs : ∀ n, a n ∈ S) (hc : CompactTrace a S)
    (he : Tendsto (fun n => dist (a n) (a (n + 1))) atTop (𝓝 0))
    {x : ℕ → ℝ} (ht : Tendsto x atTop atTop)
    (hd : Tendsto (fun n => dist (x n) (x (n + 1))) atTop (𝓝 0)) :
    CompactTrace (s.path a ∘ x) S := by
  constructor
  · intro φ hφ
    obtain ⟨z,hz,ψ,hψ,hw⟩ := hc.compact.tendsto_subseq
      (x := fun k => a (s.index (x (φ k)))) fun _ => hs _
    refine ⟨z,hz,ψ,hψ,hw.congr_dist ?_⟩
    exact squeeze_zero (fun _ => dist_nonneg) (fun _ => s.close a _)
      (he.comp (s.index_top.comp (ht.comp (hφ.comp hψ).tendsto_atTop)))
  intro z hz
  obtain ⟨φ,hφ,h₁⟩ := s.approach ht hd
  obtain ⟨ψ,hψ,h₂⟩ := hc.reach z hz
  have h : Tendsto ((s.path a ∘ x) ∘ φ ∘ ψ) atTop (𝓝 z) := by
    refine h₂.congr_dist (squeeze_zero (fun _ => dist_nonneg) ?_ (h₁.comp hψ.tendsto_atTop))
    intro n
    simpa only [comp_apply,s.path_at] using s.nonexpanding a ha (s.time (ψ n)) (x (φ (ψ n)))
  exact (MapClusterPt.of_comp (hφ.comp hψ.tendsto_atTop) h.mapClusterPt).tendsto_subseq

end Nodes

/-- Compact ambient space for mixtures, including zero shares. -/
theorem Gibbs.compact_simplex {I : Type*} [Fintype I] (A : Set I) :
    IsCompact (Gibbs.simplex A) := by
  have he : Gibbs.simplex A = (Icc (0 : I → ℝ) 1 ∩ {p : I → ℝ | ∑ i, p i = 1}) ∩
      ⋂ i ∈ Aᶜ, {p | p i = 0} := by
    ext p
    simp only [mem_inter_iff,mem_iInter,mem_ofPred_eq,mem_compl_iff]
    constructor
    · intro h
      refine ⟨⟨⟨h.1,fun i => (Nodes.range
        (show p ∈ Gibbs.simplex univ from ⟨h.1,h.2.1,subset_univ _⟩) i).2⟩,h.2.1⟩,?_⟩
      exact fun i hi => le_antisymm (le_of_not_gt fun hp => hi (h.2.2 hp)) (h.1 i)
    rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨h₁.1,h₂,fun i hi => by_contra fun hn => (show 0 < p i from hi).ne' (h₃ i hn)⟩
  rw [he]
  exact (isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)).inter_right
    (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq
      (continuous_apply i) continuous_const)

/-- Uniform continuity transfers the vanishing-step property
without compactness of the argument sequence. -/
theorem step_limit {E F : Type*} [MetricSpace E] [MetricSpace F]
    {f : E → F} (hf : UniformContinuous f) {x : ℕ → E}
    (hd : Tendsto (fun n => dist (x n) (x (n + 1))) atTop (𝓝 0)) :
    Tendsto (fun n => dist (f (x n)) (f (x (n + 1)))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuous_iff.mp hf ε he
  filter_upwards [hd.eventually (gt_mem_nhds hδ)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact hh hn

/-- A log scale of asymptotic step ratio one gives a clock with vanishing
steps. It need not be monotone. -/
theorem logLog_steps_of_ratio {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hr : Tendsto (fun n => log (t (n + 1)) / log (t n)) atTop (𝓝 1)) :
    Tendsto (fun n => dist (log (log (t n))) (log (log (t (n + 1))))) atTop (𝓝 0) := by
  have h₁ := (tendsto_log_atTop.comp ht).eventually_gt_atTop 0
  have h := (hr.log one_ne_zero).abs
  rw [log_one,abs_zero] at h
  refine h.congr' ?_
  filter_upwards [h₁,(tendsto_add_atTop_nat 1).eventually h₁] with n hn hm
  simp only [comp_apply] at hm hn
  rw [log_div hm.ne' hn.ne',dist_comm,Real.dist_eq]

theorem logLog_steps :
    Tendsto (fun n : ℕ => dist (log (log n)) (log (log (n + 1 : ℕ)))) atTop (𝓝 0) := by
  apply logLog_steps_of_ratio (t := Nat.cast) tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1
    rw [← add_zero (1 : ℝ)]
    refine (h.const_add 1).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Nat.cast_add,Nat.cast_one,add_div,div_self (by positivity : (n:ℝ) ≠ 0)]
  have h := (ht.log one_ne_zero).div_atTop Profile.log_top
  have hh := h.const_add 1
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),Profile.log_top.eventually_gt_atTop 0] with n hn hp
  rw [log_div (by positivity) (by positivity),sub_div,div_self hp.ne']
  ring

theorem CompactTrace.unique {E : Type*} [MetricSpace E] {u : ℕ → E} {S T : Set E}
    (hs : CompactTrace u S) (ht : CompactTrace u T) : S = T :=
  Set.ext fun _ => hs.cluster_iff.symm.trans ht.cluster_iff

/-- Sampling a uniformly continuous map into a compact region on
any fine diverging clock preserves the exact set of cluster points
at infinity. -/
theorem sample_trace {E : Type*} [MetricSpace E] {S : Set E} {f : ℝ → E}
    (hc : IsCompact S) (hf : UniformContinuous f) (hs : ∀ r, f r ∈ S)
    {x : ℕ → ℝ} (ht : Tendsto x atTop atTop)
    (hd : Tendsto (fun n => dist (x n) (x (n + 1))) atTop (𝓝 0)) :
    CompactTrace (f ∘ x) {p | MapClusterPt p atTop f} := by
  constructor
  · intro φ hφ
    obtain ⟨z,_,ψ,hψ,hw⟩ := hc.tendsto_subseq (x := (f ∘ x) ∘ φ) (fun _ => hs _)
    exact ⟨z,MapClusterPt.of_comp (ht.comp (hφ.comp hψ).tendsto_atTop)
      hw.mapClusterPt,ψ,hψ,hw⟩
  intro z hz
  have h (n : ℕ) : ∃ r : ℝ, n ≤ r ∧ dist (f r) z < 1 / (n + 1 : ℝ) :=
    frequently_atTop.mp (mapClusterPt_iff_frequently.mp hz _
      (Metric.ball_mem_nhds z (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))) n
  choose y hy ha using h
  have hy' : Tendsto y atTop atTop := tendsto_atTop_mono hy tendsto_natCast_atTop_atTop
  have he : Tendsto (f ∘ y) atTop (𝓝 z) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (ha n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨s,N,hN,hns⟩ := Nodes.sample hy'
  obtain ⟨φ,hφ,hh⟩ := s.approach ht hd
  rw [hns] at hh
  have hw : Tendsto ((f ∘ x) ∘ φ) atTop (𝓝 z) := by
    refine (he.comp hN.tendsto_atTop).congr_dist (Metric.tendsto_nhds.mpr fun ε hε => ?_)
    obtain ⟨δ,hδ,hf'⟩ := Metric.uniformContinuous_iff.mp hf ε hε
    filter_upwards [hh.eventually (gt_mem_nhds hδ)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
    exact hf' hn
  exact (MapClusterPt.of_comp hφ hw.mapClusterPt).tendsto_subseq

end Rati.SLT.Phase
