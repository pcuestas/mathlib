/-
Copyright (c) 2026 Pablo Cuesta Sierra. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Cuesta Sierra
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.SimpleFunc

/-!
# Functional monotone class theorem

This file proves the functional monotone class theorem for bounded real-valued measurable
functions, in both its π-system indicator form and its multiplicative-class form.

Unlike `MeasurableSpace.induction_on_inter` (for sets) and `Measurable.ennreal_induction` (for
`ℝ≥0∞`-valued functions from all measurable sets), these principles establish a property
`motive g` for all bounded measurable functions `g : α → ℝ` from closure under addition, scalar
multiplication, and pointwise limits of bounded increasing sequences of nonnegative functions.
Compared with Dellacherie–Meyer (Theorem I.21), closure under uniform convergence is not needed,
and both `Measurable` and `Bornology.IsBounded` hypotheses are supplied to the inductive branches.

## Main statements

* `Measurable.induction_on_inter_of_isBounded_of_isCountablySpanning`: induction for bounded
  real-valued measurable functions from indicators of a countably spanning π-system.
* `Measurable.induction_on_inter_of_isBounded`: induction for bounded real-valued measurable
  functions from `1` and indicators of a π-system.
* `Measurable.induction_on_mul_of_isBounded`: the functional monotone class theorem for a
  multiplicative class of bounded functions.

## Implementation notes

The predicate `motive : (α → ℝ) → Prop` is non-dependent so that callers can state relations such
as integral equalities without proof-term transport in the branches. Since `hg` and `hgb` are not
arguments of `motive`, use these eliminators via
`refine hg.induction_on_inter_of_isBounded h_eq h_inter ?_ ?_ ?_ ?_ ?_ hgb` rather than
`induction ... using`; for `H : Set (α → ℝ)`, pass `(motive := (· ∈ H))`.

## References

* {cite "dellacherie_meyer1978"}[C. Dellacherie and P.-A. Meyer, *Probabilities and potential*],
  Chapter I, Theorem 21.
-/

public section

open Bornology Filter MeasurableSpace MeasureTheory Set
open scoped Function Topology

variable {α : Type*} {m : MeasurableSpace α} {motive : (α → ℝ) → Prop}

private lemma exists_pos_abs_le {f : α → ℝ} (hf : IsBounded (range f)) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨r, hr, hsub⟩ := hf.subset_closedBall_lt 0 0
  exact ⟨r, hr, fun x ↦ by simpa [Real.dist_eq] using hsub (mem_range_self x)⟩

private lemma isBounded_range_of_abs_le {f : α → ℝ} {M : ℝ} (h : ∀ x, |f x| ≤ M) :
    IsBounded (range f) :=
  (Metric.isBounded_Icc (-M) M).subset <| by rintro _ ⟨x, rfl⟩; exact abs_le.mp (h x)

private lemma isBounded_range_indicator_one (t : Set α) :
    IsBounded (range (t.indicator (1 : α → ℝ))) :=
  isBounded_range_of_abs_le (M := 1) fun x ↦ by by_cases hx : x ∈ t <;> simp [hx]

private lemma isBounded_range_add {f g : α → ℝ} (hf : IsBounded (range f))
    (hg : IsBounded (range g)) : IsBounded (range (f + g)) := by
  obtain ⟨M₁, -, hM₁⟩ := exists_pos_abs_le hf
  obtain ⟨M₂, -, hM₂⟩ := exists_pos_abs_le hg
  exact isBounded_range_of_abs_le (M := M₁ + M₂) fun x ↦
    (abs_add_le (f x) (g x)).trans (add_le_add (hM₁ x) (hM₂ x))

private lemma isBounded_range_smul (c : ℝ) {f : α → ℝ} (hf : IsBounded (range f)) :
    IsBounded (range (c • f)) := by
  obtain ⟨M, -, hM⟩ := exists_pos_abs_le hf
  exact isBounded_range_of_abs_le (M := |c| * M) fun x ↦ by
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (hM x) (abs_nonneg c)

private lemma isBounded_range_mul {f g : α → ℝ} (hf : IsBounded (range f))
    (hg : IsBounded (range g)) : IsBounded (range (f * g)) := by
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_pos_abs_le hf
  obtain ⟨M₂, -, hM₂⟩ := exists_pos_abs_le hg
  exact isBounded_range_of_abs_le (M := M₁ * M₂) fun x ↦ by
    simpa [abs_mul] using mul_le_mul (hM₁ x) (hM₂ x) (abs_nonneg _) hM₁_pos.le

private inductive MonotoneGen (C : Set (α → ℝ)) : (α → ℝ) → Prop
  | basic {f} : f ∈ C → MonotoneGen C f
  | add {f g} : MonotoneGen C f → MonotoneGen C g → MonotoneGen C (f + g)
  | smul (c : ℝ) {f} : MonotoneGen C f → MonotoneGen C (c • f)
  | lim {f : ℕ → α → ℝ} {g : α → ℝ} :
      (∀ n, 0 ≤ f n) → Monotone f → IsBounded (range g) →
      (∀ x, Tendsto (f · x) atTop (𝓝 (g x))) → (∀ n, MonotoneGen C (f n)) →
      MonotoneGen C g

private lemma MonotoneGen.sub {C : Set (α → ℝ)} {f g : α → ℝ}
    (hf : MonotoneGen C f) (hg : MonotoneGen C g) : MonotoneGen C (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g]
  exact hf.add (hg.smul (-1))

private lemma MonotoneGen.isBounded {C : Set (α → ℝ)} (hbdd : ∀ f ∈ C, IsBounded (range f))
    {f : α → ℝ} (hf : MonotoneGen C f) : IsBounded (range f) := by
  induction hf with
  | @basic f hf => exact hbdd f hf
  | add _ _ ihf ihg => exact isBounded_range_add ihf ihg
  | smul c _ ihf => exact isBounded_range_smul c ihf
  | lim _ _ hgb _ _ _ => exact hgb

private lemma MonotoneGen.to_motive {C : Set (α → ℝ)}
    (hmeas : ∀ f ∈ C, Measurable f) (hbdd : ∀ f ∈ C, IsBounded (range f))
    (basic : ∀ f ∈ C, motive f)
    (add : ∀ ⦃f g : α → ℝ⦄, Measurable f → IsBounded (range f) →
      Measurable g → IsBounded (range g) → motive f → motive g → motive (f + g))
    (smul : ∀ (c : ℝ) ⦃f : α → ℝ⦄, Measurable f → IsBounded (range f) → motive f → motive (c • f))
    (tendsto : ∀ ⦃f : ℕ → α → ℝ⦄ ⦃g : α → ℝ⦄, (∀ n, Measurable (f n)) → (∀ n, 0 ≤ f n) →
      Monotone f → Measurable g → IsBounded (range g) →
      (∀ x, Tendsto (f · x) atTop (𝓝 (g x))) → (∀ n, motive (f n)) → motive g)
    {f : α → ℝ} (hf : MonotoneGen C f) : motive f := by
  suffices Measurable f ∧ motive f from this.2
  induction hf with
  | @basic f hf => exact ⟨hmeas f hf, basic f hf⟩
  | add hf hg ihf ihg =>
    exact ⟨ihf.1.add ihg.1, add ihf.1 (hf.isBounded hbdd) ihg.1 (hg.isBounded hbdd) ihf.2 ihg.2⟩
  | smul c hf ihf =>
    exact ⟨ihf.1.const_smul c, smul c ihf.1 (hf.isBounded hbdd) ihf.2⟩
  | lim h0 hmono hgb hlim _ ih =>
    have hg_meas : Measurable _ :=
      measurable_of_tendsto_metrizable (fun n ↦ (ih n).1) (tendsto_pi_nhds.mpr hlim)
    exact ⟨hg_meas, tendsto (fun n ↦ (ih n).1) h0 hmono hg_meas hgb hlim fun n ↦ (ih n).2⟩

/-! ### Induction from a π-system -/

private lemma MonotoneGen.indicator_iUnion {C : Set (α → ℝ)} (hzero : MonotoneGen C 0)
    {f : ℕ → Set α} (hfd : Pairwise (Disjoint on f))
    (ih : ∀ n, MonotoneGen C ((f n).indicator 1)) : MonotoneGen C ((⋃ n, f n).indicator 1) := by
  have hpart : ∀ n, MonotoneGen C ((⋃ k < n, f k).indicator 1) := fun n ↦ by
    induction n with
    | zero =>
      simpa only [Nat.not_lt_zero, iUnion_of_empty, iUnion_empty, indicator_empty,
        ← Pi.zero_def] using hzero
    | succ n ihn =>
      rw [biUnion_lt_succ, indicator_union_of_disjoint
        (disjoint_iUnion₂_left.mpr fun k hk ↦ hfd hk.ne)]
      exact ihn.add (ih n)
  refine .lim (f := fun n ↦ (⋃ k < n, f k).indicator 1)
    (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (fun _ _ hab x ↦ by
      refine indicator_le_indicator_of_subset ?_ (fun _ ↦ zero_le_one) x
      exact iUnion₂_subset fun k hk ↦ subset_iUnion₂_of_subset k (lt_of_lt_of_le hk hab) subset_rfl)
    (isBounded_range_indicator_one _) (fun x ↦ ?_) hpart
  by_cases hx : x ∈ ⋃ k, f k
  · obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
    refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩)
    rw [indicator_of_mem (mem_iUnion₂.mpr ⟨k, hn, hxk⟩), indicator_of_mem hx]
  · refine tendsto_nhds_of_eventually_eq (.of_forall fun n ↦ ?_)
    have hnot : x ∉ ⋃ k < n, f k := fun h ↦ hx (iUnion₂_subset (fun k _ ↦ subset_iUnion f k) h)
    rw [indicator_of_notMem hnot, indicator_of_notMem hx]

private lemma MonotoneGen.indicator_of_isCountablySpanning {s : Set (Set α)}
    (h_eq : m = .generateFrom s) (h_inter : IsPiSystem s) (h_span : IsCountablySpanning s)
    {t : Set α} (ht : MeasurableSet t) :
    MonotoneGen ((·.indicator (1 : α → ℝ)) '' s) (t.indicator 1) := by
  obtain ⟨u, hu_mem, hu_univ⟩ := h_span
  have hu_meas : ∀ n, MeasurableSet (u n) := fun n ↦ h_eq ▸ .basic _ (hu_mem n)
  have hzero : MonotoneGen ((·.indicator (1 : α → ℝ)) '' s) 0 := by
    simpa only [zero_smul] using (MonotoneGen.basic (mem_image_of_mem _ (hu_mem 0))).smul 0
  have hloc : ∀ n (a : Set α), MeasurableSet a →
      MonotoneGen ((·.indicator (1 : α → ℝ)) '' s) ((a ∩ u n).indicator 1) := fun n ↦ by
    refine MeasurableSpace.induction_on_inter h_eq h_inter ?_ ?_ ?_ ?_
    · rw [empty_inter, indicator_empty]; exact hzero
    · intro a ha
      rcases (a ∩ u n).eq_empty_or_nonempty with hne | hne
      · rw [hne, indicator_empty]; exact hzero
      · exact .basic (mem_image_of_mem _ (h_inter _ ha _ (hu_mem n) hne))
    · intro a _ ih
      have hdiff : (aᶜ ∩ u n).indicator (1 : α → ℝ) =
          (u n).indicator 1 - (a ∩ u n).indicator 1 := by
        rw [← indicator_sdiff inter_subset_right, sdiff_inter_self_eq_sdiff, sdiff_eq_compl_inter]
      rw [hdiff]
      exact (MonotoneGen.basic (mem_image_of_mem _ (hu_mem n))).sub ih
    · intro f hfd _ ih
      rw [iUnion_inter]
      exact MonotoneGen.indicator_iUnion hzero
        (hfd.mono fun _ _ h ↦ h.mono inter_subset_left inter_subset_left) ih
  rw [show t = ⋃ n, t ∩ disjointed u n by
    rw [← inter_iUnion, iUnion_disjointed, hu_univ, inter_univ]]
  refine MonotoneGen.indicator_iUnion hzero
    ((disjoint_disjointed u).mono fun _ _ h ↦ h.mono inter_subset_right inter_subset_right)
    fun n ↦ ?_
  rw [← inter_eq_left.mpr (inter_subset_right.trans (disjointed_subset u n))]
  exact hloc n _ (ht.inter (MeasurableSet.disjointed hu_meas n))

private lemma MonotoneGen.of_nonneg_of_isBounded {C : Set (α → ℝ)}
    (h_ind : ∀ ⦃t : Set α⦄, MeasurableSet t → MonotoneGen C (t.indicator 1))
    {g : α → ℝ} (hg : Measurable g) (hg0 : 0 ≤ g) (hgb : IsBounded (range g)) :
    MonotoneGen C g := by
  let φ : ℕ → SimpleFunc α ℝ :=
    fun n ↦ (SimpleFunc.eapprox (ENNReal.ofReal ∘ g) n).map ENNReal.toReal
  refine .lim (f := fun n ↦ φ n) (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun _ _ hab x ↦ ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top _ _ x).ne
      (SimpleFunc.monotone_eapprox _ hab x)) hgb
    (fun x ↦ by
      simpa [φ, Function.comp_def, ENNReal.toReal_ofReal (hg0 x)] using
        (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
          (SimpleFunc.tendsto_eapprox (ENNReal.measurable_ofReal.comp hg) x)) fun n ↦ ?_
  induction φ n using SimpleFunc.induction with
  | @const c t ht =>
    have heq : ⇑(SimpleFunc.piecewise t ht (.const α c) (.const α 0)) = c • t.indicator 1 := by
      ext x; by_cases hx : x ∈ t <;> simp [hx]
    rw [heq]
    exact (h_ind ht).smul c
  | add _ hf hg => exact hf.add hg

/-- Induction principle for bounded real-valued measurable functions from a countably spanning
π-system: if `m` is generated by a countably spanning π-system `s`, then to prove `motive g` for
every bounded `m`-measurable function `g : α → ℝ`, it suffices to check `motive` on indicators of
sets in `s` and verify closure under addition, scalar multiplication, and pointwise limits of
bounded increasing sequences of nonnegative functions. -/
@[elab_as_elim]
theorem Measurable.induction_on_inter_of_isBounded_of_isCountablySpanning {s : Set (Set α)}
    (h_eq : m = .generateFrom s) (h_inter : IsPiSystem s) (h_span : IsCountablySpanning s)
    (indicator : ∀ t ∈ s, motive (t.indicator 1))
    (add : ∀ ⦃f g : α → ℝ⦄, Measurable f → IsBounded (range f) →
      Measurable g → IsBounded (range g) → motive f → motive g → motive (f + g))
    (smul : ∀ (c : ℝ) ⦃f : α → ℝ⦄, Measurable f → IsBounded (range f) → motive f → motive (c • f))
    (tendsto : ∀ ⦃f : ℕ → α → ℝ⦄ ⦃g : α → ℝ⦄, (∀ n, Measurable (f n)) → (∀ n, 0 ≤ f n) →
      Monotone f → Measurable g → IsBounded (range g) →
      (∀ x, Tendsto (f · x) atTop (𝓝 (g x))) → (∀ n, motive (f n)) → motive g)
    ⦃g : α → ℝ⦄ (hg : Measurable g) (hgb : IsBounded (range g)) : motive g := by
  have h_ind : ∀ ⦃t : Set α⦄, MeasurableSet t →
      MonotoneGen ((·.indicator (1 : α → ℝ)) '' s) (t.indicator 1) := fun _ ht ↦
    MonotoneGen.indicator_of_isCountablySpanning h_eq h_inter h_span ht
  have hone : MonotoneGen ((·.indicator (1 : α → ℝ)) '' s) 1 := by
    simpa only [indicator_univ] using h_ind MeasurableSet.univ
  obtain ⟨C, -, hC⟩ := exists_pos_abs_le hgb
  have hshift : MonotoneGen ((·.indicator (1 : α → ℝ)) '' s) (g + C • (1 : α → ℝ)) :=
    MonotoneGen.of_nonneg_of_isBounded h_ind (hg.add (measurable_const.const_smul C))
      (fun x ↦ by
        simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        linarith [(abs_le.mp (hC x)).1])
      (isBounded_range_add hgb
        (isBounded_range_smul C (isBounded_singleton.subset range_const_subset)))
  have hg_mem : MonotoneGen ((·.indicator (1 : α → ℝ)) '' s) g := by
    have hg_eq : g = (g + C • (1 : α → ℝ)) - C • (1 : α → ℝ) := by ext x; simp
    rw [hg_eq]
    exact hshift.sub (hone.smul C)
  exact hg_mem.to_motive
    (by rintro _ ⟨t, ht, rfl⟩; exact measurable_const.indicator (h_eq ▸ .basic t ht))
    (by rintro _ ⟨t, -, rfl⟩; exact isBounded_range_indicator_one t)
    (by rintro _ ⟨t, ht, rfl⟩; exact indicator t ht) add smul tendsto

/-- Induction principle for bounded real-valued measurable functions from a π-system: if `m` is
generated by a π-system `s`, then to prove `motive g` for every bounded `m`-measurable function
`g : α → ℝ`, it suffices to check `motive` on `1` and indicators of sets in `s`, and verify closure
under addition, scalar multiplication, and pointwise limits of bounded increasing sequences of
nonnegative functions. -/
@[elab_as_elim]
theorem Measurable.induction_on_inter_of_isBounded {s : Set (Set α)}
    (h_eq : m = .generateFrom s) (h_inter : IsPiSystem s)
    (one : motive 1) (indicator : ∀ t ∈ s, motive (t.indicator 1))
    (add : ∀ ⦃f g : α → ℝ⦄, Measurable f → IsBounded (range f) →
      Measurable g → IsBounded (range g) → motive f → motive g → motive (f + g))
    (smul : ∀ (c : ℝ) ⦃f : α → ℝ⦄, Measurable f → IsBounded (range f) → motive f → motive (c • f))
    (tendsto : ∀ ⦃f : ℕ → α → ℝ⦄ ⦃g : α → ℝ⦄, (∀ n, Measurable (f n)) → (∀ n, 0 ≤ f n) →
      Monotone f → Measurable g → IsBounded (range g) →
      (∀ x, Tendsto (f · x) atTop (𝓝 (g x))) → (∀ n, motive (f n)) → motive g)
    ⦃g : α → ℝ⦄ (hg : Measurable g) (hgb : IsBounded (range g)) : motive g :=
  hg.induction_on_inter_of_isBounded_of_isCountablySpanning
    (h_eq.trans (MeasurableSpace.generateFrom_insert_univ s).symm) h_inter.insert_univ
    ⟨fun _ ↦ univ, fun _ ↦ mem_insert_self univ s, iUnion_const univ⟩
    (fun t ht ↦ ht.elim (fun h ↦ by simpa [h] using one) (indicator t)) add smul tendsto hgb

/-! ### Induction from a multiplicative class -/

private lemma MonotoneGen.mul_of_forall_basic_mul {C : Set (α → ℝ)} {g : α → ℝ}
    (hgb : IsBounded (range g)) (hbasic : ∀ f ∈ C, MonotoneGen C (f * g))
    {f : α → ℝ} (hf : MonotoneGen C f) : MonotoneGen C (f * g) := by
  obtain ⟨K, -, hK⟩ := exists_pos_abs_le hgb
  have hgK : ∀ x, 0 ≤ (g + K • (1 : α → ℝ)) x := fun x ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    linarith [(abs_le.mp (hK x)).1]
  induction hf with
  | @basic f hf => exact hbasic f hf
  | add _ _ ih₁ ih₂ => simpa [add_mul] using ih₁.add ih₂
  | smul c _ ih => simpa [smul_mul_assoc] using ih.smul c
  | @lim f h h0 hmono hhb hlim hf ih =>
    have hshift : MonotoneGen C (h * (g + K • 1)) :=
      .lim (f := fun n ↦ f n * (g + K • 1))
        (fun n x ↦ mul_nonneg (h0 n x) (hgK x))
        (fun _ _ hab x ↦ mul_le_mul_of_nonneg_right (hmono hab x) (hgK x))
        (isBounded_range_mul hhb
          (isBounded_range_add hgb
            (isBounded_range_smul K (isBounded_singleton.subset range_const_subset))))
        (fun x ↦ (hlim x).mul_const _)
        fun n ↦ by simpa [mul_add, mul_smul_comm] using (ih n).add ((hf n).smul K)
    have heq : h * g = h * (g + K • 1) - K • h := by ext x; simp [mul_add]
    rw [heq]
    exact hshift.sub ((MonotoneGen.lim h0 hmono hhb hlim hf).smul K)

private lemma MonotoneGen.mul {C : Set (α → ℝ)}
    (h_mul : ∀ f ∈ C, ∀ g ∈ C, f * g ∈ C) (hbdd : ∀ f ∈ C, IsBounded (range f))
    {f g : α → ℝ} (hf : MonotoneGen C f) (hg : MonotoneGen C g) : MonotoneGen C (f * g) :=
  hf.mul_of_forall_basic_mul (hg.isBounded hbdd) fun a ha ↦ by
    rw [mul_comm]
    exact hg.mul_of_forall_basic_mul (hbdd a ha) fun b hb ↦ .basic (h_mul b hb a ha)

private lemma MonotoneGen.pow {C : Set (α → ℝ)}
    (h_mul : ∀ f ∈ C, ∀ g ∈ C, f * g ∈ C) (hbdd : ∀ f ∈ C, IsBounded (range f)) (h1 : 1 ∈ C)
    {f : α → ℝ} (hf : MonotoneGen C f) (n : ℕ) : MonotoneGen C (f ^ n) := by
  induction n with
  | zero => simpa using MonotoneGen.basic h1
  | succ n ih => simpa [pow_succ] using ih.mul h_mul hbdd hf

private noncomputable def sqrtIter (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => sqrtIter a n + (a ^ 2 - sqrtIter a n ^ 2) / 2

private lemma sqrtIter_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    0 ≤ sqrtIter a n ∧ sqrtIter a n ≤ a := by
  induction n with
  | zero => exact ⟨le_rfl, ha0⟩
  | succ n ih =>
    simp only [sqrtIter]
    have hid : a - (sqrtIter a n + (a ^ 2 - sqrtIter a n ^ 2) / 2) =
        (a - sqrtIter a n) * (1 - (a + sqrtIter a n) / 2) := by ring
    exact ⟨by nlinarith [ih.1, ih.2], by nlinarith [ih.1, ih.2]⟩

private lemma monotone_sqrtIter {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : Monotone (sqrtIter a) :=
  monotone_nat_of_le_succ fun n ↦ by
    simp only [sqrtIter]
    nlinarith [(sqrtIter_bounds ha0 ha1 n).1, (sqrtIter_bounds ha0 ha1 n).2]

private lemma tendsto_sqrtIter {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Tendsto (sqrtIter a) atTop (𝓝 a) := by
  have hbdd : BddAbove (range (sqrtIter a)) := ⟨a, forall_mem_range.mpr fun n ↦
    (sqrtIter_bounds ha0 ha1 n).2⟩
  set L := ⨆ n, sqrtIter a n
  have hL : Tendsto (sqrtIter a) atTop (𝓝 L) :=
    tendsto_atTop_ciSup (monotone_sqrtIter ha0 ha1) hbdd
  have hL0 : 0 ≤ L := (sqrtIter_bounds ha0 ha1 0).1.trans (le_ciSup hbdd 0)
  have hL_eq : L = a := by
    have h1 : Tendsto (fun n ↦ sqrtIter a (n + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n ↦ sqrtIter a n + (a ^ 2 - sqrtIter a n ^ 2) / 2) atTop
        (𝓝 (L + (a ^ 2 - L ^ 2) / 2)) :=
      hL.add ((tendsto_const_nhds.sub (hL.pow 2)).div_const 2)
    have h3 : L = L + (a ^ 2 - L ^ 2) / 2 := tendsto_nhds_unique h1 h2
    nlinarith
  rwa [hL_eq] at hL

private lemma MonotoneGen.abs {C : Set (α → ℝ)}
    (h_mul : ∀ f ∈ C, ∀ g ∈ C, f * g ∈ C) (hbdd : ∀ f ∈ C, IsBounded (range f)) (h1 : 1 ∈ C)
    {f : α → ℝ} (hf : MonotoneGen C f) : MonotoneGen C (fun x ↦ |f x|) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_pos_abs_le (hf.isBounded hbdd)
  have ha0 : ∀ x, 0 ≤ |f x| / M := fun x ↦ div_nonneg (abs_nonneg _) hM_pos.le
  have ha1 : ∀ x, |f x| / M ≤ 1 := fun x ↦ (div_le_one hM_pos).mpr (hM x)
  let u : α → ℝ := (M⁻¹ * M⁻¹) • (f * f)
  have hu : MonotoneGen C u := (hf.mul h_mul hbdd hf).smul _
  let q : ℕ → α → ℝ := fun n x ↦ sqrtIter (|f x| / M) n
  have hq_mem : ∀ n, MonotoneGen C (q n) := fun n ↦ by
    induction n with
    | zero => simpa only [q, sqrtIter, zero_smul, ← Pi.zero_def] using (MonotoneGen.basic h1).smul 0
    | succ n ih =>
      have hstep : q (n + 1) = q n + (2 : ℝ)⁻¹ • (u - q n * q n) := by
        ext x
        simp only [q, sqrtIter, u, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
          smul_eq_mul, div_eq_inv_mul]
        rw [mul_pow, sq_abs]; ring
      rw [hstep]
      exact ih.add ((hu.sub (ih.mul h_mul hbdd ih)).smul _)
  have hdiv : MonotoneGen C (fun x ↦ |f x| / M) :=
    .lim (fun n x ↦ (sqrtIter_bounds (ha0 x) (ha1 x) n).1)
      (fun _ _ hab x ↦ monotone_sqrtIter (ha0 x) (ha1 x) hab)
      (isBounded_range_of_abs_le (M := 1) fun x ↦ by rw [abs_of_nonneg (ha0 x)]; exact ha1 x)
      (fun x ↦ tendsto_sqrtIter (ha0 x) (ha1 x)) hq_mem
  have hmul_eq : (fun x ↦ |f x|) = M • fun x ↦ |f x| / M := by
    ext x; simp [mul_div_cancel₀ _ hM_pos.ne']
  rw [hmul_eq]
  exact hdiv.smul M

private lemma MonotoneGen.indicator_Ioi {C : Set (α → ℝ)}
    (h_mul : ∀ f ∈ C, ∀ g ∈ C, f * g ∈ C) (hbdd : ∀ f ∈ C, IsBounded (range f)) (h1 : 1 ∈ C)
    {f : α → ℝ} (hf : MonotoneGen C f) (c : ℝ) :
    MonotoneGen C ((f ⁻¹' Ioi c).indicator 1) := by
  let h : α → ℝ := f - c • 1
  have hh : MonotoneGen C h := hf.sub ((MonotoneGen.basic h1).smul c)
  obtain ⟨K, hK_pos, hK⟩ := exists_pos_abs_le (hh.isBounded hbdd)
  let w : α → ℝ := (2 * K)⁻¹ • (h + fun x ↦ |h x|)
  have hw : MonotoneGen C w := (hh.add (hh.abs h_mul hbdd h1)).smul _
  have hw_bounds : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := fun x ↦
    ⟨mul_nonneg (by positivity) (by simp only [Pi.add_apply]; linarith [neg_abs_le (h x)]),
      (inv_mul_le_one₀ (by positivity)).mpr
        (by simp only [Pi.add_apply]; linarith [le_abs_self (h x), hK x])⟩
  have h1w : ∀ x, 0 ≤ 1 - w x ∧ 1 - w x ≤ 1 := fun x ↦
    ⟨sub_nonneg.mpr (hw_bounds x).2, sub_le_self 1 (hw_bounds x).1⟩
  refine .lim (f := fun n ↦ 1 - (1 - w) ^ n)
    (fun n x ↦ sub_nonneg.mpr (pow_le_one₀ (h1w x).1 (h1w x).2))
    (fun _ _ hab x ↦ sub_le_sub_left (pow_le_pow_of_le_one (h1w x).1 (h1w x).2 hab) 1)
    (isBounded_range_indicator_one _) (fun x ↦ ?_)
    (fun n ↦ (MonotoneGen.basic h1).sub (((MonotoneGen.basic h1).sub hw).pow h_mul hbdd h1 n))
  have hhx : h x = f x - c := by simp [h]
  by_cases hxc : c < f x
  · have hwpos : 0 < w x := by
      have hhpos : 0 < h x := by linarith
      simp only [w, Pi.smul_apply, Pi.add_apply, smul_eq_mul, abs_of_pos hhpos]; positivity
    simpa [hxc] using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (h1w x).1 (sub_lt_self 1 hwpos))
  · have hw0 : w x = 0 := by simp [w, abs_of_nonpos (by linarith : h x ≤ 0)]
    simp [hxc, hw0]

/-- The **functional monotone class theorem**: if `m` is generated by a family `C` of bounded
functions closed under pointwise multiplication, then to prove `motive g` for every bounded
`m`-measurable function `g : α → ℝ`, it suffices to check `motive` on `1` and `C`, and verify
closure under addition, scalar multiplication, and pointwise limits of bounded increasing sequences
of nonnegative functions. -/
@[elab_as_elim]
theorem Measurable.induction_on_mul_of_isBounded {C : Set (α → ℝ)}
    (h_eq : m = ⨆ f ∈ C, .comap f inferInstance)
    (h_mul : ∀ f ∈ C, ∀ g ∈ C, f * g ∈ C) (h_bdd : ∀ f ∈ C, IsBounded (range f))
    (one : motive 1) (basic : ∀ f ∈ C, motive f)
    (add : ∀ ⦃f g : α → ℝ⦄, Measurable f → IsBounded (range f) →
      Measurable g → IsBounded (range g) → motive f → motive g → motive (f + g))
    (smul : ∀ (c : ℝ) ⦃f : α → ℝ⦄, Measurable f → IsBounded (range f) → motive f → motive (c • f))
    (tendsto : ∀ ⦃f : ℕ → α → ℝ⦄ ⦃g : α → ℝ⦄, (∀ n, Measurable (f n)) → (∀ n, 0 ≤ f n) →
      Monotone f → Measurable g → IsBounded (range g) →
      (∀ x, Tendsto (f · x) atTop (𝓝 (g x))) → (∀ n, motive (f n)) → motive g)
    ⦃g : α → ℝ⦄ (hg : Measurable g) (hgb : IsBounded (range g)) : motive g := by
  let C' : Set (α → ℝ) := insert 1 C
  have h1 : (1 : α → ℝ) ∈ C' := mem_insert_self 1 C
  have hC'_meas : ∀ f ∈ C', Measurable f := forall_mem_insert.mpr ⟨measurable_const, fun f hf ↦
    measurable_iff_comap_le.mpr
      (h_eq ▸ le_iSup₂ (f := fun f (_ : f ∈ C) ↦ MeasurableSpace.comap f inferInstance) f hf)⟩
  have hC'_bdd : ∀ f ∈ C', IsBounded (range f) :=
    forall_mem_insert.mpr ⟨isBounded_singleton.subset range_const_subset, h_bdd⟩
  have hC'_mul : ∀ f ∈ C', ∀ g ∈ C', f * g ∈ C' := forall_mem_insert.mpr
    ⟨fun _ hg ↦ by rwa [one_mul], fun f hf ↦ forall_mem_insert.mpr
      ⟨by rw [mul_one]; exact mem_insert_of_mem 1 hf,
        fun g hg ↦ mem_insert_of_mem 1 (h_mul f hf g hg)⟩⟩
  let s : Set (Set α) := {t | MeasurableSet t ∧ MonotoneGen C' (t.indicator 1)}
  have hs_eq : m = .generateFrom s := by
    refine le_antisymm ?_ (generateFrom_le fun _ ht ↦ ht.1)
    rw [h_eq]
    refine iSup₂_le fun f hf ↦ ?_
    rw [BorelSpace.measurable_eq (X := ℝ), borel_eq_generateFrom_Ioi ℝ, comap_generateFrom]
    refine generateFrom_le ?_
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact measurableSet_generateFrom ⟨hC'_meas f (mem_insert_of_mem 1 hf) measurableSet_Ioi,
      (MonotoneGen.basic (mem_insert_of_mem 1 hf)).indicator_Ioi hC'_mul hC'_bdd h1 c⟩
  have hs_pi : IsPiSystem s := by
    rintro t₁ ⟨ht₁m, ht₁c⟩ t₂ ⟨ht₂m, ht₂c⟩ -
    refine ⟨ht₁m.inter ht₂m, ?_⟩
    rw [show (t₁ ∩ t₂).indicator (1 : α → ℝ) = t₁.indicator 1 * t₂.indicator 1 from
      funext fun x ↦ by simpa [Pi.one_def] using inter_indicator_mul (1 : α → ℝ) 1 x]
    exact ht₁c.mul hC'_mul hC'_bdd ht₂c
  exact hg.induction_on_inter_of_isBounded hs_eq hs_pi one
    (fun _ ht ↦ ht.2.to_motive hC'_meas hC'_bdd (forall_mem_insert.mpr ⟨one, basic⟩)
      add smul tendsto)
    add smul tendsto hgb
