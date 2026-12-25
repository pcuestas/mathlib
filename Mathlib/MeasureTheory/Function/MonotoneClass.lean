/-
Copyright (c) 2026 Pablo Cuesta Sierra. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Cuesta Sierra
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.Order.Filter.IndicatorFunction
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Functional monotone class theorem

Induction principles for bounded measurable functions `α → ℝ` from indicators of a generating
π-system and from a multiplicatively closed family of bounded functions
({cite "dellacherie_meyer1978"}[C. Dellacherie and P.-A. Meyer, *Probabilities and potential*],
Chapter I, Theorem 21).
-/

public section

open Bornology Filter MeasurableSpace MeasureTheory Set
open scoped Function Pointwise Topology

variable {α : Type*} {m : MeasurableSpace α} {motive : (α → ℝ) → Prop}

/-- Induction for bounded measurable functions from indicators of a countably spanning π-system. -/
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
  obtain ⟨u, hu, huniv⟩ := h_span
  have hib (t : Set α) : IsBounded (range (t.indicator (1 : α → ℝ))) :=
    (Metric.isBounded_Icc 0 1).subset <| by rintro _ ⟨x, rfl⟩; by_cases h : x ∈ t <;> simp [h]
  have hs {t} (ht : t ∈ s) : Measurable (t.indicator (1 : α → ℝ)) ∧
      IsBounded (range (t.indicator (1 : α → ℝ))) ∧ motive (t.indicator 1) :=
    ⟨measurable_const.indicator (h_eq ▸ .basic t ht), hib t, indicator t ht⟩
  let M : Submodule ℝ (α → ℝ) :=
    { carrier := {f | Measurable f ∧ IsBounded (range f) ∧ motive f}
      zero_mem' := ⟨measurable_const, isBounded_singleton.subset range_const_subset,
        by simpa using smul 0 (hs (hu 0)).1 (hs (hu 0)).2.1 (hs (hu 0)).2.2⟩
      add_mem' := fun a b ↦ ⟨a.1.add b.1, (a.2.1.add b.2.1).subset <| range_subset_iff.2 fun _ ↦
        add_mem_add ⟨_, rfl⟩ ⟨_, rfl⟩, add a.1 a.2.1 b.1 b.2.1 a.2.2 b.2.2⟩
      smul_mem' := fun c f h ↦ ⟨h.1.const_smul c, range_smul c f ▸ h.2.1.smul₀ c,
        smul c h.1 h.2.1 h.2.2⟩ }
  have hlim {f : ℕ → α → ℝ} {h} (h0 : ∀ n, 0 ≤ f n) (hm : Monotone f) (hb : IsBounded (range h))
      (ht : ∀ x, Tendsto (f · x) atTop (𝓝 (h x))) (hf : ∀ n, f n ∈ M) : h ∈ M :=
    have hhm := measurable_of_tendsto_metrizable (fun n ↦ (hf n).1) (tendsto_pi_nhds.2 ht)
    ⟨hhm, hb, tendsto (fun n ↦ (hf n).1) h0 hm hhm hb ht fun n ↦ (hf n).2.2⟩
  have hunion {f : ℕ → Set α} (hd : Pairwise (Disjoint on f))
      (hf : ∀ n, (f n).indicator 1 ∈ M) : (⋃ n, f n).indicator 1 ∈ M :=
    iUnion_accumulate (s := f) ▸ hlim (f := fun n ↦ (accumulate f n).indicator 1)
      (fun _ _ ↦ indicator_nonneg (by simp) _)
      (fun _ _ h _ ↦ indicator_le_indicator_of_subset (monotone_accumulate h) (by simp) _) (hib _)
      (fun x ↦ (monotone_accumulate.tendsto_indicator _ 1 x).mono_right (pure_le_nhds _))
      (Nat.rec (by simpa using hf 0) fun n ih ↦ by
        rw [accumulate_succ, indicator_union_of_disjoint (disjoint_accumulate hd n.lt_succ_self)]
        exact M.add_mem ih (hf _))
  have hloc (n : ℕ) : ∀ t, MeasurableSet t → (t ∩ u n).indicator 1 ∈ M :=
    induction_on_inter h_eq h_inter (by simp [← Pi.zero_def])
      (fun a ha ↦ (a ∩ u n).eq_empty_or_nonempty.elim (fun h ↦ by simp [h, ← Pi.zero_def])
        fun h ↦ hs (h_inter _ ha _ (hu n) h))
      (fun _ _ ih ↦ by rw [← sdiff_eq_compl_inter, ← sdiff_inter_self_eq_sdiff,
        indicator_sdiff inter_subset_right]; exact M.sub_mem (hs (hu n)) ih)
      fun _ hd _ ih ↦ iUnion_inter _ _ ▸ hunion (hd.mono fun _ _ h ↦ (h.inf_left _).inf_right _) ih
  have hind {t : Set α} (ht : MeasurableSet t) : t.indicator 1 ∈ M :=
    (show t = ⋃ n, t ∩ disjointed u n by simp [← inter_iUnion, iUnion_disjointed, huniv]) ▸
      hunion ((disjoint_disjointed u).mono fun _ _ h ↦ (h.inf_left' _).inf_right' _) fun n ↦
        inter_eq_left.2 (inter_subset_right.trans (disjointed_subset u n)) ▸
          hloc n _ (ht.inter (.disjointed (fun k ↦ h_eq ▸ .basic _ (hu k)) n))
  have hS (φ : SimpleFunc α ℝ) : (φ : α → ℝ) ∈ M := φ.induction (fun c t ht ↦ by
    convert M.smul_mem c (hind ht) using 1; ext x; by_cases h : x ∈ t <;> simp [h])
    fun _ _ _ ↦ M.add_mem
  obtain ⟨a, ha⟩ := hgb.bddBelow
  have hga : g - ⇑(SimpleFunc.const α a) ∈ M := hlim (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun _ _ h x ↦ ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top _ _ x).ne
      (SimpleFunc.monotone_eapprox _ h x))
    (by simpa [Metric.isBounded_range_iff] using hgb)
    (fun x ↦ by
      simpa [Function.comp_def, ENNReal.toReal_ofReal (sub_nonneg.2 (ha ⟨x, rfl⟩))] using
        (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
          (SimpleFunc.tendsto_eapprox (hg.sub_const a).ennreal_ofReal x))
    fun n ↦ hS ((SimpleFunc.eapprox (fun x ↦ .ofReal (g x - a)) n).map ENNReal.toReal)
  exact sub_add_cancel g _ ▸ (M.add_mem hga (hS (.const α a))).2.2

/-- Induction for bounded measurable functions from `1` and indicators of a π-system. -/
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

/-- The **functional monotone class theorem** for a multiplicative class of bounded functions. -/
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
  have hC {f} (hf : f ∈ C) : Measurable f :=
    measurable_iff_comap_le.2 (h_eq ▸ le_iSup₂_of_le f hf le_rfl)
  have h1b : IsBounded (range (1 : α → ℝ)) := isBounded_singleton.subset range_const_subset
  let M : Submodule ℝ (α → ℝ) :=
    { carrier := {f | Measurable f ∧ IsBounded (range f) ∧ motive f}
      zero_mem' := ⟨measurable_const, isBounded_singleton.subset range_const_subset,
        by simpa using smul 0 measurable_const h1b one⟩
      add_mem' := fun a b ↦ ⟨a.1.add b.1, (a.2.1.add b.2.1).subset <| range_subset_iff.2 fun _ ↦
        add_mem_add ⟨_, rfl⟩ ⟨_, rfl⟩, add a.1 a.2.1 b.1 b.2.1 a.2.2 b.2.2⟩
      smul_mem' := fun c f h ↦ ⟨h.1.const_smul c, range_smul c f ▸ h.2.1.smul₀ c,
        smul c h.1 h.2.1 h.2.2⟩ }
  let A : Subalgebra ℝ (α → ℝ) := Algebra.adjoin ℝ C
  have hAM : (A : Set (α → ℝ)) ⊆ M := by
    rw [← Subalgebra.coe_toSubmodule, Algebra.adjoin_eq_span, SetLike.coe_subset_coe,
      Submodule.span_le]
    refine fun f hf ↦ (Submonoid.closure_induction (motive := fun f _ ↦ f = 1 ∨ f ∈ C)
      (fun _ ↦ .inr) (.inl rfl) (by rintro _ _ _ _ (rfl | _) (rfl | _) <;> simp [*]) hf).elim
      (fun h ↦ h ▸ ⟨measurable_const, h1b, one⟩) fun hf ↦ ⟨hC hf, h_bdd _ hf, basic _ hf⟩
  let S : Set (Set α) := {t | MeasurableSet t ∧ ∃ φ : ℕ → α → ℝ,
    (∀ n, φ n ∈ A ∧ 0 ≤ φ n) ∧ Antitone φ ∧ ∀ x, Tendsto (φ · x) atTop (𝓝 (t.indicator 1 x))}
  refine hg.induction_on_inter_of_isBounded (s := S)
    (le_antisymm ?_ (generateFrom_le fun _ h ↦ h.1)) ?_ one ?_ add smul tendsto hgb
  · rw [h_eq]
    refine iSup₂_le fun f hf ↦ measurable_iff_comap_le.1 <|
      measurable_of_Ici (mδ := .generateFrom S) fun c ↦ measurableSet_generateFrom ?_
    obtain ⟨K, hK⟩ := (h_bdd f hf).exists_norm_le
    let r (y : ℝ) : ℝ := 0 ⊔ 1 ⊓ (y - c + 1)
    have hr (y : ℝ) : 0 ≤ r y ∧ r y ≤ 1 := ⟨le_sup_left, sup_le zero_le_one inf_le_left⟩
    choose p hp using fun n : ℕ ↦ exists_polynomial_near_of_continuousOn (-K) K
      (fun y ↦ r y ^ n + 2 * 4⁻¹ ^ n) (by fun_prop) _ (by positivity : (0 : ℝ) < 4⁻¹ ^ n)
    have hv x n := abs_lt.1 (hp n (f x) (abs_le.1 (hK _ ⟨x, rfl⟩)))
    have hlim x : Tendsto (r (f x) ^ ·) atTop (𝓝 ((f ⁻¹' Ici c).indicator 1 x)) := by
      by_cases hc : c ≤ f x
      · simp [r, hc]
      · simpa [hc] using tendsto_pow_atTop_nhds_zero_of_lt_one (hr _).1
          (sup_lt_iff.2 ⟨zero_lt_one, inf_lt_of_right_lt (by linarith)⟩)
    have h4 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num)
      (by norm_num)).const_mul 3
    refine ⟨hC hf measurableSet_Ici,
      fun n ↦ Polynomial.aeval (⟨f, Algebra.subset_adjoin hf⟩ : A) (p n),
      fun n ↦ ⟨Subtype.coe_prop _, fun x ↦ ?_⟩, antitone_nat_of_succ_le fun n x ↦ ?_,
      fun x ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim x)
        (by simpa [-inv_pow] using (hlim x).add h4) (fun n ↦ ?_) fun n ↦ ?_⟩ <;>
    simp only [Polynomial.aeval_subalgebra_coe, Polynomial.aeval_fn_apply,
      Polynomial.coe_aeval_eq_eval, Pi.zero_apply] <;>
    linarith [hv x n, hv x (n + 1), pow_succ (4⁻¹ : ℝ) n, pow_nonneg (hr (f x)).1 n,
      pow_le_pow_of_le_one (hr (f x)).1 (hr (f x)).2 (n.le_add_right 1),
      (by positivity : (0 : ℝ) ≤ 4⁻¹ ^ n)]
  · rintro _ ⟨ha, φ, hφ, hφa, hφt⟩ _ ⟨hb, ψ, hψ, hψa, hψt⟩ -
    refine ⟨ha.inter hb, φ * ψ,
      fun n ↦ ⟨A.mul_mem (hφ n).1 (hψ n).1, mul_nonneg (hφ n).2 (hψ n).2⟩,
      fun _ _ h x ↦ mul_le_mul (hφa h x) (hψa h x) ((hψ _).2 x) ((hφ _).2 x),
      fun x ↦ by simpa [inter_indicator_one] using (hφt x).mul (hψt x)⟩
  · rintro t ⟨ht, φ, hφ, hφa, hφt⟩
    have h0 := hAM (hφ 0).1
    have hφ' (n) := M.sub_mem h0 (hAM (hφ n).1)
    have hm : Measurable (φ 0 - t.indicator 1) := h0.1.sub (measurable_const.indicator ht)
    have hb : IsBounded (range (t.indicator (1 : α → ℝ))) :=
      (Metric.isBounded_Icc 0 1).subset <| by rintro _ ⟨x, rfl⟩; by_cases h : x ∈ t <;> simp [h]
    have hdb : IsBounded (range (φ 0 - t.indicator 1)) :=
      (h0.2.1.sub hb).subset <| range_subset_iff.2 fun _ ↦ sub_mem_sub ⟨_, rfl⟩ ⟨_, rfl⟩
    simpa using (M.sub_mem h0 ⟨hm, hdb, tendsto (fun n ↦ (hφ' n).1)
      (fun n x ↦ sub_nonneg.2 (hφa n.zero_le x)) (fun _ _ h x ↦ sub_le_sub_left (hφa h x) _)
      hm hdb (fun x ↦ (hφt x).const_sub _) fun n ↦ (hφ' n).2.2⟩).2.2
