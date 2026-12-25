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

Induction principles for bounded measurable functions `α → ℝ` (Theorem I.21 of
{cite "dellacherie_meyer1978"}[C. Dellacherie and P.-A. Meyer, *Probabilities and potential*]).
-/

public section

open Algebra Bornology ENNReal Filter MeasurableSpace MeasureTheory Polynomial Set SimpleFunc
open scoped Pointwise Topology

variable {α : Type*} {m : MeasurableSpace α} {motive : (α → ℝ) → Prop}

private lemma isBounded_indicator {t : Set α} : IsBounded (range (t.indicator (1 : α → ℝ))) :=
  (Metric.isBounded_Icc 0 1).subset <| range_subset_iff.2 fun x ↦
    ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) x, indicator_le_self' (fun _ _ ↦ zero_le_one) x⟩

private def approxSets (m : MeasurableSpace α) (A : Subalgebra ℝ (α → ℝ)) : Set (Set α) :=
  {t | MeasurableSet[m] t ∧ ∃ φ : ℕ → α → ℝ,
    (∀ n, φ n ∈ A ∧ 0 ≤ φ n) ∧ Antitone φ ∧ ∀ x, Tendsto (φ · x) atTop (𝓝 (t.indicator 1 x))}

private lemma isPiSystem_approxSets (A : Subalgebra ℝ (α → ℝ)) : IsPiSystem (approxSets m A) := by
  rintro _ ⟨ha, φ, hφ, hφa, hφt⟩ _ ⟨hb, ψ, hψ, hψa, hψt⟩ -
  exact ⟨ha.inter hb, φ * ψ, fun n ↦ ⟨A.mul_mem (hφ n).1 (hψ n).1, mul_nonneg (hφ n).2 (hψ n).2⟩,
    fun _ _ h x ↦ mul_le_mul (hφa h x) (hψa h x) ((hψ _).2 x) ((hφ _).2 x),
    fun x ↦ by simpa [inter_indicator_one] using (hφt x).mul (hψt x)⟩

private lemma preimage_Ici_mem {A : Subalgebra ℝ (α → ℝ)} {f : α → ℝ} (hf : f ∈ A)
    (hm : Measurable f) (hb : IsBounded (range f)) (c : ℝ) : f ⁻¹' Ici c ∈ approxSets m A := by
  obtain ⟨K, hK⟩ := hb.exists_norm_le
  let r (y : ℝ) : ℝ := 0 ⊔ 1 ⊓ (y - c + 1)
  have hr (y) : 0 ≤ r y ∧ r y ≤ 1 := ⟨le_sup_left, sup_le zero_le_one inf_le_left⟩
  choose p hp using fun n : ℕ ↦ exists_polynomial_near_of_continuousOn (-K) K
    (fun y ↦ r y ^ n + 2 * 3⁻¹ ^ n) (by fun_prop) _ (by positivity : (0 : ℝ) < 3⁻¹ ^ n)
  have hv (x n) := hp n (f x) (abs_le.1 (hK _ ⟨x, rfl⟩))
  have h3 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num) (by norm_num)
  refine ⟨hm measurableSet_Ici, fun n x ↦ (p n).eval (f x),
    fun n ↦ ⟨?_, fun x ↦ (?_ : (0 : ℝ) ≤ _)⟩, antitone_nat_of_succ_le fun n x ↦ ?_, fun x ↦ ?_⟩
  · convert (aeval (⟨f, hf⟩ : A) (p n)).property using 1; ext; simp [aeval_fn_apply]
  · linarith [(abs_lt.1 (hv x n)).1, (abs_lt.1 (hv x n)).2, pow_nonneg (hr (f x)).1 n]
  · linarith [(abs_lt.1 (hv x n)).1, (abs_lt.1 (hv x (n + 1))).2, pow_succ (3⁻¹ : ℝ) n,
      pow_le_pow_of_le_one (hr (f x)).1 (hr (f x)).2 (n.le_add_right 1)]
  · have hlim : Tendsto (r (f x) ^ ·) atTop (𝓝 ((f ⁻¹' Ici c).indicator 1 x)) :=
      if hc : c ≤ f x then by simp [r, hc] else by
        simpa [hc] using tendsto_pow_atTop_nhds_zero_of_lt_one (hr _).1 (by simp [r, not_le.1 hc])
    simpa using (hlim.add (h3.const_mul 2)).add (squeeze_zero_norm (fun n ↦ (hv x n).le) h3)

private def motiveSubmodule (one : motive 1) (add : ∀ ⦃f g⦄, Measurable f → IsBounded (range f) →
      Measurable g → IsBounded (range g) → motive f → motive g → motive (f + g))
    (smul : ∀ (c : ℝ) ⦃f⦄, Measurable f → IsBounded (range f) → motive f → motive (c • f)) :
    Submodule ℝ (α → ℝ) where
  carrier := {f | Measurable f ∧ IsBounded (range f) ∧ motive f}
  zero_mem' := ⟨measurable_const, isBounded_singleton.subset range_const_subset,
    by simpa using smul 0 measurable_const (isBounded_singleton.subset range_const_subset) one⟩
  add_mem' a b := ⟨a.1.add b.1, (a.2.1.add b.2.1).subset <|
    range_subset_iff.2 fun _ ↦ add_mem_add ⟨_, rfl⟩ ⟨_, rfl⟩, add a.1 a.2.1 b.1 b.2.1 a.2.2 b.2.2⟩
  smul_mem' c f h := ⟨h.1.const_smul c, range_smul c f ▸ h.2.1.smul₀ c, smul c h.1 h.2.1 h.2.2⟩

private lemma mem_of_indicators {M : Submodule ℝ (α → ℝ)} {g : α → ℝ} (hg : Measurable g)
    (hgb : IsBounded (range g)) (hi : ∀ ⦃t⦄, MeasurableSet t → t.indicator 1 ∈ M)
    (hlim : ∀ ⦃f : ℕ → α → ℝ⦄ ⦃h⦄, (∀ n, 0 ≤ f n) → Monotone f → IsBounded (range h) →
      (∀ x, Tendsto (f · x) atTop (𝓝 (h x))) → (∀ n, f n ∈ M) → h ∈ M) : g ∈ M := by
  have hS (φ : SimpleFunc α ℝ) : ⇑φ ∈ M := φ.induction (add := fun _ _ _ ↦ M.add_mem) fun c t h ↦ by
    convert M.smul_mem c (hi h) using 1; ext x; by_cases hx : x ∈ t <;> simp [hx]
  obtain ⟨a, ha⟩ := hgb.bddBelow
  have hga : g - const α a ∈ M := hlim (fun _ _ ↦ toReal_nonneg)
    (fun _ _ h x ↦ toReal_mono (eapprox_lt_top ..).ne (monotone_eapprox _ h x))
    (by simpa [Metric.isBounded_range_iff] using hgb)
    (fun x ↦ by simpa [Function.comp_def, toReal_ofReal (sub_nonneg.2 (ha ⟨x, rfl⟩))] using
      (tendsto_toReal ofReal_ne_top).comp (tendsto_eapprox (hg.sub_const a).ennreal_ofReal x))
    fun n ↦ hS ((eapprox (fun x ↦ .ofReal (g x - a)) n).map ENNReal.toReal)
  simpa using M.add_mem hga (hS (const α a))

/-- To prove a property of all bounded measurable functions `α → ℝ`, it suffices to check it on `1`
and on indicators of a generating π-system, and that it is closed under `add`, `smul`, `tendsto`. -/
@[elab_as_elim]
theorem Measurable.induction_on_inter_of_isBounded {s : Set (Set α)} (h_eq : m = .generateFrom s)
    (h_inter : IsPiSystem s) (one : motive 1) (indicator : ∀ t ∈ s, motive (t.indicator 1))
    (add : ∀ ⦃f g⦄, Measurable f → IsBounded (range f) →
      Measurable g → IsBounded (range g) → motive f → motive g → motive (f + g))
    (smul : ∀ (c : ℝ) ⦃f⦄, Measurable f → IsBounded (range f) → motive f → motive (c • f))
    (tendsto : ∀ ⦃f : ℕ → α → ℝ⦄ ⦃g⦄, (∀ n, Measurable (f n)) → (∀ n, 0 ≤ f n) → Monotone f →
      Measurable g → IsBounded (range g) → (∀ x, Tendsto (f · x) atTop (𝓝 (g x))) →
      (∀ n, motive (f n)) → motive g)
    ⦃g : α → ℝ⦄ (hg : Measurable g) (hgb : IsBounded (range g)) : motive g := by
  let M := motiveSubmodule one add smul
  have h1 : 1 ∈ M := ⟨measurable_const, isBounded_singleton.subset range_const_subset, one⟩
  have hlim ⦃f : ℕ → α → ℝ⦄ ⦃h⦄ (h0 : ∀ n, 0 ≤ f n) (hm : Monotone f) (hb : IsBounded (range h))
      (ht : ∀ x, Tendsto (f · x) atTop (𝓝 (h x))) (hf : ∀ n, f n ∈ M) : h ∈ M :=
    have hhm := measurable_of_tendsto_metrizable (fun n ↦ (hf n).1) (tendsto_pi_nhds.2 ht)
    ⟨hhm, hb, tendsto (fun n ↦ (hf n).1) h0 hm hhm hb ht fun n ↦ (hf n).2.2⟩
  have hind : ∀ ⦃t⦄, MeasurableSet t → t.indicator 1 ∈ M := induction_on_inter h_eq h_inter
    (by simp [← Pi.zero_def]) (fun t h ↦ ⟨measurable_const.indicator (h_eq ▸ .basic _ h),
    isBounded_indicator, indicator t h⟩) (fun _ _ h ↦ by rw [indicator_compl]; exact M.sub_mem h1 h)
    fun f hd _ ih ↦ iUnion_accumulate (s := f) ▸ hlim (f := fun n ↦ (accumulate f n).indicator 1)
      (fun _ _ ↦ indicator_nonneg (by simp) _)
      (fun _ _ h _ ↦ indicator_le_indicator_of_subset (monotone_accumulate h) zero_le_one _)
      isBounded_indicator (fun x ↦ .mono_right (monotone_accumulate.tendsto_indicator _ 1 x)
        (pure_le_nhds _)) (Nat.rec (by simpa using ih 0) fun n hacc ↦ by
        rw [accumulate_succ, indicator_union_of_disjoint (disjoint_accumulate hd n.lt_succ_self)]
        exact M.add_mem hacc (ih _))
  exact (mem_of_indicators hg hgb hind hlim).2.2

/-- The **functional monotone class theorem** for a multiplicative family of bounded functions. -/
@[elab_as_elim]
theorem Measurable.induction_on_mul_of_isBounded {C : Set (α → ℝ)}
    (h_eq : m = ⨆ f ∈ C, .comap f inferInstance) (h_mul : ∀ f ∈ C, ∀ g ∈ C, f * g ∈ C)
    (h_bdd : ∀ f ∈ C, IsBounded (range f)) (one : motive 1) (basic : ∀ f ∈ C, motive f)
    (add : ∀ ⦃f g⦄, Measurable f → IsBounded (range f) →
      Measurable g → IsBounded (range g) → motive f → motive g → motive (f + g))
    (smul : ∀ (c : ℝ) ⦃f⦄, Measurable f → IsBounded (range f) → motive f → motive (c • f))
    (tendsto : ∀ ⦃f : ℕ → α → ℝ⦄ ⦃g⦄, (∀ n, Measurable (f n)) → (∀ n, 0 ≤ f n) → Monotone f →
      Measurable g → IsBounded (range g) → (∀ x, Tendsto (f · x) atTop (𝓝 (g x))) →
      (∀ n, motive (f n)) → motive g)
    ⦃g : α → ℝ⦄ (hg : Measurable g) (hgb : IsBounded (range g)) : motive g := by
  have hC {f} (hf : f ∈ C) := measurable_iff_comap_le.2 (h_eq ▸ le_iSup₂_of_le f hf le_rfl)
  have hAM : (adjoin ℝ C).toSubmodule ≤ motiveSubmodule one add smul := by
    rw [adjoin_toSubmodule_le, Submonoid.closure_eq_one_union,
      show Subsemigroup.closure C = _ from Subsemigroup.closure_eq ⟨C, fun ha hb ↦ h_mul _ ha _ hb⟩]
    refine union_subset (singleton_subset_iff.2 ?_) fun f hf ↦ ⟨hC hf, h_bdd f hf, basic f hf⟩
    exact ⟨measurable_const, isBounded_singleton.subset range_const_subset, one⟩
  refine hg.induction_on_inter_of_isBounded (le_antisymm ?_ (generateFrom_le fun _ ↦ And.left))
    (isPiSystem_approxSets (adjoin ℝ C)) one (fun t ⟨ht, φ, hφ, hφa, hφt⟩ ↦ ?_) add smul tendsto hgb
  · exact h_eq.trans_le <| iSup₂_le fun f hf ↦ measurable_iff_comap_le.1 <| measurable_of_Ici
      fun c ↦ .basic _ (preimage_Ici_mem (subset_adjoin hf) (hC hf) (h_bdd f hf) c)
  · have h0 := hAM (hφ 0).1
    have hφ' (n) := Submodule.sub_mem _ h0 (hAM (hφ n).1)
    have hm : Measurable (φ 0 - t.indicator 1) := h0.1.sub (measurable_const.indicator ht)
    have hdb := (h0.2.1.sub (isBounded_indicator (t := t))).subset
      (range_subset_iff.2 fun x ↦ sub_mem_sub ⟨x, rfl⟩ ⟨x, rfl⟩)
    have hdiff : motive (φ 0 - t.indicator 1) := tendsto (fun n ↦ (hφ' n).1)
      (fun n x ↦ sub_nonneg.2 (hφa n.zero_le x)) (fun _ _ h x ↦ sub_le_sub_left (hφa h x) _)
      hm hdb (fun x ↦ (hφt x).const_sub _) fun n ↦ (hφ' n).2.2
    simpa using (Submodule.sub_mem _ h0 ⟨hm, hdb, hdiff⟩).2.2
