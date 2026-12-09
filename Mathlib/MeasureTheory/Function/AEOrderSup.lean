/-
Copyright (c) 2026 Pablo Cuesta Sierra. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Cuesta Sierra
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Topology.Order.CountableSeparating

/-!
# Countable subfamilies with the same almost-everywhere bounds

Let `μ` be an s-finite measure on `α`, and let `β` be a linear order whose order topology is
second countable and whose open sets are measurable. For any family `f : ι → α → β` of
`μ`-null-measurable functions, `MeasureTheory.exists_countable_ae_upperBounds` gives a countable
subfamily with the same `μ`-a.e. upper bounds as `f`.

If `f` is upward directed in the `μ`-a.e. order, `MeasureTheory.exists_seq_monotone_ae_upperBounds`
selects a `μ`-a.e. monotone sequence from `f` starting at any given index with the same `μ`-a.e.
upper bounds as `f`.

More generally, for any type `β` with a relation `≤`,
`MeasureTheory.exists_countable_ae_upperBounds_of_separating` gives a countable subfamily of `f`
with the same `μ`-a.e. upper bounds whenever a countable family of upper sets separates `≤` on `β`
and their preimages under each `f i` are `μ`-null-measurable.

Each result has a dual statement for lower bounds.

## References

* [J. Neveu, *Discrete-parameter martingales*][neveu1975], Proposition VI-1-1.
* [D. H. Fremlin, *Measure Theory*, vol. 2][fremlin_vol2], 241G, on order completeness of `L⁰`.
-/

public section

open Filter Set

namespace MeasureTheory

variable {α β ι : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {f : ι → α → β}

private theorem exists_countable_ae_subset_biUnion {s : ι → Set α}
    (hs : ∀ i, NullMeasurableSet (s i) μ) :
    ∃ J : Set ι, J.Countable ∧ ∀ i, s i ≤ᵐ[μ] ⋃ j ∈ J, s j := by
  let t i := toMeasurable μ (s i)
  obtain ⟨D, hsub, hcnt, hD⟩ := Measure.exists_ae_subset_biUnion_countable μ
    (C := range t) (forall_mem_range.2 fun _ ↦ measurableSet_toMeasurable ..)
  have : Countable D := hcnt.to_subtype
  choose g hg using fun u : D ↦ hsub u.property
  refine ⟨range g, countable_range g, fun i ↦ ?_⟩
  calc
    s i ≤ᵐ[μ] t i := (subset_toMeasurable μ (s i)).eventuallySubset
    _ ≤ᵐ[μ] ⋃₀ D := hD _ (mem_range_self i)
    _ = ⋃ u : D, t (g u) := by simp [sUnion_eq_iUnion, hg]
    _ ≤ᵐ[μ] ⋃ u : D, s (g u) := .countable_iUnion fun u ↦ (hs (g u)).toMeasurable_ae_eq.subset
    _ = ⋃ j ∈ range g, s j := (biUnion_range ..).symm

/-- A countable order-separating family of upper sets whose preimages under `f i` are
`μ`-null-measurable yields a countable subfamily of `f` with the same `μ`-a.e. upper bounds as `f`.
-/
@[to_dual
/-- A countable order-separating family of lower sets whose preimages under `f i` are
`μ`-null-measurable yields a countable subfamily of `f` with the same `μ`-a.e. lower bounds as `f`.
-/]
theorem exists_countable_ae_upperBounds_of_separating {κ : Sort*} [Countable κ] [LE β]
    {U : κ → Set β} (hU : ∀ k, IsUpperSet (U k))
    (hsep : ∀ x y : β, (∀ k, x ∈ U k → y ∈ U k) → x ≤ y)
    (hf : ∀ k i, NullMeasurableSet (f i ⁻¹' U k) μ) :
    ∃ J : Set ι, J.Countable ∧ ∀ g : α → β, (∀ j ∈ J, f j ≤ᵐ[μ] g) → ∀ i, f i ≤ᵐ[μ] g := by
  choose K hK hcover using fun k ↦ exists_countable_ae_subset_biUnion (hf k)
  have hJ : (⋃ k, K k).Countable := countable_iUnion hK
  refine ⟨⋃ k, K k, hJ, fun g hg i ↦ ?_⟩
  filter_upwards [(ae_ball_iff hJ).2 hg, ae_all_iff.2 fun k ↦ hcover k i] with x hx hxi
  refine hsep _ _ fun k hk ↦ ?_
  obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.1 (hxi k hk)
  exact hU k (hx j (mem_iUnion_of_mem k hj)) hjx

section LinearOrder

variable [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
  [SecondCountableTopology β] [MeasurableSpace β] [OpensMeasurableSpace β]

/-- Every family of `μ`-null-measurable functions has a countable subfamily with the same `μ`-a.e.
upper bounds. -/
@[to_dual
/-- Every family of `μ`-null-measurable functions has a countable subfamily with the same `μ`-a.e.
lower bounds. -/]
theorem exists_countable_ae_upperBounds (hf : ∀ i, NullMeasurable (f i) μ) :
    ∃ J : Set ι, J.Countable ∧ ∀ g : α → β, (∀ j ∈ J, f j ≤ᵐ[μ] g) → ∀ i, f i ≤ᵐ[μ] g := by
  obtain ⟨S, hSc, hS, hsep⟩ :=
    (HasCountableSeparatingOn.range_Ioi (X := β) (s := univ)).exists_countable_separating
  have : Countable (Ioi ⁻¹' S) := (hSc.preimage Ioi_injective).to_subtype
  refine exists_countable_ae_upperBounds_of_separating (U := fun b : Ioi ⁻¹' S ↦ Ioi b.val)
    (fun _ ↦ IsUpperSet.Ioi _) (fun x y h ↦ ?_) (fun _ i ↦ hf i isOpen_Ioi.measurableSet)
  rcases le_total x y with hxy | hyx
  · exact hxy
  · refine le_of_eq <| hsep x (mem_univ x) y (mem_univ y) fun U hU ↦ ?_
    obtain ⟨b, rfl⟩ := hS U hU
    exact ⟨h ⟨b, hU⟩, IsUpperSet.Ioi b hyx⟩

/-- Any `μ`-a.e. upward-directed family `f` of `μ`-null-measurable functions has a `μ`-a.e.
monotone sequence starting at any given index with the same `μ`-a.e. upper bounds as `f`. -/
theorem exists_seq_monotone_ae_upperBounds (hf : ∀ i, NullMeasurable (f i) μ)
    (hd : Directed (· ≤ᵐ[μ] ·) f) (i₀ : ι) :
    ∃ u : ℕ → ι, u 0 = i₀ ∧ (∀ᵐ x ∂μ, Monotone fun n ↦ f (u n) x) ∧
      ∀ g : α → β, (∀ n, f (u n) ≤ᵐ[μ] g) → ∀ i, f i ≤ᵐ[μ] g := by
  obtain ⟨J, hJ, hcov⟩ := exists_countable_ae_upperBounds hf
  let u : ℕ → ι := enumerateCountable hJ i₀
  choose k hleft hright using hd
  let v : ℕ → ι := Nat.rec i₀ fun n j ↦ k j (u n)
  refine ⟨v, rfl, ?_, fun g hg ↦ hcov g fun j hj ↦ ?_⟩
  · filter_upwards [ae_all_iff.2 fun n ↦ hleft (v n) (u n)] with _ hx using
      monotone_nat_of_le_succ hx
  · obtain ⟨n, rfl⟩ := subset_range_enumerate hJ i₀ hj
    exact (hright (v n) (u n)).trans (hg (n + 1))

/-- Any `μ`-a.e. downward-directed family `f` of `μ`-null-measurable functions has a `μ`-a.e.
antitone sequence starting at any given index with the same `μ`-a.e. lower bounds as `f`. -/
theorem exists_seq_antitone_ae_lowerBounds (hf : ∀ i, NullMeasurable (f i) μ)
    (hd : Directed (fun g h ↦ h ≤ᵐ[μ] g) f) (i₀ : ι) :
    ∃ u : ℕ → ι, u 0 = i₀ ∧ (∀ᵐ x ∂μ, Antitone fun n ↦ f (u n) x) ∧
      ∀ g : α → β, (∀ n, g ≤ᵐ[μ] f (u n)) → ∀ i, g ≤ᵐ[μ] f i :=
  exists_seq_monotone_ae_upperBounds (β := βᵒᵈ) hf hd i₀

end LinearOrder

end MeasureTheory
