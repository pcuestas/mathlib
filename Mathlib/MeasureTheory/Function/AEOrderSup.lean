/-
Copyright (c) 2026 Pablo Cuesta Sierra. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Cuesta Sierra
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

import Mathlib.Topology.Order.CountableSeparating
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Countable exhaustion in the almost-everywhere order

We prove countable exhaustion and anchored directed monotone convergence in the almost-everywhere
order on any s-finite measure space `(α, μ)`.

These theorems require only `[OpensMeasurableSpace β]` and `NullMeasurable` inputs. When `β`
carries a `[BorelSpace β]` (importing `Mathlib.MeasureTheory.Constructions.BorelSpace.Order`),
`NullMeasurable.aemeasurable` upgrades the inputs to `AEMeasurable`, and then `AEMeasurable.iSup`
or `AEMeasurable.biSup` shows the countable supremum is `AEMeasurable`.

## Main results

* `exists_countable_ae_upperBounds_of_separating`: countable selection from separating upper sets.
* `exists_countable_ae_upperBounds`, `exists_seq_monotone_ae_upperBounds`: countable and anchored
  monotone selection for a second-countable linear order (+ duals).
* `exists_seq_ciSup_ae_le_iff`, `exists_countable_biSup_ae_le_iff`: countable exhaustion (+ duals).
* `exists_seq_monotone_ciSup_ae_le_iff`, `exists_seq_monotone_iSup_ae_le_iff`: anchored monotone
  exhausting sequences with `μ`-a.e. order-topology convergence (+ antitone duals).

## References

* [J. Neveu, *Discrete-parameter martingales*][neveu1975], Proposition VI-1-1
* [Fremlin, *Measure Theory* (volume 2)][fremlin_vol2], 241G
-/

public section

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {α β ι : Type*} {κ : Sort*} [MeasurableSpace α] {μ : Measure α} {f : ι → α → β}

-- Indexed, null-measurable wrapper around `Measure.exists_ae_subset_biUnion_countable`.
private theorem exists_countable_ae_subset_biUnion [SFinite μ] {s : ι → Set α}
    (hs : ∀ i, NullMeasurableSet (s i) μ) :
    ∃ J : Set ι, J.Countable ∧ ∀ i, s i ≤ᵐ[μ] ⋃ j ∈ J, s j := by
  obtain ⟨D, hsub, hcnt, hD⟩ := Measure.exists_ae_subset_biUnion_countable μ
    (C := range fun i ↦ toMeasurable μ (s i))
    (forall_mem_range.2 fun _ ↦ measurableSet_toMeasurable ..)
  obtain ⟨J, rfl, hinj⟩ := exists_image_eq_injOn_of_subset_range hsub
  have hJ : J.Countable := countable_of_injective_of_countable_image hinj hcnt
  refine ⟨J, hJ, fun i ↦ (subset_toMeasurable μ (s i)).eventuallySubset.trans ?_⟩
  have hDi : toMeasurable μ (s i) ≤ᵐ[μ] ⋃ j ∈ J, toMeasurable μ (s j) := by
    simpa only [sUnion_image] using hD _ (mem_range_self i)
  exact hDi.trans (EventuallyEqSet.countable_bUnion hJ fun j _ ↦ (hs j).toMeasurable_ae_eq).subset

private theorem exists_seq_directed_of_seq {γ : Type*} {r : γ → γ → Prop} {g : ι → γ}
    (hd : Directed r g) (i₀ : ι) (u : ℕ → ι) :
    ∃ v : ℕ → ι, v 0 = i₀ ∧ (∀ n, r (g (v n)) (g (v (n + 1)))) ∧
      ∀ n, r (g (u n)) (g (v (n + 1))) := by
  choose k hleft hright using hd
  exact ⟨Nat.rec i₀ fun n j ↦ k j (u n), rfl, fun _ ↦ hleft _ _, fun _ ↦ hright _ _⟩

@[to_dual ae_le_ciInf_iff_of_lowerBounds]
private theorem ciSup_ae_le_iff_of_upperBounds [ConditionallyCompleteLattice β] {u : ℕ → ι}
    (hexh : ∀ g : α → β, (∀ n, f (u n) ≤ᵐ[μ] g) → ∀ i, f i ≤ᵐ[μ] g)
    (hb : ∃ b : α → β, ∀ i, f i ≤ᵐ[μ] b) (g : α → β) :
    (fun x ↦ ⨆ n, f (u n) x) ≤ᵐ[μ] g ↔ ∀ i, f i ≤ᵐ[μ] g := by
  refine ⟨fun hg ↦ hexh g fun n ↦ EventuallyLE.trans ?_ hg, fun hg ↦ ?_⟩
  · obtain ⟨b, hb⟩ := hb
    filter_upwards [ae_all_iff.2 fun m ↦ hb (u m)] with x hx
    exact le_ciSup ⟨b x, forall_mem_range.2 hx⟩ n
  · filter_upwards [ae_all_iff.2 fun n ↦ hg (u n)] with x hx
    exact ciSup_le hx

@[to_dual le_ciInf_of_orderTop]
private theorem ciSup_le_of_orderBot [ConditionallyCompleteLattice β] [OrderBot β]
    {g : κ → β} {a : β} (h : ∀ i, g i ≤ a) : ⨆ i, g i ≤ a := by
  rcases isEmpty_or_nonempty κ with _ | _
  · rw [iSup_of_empty]; exact bot_le
  · exact ciSup_le h

/-- A countable order-separating family of upper sets whose preimages under `f i` are
`μ`-null-measurable yields a countable subfamily with the same `μ`-a.e. upper bounds. -/
@[to_dual
/-- A countable order-separating family of lower sets whose preimages under `f i` are
`μ`-null-measurable yields a countable subfamily with the same `μ`-a.e. lower bounds. -/]
theorem exists_countable_ae_upperBounds_of_separating [Countable κ] [LE β] [SFinite μ]
    {U : κ → Set β} (hU : ∀ k, IsUpperSet (U k))
    (hsep : ∀ x y : β, (∀ k, x ∈ U k → y ∈ U k) → x ≤ y)
    (hf : ∀ k i, NullMeasurableSet (f i ⁻¹' U k) μ) :
    ∃ J : Set ι, J.Countable ∧ ∀ g : α → β, (∀ j ∈ J, f j ≤ᵐ[μ] g) → ∀ i, f i ≤ᵐ[μ] g := by
  choose K hK hcover using fun k ↦ exists_countable_ae_subset_biUnion (μ := μ) (hf k)
  refine ⟨⋃ k, K k, countable_iUnion hK, fun g hg i ↦ ?_⟩
  filter_upwards [(ae_ball_iff (countable_iUnion hK)).2 hg,
    ae_all_iff.2 fun k ↦ hcover k i] with x hx hxi
  refine hsep _ _ fun k hk ↦ ?_
  obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.1 (hxi k hk)
  exact hU k (hx j (mem_iUnion_of_mem k hj)) hjx

section LinearOrder

variable [LinearOrder β] [TopologicalSpace β] [OrderTopology β]
  [SecondCountableTopology β] [MeasurableSpace β] [OpensMeasurableSpace β] [SFinite μ]

/-- Any family of `μ`-null-measurable functions into a second-countable linear order with the order
topology admits a countable subfamily with the same `μ`-a.e. upper bounds. -/
@[to_dual
/-- Any family of `μ`-null-measurable functions into a second-countable linear order with the order
topology admits a countable subfamily with the same `μ`-a.e. lower bounds. -/]
theorem exists_countable_ae_upperBounds (hf : ∀ i, NullMeasurable (f i) μ) :
    ∃ J : Set ι, J.Countable ∧ ∀ g : α → β, (∀ j ∈ J, f j ≤ᵐ[μ] g) → ∀ i, f i ≤ᵐ[μ] g := by
  obtain ⟨S, hSc, hS, hsep⟩ :=
    (HasCountableSeparatingOn.range_Ici (X := β) (s := univ)).exists_countable_separating
  have := (hSc.preimage Ici_injective).to_subtype
  refine exists_countable_ae_upperBounds_of_separating (U := fun t : Ici ⁻¹' S ↦ Ici t.val)
    (fun _ ↦ IsUpperSet.Ici _) (fun x y h ↦ ?_) (fun _ i ↦ hf i isClosed_Ici.measurableSet)
  by_contra! hyx
  refine hyx.ne' <| hsep _ trivial _ trivial fun U hU ↦ ?_
  obtain ⟨b, rfl⟩ := hS U hU
  exact ⟨h ⟨b, hU⟩, fun hb ↦ hb.trans hyx.le⟩

@[to_dual]
private theorem exists_seq_ae_upperBounds [Nonempty ι] (hf : ∀ i, NullMeasurable (f i) μ) :
    ∃ u : ℕ → ι, ∀ g : α → β, (∀ n, f (u n) ≤ᵐ[μ] g) → ∀ i, f i ≤ᵐ[μ] g := by
  obtain ⟨J, hJ, hcov⟩ := exists_countable_ae_upperBounds hf
  obtain ⟨u, hu⟩ := countable_iff_exists_subset_range.mp hJ
  exact ⟨u, fun g hg ↦ hcov g fun j hj ↦ let ⟨n, hn⟩ := hu hj; hn ▸ hg n⟩

/-- Any `μ`-a.e. upward-directed family of null-measurable functions into a second-countable linear
order with the order topology has an anchored `μ`-a.e. monotone sequence with the same `μ`-a.e.
upper bounds. -/
theorem exists_seq_monotone_ae_upperBounds (hf : ∀ i, NullMeasurable (f i) μ)
    (hd : Directed (· ≤ᵐ[μ] ·) f) (i₀ : ι) :
    ∃ u : ℕ → ι, u 0 = i₀ ∧ (∀ᵐ x ∂μ, Monotone fun n ↦ f (u n) x) ∧
      ∀ g : α → β, (∀ n, f (u n) ≤ᵐ[μ] g) → ∀ i, f i ≤ᵐ[μ] g := by
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨u, hu⟩ := exists_seq_ae_upperBounds hf
  obtain ⟨v, hv0, hv, huv⟩ := exists_seq_directed_of_seq hd i₀ u
  exact ⟨v, hv0, (ae_all_iff.2 hv).mono fun _ ↦ monotone_nat_of_le_succ,
    fun g hg ↦ hu g fun n ↦ (huv n).trans (hg (n + 1))⟩

/-- Any `μ`-a.e. downward-directed family of null-measurable functions into a second-countable
linear order with the order topology has an anchored `μ`-a.e. antitone sequence with the same
`μ`-a.e. lower bounds. -/
theorem exists_seq_antitone_ae_lowerBounds (hf : ∀ i, NullMeasurable (f i) μ)
    (hd : Directed (fun g h ↦ h ≤ᵐ[μ] g) f) (i₀ : ι) :
    ∃ u : ℕ → ι, u 0 = i₀ ∧ (∀ᵐ x ∂μ, Antitone fun n ↦ f (u n) x) ∧
      ∀ g : α → β, (∀ n, g ≤ᵐ[μ] f (u n)) → ∀ i, g ≤ᵐ[μ] f i :=
  exists_seq_monotone_ae_upperBounds (β := βᵒᵈ) hf hd i₀

end LinearOrder

section ConditionallyCompleteLinearOrder

variable [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [OrderTopology β]
  [SecondCountableTopology β] [MeasurableSpace β] [OpensMeasurableSpace β] [SFinite μ]

/-- Countable exhaustion in the `μ`-a.e. order for a nonempty `μ`-a.e. bounded-above family of
null-measurable functions into a second-countable conditionally complete linear order. -/
@[to_dual exists_seq_ae_le_ciInf_iff
/-- Countable exhaustion in the `μ`-a.e. order for a nonempty `μ`-a.e. bounded-below family of
null-measurable functions into a second-countable conditionally complete linear order. -/]
theorem exists_seq_ciSup_ae_le_iff [Nonempty ι] (hf : ∀ i, NullMeasurable (f i) μ)
    (hb : ∃ b : α → β, ∀ i, f i ≤ᵐ[μ] b) :
    ∃ u : ℕ → ι, ∀ g : α → β, (fun x ↦ ⨆ n, f (u n) x) ≤ᵐ[μ] g ↔ ∀ i, f i ≤ᵐ[μ] g :=
  let ⟨u, hu⟩ := exists_seq_ae_upperBounds hf
  ⟨u, ciSup_ae_le_iff_of_upperBounds hu hb⟩

/-- In a conditionally complete linear order, a `μ`-a.e. upward-directed, bounded-above family
has an anchored `μ`-a.e. monotone sequence converging `μ`-a.e. to a `μ`-a.e. least upper bound. -/
theorem exists_seq_monotone_ciSup_ae_le_iff (hf : ∀ i, NullMeasurable (f i) μ)
    (hd : Directed (· ≤ᵐ[μ] ·) f) (hb : ∃ b : α → β, ∀ i, f i ≤ᵐ[μ] b) (i₀ : ι) :
    ∃ u : ℕ → ι, u 0 = i₀ ∧ (∀ᵐ x ∂μ, Monotone fun n ↦ f (u n) x) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ f (u n) x) atTop (𝓝 (⨆ n, f (u n) x))) ∧
      ∀ g : α → β, (fun x ↦ ⨆ n, f (u n) x) ≤ᵐ[μ] g ↔ ∀ i, f i ≤ᵐ[μ] g := by
  obtain ⟨v, hv0, hmono, hv⟩ := exists_seq_monotone_ae_upperBounds hf hd i₀
  refine ⟨v, hv0, hmono, ?_, ciSup_ae_le_iff_of_upperBounds hv hb⟩
  obtain ⟨b, hb⟩ := hb
  filter_upwards [hmono, ae_all_iff.2 fun n ↦ hb (v n)] with x hx hbound
  exact tendsto_atTop_ciSup hx ⟨b x, forall_mem_range.2 hbound⟩

/-- In a conditionally complete linear order, a `μ`-a.e. downward-directed, bounded-below family
has an anchored `μ`-a.e. antitone sequence converging `μ`-a.e. to a `μ`-a.e. greatest lower
bound. -/
theorem exists_seq_antitone_ae_le_ciInf_iff (hf : ∀ i, NullMeasurable (f i) μ)
    (hd : Directed (fun g h ↦ h ≤ᵐ[μ] g) f) (hb : ∃ b : α → β, ∀ i, b ≤ᵐ[μ] f i) (i₀ : ι) :
    ∃ u : ℕ → ι, u 0 = i₀ ∧ (∀ᵐ x ∂μ, Antitone fun n ↦ f (u n) x) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ f (u n) x) atTop (𝓝 (⨅ n, f (u n) x))) ∧
      ∀ g : α → β, g ≤ᵐ[μ] (fun x ↦ ⨅ n, f (u n) x) ↔ ∀ i, g ≤ᵐ[μ] f i :=
  exists_seq_monotone_ciSup_ae_le_iff (β := βᵒᵈ) hf hd hb i₀

/-- In a conditionally complete linear order with top, a `μ`-a.e. upward-directed family has an
anchored `μ`-a.e. monotone sequence converging `μ`-a.e. to a `μ`-a.e. least upper bound. -/
theorem exists_seq_monotone_iSup_ae_le_iff [OrderTop β] (hf : ∀ i, NullMeasurable (f i) μ)
    (hd : Directed (· ≤ᵐ[μ] ·) f) (i₀ : ι) :
    ∃ u : ℕ → ι, u 0 = i₀ ∧ (∀ᵐ x ∂μ, Monotone fun n ↦ f (u n) x) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ f (u n) x) atTop (𝓝 (⨆ n, f (u n) x))) ∧
      ∀ g : α → β, (fun x ↦ ⨆ n, f (u n) x) ≤ᵐ[μ] g ↔ ∀ i, f i ≤ᵐ[μ] g :=
  exists_seq_monotone_ciSup_ae_le_iff hf hd ⟨fun _ ↦ ⊤, fun _ ↦ .of_forall fun _ ↦ le_top⟩ i₀

/-- In a conditionally complete linear order with bottom, a `μ`-a.e. downward-directed family has
an anchored `μ`-a.e. antitone sequence converging `μ`-a.e. to a `μ`-a.e. greatest lower bound. -/
theorem exists_seq_antitone_ae_le_iInf_iff [OrderBot β] (hf : ∀ i, NullMeasurable (f i) μ)
    (hd : Directed (fun g h ↦ h ≤ᵐ[μ] g) f) (i₀ : ι) :
    ∃ u : ℕ → ι, u 0 = i₀ ∧ (∀ᵐ x ∂μ, Antitone fun n ↦ f (u n) x) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ f (u n) x) atTop (𝓝 (⨅ n, f (u n) x))) ∧
      ∀ g : α → β, g ≤ᵐ[μ] (fun x ↦ ⨅ n, f (u n) x) ↔ ∀ i, g ≤ᵐ[μ] f i :=
  exists_seq_monotone_iSup_ae_le_iff (β := βᵒᵈ) hf hd i₀

/-- Countable supremum exhaustion in the `μ`-a.e. order for an arbitrary (possibly empty) family
of null-measurable functions into a bounded second-countable conditionally complete linear
order. -/
@[to_dual exists_countable_ae_le_biInf_iff
/-- Countable infimum exhaustion in the `μ`-a.e. order for an arbitrary (possibly empty) family
of null-measurable functions into a bounded second-countable conditionally complete linear
order. -/]
theorem exists_countable_biSup_ae_le_iff [BoundedOrder β] (hf : ∀ i, NullMeasurable (f i) μ) :
    ∃ J : Set ι, J.Countable ∧
      ∀ g : α → β, (fun x ↦ ⨆ j ∈ J, f j x) ≤ᵐ[μ] g ↔ ∀ i, f i ≤ᵐ[μ] g := by
  obtain ⟨J, hJ, hcov⟩ := exists_countable_ae_upperBounds hf
  refine ⟨J, hJ, fun g ↦ ⟨fun hg ↦ hcov g fun j hj ↦ ?_, fun hg ↦ ?_⟩⟩
  · exact EventuallyLE.trans
      (.of_forall fun x ↦ le_ciSup₂ (f := fun j _ ↦ f j x) (OrderTop.bddAbove _) j hj) hg
  · filter_upwards [(ae_ball_iff hJ).2 fun j _ ↦ hg j] with x hx
    exact ciSup_le_of_orderBot fun j ↦ ciSup_le_of_orderBot (hx j)

end ConditionallyCompleteLinearOrder

end MeasureTheory
