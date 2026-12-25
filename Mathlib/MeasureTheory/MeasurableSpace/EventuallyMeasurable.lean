/-
Copyright (c) 2024 Felix Weilacher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Felix Weilacher
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Filter.CountableInter

/-!
# Measurability modulo a filter

In this file we consider the general notion of measurability modulo a σ-filter.
Two important instances of this construction are null-measurability with respect to a measure,
where the filter is the collection of co-null sets, and
Baire-measurability with respect to a topology,
where the filter is the collection of comeager (residual) sets.
(not to be confused with measurability with respect to the sigma algebra
of Baire sets, which is sometimes also called this.)
TODO: Implement the latter.

## Main definitions

* `eventuallyMeasurableSpace`: A `MeasurableSpace` on a type `α` consisting of sets which are
  `Filter.EventuallyEq` to a measurable set with respect to a given `CountableInterFilter` on `α`
  and `MeasurableSpace` on `α`.
* `EventuallyMeasurableSet`: A `Prop` for sets which are measurable with respect to some
  `eventuallyMeasurableSpace`.
* `EventuallyMeasurable`: A `Prop` for functions which are measurable with respect to some
  `eventuallyMeasurableSpace` on the domain.
-/

@[expose] public section

open Filter Set MeasurableSpace

variable {α : Type*} (m : MeasurableSpace α) {s t : Set α}

/-- The `MeasurableSpace` of sets which are measurable with respect to a given σ-algebra `m`
on `α`, modulo a given σ-filter `l` on `α`. -/
@[instance_reducible]
def eventuallyMeasurableSpace (l : Filter α) [CountableInterFilter l] : MeasurableSpace α where
  MeasurableSet' s := ∃ t, MeasurableSet t ∧ s =ᶠ[l] t
  measurableSet_empty := ⟨∅, MeasurableSet.empty, .rfl⟩
  measurableSet_compl := fun _ ⟨t, ht, hts⟩ => ⟨tᶜ, ht.compl, hts.compl⟩
  measurableSet_iUnion s hs := by
    choose t ht hts using hs
    exact ⟨⋃ i, t i, MeasurableSet.iUnion ht, .countable_iUnion hts⟩

/-- We say a set `s` is an `EventuallyMeasurableSet` with respect to a given
σ-algebra `m` and σ-filter `l` if it differs from a set in `m` by a set in
the dual ideal of `l`. -/
def EventuallyMeasurableSet (l : Filter α) [CountableInterFilter l] (s : Set α) : Prop :=
  @MeasurableSet _ (eventuallyMeasurableSpace m l) s

variable {l : Filter α} [CountableInterFilter l]
variable {m}

theorem MeasurableSet.eventuallyMeasurableSet (hs : MeasurableSet s) :
    EventuallyMeasurableSet m l s :=
  ⟨s, hs, .rfl⟩

theorem le_eventuallyMeasurableSpace : m ≤ eventuallyMeasurableSpace m l :=
  fun _ hs => hs.eventuallyMeasurableSet

theorem eventuallyMeasurableSet_of_mem_filter (hs : s ∈ l) : EventuallyMeasurableSet m l s :=
  ⟨univ, MeasurableSet.univ, eventuallyEqSet_univ.mpr hs⟩

/-- A set which is `EventuallyEq` to an `EventuallyMeasurableSet`
is an `EventuallyMeasurableSet`. -/
theorem EventuallyMeasurableSet.congr
    (ht : EventuallyMeasurableSet m l t) (hst : s =ᶠ[l] t) : EventuallyMeasurableSet m l s := by
  rcases ht with ⟨t', ht', htt'⟩
  exact ⟨t', ht', hst.trans htt'⟩

@[gcongr]
theorem eventuallyMeasurableSpace_mono {m₁ m₂ : MeasurableSpace α} (hm : m₁ ≤ m₂) :
    eventuallyMeasurableSpace m₁ l ≤ eventuallyMeasurableSpace m₂ l :=
  fun _ ⟨t, ht, hst⟩ ↦ ⟨t, hm _ ht, hst⟩

@[simp]
theorem eventuallyMeasurableSpace_idem :
    eventuallyMeasurableSpace (eventuallyMeasurableSpace m l) l = eventuallyMeasurableSpace m l :=
  le_antisymm (fun _ ⟨_, ⟨t, ht, htu⟩, hst⟩ ↦ ⟨t, ht, hst.trans htu⟩) le_eventuallyMeasurableSpace

variable (m l) in
theorem eventuallyMeasurableSpace_eq_sup :
    eventuallyMeasurableSpace m l = m ⊔ MeasurableSpace.generateFrom {s | s ∈ l} := by
  refine le_antisymm (fun s ⟨t, ht, hst⟩ ↦ ?_) (sup_le le_eventuallyMeasurableSpace
    (generateFrom_le fun _ ↦ eventuallyMeasurableSet_of_mem_filter))
  rw [← symmDiff_symmDiff_cancel_left t s]
  refine (le_sup_left (a := m) _ ht).symmDiff (le_sup_right (a := m) _ ?_)
  exact (measurableSet_generateFrom (hst.mono fun _ hx ↦ by simp [mem_symmDiff, hx])).of_compl

/-- `eventuallyMeasurableSpace` commutes with infima admitting a countable coinitial sequence. -/
theorem eventuallyMeasurableSpace_iInf {ι : Sort*} {m : ι → MeasurableSpace α} {u : ℕ → ι}
    (hu : ∀ i, ∃ N, ∀ n ≥ N, m (u n) ≤ m i) :
    eventuallyMeasurableSpace (⨅ i, m i) l = ⨅ i, eventuallyMeasurableSpace (m i) l := by
  refine le_antisymm (le_iInf fun i ↦ eventuallyMeasurableSpace_mono (iInf_le m i)) fun s hs ↦ ?_
  rw [measurableSet_iInf] at hs
  choose t ht hst using fun n ↦ hs (u n)
  refine ⟨⋂ k, ⋃ n, t (k + n), measurableSet_iInf.2 fun i ↦ ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hu i
    have hA : (⋂ k, ⋃ n, t (k + n)) = ⋂ k, ⋃ n, t (k + N + n) := by
      ext x
      simp only [mem_iInter, mem_iUnion]
      exact ⟨fun h k ↦ h (k + N), fun h k ↦ let ⟨n, hn⟩ := h k; ⟨N + n, Nat.add_assoc k N n ▸ hn⟩⟩
    rw [hA]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun n ↦ hN _ (by omega) _ (ht _)
  · have h1 : ∀ k, s =ᶠ[l] ⋃ n, t (k + n) := fun k ↦ by
      simpa only [iUnion_const] using EventuallyEqSet.countable_iUnion fun n ↦ hst (k + n)
    simpa only [iInter_const] using EventuallyEqSet.countable_iInter h1

section instances

instance eventuallyMeasurableSingleton [MeasurableSingletonClass α] :
    @MeasurableSingletonClass α (eventuallyMeasurableSpace m l) :=
  @MeasurableSingletonClass.mk _ (_) <| fun x => (MeasurableSet.singleton x).eventuallyMeasurableSet

end instances

section EventuallyMeasurable

open Function

variable (m l) {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]

/-- We say a function is `EventuallyMeasurable` with respect to a given
σ-algebra `m` and σ-filter `l` if the preimage of any measurable set is equal to some
`m`-measurable set modulo `l`.
Warning: This is not always the same as being equal to some `m`-measurable function modulo `l`.
In general it is weaker. See `Measurable.eventuallyMeasurable_of_eventuallyEq`.
_TODO_: Add lemmas about when these are equivalent. -/
def EventuallyMeasurable (f : α → β) : Prop := @Measurable _ _ (eventuallyMeasurableSpace m l) _ f

variable {m l} {f g : α → β} {h : β → γ}

theorem Measurable.eventuallyMeasurable (hf : Measurable f) : EventuallyMeasurable m l f :=
  hf.le le_eventuallyMeasurableSpace

theorem Measurable.comp_eventuallyMeasurable (hh : Measurable h) (hf : EventuallyMeasurable m l f) :
    EventuallyMeasurable m l (h ∘ f) :=
  hh.comp hf

/-- A function which is `EventuallyEq` to some `EventuallyMeasurable` function
is `EventuallyMeasurable`. -/
theorem EventuallyMeasurable.congr
    (hf : EventuallyMeasurable m l f) (hgf : g =ᶠ[l] f) : EventuallyMeasurable m l g :=
  fun _ hs => EventuallyMeasurableSet.congr (hf hs)
    (hgf.preimage _)

/-- A function which is `EventuallyEq` to some `Measurable` function is `EventuallyMeasurable`. -/
theorem Measurable.eventuallyMeasurable_of_eventuallyEq
    (hf : Measurable f) (hgf : g =ᶠ[l] f) : EventuallyMeasurable m l g :=
  hf.eventuallyMeasurable.congr hgf

end EventuallyMeasurable
