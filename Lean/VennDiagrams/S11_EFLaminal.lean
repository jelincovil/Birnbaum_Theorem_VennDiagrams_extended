import VennDiagrams.S10_EFAncillary

/-!
# Evans--Frangakis (2023), Proposition 2 (ii): the laminal ancillary

The repository's `ReducedStable.laminalCell` is the laminal ancillary of a
finite model: the intersection of all conforming (central) ancillary events
through an observation.  This module proves that it is the *maximal minimal
ancillary* in the sense of Evans and Frangakis (2023, Proposition 2 (ii)):

* `laminalCell_minimalAncillary` : the laminal statistic is a minimal ancillary
  (Basu: jointly ancillary with every ancillary statistic);
* `minimalAncillary_factor_laminalCell` : every minimal ancillary factors
  through the laminal statistic;
* `exists_maximal_minimalAncillary` : existence of a maximal minimal ancillary.

The class of minimal ancillaries is not empty (`laminalCell` is one), so
Proposition 2 (ii) has content: `minimalAncillary_nonempty`.
-/

set_option linter.unusedSectionVars false

open Finset Classical
open scoped BigOperators

namespace VennDiagrams
namespace EF

universe u v w

variable {Theta : Type u} {X : Type v}
variable [Fintype Theta] [Nonempty Theta] [Fintype X] [Nonempty X]

/-! ## The two-point statistic detecting an event -/

@[simp] theorem univ_ne_empty_finset : (univ : Finset X) ≠ ∅ :=
  Finset.univ_nonempty.ne_empty

@[simp] theorem empty_ne_univ_finset : (∅ : Finset X) ≠ univ :=
  univ_ne_empty_finset.symm

/-- The statistic that reports whether the observation lies in `t`. -/
noncomputable def eventIndicator (t : Finset X) : X → Finset X := by
  classical
  exact fun x ↦ if x ∈ t then univ else ∅

theorem eventIndicator_of_mem {t : Finset X} {x : X} (h : x ∈ t) :
    eventIndicator t x = univ := by
  classical
  simp [eventIndicator, h]

theorem eventIndicator_of_not_mem {t : Finset X} {x : X} (h : x ∉ t) :
    eventIndicator t x = ∅ := by
  classical
  simp [eventIndicator, h]

/-- The fibre of the indicator at `univ` is the event itself. -/
theorem fib_eventIndicator_univ (t : Finset X) :
    fib (eventIndicator t) univ = t := by
  classical
  ext x
  rw [mem_fib]
  by_cases h : x ∈ t
  · rw [eventIndicator_of_mem h]
    simp [h]
  · rw [eventIndicator_of_not_mem h]
    simp [h]

/-- The fibre of the indicator at `∅` is the complement of the event. -/
theorem fib_eventIndicator_empty (t : Finset X) :
    fib (eventIndicator t) ∅ = tᶜ := by
  classical
  ext x
  rw [mem_fib, Finset.mem_compl]
  by_cases h : x ∈ t
  · rw [eventIndicator_of_mem h]
    simp [h]
  · rw [eventIndicator_of_not_mem h]
    simp [h]

/-- Any other fibre of the indicator is empty. -/
theorem fib_eventIndicator_eq_empty (t : Finset X) {a : Finset X}
    (ha : a ≠ univ) (ha' : a ≠ ∅) :
    fib (eventIndicator t) a = ∅ := by
  classical
  rw [← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨x, hx⟩
  rw [mem_fib] at hx
  by_cases h : x ∈ t
  · rw [eventIndicator_of_mem h] at hx
    exact ha hx.symm
  · rw [eventIndicator_of_not_mem h] at hx
    exact ha' hx.symm

/-- The indicator of an ancillary event is an ancillary statistic. -/
theorem ancillary_eventIndicator (E : FiniteModel Theta X) {t : Finset X}
    (ht : ReducedStable.AncillaryEvent E t) :
    Ancillary E (eventIndicator t) := by
  classical
  rw [ancillary_iff_eventMass_fib]
  intro theta psi a
  by_cases ha : a = univ
  · subst ha
    rw [fib_eventIndicator_univ]
    exact ht theta psi
  · by_cases ha' : a = ∅
    · subst ha'
      rw [fib_eventIndicator_empty]
      exact ReducedStable.ancillaryEvent_compl E t ht theta psi
    · rw [fib_eventIndicator_eq_empty t ha ha']
      simp [ReducedStable.eventMass]

/-! ## Fibres of the laminal statistic -/

/-- A fibre of the laminal statistic is a laminal cell or is empty. -/
theorem fib_laminalCell (E : FiniteModel Theta X) (b : Finset X) :
    (∃ x : X, fib (ReducedStable.laminalCell E) b = ReducedStable.laminalCell E x) ∨
      fib (ReducedStable.laminalCell E) b = ∅ := by
  classical
  by_cases h : ∃ x : X, ReducedStable.laminalCell E x = b
  · obtain ⟨x, hx⟩ := h
    left
    refine ⟨x, ?_⟩
    ext y
    rw [mem_fib, ← hx]
    exact eq_comm.trans (ReducedStable.laminalCell_eq_iff E x y)
  · right
    rw [← Finset.not_nonempty_iff_eq_empty]
    rintro ⟨y, hy⟩
    rw [mem_fib] at hy
    exact h ⟨y, hy⟩

/-! ## Proposition 2 (ii) -/

/-- The laminal statistic is a minimal ancillary: jointly with any ancillary
statistic it is again ancillary, because its cells are conforming events. -/
theorem laminalCell_minimalAncillary (E : FiniteModel Theta X) :
    MinimalAncillary E (ReducedStable.laminalCell E) := by
  classical
  refine ⟨ReducedStable.laminalStatistic_ancillary E, ?_⟩
  intro Z _ A hA
  rw [ancillary_pair_iff]
  intro theta psi b a
  rcases fib_laminalCell E b with ⟨x, hx⟩ | hb
  · rw [hx]
    exact (ReducedStable.laminalCell_central E x).2 (fib A a)
      (fun theta psi ↦ (ancillary_iff_eventMass_fib E A).mp hA theta psi a) theta psi
  · rw [hb]
    simp [ReducedStable.eventMass]

/-- Every fibre of a minimal ancillary is a conforming (central) event. -/
theorem minimalAncillary_fibers_central (E : FiniteModel Theta X)
    {Y : Type v} {U : X → Y} (hU : MinimalAncillary E U) (b : Y) :
    ReducedStable.CentralEvent E (fib U b) := by
  classical
  refine ⟨fun theta psi ↦ (ancillary_iff_eventMass_fib E U).mp hU.1 theta psi b, ?_⟩
  intro t ht
  have hAt : Ancillary E (eventIndicator t) := ancillary_eventIndicator E ht
  have hpair := (ancillary_pair_iff E U (eventIndicator t)).mp
    (hU.2 (Finset X) (eventIndicator t) hAt)
  intro theta psi
  have h := hpair theta psi b univ
  rwa [fib_eventIndicator_univ] at h

/-- **Evans--Frangakis 2023, Proposition 2 (ii), maximality.**  Every minimal
ancillary is a function of the laminal statistic. -/
theorem minimalAncillary_factor_laminalCell (E : FiniteModel Theta X)
    {Y : Type v} {U : X → Y} (hU : MinimalAncillary E U) {x y : X}
    (hxy : ReducedStable.laminalCell E x = ReducedStable.laminalCell E y) :
    U x = U y :=
  ReducedStable.statistic_eq_of_laminalCell_eq E U
    (fun b ↦ minimalAncillary_fibers_central E hU b) hxy

/-- **Evans--Frangakis 2023, Proposition 2 (ii).**  There exists a maximal
minimal ancillary, namely the laminal ancillary. -/
theorem exists_maximal_minimalAncillary (E : FiniteModel Theta X) :
    ∃ L : X → Finset X,
      MinimalAncillary E L ∧
        ∀ {Y : Type v} (U : X → Y), MinimalAncillary E U →
          ∀ x y, L x = L y → U x = U y := by
  refine ⟨ReducedStable.laminalCell E, laminalCell_minimalAncillary E, ?_⟩
  intro Y U hU x y hxy
  exact minimalAncillary_factor_laminalCell E hU hxy

/-- Basu's original form of Proposition 2 (i): a minimal ancillary is a function
of every *maximal* ancillary, i.e. of every ancillary through which all
ancillary statistics factor.  This reconciles `MinimalAncillary` with the
definition used in the proof of Evans--Frangakis' Proposition 2. -/
theorem minimalAncillary_factor_of_maximal (E : FiniteModel Theta X)
    {Z : Type v} {V : X → Z} (hV : Ancillary E V)
    (hmax : ∀ {Y : Type v} (U : X → Y), Ancillary E U →
      ∀ x y, V x = V y → U x = U y)
    {Y : Type v} {U : X → Y} (hU : MinimalAncillary E U) :
    ∀ x y, V x = V y → U x = U y := by
  intro x y hxy
  exact minimalAncillary_factor_laminalCell E hU
    (hmax (ReducedStable.laminalCell E)
      (ReducedStable.laminalStatistic_ancillary E) x y hxy)

/-- The class of minimal ancillaries is nonempty, so Proposition 2 (ii) is not
vacuous. -/
theorem minimalAncillary_nonempty (E : FiniteModel Theta X) :
    Nonempty {U : X → Finset X // MinimalAncillary E U} :=
  ⟨⟨ReducedStable.laminalCell E, laminalCell_minimalAncillary E⟩⟩

/-- The laminal cells are exactly the common fibres of the minimal ancillaries:
two observations lie in the same laminal cell if and only if every minimal
ancillary takes the same value on them. -/
theorem laminalCell_eq_iff_forall_minimalAncillary (E : FiniteModel Theta X) (x y : X) :
    ReducedStable.laminalCell E x = ReducedStable.laminalCell E y ↔
      ∀ {Y : Type v} (U : X → Y), MinimalAncillary E U → U x = U y := by
  constructor
  · intro hxy Y U hU
    exact minimalAncillary_factor_laminalCell E hU hxy
  · intro h
    exact h (ReducedStable.laminalCell E) (laminalCell_minimalAncillary E)

end EF
end VennDiagrams
