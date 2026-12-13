import VennDiagrams.S11_EFLaminal
import VennDiagrams.S12_EFWitness

set_option pp.fullNames true


/-!
# Ancillary integration: minimal ancillaries, the laminal partition, and the
sample-size threshold of the `S12` witness

Candidate module for the numbered architecture (S21 or later).  It consolidates
the two auxiliary files of the previous campaign
(`.ultramath/smxgwtz5z/m7/AncillaryLattice.lean` and
`.ultramath/smxgwtz5z/m7/AncillarySharpness.lean`), with every statement checked
against its source, and closes the injectivity gap that those files left open.

## Inherited from the corpus

`S10_EFAncillary` defines `Ancillary`, `MinimalAncillary`, `StableAncillary`,
`StrongAncillary`, and proves `stableAncillary_iff_minimalAncillary` (EF 2023,
Prop. 2(i)).  `S11_EFLaminal` proves the directions that the corpus already had:

* `minimalAncillary_fibers_central` : minimal ⇒ every fibre is a central event;
* `minimalAncillary_factor_laminalCell` : minimal ⇒ factors through the laminal;
* `laminalCell_minimalAncillary` : the laminal statistic is minimal.

`S05_SufficiencyConditionality` already contains, for central events, `univ`,
complement, binary intersection and finite intersection
(`centralEvent_univ`, `centralEvent_compl`, `centralEvent_inter`,
`centralEvent_finiteIntersection`).  The empty set, binary unions and finite
unions were missing.

Terminology: `CentralEvent E s` (ancillary, and `s ∩ t` ancillary for every
ancillary `t`) is Basu's `Γ₀`, the set of events conforming to every ancillary
event; EF (2023, §2) recall that `Γ₀` is a σ-field.  Section 2 below proves the
finite Boolean-algebra part of that statement (empty set and finite unions,
together with the inherited complement and intersection).

`MinimalAncillary` is the fibre (conjunction) form of Basu's minimal ancillary:
ancillary, and jointly ancillary with every ancillary statistic.  `S11`'s
`minimalAncillary_factor_of_maximal` recovers the functional form "a function of
every maximal ancillary" that the paper uses as the definition.

## Added here

* the converses: `minimalAncillary_of_fibers_central`,
  `minimalAncillary_iff_fibers_central`, `minimalAncillary_iff_factors_laminalCell`;
* `centralEvent_empty`, `centralEvent_union`, `centralEvent_biUnion`;
* the lattice consequences: closure under coarsening (`minimalAncillary_comp`),
  under pairing (= meet, `minimalAncillary_pair`) and under joins
  (`minimalAncillary_join`), with the constant statistic as bottom and the
  laminal statistic as top.  The join half was *not* formalised before;
* the partition reading: `MinimalAncillary E U ↔ laminalSetoid E ≤ fibreSetoid U`;
  every coarsening of the laminal setoid is realised by a minimal ancillary
  (`minimalAncillary_quotient_mk`), and the realisation has exactly the
  prescribed fibre relation (`fibreSetoid_quotient_mk`).  This is the precise
  content of "`Min(E)` modulo equality of fibres is the lattice of partitions of
  the laminal cells".  The previous files only had the surjectivity half
  (`minimalAncillary_quotient_cells`, kept below); §6b closes the injectivity
  half with the exact bijection
  `coarseningEquivCellSetoid : {s : Setoid X // laminalSetoid E ≤ s} ≃
  Setoid (LaminalCells E)`;
* the sharpness results for two `Bool`-valued ancillaries: an empty atom removes
  the obstruction, hence `|X| ≤ 3` makes the pair ancillary, while the `S12`
  witness with `|X| = 4` shows that 4 is attained
  (`minimal_sample_size_for_bool_pair`);
* a non-vacuity check at the degenerate parameter space (`[Subsingleton Theta]`):
  every event is central, the laminal partition is discrete
  (`mem_laminalCell_of_subsingleton`) and *every* statistic is minimal
  (`minimalAncillary_of_subsingleton`) — the opposite extreme to the `S12`
  witness;
* a bridge to the event-level `|X| ≤ 3` result of the companion audit direction
  (§7b): if every ancillary event is central, then every ancillary statistic is
  minimal, so m8's `centralEvent_iff_ancillaryEvent_of_card_le_three` gives
  `Ancillary = Minimal` for `|X| ≤ 3`.

## What is *not* new here

The witness model of size four is **not** new: `witnessModel`, `marginA`,
`marginB`, `witness_marginA_ancillary`, `witness_marginB_ancillary` and
`witness_joint_not_ancillary` are quoted from `S12_EFWitness`.  Only the lower
bound `|X| ≤ 3 ⇒ the pair is ancillary` and the resulting exactness statement
are new.  The previous campaign's `AncillaryNotLattice.lean` was withdrawn
because it duplicated `S12`; nothing of it is used or re-derived here.

## Deliberate universe and type restrictions

`MinimalAncillary E U` quantifies over statistics `A : X → Z` with `Z` in the
*same* universe as the codomain `Y` of `U`.  Consequently the step
"minimal ⇒ central fibres" (inherited from `S11`) is available at `Y : Type v`,
and every statement that uses it is stated at `Y : Type v`.  The converse
`minimalAncillary_of_fibers_central` is universe-general (`Y : Type w`).  The
sharpness results are stated for `Bool`-valued statistics only; no
`(r-1)(c-1)`-dimensional generalisation is claimed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

open Finset Classical
open scoped BigOperators

namespace VennDiagrams
namespace EF

universe u v w

variable {Theta : Type u} {X : Type v}
variable [Fintype Theta] [Nonempty Theta] [Fintype X] [Nonempty X]

/-! ## 1. The converse of `minimalAncillary_fibers_central` -/

/-- If every fibre of `U` is a central event, then `U` is a minimal ancillary.
This is the converse of `minimalAncillary_fibers_central`, which was the only
direction available in `S11_EFLaminal`. -/
theorem minimalAncillary_of_fibers_central (E : FiniteModel Theta X) {Y : Type w}
    {U : X → Y} (h : ∀ b, ReducedStable.CentralEvent E (fib U b)) :
    MinimalAncillary E U := by
  classical
  refine ⟨?_, ?_⟩
  · rw [ancillary_iff_eventMass_fib]
    intro theta psi a
    exact (h a).1 theta psi
  · intro Z _ A hA
    rw [ancillary_pair_iff]
    intro theta psi b a
    exact (h b).2 (fib A a)
      (fun theta psi ↦ (ancillary_iff_eventMass_fib E A).mp hA theta psi a) theta psi

/-- Characterisation of minimal ancillaries by central fibres. -/
theorem minimalAncillary_iff_fibers_central (E : FiniteModel Theta X) {Y : Type v}
    (U : X → Y) :
    MinimalAncillary E U ↔ ∀ b, ReducedStable.CentralEvent E (fib U b) :=
  ⟨fun hU b ↦ minimalAncillary_fibers_central E hU b,
    fun h ↦ minimalAncillary_of_fibers_central E h⟩

/-! ## 2. The central events are closed under empty set and finite unions

In the terminology of Evans--Frangakis (2023, §2), the central events are Basu's
`Γ₀`, the events that conform to every ancillary event; the paper recalls that
`Γ₀` is a σ-field.  The finite Boolean-algebra part of that statement is what
follows: empty set and finite unions here, complement and binary/finite
intersections already in `S05`. -/

/-- The empty event is central.  In `S05` it is immediate from `univᶜ = ∅` and
`centralEvent_compl`; it is recorded separately because it is what makes the
unattained fibres of a statistic harmless. -/
theorem centralEvent_empty (E : FiniteModel Theta X) :
    ReducedStable.CentralEvent E ∅ := by
  simpa using ReducedStable.centralEvent_compl E (univ : Finset X)
    (ReducedStable.centralEvent_univ E)

/-- Central events are closed under binary unions (via complements and
`centralEvent_inter`). -/
theorem centralEvent_union (E : FiniteModel Theta X) {s t : Finset X}
    (hs : ReducedStable.CentralEvent E s) (ht : ReducedStable.CentralEvent E t) :
    ReducedStable.CentralEvent E (s ∪ t) := by
  classical
  have heq : s ∪ t = (sᶜ ∩ tᶜ)ᶜ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_inter]
    tauto
  rw [heq]
  exact ReducedStable.centralEvent_compl E _ <| ReducedStable.centralEvent_inter E _ _
    (ReducedStable.centralEvent_compl E s hs) (ReducedStable.centralEvent_compl E t ht)

/-- Central events are closed under finite unions. -/
theorem centralEvent_biUnion (E : FiniteModel Theta X) (F : Finset X)
    (g : X → Finset X) (h : ∀ x ∈ F, ReducedStable.CentralEvent E (g x)) :
    ReducedStable.CentralEvent E (F.biUnion g) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using centralEvent_empty E
  | @insert a F ha ih =>
    rw [Finset.biUnion_insert]
    exact centralEvent_union E (h a (mem_insert_self a F))
      (ih fun x hx ↦ h x (mem_insert_of_mem hx))

/-! ## 3. Characterisation by coarsening the laminal partition -/

/-- The fibre of a statistic that factors through the laminal statistic is the
union of the laminal cells that meet it. -/
theorem fib_eq_biUnion_laminalCell (E : FiniteModel Theta X) {Y : Type w}
    {U : X → Y}
    (h : ∀ x y, ReducedStable.laminalCell E x = ReducedStable.laminalCell E y →
      U x = U y) (b : Y) :
    fib U b = (fib U b).biUnion (fun x ↦ ReducedStable.laminalCell E x) := by
  classical
  ext y
  simp only [mem_fib, Finset.mem_biUnion]
  constructor
  · intro hy
    exact ⟨y, hy, ReducedStable.mem_laminalCell_self E y⟩
  · rintro ⟨x, hx, hyx⟩
    have hlam : ReducedStable.laminalCell E y = ReducedStable.laminalCell E x :=
      (ReducedStable.laminalCell_eq_of_mem E hyx).symm
    rw [h y x hlam]
    exact hx

/-- Every coarsening of the laminal statistic has central fibres. -/
theorem centralEvent_fib_of_factors_laminalCell (E : FiniteModel Theta X)
    {Y : Type w} {U : X → Y}
    (h : ∀ x y, ReducedStable.laminalCell E x = ReducedStable.laminalCell E y →
      U x = U y) (b : Y) :
    ReducedStable.CentralEvent E (fib U b) := by
  rw [fib_eq_biUnion_laminalCell E h b]
  exact centralEvent_biUnion E _ _ fun x _ ↦ ReducedStable.laminalCell_central E x

/-- **Complete characterisation of the minimal ancillaries.**  `U` is a minimal
ancillary if and only if it factors through the laminal statistic, i.e. if and
only if its partition coarsens the laminal partition. -/
theorem minimalAncillary_iff_factors_laminalCell (E : FiniteModel Theta X)
    {Y : Type v} (U : X → Y) :
    MinimalAncillary E U ↔
      ∀ x y, ReducedStable.laminalCell E x = ReducedStable.laminalCell E y →
        U x = U y := by
  constructor
  · intro hU x y hxy
    exact minimalAncillary_factor_laminalCell E hU hxy
  · intro h
    exact minimalAncillary_of_fibers_central E
      fun b ↦ centralEvent_fib_of_factors_laminalCell E h b

/-! ## 4. Lattice consequences -/

/-- Every coarsening of a minimal ancillary is a minimal ancillary: the class is
closed upwards in the coarsening order. -/
theorem minimalAncillary_comp (E : FiniteModel Theta X) {Y : Type v} {Z : Type v}
    {U : X → Y} (hU : MinimalAncillary E U) (f : Y → Z) :
    MinimalAncillary E (fun x ↦ f (U x)) := by
  rw [minimalAncillary_iff_factors_laminalCell] at hU ⊢
  exact fun x y hxy ↦ by rw [hU x y hxy]

/-- Minimality is a property of the fibre partition, not of the labelling: an
injective relabelling of the values preserves and reflects it. -/
theorem minimalAncillary_comp_injective (E : FiniteModel Theta X)
    {Y : Type v} {Z : Type v} {U : X → Y} (f : Y → Z)
    (hf : Function.Injective f) :
    MinimalAncillary E (fun x ↦ f (U x)) ↔ MinimalAncillary E U := by
  rw [minimalAncillary_iff_factors_laminalCell, minimalAncillary_iff_factors_laminalCell]
  constructor
  · intro h x y hxy
    exact hf (h x y hxy)
  · intro h x y hxy
    exact congrArg f (h x y hxy)

/-- The pairing (infimum in the coarsening order) of two minimal ancillaries is
a minimal ancillary. -/
theorem minimalAncillary_pair (E : FiniteModel Theta X) {Y : Type v} {Z : Type v}
    {U : X → Y} {V : X → Z} (hU : MinimalAncillary E U) (hV : MinimalAncillary E V) :
    MinimalAncillary E (fun x ↦ (U x, V x)) := by
  rw [minimalAncillary_iff_factors_laminalCell] at hU hV ⊢
  intro x y hxy
  rw [hU x y hxy, hV x y hxy]

/-- The constant statistic is the coarsest minimal ancillary (bottom). -/
theorem minimalAncillary_const (E : FiniteModel Theta X) {Y : Type v} (y₀ : Y) :
    MinimalAncillary E (fun _ : X ↦ y₀) := by
  rw [minimalAncillary_iff_factors_laminalCell]
  intro x y _
  rfl

/-- The laminal statistic is the finest minimal ancillary (top). -/
theorem minimalAncillary_laminal (E : FiniteModel Theta X) :
    MinimalAncillary E (ReducedStable.laminalCell E) :=
  laminalCell_minimalAncillary E

/-- Working form of the characterisation: to refute that `U` is minimal it
suffices to exhibit an ancillary `V` whose pair with `U` is not ancillary. -/
theorem not_minimalAncillary_of_not_ancillary_pair (E : FiniteModel Theta X)
    {Y : Type v} {Z : Type v} [Fintype Z] {U : X → Y} {V : X → Z}
    (hV : Ancillary E V) (hpair : ¬ Ancillary E (fun x ↦ (U x, V x))) :
    ¬ MinimalAncillary E U :=
  fun hU ↦ hpair (hU.2 Z V hV)

/-- A minimal ancillary is jointly ancillary with *every* ancillary statistic.
This is the defining property; it is recorded here to contrast with `S12`, where
two ancillary statistics have a non-ancillary pair. -/
theorem ancillary_pair_of_minimalAncillary (E : FiniteModel Theta X)
    {Y : Type v} {Z : Type v} [Fintype Z] {U : X → Y} {V : X → Z}
    (hU : MinimalAncillary E U) (hV : Ancillary E V) :
    Ancillary E (fun x ↦ (U x, V x)) :=
  hU.2 Z V hV

/-! ## 5. The Evans--Frangakis hierarchy in partition form

`S10` proves `StrongAncillary ↔ StableAncillary ↔ MinimalAncillary`
(EF 2023, Prop. 1 and Prop. 2(i)).  Composed with Section 3, the whole hierarchy
is exactly the family of coarsenings of the laminal partition. -/

/-- A statistic is stable (equivalently strong, equivalently minimal) exactly
when it factors through the laminal statistic. -/
theorem stableAncillary_iff_factors_laminalCell (E : FiniteModel Theta X)
    {Y : Type v} (U : X → Y) :
    StableAncillary E U ↔
      ∀ x y, ReducedStable.laminalCell E x = ReducedStable.laminalCell E y →
        U x = U y :=
  (stableAncillary_iff_minimalAncillary E U).trans
    (minimalAncillary_iff_factors_laminalCell E U)

/-- A statistic is strong (equivalently stable, equivalently minimal) exactly
when all its fibres are central events. -/
theorem strongAncillary_iff_fibers_central (E : FiniteModel Theta X)
    {Y : Type v} [Fintype Y] (U : X → Y) :
    StrongAncillary E U ↔ ∀ b, ReducedStable.CentralEvent E (fib U b) :=
  (strongAncillary_iff_minimalAncillary E U).trans
    (minimalAncillary_iff_fibers_central E U)

/-! ## 6. The fibre setoid: `Min(E)` modulo equality of fibres

`fibreSetoid U` is the equivalence relation "`U` takes the same value".  It is
literally `Setoid.ker U`.  Two statistics are the same statistic for
sufficiency/ancillarity purposes exactly when their fibre setoids agree, since
`fib U b = {x | U x = b}`. -/

/-- The equivalence relation "same value of the statistic". -/
abbrev fibreSetoid {Y : Type w} (U : X → Y) : Setoid X := Setoid.ker U

/-- The relation "in the same laminal cell". -/
def laminalSetoid (E : FiniteModel Theta X) : Setoid X where
  r x y := ReducedStable.laminalCell E x = ReducedStable.laminalCell E y
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp] theorem fibreSetoid_apply {Y : Type w} (U : X → Y) (x y : X) :
    fibreSetoid U x y ↔ U x = U y :=
  Iff.rfl

@[simp] theorem laminalSetoid_apply (E : FiniteModel Theta X) (x y : X) :
    laminalSetoid E x y ↔
      ReducedStable.laminalCell E x = ReducedStable.laminalCell E y :=
  Iff.rfl

/-- Minimality, read as: the fibre relation coarsens the laminal relation. -/
theorem minimalAncillary_iff_laminalSetoid_le (E : FiniteModel Theta X)
    {Y : Type v} (U : X → Y) :
    MinimalAncillary E U ↔ laminalSetoid E ≤ fibreSetoid U := by
  rw [minimalAncillary_iff_factors_laminalCell, Setoid.le_def]
  exact Iff.rfl

/-- One direction, stated for rewriting. -/
theorem minimalAncillary_fibreSetoid_le (E : FiniteModel Theta X) {Y : Type v}
    {U : X → Y} (hU : MinimalAncillary E U) :
    laminalSetoid E ≤ fibreSetoid U :=
  (minimalAncillary_iff_laminalSetoid_le E U).mp hU

/-- Minimality depends only on the fibre relation. -/
theorem minimalAncillary_iff_of_fibreSetoid_eq (E : FiniteModel Theta X)
    {Y : Type v} {Z : Type v} {U : X → Y} {V : X → Z}
    (h : fibreSetoid U = fibreSetoid V) :
    MinimalAncillary E U ↔ MinimalAncillary E V := by
  rw [minimalAncillary_iff_factors_laminalCell, minimalAncillary_iff_factors_laminalCell]
  constructor
  · intro hU x y hxy
    have hUX : U x = U y := hU x y hxy
    have hrel : fibreSetoid U x y := hUX
    rw [h] at hrel
    exact hrel
  · intro hV x y hxy
    have hVX : V x = V y := hV x y hxy
    have hrel : fibreSetoid V x y := hVX
    rw [← h] at hrel
    exact hrel

/-- The fibre relation of the quotient statistic is the relation itself. -/
theorem fibreSetoid_quotient_mk (s : Setoid X) :
    fibreSetoid (fun x ↦ Quotient.mk s x) = s := by
  simpa [fibreSetoid] using Setoid.ker_mk_eq s

/-- The realisation of coarsenings by quotient maps is injective: the fibre
relation of the quotient map is the relation itself.  This is the missing half
that turns `minimalAncillary_fibreSetoid_bijection` into a bijection. -/
theorem fibreSetoid_quotient_mk_injective {s t : Setoid X}
    (h : fibreSetoid (fun x ↦ Quotient.mk s x) =
      fibreSetoid (fun x ↦ Quotient.mk t x)) :
    s = t := by
  rwa [fibreSetoid_quotient_mk, fibreSetoid_quotient_mk] at h

/-- **Every coarsening of the laminal relation is realised by a minimal
ancillary**, namely by the quotient map. -/
theorem minimalAncillary_quotient_mk (E : FiniteModel Theta X) (s : Setoid X) :
    MinimalAncillary E (fun x ↦ Quotient.mk s x) ↔ laminalSetoid E ≤ s := by
  rw [minimalAncillary_iff_laminalSetoid_le E (fun x ↦ Quotient.mk s x),
    fibreSetoid_quotient_mk]

/-- The realisation statement with the fibre relation pinned down. -/
theorem exists_minimalAncillary_fibreSetoid (E : FiniteModel Theta X)
    {s : Setoid X} (hs : laminalSetoid E ≤ s) :
    ∃ U : X → Quotient s, MinimalAncillary E U ∧ fibreSetoid U = s :=
  ⟨fun x ↦ Quotient.mk s x, (minimalAncillary_quotient_mk E s).mpr hs,
    fibreSetoid_quotient_mk s⟩

/-- **The classification of minimal ancillaries.**  Modulo equality of fibres,
the minimal ancillaries are exactly the coarsenings of the laminal relation:
every minimal ancillary has a fibre relation coarsening the laminal relation,
and every coarsening is the fibre relation of a minimal ancillary (the quotient
map).  Together with `fibreSetoid_quotient_mk` this is a bijection between
coarsenings of `laminalSetoid E` and minimal ancillaries up to equality of
fibres. -/
theorem minimalAncillary_fibreSetoid_bijection (E : FiniteModel Theta X) :
    (∀ {Y : Type v} (U : X → Y), MinimalAncillary E U →
        laminalSetoid E ≤ fibreSetoid U) ∧
      (∀ (s : Setoid X), laminalSetoid E ≤ s →
        ∃ U : X → Quotient s, MinimalAncillary E U ∧ fibreSetoid U = s) :=
  ⟨fun U hU ↦ minimalAncillary_fibreSetoid_le E hU,
    fun s hs ↦ exists_minimalAncillary_fibreSetoid E hs⟩

/-- The meet of two fibre relations is realised by the pairing. -/
theorem fibreSetoid_pair {Y : Type v} {Z : Type v} (U : X → Y) (V : X → Z) :
    fibreSetoid (fun x ↦ (U x, V x)) = fibreSetoid U ⊓ fibreSetoid V := by
  refine Setoid.ext fun x y ↦ ?_
  simp [Setoid.inf_iff_and, Prod.ext_iff]

/-- **Every Setoid on the laminal cells is realised** as a minimal ancillary:
send the observation to the class of its laminal cell.  This is the
surjectivity half in the original cell-based form (kept from the previous
campaign). -/
theorem minimalAncillary_quotient_cells (E : FiniteModel Theta X)
    (r : Setoid {c : Finset X // ∃ x : X, c = ReducedStable.laminalCell E x}) :
    MinimalAncillary E
      (fun x ↦ Quotient.mk r ⟨ReducedStable.laminalCell E x, ⟨x, rfl⟩⟩) := by
  rw [minimalAncillary_iff_factors_laminalCell]
  intro x y hxy
  exact congrArg (Quotient.mk r) (Subtype.ext hxy)

/-! ## 6b. The laminal cells: partitions and the exact bijection

The previous campaign stated "modulo equality of fibres, `Min(E)` is the lattice
of partitions of the laminal cells" but only formalised the surjectivity half.
The following `Equiv` is the exact statement: coarsenings of `laminalSetoid E`
are in bijection with `Setoid` structures (partitions) on the type of laminal
cells.  Combined with `minimalAncillary_fibreSetoid_bijection`, the minimal
ancillaries modulo equality of fibres are exactly those partitions. -/

/-- The type of laminal cells of a model. -/
abbrev LaminalCells (E : FiniteModel Theta X) : Type v :=
  {c : Finset X // ∃ x : X, c = ReducedStable.laminalCell E x}

/-- The laminal cell of an observation. -/
noncomputable def cellOf (E : FiniteModel Theta X) (x : X) : LaminalCells E :=
  ⟨ReducedStable.laminalCell E x, ⟨x, rfl⟩⟩

@[simp] theorem cellOf_val (E : FiniteModel Theta X) (x : X) :
    (cellOf E x).1 = ReducedStable.laminalCell E x := rfl

theorem cellOf_eq_iff (E : FiniteModel Theta X) (x y : X) :
    cellOf E x = cellOf E y ↔ laminalSetoid E x y :=
  Subtype.ext_iff

theorem cellOf_eq_of_mem_laminalCell (E : FiniteModel Theta X) {c : LaminalCells E}
    {x : X} (hx : x ∈ c.1) : cellOf E x = c := by
  obtain ⟨x₀, hx₀⟩ := c.2
  have hx' : x ∈ ReducedStable.laminalCell E x₀ := by rw [← hx₀]; exact hx
  exact Subtype.ext ((ReducedStable.laminalCell_eq_of_mem E hx').symm.trans hx₀.symm)

/-- Every laminal cell is non-empty. -/
theorem laminalCell_nonempty (E : FiniteModel Theta X) (c : LaminalCells E) :
    c.1.Nonempty := by
  obtain ⟨x, hx⟩ := c.2
  rw [hx]
  exact ⟨x, ReducedStable.mem_laminalCell_self E x⟩

/-- The setoid on the laminal cells induced by a coarsening of the laminal
relation: two cells are related when some (equivalently, every) pair of points
in them is related by the coarsening. -/
def cellSetoidOf (E : FiniteModel Theta X) (s : Setoid X)
    (hs : laminalSetoid E ≤ s) : Setoid (LaminalCells E) where
  r c d := ∀ x ∈ c.1, ∀ y ∈ d.1, s x y
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro c x hx y hy
      obtain ⟨x₀, hx₀⟩ := c.2
      have hx' : x ∈ ReducedStable.laminalCell E x₀ := by rw [← hx₀]; exact hx
      have hy' : y ∈ ReducedStable.laminalCell E x₀ := by rw [← hx₀]; exact hy
      have h1 : laminalSetoid E x x₀ :=
        (ReducedStable.laminalCell_eq_of_mem E hx').symm
      have h2 : laminalSetoid E y x₀ :=
        (ReducedStable.laminalCell_eq_of_mem E hy').symm
      exact s.trans (hs h1) (s.symm (hs h2))
    · intro c d h x hx y hy
      exact s.symm (h y hy x hx)
    · intro c d e hcd hde x hx z hz
      obtain ⟨y₀, hy₀⟩ := d.2
      have hy : y₀ ∈ d.1 := by rw [hy₀]; exact ReducedStable.mem_laminalCell_self E y₀
      exact s.trans (hcd x hx y₀ hy) (hde y₀ hy z hz)

/-- On the cells of two observations, `cellSetoidOf` agrees with the coarsening. -/
theorem cellSetoidOf_spec (E : FiniteModel Theta X) (s : Setoid X)
    (hs : laminalSetoid E ≤ s) (x y : X) :
    s x y ↔ cellSetoidOf E s hs (cellOf E x) (cellOf E y) := by
  constructor
  · intro hxy a ha b hb
    have hxa : laminalSetoid E a x :=
      (ReducedStable.laminalCell_eq_of_mem E ha).symm
    have hyb : laminalSetoid E y b := ReducedStable.laminalCell_eq_of_mem E hb
    exact s.trans (hs hxa) (s.trans hxy (hs hyb))
  · intro h
    exact h x (ReducedStable.mem_laminalCell_self E x) y
      (ReducedStable.mem_laminalCell_self E y)

/-- The setoid on the observations induced by a setoid on the laminal cells. -/
def setoidOfCellSetoid (E : FiniteModel Theta X) (r : Setoid (LaminalCells E)) :
    Setoid X where
  r x y := r (cellOf E x) (cellOf E y)
  iseqv := ⟨fun x ↦ r.refl' (cellOf E x), fun h ↦ r.symm' h,
    fun h₁ h₂ ↦ r.trans' h₁ h₂⟩

/-- The induced relation on observations always coarsens the laminal relation. -/
theorem laminalSetoid_le_setoidOfCellSetoid (E : FiniteModel Theta X)
    (r : Setoid (LaminalCells E)) :
    laminalSetoid E ≤ setoidOfCellSetoid E r := by
  intro x y hxy
  have h : cellOf E x = cellOf E y := Subtype.ext hxy
  show r (cellOf E x) (cellOf E y)
  rw [h]

/-- The two constructions are inverse on coarsenings. -/
theorem setoidOfCellSetoid_cellSetoidOf (E : FiniteModel Theta X) (s : Setoid X)
    (hs : laminalSetoid E ≤ s) :
    setoidOfCellSetoid E (cellSetoidOf E s hs) = s := by
  refine Setoid.ext fun x y ↦ ?_
  exact (cellSetoidOf_spec E s hs x y).symm

/-- The two constructions are inverse on setoids over the laminal cells. -/
theorem cellSetoidOf_setoidOfCellSetoid (E : FiniteModel Theta X)
    (r : Setoid (LaminalCells E)) :
    cellSetoidOf E (setoidOfCellSetoid E r)
      (laminalSetoid_le_setoidOfCellSetoid E r) = r := by
  refine Setoid.ext fun c d ↦ ?_
  constructor
  · intro h
    obtain ⟨x, hx⟩ := c.2
    obtain ⟨y, hy⟩ := d.2
    have hx' : x ∈ c.1 := by rw [hx]; exact ReducedStable.mem_laminalCell_self E x
    have hy' : y ∈ d.1 := by rw [hy]; exact ReducedStable.mem_laminalCell_self E y
    have h1 : cellOf E x = c := Subtype.ext hx.symm
    have h2 : cellOf E y = d := Subtype.ext hy.symm
    have this' : r (cellOf E x) (cellOf E y) := h x hx' y hy'
    rwa [h1, h2] at this'
  · intro h x hx y hy
    have h1 : cellOf E x = c := cellOf_eq_of_mem_laminalCell E hx
    have h2 : cellOf E y = d := cellOf_eq_of_mem_laminalCell E hy
    show r (cellOf E x) (cellOf E y)
    rw [h1, h2]
    exact h

/-- **Exact cell-partition theorem.**  Coarsenings of the laminal relation are
in bijection with `Setoid` structures, i.e. partitions, on the type of laminal
cells.  This closes the gap left by the previous campaign, which had only the
surjectivity of `s ↦ cellSetoidOf`. -/
noncomputable def coarseningEquivCellSetoid (E : FiniteModel Theta X) :
    {s : Setoid X // laminalSetoid E ≤ s} ≃ Setoid (LaminalCells E) where
  toFun s := cellSetoidOf E s.1 s.2
  invFun r := ⟨setoidOfCellSetoid E r, laminalSetoid_le_setoidOfCellSetoid E r⟩
  left_inv s := Subtype.ext (setoidOfCellSetoid_cellSetoidOf E s.1 s.2)
  right_inv r := cellSetoidOf_setoidOfCellSetoid E r

/-- **Closure under joins.**  If `s` and `t` coarsen the laminal relation then
so does `s ⊔ t`, and the quotient map by the join is a minimal ancillary. -/
theorem minimalAncillary_quotient_sup (E : FiniteModel Theta X) {s t : Setoid X}
    (hs : laminalSetoid E ≤ s) (ht : laminalSetoid E ≤ t) :
    MinimalAncillary E (fun x ↦ Quotient.mk (s ⊔ t) x) :=
  (minimalAncillary_quotient_mk E (s ⊔ t)).mpr <| by
    simpa using sup_le_sup hs ht

/-- The join of two minimal ancillaries is a minimal ancillary, realised by the
quotient by the supremum of the two fibre relations.  With
`minimalAncillary_pair` (meet), `minimalAncillary_const` (bottom) and
`minimalAncillary_laminal` (top) this makes the minimal ancillaries a bounded
lattice; modulo equality of fibres that lattice is the lattice of coarsenings of
the laminal relation, i.e. the lattice of partitions of the laminal cells. -/
theorem minimalAncillary_join (E : FiniteModel Theta X) {Y : Type v} {Z : Type v}
    {U : X → Y} {V : X → Z} (hU : MinimalAncillary E U) (hV : MinimalAncillary E V) :
    MinimalAncillary E
      (fun x ↦ Quotient.mk (fibreSetoid U ⊔ fibreSetoid V) x) :=
  minimalAncillary_quotient_sup E (minimalAncillary_fibreSetoid_le E hU)
    (minimalAncillary_fibreSetoid_le E hV)

/-- The two lattice operations of the minimal ancillaries, computed on fibre
relations: meet is the pairing and join is the quotient by the supremum. -/
theorem minimalAncillary_meet_join (E : FiniteModel Theta X) {Y : Type v} {Z : Type v}
    {U : X → Y} {V : X → Z} (hU : MinimalAncillary E U) (hV : MinimalAncillary E V) :
    MinimalAncillary E (fun x ↦ (U x, V x)) ∧
      fibreSetoid (fun x ↦ (U x, V x)) = fibreSetoid U ⊓ fibreSetoid V ∧
      MinimalAncillary E (fun x ↦ Quotient.mk (fibreSetoid U ⊔ fibreSetoid V) x) ∧
      fibreSetoid (fun x ↦ Quotient.mk (fibreSetoid U ⊔ fibreSetoid V) x) =
        fibreSetoid U ⊔ fibreSetoid V :=
  ⟨minimalAncillary_pair E hU hV, fibreSetoid_pair U V,
    minimalAncillary_join E hU hV, fibreSetoid_quotient_mk _⟩

/-! ## 7. Two `Bool`-valued ancillaries: the empty-atom obstruction and the
sample-size threshold of the `S12` witness -/

/-- The empty event is ancillary (immediate from `ancillaryEvent_univ` and
`ancillaryEvent_compl` in `S05`). -/
theorem ancillaryEvent_empty (E : FiniteModel Theta X) :
    ReducedStable.AncillaryEvent E ∅ := by
  simpa using ReducedStable.ancillaryEvent_compl E (univ : Finset X)
    (ReducedStable.ancillaryEvent_univ E)

/-- The complement of the fibre of a Boolean value is the fibre of the other
value. -/
theorem fib_bool_not (U : X → Bool) (b : Bool) : fib U (!b) = (fib U b)ᶜ := by
  ext x
  simp only [mem_fib, Finset.mem_compl]
  cases b <;> simp

/-- Every atom of a pair of `Bool`-valued statistics is a difference of
marginal fibres. -/
theorem fib_inter_bool_eq_sdiff (U V : X → Bool) (b a : Bool) :
    fib U b ∩ fib V (!a) = fib U b \ fib V a := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_sdiff, mem_fib]
  cases a <;> simp

/-- If one atom of `(U,V)` is empty, ancillarity of the two margins already
implies joint ancillarity: each remaining atom is a difference of ancillary
events with ancillary (or empty) intersection. -/
theorem ancillary_pair_of_bool_of_empty_atom (E : FiniteModel Theta X)
    {U V : X → Bool} (hU : Ancillary E U) (hV : Ancillary E V) {b₀ a₀ : Bool}
    (hempty : fib U b₀ ∩ fib V a₀ = ∅) :
    Ancillary E (fun x ↦ (U x, V x)) := by
  classical
  have hUe : ∀ b : Bool, ReducedStable.AncillaryEvent E (fib U b) :=
    fun b theta psi ↦ (ancillary_iff_eventMass_fib E U).mp hU theta psi b
  have hVe : ∀ a : Bool, ReducedStable.AncillaryEvent E (fib V a) :=
    fun a theta psi ↦ (ancillary_iff_eventMass_fib E V).mp hV theta psi a
  have hUs₀ : ReducedStable.AncillaryEvent E (fib U b₀) := hUe b₀
  have hUs₁ : ReducedStable.AncillaryEvent E (fib U (!b₀)) := hUe (!b₀)
  have hVs₀ : ReducedStable.AncillaryEvent E (fib V a₀) := hVe a₀
  have hAT : ReducedStable.AncillaryEvent E (fib U (!b₀) ∩ fib V a₀) := by
    rw [Finset.inter_comm, fib_inter_bool_eq_sdiff V U a₀ b₀]
    exact ReducedStable.ancillaryEvent_sdiff E (fib V a₀) (fib U b₀) hVs₀
      (by rw [← Finset.inter_comm, hempty]; exact ancillaryEvent_empty E)
  have hAT' : ReducedStable.AncillaryEvent E (fib U b₀ ∩ fib V (!a₀)) := by
    rw [fib_inter_bool_eq_sdiff U V b₀ a₀]
    exact ReducedStable.ancillaryEvent_sdiff E (fib U b₀) (fib V a₀) hUs₀
      (by rw [hempty]; exact ancillaryEvent_empty E)
  have hA : ReducedStable.AncillaryEvent E (fib U (!b₀) ∩ fib V (!a₀)) := by
    rw [fib_inter_bool_eq_sdiff U V (!b₀) a₀]
    exact ReducedStable.ancillaryEvent_sdiff E (fib U (!b₀)) (fib V a₀) hUs₁ hAT
  have hatoms : ∀ p q : Bool, ReducedStable.AncillaryEvent E (fib U p ∩ fib V q) := by
    intro p q
    by_cases hp : p = b₀
    · subst hp
      by_cases hq : q = a₀
      · subst hq
        rw [hempty]
        exact ancillaryEvent_empty E
      · have hq' : q = !a₀ := by cases q <;> cases a₀ <;> simp_all
        subst hq'
        exact hAT'
    · have hp' : p = !b₀ := by cases p <;> cases b₀ <;> simp_all
      subst hp'
      by_cases hq : q = a₀
      · subst hq
        exact hAT
      · have hq' : q = !a₀ := by cases q <;> cases a₀ <;> simp_all
        subst hq'
        exact hA
  rw [ancillary_iff_eventMass_fib]
  intro theta psi pq
  obtain ⟨p, q⟩ := pq
  rw [fib_pair U V p q]
  exact hatoms p q theta psi

/-- With at most three sample points, four atoms cannot all be non-empty. -/
theorem exists_empty_atom_of_card_le_three (U V : X → Bool)
    (hcard : Fintype.card X ≤ 3) :
    ∃ b a : Bool, fib U b ∩ fib V a = ∅ := by
  classical
  by_contra h
  simp only [not_exists] at h
  have hcard_sum : (univ : Finset X).card =
      ∑ p : Bool × Bool, (fib (fun x ↦ (U x, V x)) p).card := by
    rw [Finset.card_eq_sum_card_fiberwise (t := (univ : Finset (Bool × Bool)))
      (f := fun x ↦ (U x, V x)) (fun x _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [fib, eq_comm]
  have hge : 4 ≤ ∑ p : Bool × Bool, (fib (fun x ↦ (U x, V x)) p).card := by
    have hone : ∀ p : Bool × Bool, 1 ≤ (fib (fun x ↦ (U x, V x)) p).card := by
      rintro ⟨b, a⟩
      have hne : fib U b ∩ fib V a ≠ ∅ := h b a
      rw [fib_pair U V b a]
      exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    calc (4 : ℕ) = ∑ _p : Bool × Bool, 1 := by simp
      _ ≤ ∑ p : Bool × Bool, (fib (fun x ↦ (U x, V x)) p).card :=
        Finset.sum_le_sum fun p _ ↦ hone p
  have : (univ : Finset X).card ≤ 3 := by simpa using hcard
  omega

/-- **Lower bound.**  With `|X| ≤ 3` any two `Bool`-valued ancillary statistics
are jointly ancillary.  (Their `2 × 2` atom table has an empty atom, and the
other three are forced by the margins.) -/
theorem ancillary_pair_of_bool_of_card_le_three (E : FiniteModel Theta X)
    {U V : X → Bool} (hU : Ancillary E U) (hV : Ancillary E V)
    (hcard : Fintype.card X ≤ 3) :
    Ancillary E (fun x ↦ (U x, V x)) := by
  obtain ⟨b, a, hba⟩ := exists_empty_atom_of_card_le_three U V hcard
  exact ancillary_pair_of_bool_of_empty_atom E hU hV hba

/-- **Upper bound, quoted from `S12_EFWitness`.**  The four-point model
`(1/4,1/4,1/4,1/4)` / `(1/8,3/8,3/8,1/8)` has two ancillary `Bool`-valued
margins whose pair is not ancillary.  This is a restatement of `S12`; it is not
new, and is included only to state the exactness theorem below. -/
theorem exists_bool_ancillary_pair_not_ancillary :
    ∃ (U V : Fin 4 → Bool) (E : FiniteModel Bool (Fin 4)),
      Ancillary E U ∧ Ancillary E V ∧ ¬ Ancillary E (fun x ↦ (U x, V x)) :=
  ⟨marginA, marginB, witnessModel, witness_marginA_ancillary,
    witness_marginB_ancillary, witness_joint_not_ancillary⟩

/-- **Sharpness: four is the minimal sample size.**  For `|X| ≤ 3` the pair of
two ancillary `Bool`-valued statistics is always ancillary, and the `S12`
witness attains `|X| = 4`.  In the `S12` witness all four atoms are non-empty
(otherwise the empty-atom lemma would make the pair ancillary), and four
non-empty atoms require at least four sample points.  Note that non-emptiness of
the four atoms is necessary, not sufficient, for a failure of joint ancillarity:
with a one-point parameter space every pair is ancillary. -/
theorem minimal_sample_size_for_bool_pair :
    (∀ (X' : Type v) [Fintype X'] [Nonempty X'] (E : FiniteModel Theta X')
        (U V : X' → Bool), Fintype.card X' ≤ 3 → Ancillary E U →
          Ancillary E V → Ancillary E (fun x ↦ (U x, V x))) ∧
      (∃ (U V : Fin 4 → Bool) (E : FiniteModel Bool (Fin 4)),
        Ancillary E U ∧ Ancillary E V ∧ ¬ Ancillary E (fun x ↦ (U x, V x))) :=
  ⟨fun X' _ _ E U V hcard hU hV ↦
      ancillary_pair_of_bool_of_card_le_three E hU hV hcard,
    exists_bool_ancillary_pair_not_ancillary⟩

/-! ## 7b. Bridge to the event-level `|X| ≤ 3` result

The companion audit direction (m8, `.ultramath/smxgy63cu/m8/lean/LimitCases.lean`)
proves that for `Fintype.card X ≤ 3` every ancillary event is central
(`VennDiagrams.ReducedStable.centralEvent_iff_ancillaryEvent_of_card_le_three`,
with hypothesis `Fintype.card X ≤ 3`).  That proof is *not*
reproduced here.  The lemma below is the exact bridge: if every ancillary event
is central, then every ancillary statistic is minimal.  Combined with m8's
event-level result this gives `Ancillary = Minimal = Stable = Strong` for
`|X| ≤ 3`, so the `S12` witness with `|X| = 4` is optimal for the whole
strictness `Ancillary ⊋ Stable`, not only for the pair form of §7. -/

/-- If every ancillary event is central, then every ancillary statistic is a
minimal ancillary (its fibres are ancillary, hence central, hence the statistic
is minimal by §1). -/
theorem minimalAncillary_of_ancillary_of_all_central (E : FiniteModel Theta X)
    (h : ∀ s : Finset X, ReducedStable.AncillaryEvent E s →
      ReducedStable.CentralEvent E s)
    {Y : Type v} {U : X → Y} (hU : Ancillary E U) :
    MinimalAncillary E U :=
  minimalAncillary_of_fibers_central E fun b ↦
    h _ fun theta psi ↦ (ancillary_iff_eventMass_fib E U).mp hU theta psi b

/-- Under the same hypothesis, ancillary and minimal ancillaries coincide. -/
theorem minimalAncillary_iff_ancillary_of_all_central (E : FiniteModel Theta X)
    (h : ∀ s : Finset X, ReducedStable.AncillaryEvent E s →
      ReducedStable.CentralEvent E s)
    {Y : Type v} (U : X → Y) :
    MinimalAncillary E U ↔ Ancillary E U :=
  ⟨fun hU ↦ hU.1, fun hU ↦ minimalAncillary_of_ancillary_of_all_central E h hU⟩

/-! ## 8. The `S12` witness cannot weaken the characterisation

`S12`'s `marginA` is ancillary.  The hypothesis "central fibres" in
`minimalAncillary_iff_fibers_central` cannot be weakened to "ancillary fibres":
the fibres of `marginA` are not all central.  This is the exact content of
`witness_marginA_not_minimal` read through the new characterisation. -/

theorem witness_marginA_fibres_not_all_central :
    ¬ ∀ b, ReducedStable.CentralEvent witnessModel (fib marginA b) :=
  fun h ↦ witness_marginA_not_minimal
    ((minimalAncillary_iff_fibers_central witnessModel marginA).mpr h)

/-! ## 9. Non-vacuity check: a subsingleton parameter space

With a single parameter value nothing can depend on the parameter, so every event
is ancillary, every event is central, the laminal partition is discrete and
*every* statistic is minimal.  This is the opposite extreme to the `S12` witness,
and it shows that the two characterisations of §1 and §3 are not vacuous and
specialise correctly at the degenerate parameter space. -/

section SubsingletonTheta

variable [Subsingleton Theta]

/-- With a subsingleton parameter space every event is ancillary. -/
theorem ancillaryEvent_of_subsingleton (E : FiniteModel Theta X) (s : Finset X) :
    ReducedStable.AncillaryEvent E s := by
  intro theta psi
  rw [Subsingleton.elim theta psi]

/-- With a subsingleton parameter space every event is central. -/
theorem centralEvent_of_subsingleton (E : FiniteModel Theta X) (s : Finset X) :
    ReducedStable.CentralEvent E s :=
  ⟨ancillaryEvent_of_subsingleton E s,
    fun t _ ↦ ancillaryEvent_of_subsingleton E (s ∩ t)⟩

/-- With a subsingleton parameter space the laminal cells are singletons: for
each observation the only event separating it from any other point is the
singleton, which is central. -/
theorem mem_laminalCell_of_subsingleton (E : FiniteModel Theta X) (x y : X) :
    y ∈ ReducedStable.laminalCell E x ↔ y = x := by
  rw [ReducedStable.mem_laminalCell_iff]
  constructor
  · intro h
    have hx : x ∈ ({x} : Finset X) := by simp
    have := (h {x} (centralEvent_of_subsingleton E {x})).mp hx
    simpa using this
  · intro h s _
    subst h
    rfl

/-- With a subsingleton parameter space every statistic is a minimal ancillary:
there is no parameter-dependent information to preserve. -/
theorem minimalAncillary_of_subsingleton (E : FiniteModel Theta X) {Y : Type v}
    (U : X → Y) :
    MinimalAncillary E U := by
  rw [minimalAncillary_iff_fibers_central]
  exact fun b ↦ centralEvent_of_subsingleton E _

end SubsingletonTheta

end EF
end VennDiagrams
