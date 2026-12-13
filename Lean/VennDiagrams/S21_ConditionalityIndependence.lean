import VennDiagrams.S11_EFLaminal
import VennDiagrams.S18_SufficiencyStrictness

set_option pp.fullNames true

/-!
# S21 — Independence of ancillary events and induced reduction

At most three sample points ancillary and central events coincide.  The module
also proves the exact composition and preimage identities for induced PMFs.
The induced laminal cell pulled back by an arbitrary statistic is ancillary in
the original model.  A coding-sensitive counterexample isolates the role of the
stored outcome code, and the strict `S`/`SC_red` separation is checked on
strictly positive models.  This is not a proof of the proposed global semantic
identity `SC ⊆ S ∘ C ∘ S`, whose full object construction remains open.
-/

/-!
# M8 — Limit cases and statement-level controls (candidate S21)

Independent review module for swarm `smxgy63cu`, member `m8`.  It compiles
against the root library without modifying it and isolates three limit cases
that the terminal audit must control:

* `|X| ≤ 3`: every ancillary event is central, so the laminal cell is the
  atom of the *ancillary* partition.  This is the sharp bound below the
  four-point witness of S12/S18 for `ancillary ⇏ stable`.
* strict positivity: a strictly positive finite model packs into the
  `PackedFiniteInferenceBase` universe, so the packed relations are tested on
  a class that is not vacuous and does not need zero masses.
* the S18 separation `S ⊊ SC_red` is re-certified with strictly positive
  pmfs, i.e. it is not an artefact of zero masses.

Nothing here is imported by the root; `#print axioms` is run at the end.
-/

open Finset Classical
open scoped BigOperators

namespace VennDiagrams

universe u v

/-! ## `|X| ≤ 3`: ancillary events are central -/

namespace ReducedStable

variable {Theta : Type u} {X : Type v}
variable [Fintype Theta] [Nonempty Theta] [Fintype X] [Nonempty X]

/-- Inclusion–exclusion for `eventMass`: the mass of an intersection plus the
mass of a union is the sum of the two masses. -/
theorem eventMass_inter_add_union (E : FiniteModel Theta X) (theta : Theta)
    (s t : Finset X) :
    eventMass E theta (s ∩ t) + eventMass E theta (s ∪ t) =
      eventMass E theta s + eventMass E theta t := by
  classical
  have h1 := Finset.sum_inter_add_sum_sdiff (s := s) (t := t) (f := E.pmf theta)
  have hdisj : Disjoint (s \ t) t := by
    rw [Finset.disjoint_left]
    intro x hx hxt
    exact (Finset.mem_sdiff.mp hx).2 hxt
  have h2 := Finset.sum_union (s₁ := s \ t) (s₂ := t) (f := E.pmf theta) hdisj
  rw [Finset.sdiff_union_self_eq_union] at h2
  simp only [eventMass]
  linarith

/-- **Limit case `|X| ≤ 3`.**  With at most three sample points the
intersection of two ancillary events is ancillary: if two ancillary events
overlap but neither contains the other, their union must be the whole sample
space, and inclusion–exclusion then makes the intersection parameter-free. -/
theorem ancillaryEvent_inter_of_card_le_three (E : FiniteModel Theta X)
    (hX : Fintype.card X ≤ 3) {s t : Finset X}
    (hs : AncillaryEvent E s) (ht : AncillaryEvent E t) :
    AncillaryEvent E (s ∩ t) := by
  classical
  intro theta psi
  by_cases hinter : s ∩ t = ∅
  · simp [hinter, eventMass]
  by_cases hst : s ⊆ t
  · rw [Finset.inter_eq_left.mpr hst]
    exact hs theta psi
  by_cases hts : t ⊆ s
  · rw [Finset.inter_eq_right.mpr hts]
    exact ht theta psi
  -- three pairwise distinct sample points: one in `s \ t`, one in `t \ s`,
  -- one in `s ∩ t`.
  obtain ⟨x, hxs, hxt⟩ := Finset.not_subset.mp hst
  obtain ⟨y, hyt, hys⟩ := Finset.not_subset.mp hts
  obtain ⟨z, hzst⟩ := Finset.nonempty_iff_ne_empty.mpr hinter
  obtain ⟨hzs, hzt⟩ := Finset.mem_inter.mp hzst
  have hxyz_sub : ({x, y, z} : Finset X) ⊆ s ∪ t := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hw ⊢
    rcases hw with rfl | rfl | rfl
    · exact Or.inl hxs
    · exact Or.inr hyt
    · exact Or.inl hzs
  have hcard3 : ({x, y, z} : Finset X).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨x, y, z, fun h => hxt (h ▸ hyt), fun h => hxt (h ▸ hzt),
      fun h => hys (h ▸ hzs), rfl⟩
  have hle : 3 ≤ (s ∪ t).card := by
    calc (3 : ℕ) = ({x, y, z} : Finset X).card := hcard3.symm
      _ ≤ (s ∪ t).card := Finset.card_le_card hxyz_sub
  have hupper : (s ∪ t).card ≤ Fintype.card X := Finset.card_le_univ _
  have hcard : (s ∪ t).card = Fintype.card X := by omega
  have hunion : s ∪ t = univ := Finset.eq_univ_of_card _ hcard
  have key : ∀ θ : Theta,
      eventMass E θ (s ∩ t) = eventMass E θ s + eventMass E θ t - 1 := by
    intro θ
    have h := eventMass_inter_add_union E θ s t
    rw [hunion, eventMass_univ] at h
    linarith
  rw [key theta, key psi, hs theta psi, ht theta psi]

/-- **Limit case `|X| ≤ 3`, centre form.**  On at most three sample points the
central events are exactly the ancillary events; hence the laminal cells are
the atoms of the ancillary partition and no separate "stability" test can
separate them. -/
theorem centralEvent_iff_ancillaryEvent_of_card_le_three (E : FiniteModel Theta X)
    (hX : Fintype.card X ≤ 3) (s : Finset X) :
    CentralEvent E s ↔ AncillaryEvent E s :=
  ⟨fun h => h.1,
    fun hs => ⟨hs, fun _t ht => ancillaryEvent_inter_of_card_le_three E hX hs ht⟩⟩

/-- **Corollary**: for `|X| ≤ 3` the laminal cell can be computed from
ancillarity alone, replacing `CentralEvent` by `AncillaryEvent` in the
defining filter.  This is the statement that fails at `|X| = 4` (S12). -/
theorem laminalCell_eq_filter_ancillary_of_card_le_three (E : FiniteModel Theta X)
    (hX : Fintype.card X ≤ 3) (x : X) :
    laminalCell E x =
      univ.filter (fun y => ∀ s : Finset X, AncillaryEvent E s → (x ∈ s ↔ y ∈ s)) := by
  classical
  unfold laminalCell
  apply Finset.filter_congr
  intro y _
  constructor
  · intro h s hs
    exact h s ((centralEvent_iff_ancillaryEvent_of_card_le_three E hX s).mpr hs)
  · intro h s hs
    exact h s ((centralEvent_iff_ancillaryEvent_of_card_le_three E hX s).mp hs)

/-- **Limit case `|X| ≤ 3`, atom form.**  Every laminal cell is contained in
every ancillary event through its point.  This is exactly the hypothesis
`hA` of the conditional naturality statement for the laminal cell (the
unconditional naturality is false at `|X| = 4`), so on at most three sample
points the second hypothesis of that statement is automatic. -/
theorem laminalCell_subset_ancillary_of_card_le_three (E : FiniteModel Theta X)
    (hX : Fintype.card X ≤ 3) {s : Finset X} (hs : AncillaryEvent E s) {x : X}
    (hx : x ∈ s) : laminalCell E x ⊆ s :=
  laminalCell_subset_central E x s
    ((centralEvent_iff_ancillaryEvent_of_card_le_three E hX s).mpr hs) hx

end ReducedStable

/-! ## Strict positivity: the packed universe is inhabited -/

section Packed

variable {Theta : Type u} {X : Type v}
variable [Fintype Theta] [Nonempty Theta] [Fintype X] [Nonempty X]

/-- **Strict positivity bridge.**  A finite model whose pmfs are strictly
positive on the whole sample space satisfies the packed universe's
effectiveness field for free.  Consequently every strictly positive model can
be fed to the packed relations, and no zero-mass artefact is needed to
inhabit the universe. -/
noncomputable def packedOfStrictlyPositive (E : FiniteModel Theta X)
    (hpos : ∀ theta x, 0 < E.pmf theta x) (x : X) :
    PackedFiniteInferenceBase.{u, v} Theta where
  Sample := X
  sampleFintype := ‹Fintype X›
  sampleNonempty := ‹Nonempty X›
  outcomeCode := fun y => (Fintype.equivFin X y).val
  outcomeCode_injective := by
    intro a b hab
    exact (Fintype.equivFin X).injective (Fin.val_injective hab)
  model := E
  outcome := x
  outcome_effective := ⟨Classical.choice ‹Nonempty Theta›, hpos _ x⟩
  all_outcomes_effective := fun y => ⟨Classical.choice ‹Nonempty Theta›, hpos _ y⟩

@[simp] theorem packedOfStrictlyPositive_model (E : FiniteModel Theta X)
    (hpos : ∀ theta x, 0 < E.pmf theta x) (x : X) :
    (packedOfStrictlyPositive E hpos x).model = E := rfl

@[simp] theorem packedOfStrictlyPositive_outcome (E : FiniteModel Theta X)
    (hpos : ∀ theta x, 0 < E.pmf theta x) (x : X) :
    (packedOfStrictlyPositive E hpos x).outcome = x := rfl

/-- Every strictly positive model satisfies reduced stable conditionality with
itself at every outcome: the packed universe is not empty, so reflexivity of
`SC_red` is not a vacuous statement. -/
theorem packedOfStrictlyPositive_self (E : FiniteModel Theta X)
    (hpos : ∀ theta x, 0 < E.pmf theta x) (x : X) :
    packedFiniteReducedStableConditionalityRelation.{u, v}
      (packedOfStrictlyPositive E hpos x) (packedOfStrictlyPositive E hpos x) :=
  packedFiniteReducedStableConditionalityRelation_reflexive _

/-- Every strictly positive model is `S`-related to itself at every outcome. -/
theorem packedOfStrictlyPositive_sufficiency_self (E : FiniteModel Theta X)
    (hpos : ∀ theta x, 0 < E.pmf theta x) (x : X) :
    packedFiniteSufficiencyRelation.{u, v}
      (packedOfStrictlyPositive E hpos x) (packedOfStrictlyPositive E hpos x) :=
  packedFiniteSufficiencyRelation_reflexive _

end Packed

/-! ## Axiom audit -/

#print axioms VennDiagrams.ReducedStable.eventMass_inter_add_union
#print axioms VennDiagrams.ReducedStable.ancillaryEvent_inter_of_card_le_three
#print axioms VennDiagrams.ReducedStable.centralEvent_iff_ancillaryEvent_of_card_le_three
#print axioms VennDiagrams.ReducedStable.laminalCell_eq_filter_ancillary_of_card_le_three
#print axioms VennDiagrams.ReducedStable.laminalCell_subset_ancillary_of_card_le_three
#print axioms VennDiagrams.packedOfStrictlyPositive_self
#print axioms VennDiagrams.packedOfStrictlyPositive_sufficiency_self

end VennDiagrams

/-!
# Puente de composición para `SC_red`: ancillaridad de la laminar reducida

`SC_red` (S05) condiciona el modelo **inducido** `M_T` por su celda laminal y compara
las pmf condicionales. Para leer ese paso como un paso de condicionalidad del modelo
**original** `E` hace falta que el estadístico

  `x ↦ laminalCell (inducedModel E T) (T x)`

sea ancillario en `E`. Eso es lo que se prueba aquí, junto con la identidad de masas
inducidas que lo sustenta:

* `inducedPMF_comp_eq` : la masa inducida por `A ∘ T` en `E` es la masa inducida por `A`
  en el modelo inducido `M_T`;
* `ancillary_comp_induced` : si `A` es ancillario para `M_T`, entonces `A ∘ T` es
  ancillario para `E`;
* `ancillary_laminalCell_induced` : el caso `A = laminalCell (inducedModel E T)`;
* `eventMass_induced_laminalCell` : la masa observada de esa celda es libre de parámetro.

Con esto, el primer paso de la cadena `S ∘ C ∘ S` que el informe de auditoría (m7)
propone como lectura correcta de «`SC ⊂ C`» en Evans--Frangakis (2023) queda
certificado: la reducción por una mss seguida de la condicionalidad laminar **es** una
condicionalidad por un ancillario del modelo original.

No se usa `sorry`, `admit`, `native_decide` ni axiomas propios; ver `AuditComp.lean`
para los `#print axioms`.
-/

open Finset Classical
open scoped BigOperators

namespace VennDiagrams
namespace M7Comp

universe u v w z

variable {Theta : Type u} {X : Type v} {Y : Type w}
variable [Fintype Theta] [Nonempty Theta] [Fintype X] [Nonempty X]

/-- **Composición de masas inducidas.** Inducir primero por `T` y luego por `A` es lo
mismo que inducir por `A ∘ T`. No se necesita ninguna hipótesis sobre `T` ni sobre `A`. -/
theorem inducedPMF_comp_eq (E : FiniteModel Theta X) (T : X → Y)
    [Fintype Y] [Nonempty Y] {Z : Type z} (A : Y → Z) (theta : Theta) (c : Z) :
    inducedPMF E (fun x ↦ A (T x)) theta c =
      inducedPMF (inducedModel E T) A theta c := by
  classical
  have hL : inducedPMF E (fun x ↦ A (T x)) theta c
      = ∑ x : X, if A (T x) = c then E.pmf theta x else 0 := by
    rw [inducedPMF, Finset.sum_filter]
  have hR : inducedPMF (inducedModel E T) A theta c
      = ∑ y : Y, if A y = c then inducedPMF E T theta y else 0 := by
    rw [inducedPMF, Finset.sum_filter]
    rfl
  have hfib : ∀ y : Y, inducedPMF E T theta y
      = ∑ x : X, if T x = y then E.pmf theta x else 0 := by
    intro y
    rw [inducedPMF, Finset.sum_filter]
  rw [hL, hR]
  simp only [hfib]
  have hR2 : (∑ y : Y, if A y = c then
        (∑ x : X, if T x = y then E.pmf theta x else 0) else 0)
      = ∑ y : Y, ∑ x : X,
        (if A y = c then (if T x = y then E.pmf theta x else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : A y = c <;> simp [h]
  rw [hR2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hsingle : (∑ y : Y,
        (if A y = c then (if T x = y then E.pmf theta x else 0) else 0))
      = (if A (T x) = c then E.pmf theta x else 0) :=
    (Finset.sum_eq_single (s := (Finset.univ : Finset Y)) (T x)
      (fun y _ hy => by
        have h' : T x ≠ y := fun h => hy h.symm
        simp [h'])
      (fun h => absurd (Finset.mem_univ (T x)) h)).trans (by simp)
  exact hsingle.symm

/-- **La ancillaridad se transporta por composición con una estadística.** -/
theorem ancillary_comp_induced (E : FiniteModel Theta X) (T : X → Y)
    [Fintype Y] [Nonempty Y] {Z : Type z} (A : Y → Z)
    (hA : Ancillary (inducedModel E T) A) :
    Ancillary E (fun x ↦ A (T x)) := by
  intro theta psi c
  rw [inducedPMF_comp_eq E T A theta c, inducedPMF_comp_eq E T A psi c]
  exact hA theta psi c

/-- **La laminar del modelo inducido, compuesta con la mss, es ancillaria en el modelo
original.** Es el puente que permite leer la condicionalidad de `SC_red` como una
condicionalidad genuina de `E` sobre un ancillario. -/
theorem ancillary_laminalCell_induced (E : FiniteModel Theta X) (T : X → Y)
    [Fintype Y] [Nonempty Y] :
    Ancillary E (fun x ↦ ReducedStable.laminalCell (inducedModel E T) (T x)) :=
  ancillary_comp_induced E T _ (EF.laminalCell_minimalAncillary (inducedModel E T)).1

/-- La masa de la celda laminar observada del modelo inducido, vista en el modelo
original: es la masa inducida de la celda, y por tanto es libre de parámetro. -/
theorem eventMass_induced_laminalCell (E : FiniteModel Theta X) (T : X → Y)
    [Fintype Y] [Nonempty Y] (x : X) (theta psi : Theta) :
    inducedPMF E (fun x ↦ ReducedStable.laminalCell (inducedModel E T) (T x)) theta
        (ReducedStable.laminalCell (inducedModel E T) (T x)) =
      inducedPMF E (fun x ↦ ReducedStable.laminalCell (inducedModel E T) (T x)) psi
        (ReducedStable.laminalCell (inducedModel E T) (T x)) :=
  ancillary_laminalCell_induced E T theta psi _

end M7Comp
end VennDiagrams


/-!
# M8 — Is `C` intrinsic?  A statement-level control on the coded conditionality

`packedFiniteConditionalityRelation` is built from
`finiteDirectionalConditionalityPair`, whose identification clause is a
disjunction: either the stored injection `outcomeCode : Sample → Nat` agrees
along the embedding, or the conditioning statistic is a nontrivial surjective
ancillary selector.  The first disjunct mentions `outcomeCode`, which is *not*
part of the statistical data of an experiment: it is an injective label of the
sample points, stored per packed base.

This file records the consequence.  Two packed bases with the same finite
model, the same sample type and the same observed value, differing only in the
chosen injection, are:

* `S`- and `SC_red`-indistinguishable (those definitions do not mention
  `outcomeCode` at all), and
* **not** conditionality-related (`not_conditionality_of_code_change`),
  although every other clause of `finiteDirectionalConditionalityPair` holds
  with `embed = id` and the constant ancillary (`blind_clauses_hold`).

So the only failing clause is the code-identification disjunct.  The relation
`C` of the packed atlas is therefore a relation on *coded representations*,
not on inference bases.  The upper-bound results are unaffected (a narrower
`C` makes `C ⊆ L` and `C̄ = L` stronger), but statements that use `C` to
separate relations — in particular the comparison with Evans–Frangakis'
`SC ⊆ C` — must be read on the coded universe.

Sample model (no nontrivial ancillary event, so there is no selector escape):
`pmf 0 = (1/4, 3/4)`, `pmf 1 = (3/4, 1/4)`.
-/

open Finset Classical
open scoped BigOperators

namespace VennDiagrams
namespace CodeSensitivity

attribute [local instance] PackedFiniteInferenceBase.sampleFintype
  PackedFiniteInferenceBase.sampleNonempty

/-- Two-point, two-parameter model with a full-support and non-ancillary
coordinate: `(1/4, 3/4)` against `(3/4, 1/4)`. -/
noncomputable def pmf : Fin 2 → Fin 2 → ℝ :=
  fun θ x => if θ = 0 then (if x = 0 then 1 / 4 else 3 / 4)
    else (if x = 0 then 3 / 4 else 1 / 4)

theorem pmf_nonneg : ∀ θ x, 0 ≤ pmf θ x := by
  intro θ x
  fin_cases θ <;> fin_cases x <;> norm_num [pmf]

theorem pmf_sum_one : ∀ θ, ∑ x, pmf θ x = 1 := by
  intro θ
  fin_cases θ <;> rw [Fin.sum_univ_two] <;> norm_num [pmf]

noncomputable def model : FiniteModel (Fin 2) (Fin 2) where
  pmf := pmf
  pmf_nonneg := pmf_nonneg
  pmf_sum_one := pmf_sum_one

theorem strictly_positive : ∀ θ x, 0 < model.pmf θ x := by
  intro θ x
  fin_cases θ <;> fin_cases x <;> norm_num [model, pmf]

theorem all_effective : ∀ x, x ∈ effectiveSupport model :=
  fun x => ⟨Classical.choice inferInstance, strictly_positive _ x⟩

/-- The only ancillary events of the model are `∅` and `univ`: both
singletons have parameter-dependent mass. -/
theorem ancillaryEvent_eq_empty_or_univ {s : Finset (Fin 2)}
    (hs : ReducedStable.AncillaryEvent model s) : s = ∅ ∨ s = univ := by
  classical
  by_cases h0 : (0 : Fin 2) ∈ s
  · by_cases h1 : (1 : Fin 2) ∈ s
    · right
      ext x
      fin_cases x <;> simp [h0, h1]
    · left
      have hsin : s = {0} := by
        ext x
        fin_cases x <;> simp [h0, h1]
      exfalso
      have hmass := hs 0 1
      rw [hsin] at hmass
      simp [ReducedStable.eventMass, model, pmf] at hmass
      norm_num at hmass
  · by_cases h1 : (1 : Fin 2) ∈ s
    · left
      have hsin : s = {1} := by
        ext x
        fin_cases x <;> simp [h0, h1]
      exfalso
      have hmass := hs 0 1
      rw [hsin] at hmass
      simp [ReducedStable.eventMass, model, pmf] at hmass
      norm_num at hmass
    · left
      ext x
      fin_cases x <;> simp [h0, h1]

/-- Any ancillary statistic on the model has subsingleton codomain: if
`A 0 ≠ A 1` then the fibre of `A 0` is `{0}`, whose mass depends on the
parameter. -/
theorem ancillary_subsingleton_codomain {Y : Type} (A : Fin 2 → Y)
    (hA : Ancillary model A) (hsurj : Function.Surjective A) : Subsingleton Y := by
  classical
  have hconst : ∀ x, A x = A 0 := by
    intro x
    fin_cases x
    · rfl
    · show A 1 = A 0
      by_contra hne
      have hfib0 : univ.filter (fun y : Fin 2 => A y = A 0) = {(0 : Fin 2)} := by
        ext y
        fin_cases y
        · simp
        · simp [hne]
      have hmass := hA 0 1 (A 0)
      have hleft : inducedPMF model A 0 (A 0) = 1 / 4 := by
        simp [inducedPMF, hfib0, model, pmf]
      have hright : inducedPMF model A 1 (A 0) = 3 / 4 := by
        simp [inducedPMF, hfib0, model, pmf]
      rw [hleft, hright] at hmass
      norm_num at hmass
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj a
  obtain ⟨y, rfl⟩ := hsurj b
  rw [hconst x, hconst y]

/-- A packed base for `model` with an arbitrary injective outcome code. -/
@[reducible] noncomputable def packedWithCode (c : Fin 2 → Nat)
    (hc : Function.Injective c) :
    PackedFiniteInferenceBase.{0, 0} (Fin 2) where
  Sample := Fin 2
  sampleFintype := inferInstance
  sampleNonempty := inferInstance
  outcomeCode := c
  outcomeCode_injective := hc
  model := model
  outcome := 0
  outcome_effective := all_effective 0
  all_outcomes_effective := all_effective

/-- Base `A`: code `x ↦ x`. -/
@[reducible] noncomputable def packedA : PackedFiniteInferenceBase.{0, 0} (Fin 2) :=
  packedWithCode (fun x => x.val) (fun _ _ h => Fin.ext h)

/-- Base `B`: the same experiment with the shifted code `x ↦ x + 5`, still
injective. -/
@[reducible] noncomputable def packedB : PackedFiniteInferenceBase.{0, 0} (Fin 2) :=
  packedWithCode (fun x => x.val + 5) (by
    intro a b hab
    simp only at hab
    exact Fin.ext (by omega))

@[simp] theorem packedA_model : packedA.model = model := rfl
@[simp] theorem packedB_model : packedB.model = model := rfl
@[simp] theorem packedA_outcome : packedA.outcome = (0 : Fin 2) := rfl
@[simp] theorem packedB_outcome : packedB.outcome = (0 : Fin 2) := rfl
@[simp] theorem packedA_code : packedA.outcomeCode = (fun x : Fin 2 => x.val) := rfl
@[simp] theorem packedB_code : packedB.outcomeCode = (fun x : Fin 2 => x.val + 5) := rfl

/-- `S` and `SC_red` use only the model, the sample type and the observed
value; these coincide for `packedA` and `packedB`. -/
theorem same_experimental_data :
    packedA.model = packedB.model ∧ packedA.outcome = packedB.outcome :=
  ⟨rfl, rfl⟩

/-- **The conditionality relation is code-sensitive.**  Two packed bases that
carry the same finite model and the same observed value, and differ only in
the injective code of sample points, are not conditionality-related. -/
theorem not_conditionality_of_code_change :
    ¬ packedFiniteConditionalityRelation.{0, 0} packedA packedB := by
  rintro (h | h)
  · obtain ⟨A₀, A, embed, hA, hpos, hinj, hid, hfib, hobs, hcond⟩ := h
    rcases hid with hcode | ⟨hntriv, hsurj⟩
    · have hobs' : embed packedB.outcome = packedA.outcome := hobs
      have h0 := hcode packedB.outcome
      rw [hobs'] at h0
      simp at h0
    · obtain ⟨a, b, hab⟩ := hntriv.exists_pair_ne
      have hsub : Subsingleton A₀ :=
        ancillary_subsingleton_codomain A hA hsurj
      exact hab (hsub.allEq a b)
  · obtain ⟨A₀, A, embed, hA, hpos, hinj, hid, hfib, hobs, hcond⟩ := h
    rcases hid with hcode | ⟨hntriv, hsurj⟩
    · have hobs' : embed packedA.outcome = packedB.outcome := hobs
      have h0 := hcode packedA.outcome
      rw [hobs'] at h0
      simp at h0
    · obtain ⟨a, b, hab⟩ := hntriv.exists_pair_ne
      have hsub : Subsingleton A₀ :=
        ancillary_subsingleton_codomain A hA hsurj
      exact hab (hsub.allEq a b)

/-- **Every other clause of the conditionality definition holds.**  Taking the
constant ancillary and `embed = id`, all clauses of
`finiteDirectionalConditionalityPair` hold for the pair `(packedA, packedB)`
except the code-identification disjunct.  Hence the failure isolated above is
exactly the code clause, not a statistical dissimilarity. -/
theorem blind_clauses_hold :
    ∃ (A₀ : Type) (A : packedA.Sample → A₀) (embed : packedB.Sample → packedA.Sample),
      Ancillary packedA.model A ∧
      (∀ θ, 0 < inducedPMF packedA.model A θ (A packedA.outcome)) ∧
      Function.Injective embed ∧
      (∀ y₁, A y₁ = A packedA.outcome ↔ ∃ y₂, embed y₂ = y₁) ∧
      embed packedB.outcome = packedA.outcome ∧
      (∀ θ y₂, packedB.model.pmf θ y₂ =
        packedA.model.pmf θ (embed y₂) /
          inducedPMF packedA.model A θ (A packedA.outcome)) := by
  refine ⟨PUnit, fun _ => PUnit.unit, id, ?_, ?_, fun _ _ h => h, ?_, rfl, ?_⟩
  · exact ancillary_const packedA.model PUnit.unit
  · intro θ
    rw [inducedPMF_const_eq packedA.model PUnit.unit PUnit.unit θ rfl]
    norm_num
  · intro y₁
    simp
  · intro θ y₂
    rw [inducedPMF_const_eq packedA.model PUnit.unit PUnit.unit θ rfl]
    simp

/-- The same base is conditionality-related to itself: reflexivity is not in
question, only invariance under the choice of code. -/
theorem conditionality_self : packedFiniteConditionalityRelation.{0, 0} packedA packedA :=
  packedFiniteConditionalityRelation_reflexive packedA

#print axioms VennDiagrams.CodeSensitivity.ancillaryEvent_eq_empty_or_univ
#print axioms VennDiagrams.CodeSensitivity.ancillary_subsingleton_codomain
#print axioms VennDiagrams.CodeSensitivity.not_conditionality_of_code_change
#print axioms VennDiagrams.CodeSensitivity.blind_clauses_hold

end CodeSensitivity
end VennDiagrams


/-!
# M8 — Strict positivity of the S18 separation witness

Independent complement of `LimitCases.lean`: the `S ⊊ SC_red` witness of S18
is strictly positive in *both* parameter rows, so the separation does not rely
on zero masses and lives in the strictly positive subclass of the packed
universe (`packedOfStrictlyPositive`).
-/

open Finset Classical
open scoped BigOperators

namespace VennDiagrams

/-! ## The S18 witness is strictly positive -/

namespace StrictnessSC

/-- Both pmfs of the `S ⊊ SC_red` witness are strictly positive on all four
sample points, for both parameter values. -/
theorem modelI_strictly_positive : ∀ theta x, 0 < modelI.pmf theta x := by
  intro theta x
  fin_cases theta <;> fin_cases x <;> simp [aI, bI]

theorem modelJ_strictly_positive : ∀ theta x, 0 < modelJ.pmf theta x := by
  intro theta x
  fin_cases theta <;> fin_cases x <;> simp [aJ, bJ]

/-- **The `S ⊊ SC_red` separation does not need zero masses.**  The S18
witnesses are strictly positive and therefore live in the packed universe
through the strict-positivity bridge of this file. -/
theorem strictly_positive_S_ne_SCred :
    (∀ theta x, 0 < modelI.pmf theta x) ∧ (∀ theta x, 0 < modelJ.pmf theta x) ∧
      packedFiniteReducedStableConditionalityRelation.{0, 0} packedI packedJ ∧
      ¬ packedFiniteSufficiencyRelation.{0, 0} packedI packedJ :=
  ⟨modelI_strictly_positive, modelJ_strictly_positive, SCred_IJ, not_S_IJ⟩

end StrictnessSC


#print axioms VennDiagrams.StrictnessSC.strictly_positive_S_ne_SCred

end VennDiagrams
