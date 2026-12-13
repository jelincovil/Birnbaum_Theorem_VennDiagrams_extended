import VennDiagrams.S07_ReducedStableClosure
import VennDiagrams.S08_WeakChainCore
import VennDiagrams.S09_WeakRelations
import VennDiagrams.S16_EFProp5
import VennDiagrams.S17_ReducedStableStrictness
import VennDiagrams.S18_SufficiencyStrictness

/-!
# Unified evidence atlas and Evans--Frangakis functional evidence

This module has two distinct goals.  First, it collects the closure and
preserving-class results already proved for the packed relations and for the
weak thesis relations.  Second, it defines `EvMS` and `EvSC` as composable
functions on sufficiency classes.  Evans--Frangakis specify their evidence
presentations only up to bijective relabelling, so these classes are the
appropriate common codomain; literal equality of separately packed structures
would be a stronger and different claim.
-/

open Finset Classical
open scoped BigOperators

namespace VennDiagrams

universe u v w

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]

attribute [local instance] PackedFiniteInferenceBase.sampleFintype
  PackedFiniteInferenceBase.sampleNonempty PackedFiniteStatistic.codomainFintype
  PackedFiniteStatistic.codomainNonempty

namespace EF

/-- The minimal-sufficient reduction selected by a packed statistic, equipped
with an arbitrary injective natural code for its finite sample type. -/
noncomputable def reducedBase {I : PackedFiniteInferenceBase.{u, v} Theta}
    (T : PackedFiniteStatistic I) : PackedFiniteInferenceBase.{u, v} Theta := by
  classical
  letI : Fintype T.Codomain := T.codomainFintype
  letI : Nonempty T.Codomain := T.codomainNonempty
  exact
    { Sample := T.Codomain
      sampleFintype := inferInstance
      sampleNonempty := inferInstance
      outcomeCode := fun y ↦ (Fintype.equivFin _ y).val
      outcomeCode_injective := fun a b hab ↦
        (Fintype.equivFin T.Codomain).injective (Fin.val_injective hab)
      model := T.inducedModel
      outcome := T.statistic I.outcome
      outcome_effective := T.inducedModel_all_effective _
      all_outcomes_effective := T.inducedModel_all_effective }

/-- Reduction by a genuinely minimal sufficient statistic is
sufficiency-equivalent to the original base. -/
theorem packedFiniteSufficiencyRelation_reducedBase
    {I : PackedFiniteInferenceBase.{u, v} Theta}
    (T : PackedFiniteStatistic I)
    (hT : FiniteMinimalSufficient I.model T.statistic) :
    packedFiniteSufficiencyRelation I (reducedBase T) := by
  letI : Fintype I.Sample := I.sampleFintype
  letI : Nonempty I.Sample := I.sampleNonempty
  letI : Fintype T.Codomain := T.codomainFintype
  letI : Nonempty T.Codomain := T.codomainNonempty
  refine ⟨T, identityStatistic (reducedBase T), Equiv.refl _, hT, ?_, ?_, rfl⟩
  · exact inducedModel_identity_minimalSufficient I.model I.all_outcomes_effective
      T.statistic_surjective hT
  · intro theta y
    change T.inducedModel.pmf theta y = inducedPMF T.inducedModel id theta y
    rw [inducedPMF_id]

/-- Changing the minimal-sufficient statistic before laminal conditioning does
not change the sufficiency class of `cellBase`. -/
theorem cellBase_sufficiency_of_two_minimal
    {I : PackedFiniteInferenceBase.{u, v} Theta}
    (T U : PackedFiniteStatistic I)
    (hT : FiniteMinimalSufficient I.model T.statistic)
    (hU : FiniteMinimalSufficient I.model U.statistic) :
    packedFiniteSufficiencyRelation (cellBase T) (cellBase U) := by
  obtain ⟨g, hg, hmass⟩ := exists_relabel_of_two_minimal_sufficient
    I.all_outcomes_effective hT hU T.statistic_surjective U.statistic_surjective
  apply cellBase_sufficiency_of_reducedStable_witness T U g hT hU _ (hg I.outcome).symm
  intro theta y
  rw [← hg I.outcome]
  exact ReducedStable.laminalConditionalPMF_equiv
    T.inducedModel U.inducedModel g hmass (U.statistic I.outcome) y theta

/-- The chosen canonical minimal-sufficient reduction of a packed base. -/
noncomputable def evMSBase (I : PackedFiniteInferenceBase.{u, v} Theta) :
    PackedFiniteInferenceBase.{u, v} Theta :=
  reducedBase (packedCanonicalMinimalSufficientStatistic I)

/-- The chosen reduced-first laminal conditional presentation of a packed base. -/
noncomputable def evSCBase (I : PackedFiniteInferenceBase.{u, v} Theta) :
    PackedFiniteInferenceBase.{u, v} Theta :=
  cellBase (packedCanonicalMinimalSufficientStatistic I)

theorem evMSBase_sufficiency (I : PackedFiniteInferenceBase.{u, v} Theta) :
    packedFiniteSufficiencyRelation I (evMSBase I) :=
  packedFiniteSufficiencyRelation_reducedBase _
    (canonicalMinimalSufficient_isFiniteMinimalSufficient
      I.model I.all_outcomes_effective)

theorem evSCBase_sufficiency_congr {I J : PackedFiniteInferenceBase.{u, v} Theta}
    (hS : packedFiniteSufficiencyRelation I J) :
    packedFiniteSufficiencyRelation (evSCBase I) (evSCBase J) := by
  rcases hS with ⟨T, U, h, hminT, hminU, hmass, hobserved⟩
  have hcanonicalT : FiniteMinimalSufficient I.model T.statistic := hminT
  have hcanonicalU : FiniteMinimalSufficient J.model U.statistic := hminU
  have hleft : packedFiniteSufficiencyRelation (evSCBase I) (cellBase T) :=
    cellBase_sufficiency_of_two_minimal _ T
      (canonicalMinimalSufficient_isFiniteMinimalSufficient
        I.model I.all_outcomes_effective) hcanonicalT
  have hmid : packedFiniteSufficiencyRelation (cellBase T) (cellBase U) :=
    cellBase_sufficiency_of_reducedStable_witness T U h hminT hminU
      (fun theta y ↦ by
        rw [hobserved]
        exact ReducedStable.laminalConditionalPMF_equiv
          T.inducedModel U.inducedModel h hmass (U.statistic J.outcome) y theta)
      hobserved
  have hright : packedFiniteSufficiencyRelation (cellBase U) (evSCBase J) :=
    cellBase_sufficiency_of_two_minimal U _
      hcanonicalU (canonicalMinimalSufficient_isFiniteMinimalSufficient
        J.model J.all_outcomes_effective)
  exact packedFiniteSufficiencyRelation_transitive hleft
    (packedFiniteSufficiencyRelation_transitive hmid hright)

/-- The setoid of packed finite inference bases modulo exact sufficiency. -/
def sufficiencySetoid : Setoid (PackedFiniteInferenceBase.{u, v} Theta) where
  r := packedFiniteSufficiencyRelation
  iseqv := packedFiniteSufficiencyRelation_isEquivalence

/-- Evidence presentations up to bijective relabelling, the implicit codomain
of Evans--Frangakis' evidence functions. -/
def EvidenceClass := Quotient (@sufficiencySetoid Theta _ _)

/-- Include a packed base into its evidence class. -/
noncomputable def evidenceClassOf (I : PackedFiniteInferenceBase.{u, v} Theta) :
    EvidenceClass (Theta := Theta) :=
  Quotient.mk (@sufficiencySetoid Theta _ _) I

/-- Minimal-sufficiency evidence as a composable endofunction on evidence
classes. -/
noncomputable def EvMS : EvidenceClass (Theta := Theta) → EvidenceClass (Theta := Theta) :=
  Quotient.lift (fun I ↦ evidenceClassOf (evMSBase I)) (by
    intro I J hIJ
    apply Quotient.sound
    exact packedFiniteSufficiencyRelation_transitive
      (packedFiniteSufficiencyRelation_symmetric (evMSBase_sufficiency I))
      (packedFiniteSufficiencyRelation_transitive hIJ (evMSBase_sufficiency J)))

/-- Stable-conditional evidence as a composable endofunction on evidence
classes.  Proposition 5 is what makes this lift independent of the chosen
representative. -/
noncomputable def EvSC : EvidenceClass (Theta := Theta) → EvidenceClass (Theta := Theta) :=
  Quotient.lift (fun I ↦ evidenceClassOf (evSCBase I)) (by
    intro I J hIJ
    exact @Quotient.sound _ (@sufficiencySetoid Theta _ _) _ _
      (evSCBase_sufficiency_congr hIJ))

/-- **Evans--Frangakis (2023), Proposition 6, first composition.**
Minimal-sufficient reduction after stable conditioning is already the same
evidence class. -/
theorem evSC_eq_evMS_comp_evSC :
    (EvSC (Theta := Theta)) = EvMS ∘ EvSC := by
  funext q
  refine Quotient.inductionOn q ?_
  intro I
  exact @Quotient.sound _ (@sufficiencySetoid Theta _ _) _ _
      (evMSBase_sufficiency (evSCBase I))

/-- **Evans--Frangakis (2023), Proposition 6, second composition.**
Stable conditioning is unchanged by first passing to the minimal-sufficient
evidence class. -/
theorem evSC_eq_evSC_comp_evMS :
    (EvSC (Theta := Theta)) = EvSC ∘ EvMS := by
  funext q
  refine Quotient.inductionOn q ?_
  intro I
  exact @Quotient.sound _ (@sufficiencySetoid Theta _ _) _ _
      (evSCBase_sufficiency_congr (evMSBase_sufficiency I))

end EF

/-! ## The two strictness results -/

/-- At two parameter values, the complete chain of strict inclusions holds.
This is not asserted for a singleton parameter space. -/
theorem packed_strict_atlas_two_parameters :
    packedFiniteSufficiencyRelation.{0, v} (Theta := Fin 2) <
      packedFiniteReducedStableConditionalityRelation.{0, v} (Theta := Fin 2) ∧
    packedFiniteReducedStableConditionalityRelation.{0, v} (Theta := Fin 2) <
      packedFiniteLikelihoodRelation.{0, v} (Theta := Fin 2) := by
  exact ⟨StrictnessSCLift.packedFiniteSufficiencyRelation_lt_reducedStable,
    reducedStable_lt_likelihood (Theta := Fin 2)⟩

/-- The likelihood separation for every nontrivial finite parameter type,
including every sample universe. -/
theorem packed_strict_atlas_nontrivial_parameters
    {Theta : Type u} [Fintype Theta] [Nonempty Theta] [Nontrivial Theta] :
    packedFiniteReducedStableConditionalityRelation.{u, v} (Theta := Theta) <
      packedFiniteLikelihoodRelation.{u, v} (Theta := Theta) :=
  reducedStable_lt_likelihood (Theta := Theta)

/-! ## Unified packed-relation atlas -/

/-- The principal packed-relation identities and inclusions.  Strictness is stated separately above, because its form depends on
the parameter space.  The inclusions here do not presuppose non-singleton parameters. -/
theorem packed_evidence_atlas
    (A : Type w) :
    equivalenceClosure packedFiniteConditionalityRelation =
        packedFiniteLikelihoodRelation.{u, v} (Theta := Theta) ∧
      equivalenceClosure
          (relationUnion packedFiniteConditionalityRelation
            packedFiniteSufficiencyRelation) =
        packedFiniteLikelihoodRelation.{u, v} (Theta := Theta) ∧
      packedFiniteSufficiencyRelation.{u, v} (Theta := Theta) ≤
        packedFiniteReducedStableConditionalityRelation ∧
      packedFiniteReducedStableConditionalityRelation.{u, v} (Theta := Theta) ≤
        packedFiniteLikelihoodRelation ∧
      Equivalence (packedFiniteReducedStableConditionalityRelation.{u, v} (Theta := Theta)) ∧
      equivalenceClosure
          (relationUnion packedFiniteConditionalityRelation
            packedFiniteReducedStableConditionalityRelation) =
        packedFiniteLikelihoodRelation.{u, v} (Theta := Theta) ∧
      preservingClass A (packedFiniteLikelihoodRelation.{u, v} (Theta := Theta)) =
        preservingClass A packedFiniteConditionalityRelation ∩
          preservingClass A packedFiniteReducedStableConditionalityRelation := by
  exact ⟨packedFiniteConditionalityClosure_eq_likelihoodRelation,
    packedFiniteJointClosure_eq_likelihoodRelation,
    packedFiniteSufficiencyRelation_le_reducedStableConditionality,
    packedFiniteReducedStableConditionalityRelation_le_likelihoodRelation,
    packedFiniteReducedStableConditionalityRelation_isEquivalence,
    packedFiniteJointClosure_with_reducedStable_eq_likelihoodRelation,
    preservingClass_likelihood_eq_conditionality_inter_reducedStable A⟩

/-- Adjoining or omitting reflexive pairs does not affect the equivalence
closure of the hierarchical same-chain relation. -/
theorem WeakChain.eqvGen_HW_eq_eqvGen_sameChain
    {α : Type v} (up : α → α → Prop) :
    Relation.EqvGen (WeakChain.HW up) =
      Relation.EqvGen (WeakChain.SameChain up) := by
  apply le_antisymm
  · exact Relation.EqvGen.mono (fun _ _ h ↦ h.1)
  · intro x y hxy
    induction hxy with
    | rel a b hab =>
        by_cases hne : a = b
        · subst hne
          exact Relation.EqvGen.refl a
        · exact Relation.EqvGen.rel a b ⟨hab, hne⟩
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The weak thesis relations and their hierarchical counterparts, including
closure identities and procedure classes for an arbitrary codomain. -/
theorem WeakRelations.weak_evidence_atlas (A : Type w) :
    equivalenceClosure (relationUnion SWrel CWrel) = Lrel.{u, v} (Theta := Theta) ∧
      Relation.EqvGen (WeakChain.HW (fun M N : WBase.{u, v} Theta ↦ CWmix M N)) =
        equivalenceClosure (CWrel.{u, v} (Theta := Theta)) ∧
      preservingClass A (Lrel.{u, v} (Theta := Theta)) =
        preservingClass A (SWrel.{u, v} (Theta := Theta)) ∩
          preservingClass A (CWrel.{u, v} (Theta := Theta)) := by
  refine ⟨closure_SW_CW_eq_L, ?_, preservingClass_L_eq_SW_inter_CW A⟩
  rw [WeakChain.eqvGen_HW_eq_eqvGen_sameChain]
  exact WeakChain.eqvGen_sameChain_eq_eqvGen_weakCond _

/-- Strict inclusions of weak preserving classes use a nonempty codomain;
the equalities in `weak_evidence_atlas` do not. -/
theorem WeakRelations.weak_preservingClass_strict_atlas (A : Type w) [Nonempty A] :
    preservingClass A (Lrel.{u, v} (Theta := Theta)) ⊂
        preservingClass A (SWrel.{u, v} (Theta := Theta)) ∧
      preservingClass A (Lrel.{u, v} (Theta := Theta)) ⊂
        preservingClass A (CWrel.{u, v} (Theta := Theta)) :=
  ⟨preservingClass_L_ssubset_SW A, preservingClass_L_ssubset_CW A⟩

end VennDiagrams
