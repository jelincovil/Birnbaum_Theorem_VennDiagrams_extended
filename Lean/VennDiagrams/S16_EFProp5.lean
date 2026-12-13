import VennDiagrams.S15_EFNoReduction

/-!
# Evans--Frangakis (2023), Proposition 5: the conditional bases are sufficient

Evans and Frangakis (2023, Proposition 5): if two inference bases are related
by stable conditionality `SC`, then their *conditional* inference bases — the
minimal sufficient statistic conditioned on the observed laminal cell — are
related by sufficiency `S`.

In the repository's packed universe this says: the data witnessing
`packedFiniteReducedStableConditionalityRelation` (two genuinely minimal
sufficient statistics, the relabelling of their ranges, the pointwise equality
of the laminal conditional mass functions, and the matching observed values)
produce two packed conditional inference bases that are related by
`packedFiniteSufficiencyRelation`.  The statistics used there are the
identities of the cell subtypes, which are minimal sufficient by
`cellModel_identity_minimalSufficient` and
`inducedModel_identity_minimalSufficient`.
-/

set_option linter.unusedSectionVars false

open Finset Classical
open scoped BigOperators

namespace VennDiagrams
namespace EF

universe u v

attribute [local instance] PackedFiniteInferenceBase.sampleFintype
  PackedFiniteInferenceBase.sampleNonempty PackedFiniteStatistic.codomainFintype
  PackedFiniteStatistic.codomainNonempty

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]

/-! ## The laminal cell subtype as a packed inference base -/

/-- The conditional inference base of a packed base after reduction by `T`:
the laminal cell of the observed value of `T` inside the experiment induced by
`T`, as a packed inference base (so every one of its outcomes is effective). -/
noncomputable def cellBase {I : PackedFiniteInferenceBase.{u, v} Theta}
    (T : PackedFiniteStatistic I) : PackedFiniteInferenceBase.{u, v} Theta := by
  classical
  letI : Fintype I.Sample := I.sampleFintype
  letI : Nonempty I.Sample := I.sampleNonempty
  letI : Fintype T.Codomain := T.codomainFintype
  letI : Nonempty T.Codomain := T.codomainNonempty
  letI : Fintype (Cell T.inducedModel (T.statistic I.outcome)) := inferInstance
  letI : Nonempty (Cell T.inducedModel (T.statistic I.outcome)) :=
    cellNonempty T.inducedModel (T.statistic I.outcome)
  exact
    { Sample := Cell T.inducedModel (T.statistic I.outcome)
      sampleFintype := inferInstance
      sampleNonempty := inferInstance
      outcomeCode := fun y ↦ (Fintype.equivFin _ y).val
      outcomeCode_injective := fun a b hab ↦
        (Fintype.equivFin (Cell T.inducedModel (T.statistic I.outcome))).injective
          (Fin.val_injective hab)
      model := cellModel T.inducedModel
        (PackedFiniteStatistic.inducedModel_all_effective T)
        (T.statistic I.outcome)
      outcome := ⟨T.statistic I.outcome, ReducedStable.mem_laminalCell_self _ _⟩
      outcome_effective := cellModel_all_effective T.inducedModel
        (PackedFiniteStatistic.inducedModel_all_effective T) (T.statistic I.outcome) _
      all_outcomes_effective := cellModel_all_effective T.inducedModel
        (PackedFiniteStatistic.inducedModel_all_effective T) (T.statistic I.outcome) }

/-! ## Cells as the support of the conditional mass function -/

/-- A point belongs to its laminal cell exactly when some parameter value gives
it positive conditional mass.  This transports cell membership across the
relabelling of an `SC` witness. -/
theorem mem_laminalCell_iff_exists_pos_conditional {X : Type v} [Fintype X]
    [Nonempty X] (E : FiniteModel Theta X) (hall : ∀ x, x ∈ effectiveSupport E)
    (x₀ y : X) :
    y ∈ ReducedStable.laminalCell E x₀ ↔
      ∃ theta : Theta, 0 < ReducedStable.laminalConditionalPMF E x₀ theta y := by
  classical
  constructor
  · intro hy
    obtain ⟨theta, htheta⟩ := hall y
    refine ⟨theta, ?_⟩
    rw [ReducedStable.laminalConditionalPMF]
    simp only [if_pos hy]
    exact div_pos htheta (ReducedStable.laminalCell_mass_pos E hall x₀ theta)
  · rintro ⟨theta, htheta⟩
    by_contra hy
    rw [ReducedStable.laminalConditionalPMF] at htheta
    simp only [if_neg hy] at htheta
    exact lt_irrefl _ htheta

/-- The identity is a minimal sufficient statistic of the model induced by it. -/
theorem inducedPMF_id {X : Type v} [Fintype X] [Nonempty X]
    (E : FiniteModel Theta X) (theta : Theta) (y : X) :
    inducedPMF E id theta y = E.pmf theta y := by
  classical
  unfold inducedPMF
  rw [show Finset.univ.filter (fun x : X ↦ id x = y) = {y} from by
    ext x
    simp]
  simp

/-! ## Identity statistics and exact relabellings -/

/-- The identity, bundled as a packed statistic on any packed finite
inference base. -/
noncomputable def identityStatistic (I : PackedFiniteInferenceBase.{u, v} Theta) :
    PackedFiniteStatistic I where
  Codomain := I.Sample
  codomainFintype := I.sampleFintype
  codomainNonempty := I.sampleNonempty
  statistic := id
  statistic_surjective := Function.surjective_id

/-- An exact relabelling of two effective experiments whose identities are
minimal sufficient witnesses `S`.  This helper keeps the model-level
calculations separate from the packaging in Proposition 5. -/
theorem packedFiniteSufficiencyRelation_of_exact_equiv_identity
    (I J : PackedFiniteInferenceBase.{u, v} Theta) (h : J.Sample ≃ I.Sample)
    (hmass : ∀ theta y, I.model.pmf theta (h y) = J.model.pmf theta y)
    (hobserved : I.outcome = h J.outcome)
    (hmin₁ : FiniteMinimalSufficient I.model id)
    (hmin₂ : FiniteMinimalSufficient J.model id) :
    packedFiniteSufficiencyRelation I J := by
  letI : Fintype I.Sample := I.sampleFintype
  letI : Nonempty I.Sample := I.sampleNonempty
  letI : Fintype J.Sample := J.sampleFintype
  letI : Nonempty J.Sample := J.sampleNonempty
  refine ⟨identityStatistic I, identityStatistic J, h, hmin₁, hmin₂, ?_, hobserved⟩
  intro theta y
  change inducedPMF I.model id theta (h y) = inducedPMF J.model id theta y
  rw [inducedPMF_id, inducedPMF_id]
  exact hmass theta y

/-- After minimal-sufficient reduction and laminal conditioning, the identity
of the cell is minimal sufficient. -/
theorem cellBase_identity_minimalSufficient
    {I : PackedFiniteInferenceBase.{u, v} Theta}
    (T : PackedFiniteStatistic I)
    (hT : FiniteMinimalSufficient I.model T.statistic) :
    FiniteMinimalSufficient (cellBase T).model id := by
  letI : Fintype I.Sample := I.sampleFintype
  letI : Nonempty I.Sample := I.sampleNonempty
  letI : Fintype T.Codomain := T.codomainFintype
  letI : Nonempty T.Codomain := T.codomainNonempty
  exact cellModel_identity_minimalSufficient T.inducedModel
    T.inducedModel_all_effective
    (inducedModel_identity_minimalSufficient I.model I.all_outcomes_effective
      T.statistic_surjective hT) _

/-! ## Transport of laminal cells across an `SC_red` witness -/

/-- The conditional support characterisation transports laminal-cell
membership through the bijection supplied by `SC_red`. -/
theorem mem_laminalCell_map_iff
    {I J : PackedFiniteInferenceBase.{u, v} Theta}
    {T₁ : PackedFiniteStatistic I} {T₂ : PackedFiniteStatistic J}
    (h : T₂.Codomain ≃ T₁.Codomain)
    (hlam : ∀ theta y,
      ReducedStable.laminalConditionalPMF T₁.inducedModel
          (T₁.statistic I.outcome) theta (h y) =
        ReducedStable.laminalConditionalPMF T₂.inducedModel
          (T₂.statistic J.outcome) theta y)
    {y : T₂.Codomain} :
    h y ∈ ReducedStable.laminalCell T₁.inducedModel
        (T₁.statistic I.outcome) ↔
      y ∈ ReducedStable.laminalCell T₂.inducedModel
        (T₂.statistic J.outcome) := by
  letI : Fintype T₁.Codomain := T₁.codomainFintype
  letI : Nonempty T₁.Codomain := T₁.codomainNonempty
  letI : Fintype T₂.Codomain := T₂.codomainFintype
  letI : Nonempty T₂.Codomain := T₂.codomainNonempty
  rw [mem_laminalCell_iff_exists_pos_conditional
      T₁.inducedModel T₁.inducedModel_all_effective,
    mem_laminalCell_iff_exists_pos_conditional
      T₂.inducedModel T₂.inducedModel_all_effective]
  constructor
  · rintro ⟨theta, htheta⟩
    exact ⟨theta, by rwa [← hlam theta y]⟩
  · rintro ⟨theta, htheta⟩
    refine ⟨theta, ?_⟩
    rwa [hlam theta y]

/-- The two observed laminal cells induced by an `SC_red` witness are in
bijection by restriction of its statistic relabelling. -/
noncomputable def cellRelabel
    {I J : PackedFiniteInferenceBase.{u, v} Theta}
    {T₁ : PackedFiniteStatistic I} {T₂ : PackedFiniteStatistic J}
    (h : T₂.Codomain ≃ T₁.Codomain)
    (hlam : ∀ theta y,
      ReducedStable.laminalConditionalPMF T₁.inducedModel
          (T₁.statistic I.outcome) theta (h y) =
        ReducedStable.laminalConditionalPMF T₂.inducedModel
          (T₂.statistic J.outcome) theta y) :
    Cell T₂.inducedModel (T₂.statistic J.outcome) ≃
      Cell T₁.inducedModel (T₁.statistic I.outcome) where
  toFun y := ⟨h y.1, (mem_laminalCell_map_iff h hlam).2 y.2⟩
  invFun x := ⟨h.symm x.1, by
    have hx := (mem_laminalCell_map_iff h hlam (y := h.symm x.1)).1
      (by simpa using x.2)
    simpa using hx⟩
  left_inv y := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

/-! ## Proposition 5 assembly -/

/-- **Evans--Frangakis (2023), Proposition 5, witness-level form.**  The data
of an `SC_red` witness make the two conditional cell bases sufficient-equivalent. -/
theorem cellBase_sufficiency_of_reducedStable_witness
    {I J : PackedFiniteInferenceBase.{u, v} Theta}
    (T₁ : PackedFiniteStatistic I) (T₂ : PackedFiniteStatistic J)
    (h : T₂.Codomain ≃ T₁.Codomain)
    (hmin₁ : FiniteMinimalSufficient I.model T₁.statistic)
    (hmin₂ : FiniteMinimalSufficient J.model T₂.statistic)
    (hlam : ∀ theta y,
      ReducedStable.laminalConditionalPMF T₁.inducedModel
          (T₁.statistic I.outcome) theta (h y) =
        ReducedStable.laminalConditionalPMF T₂.inducedModel
          (T₂.statistic J.outcome) theta y)
    (hobserved : T₁.statistic I.outcome = h (T₂.statistic J.outcome)) :
    packedFiniteSufficiencyRelation (cellBase T₁) (cellBase T₂) := by
  refine packedFiniteSufficiencyRelation_of_exact_equiv_identity
    (cellBase T₁) (cellBase T₂) (cellRelabel h hlam) ?_ ?_
    (cellBase_identity_minimalSufficient T₁ hmin₁)
    (cellBase_identity_minimalSufficient T₂ hmin₂)
  · intro theta y
    exact hlam theta y.1
  · exact Subtype.ext hobserved

/-- **Evans--Frangakis (2023), Proposition 5.**  Reduced-first stable
conditionality implies sufficiency of the conditional inference bases selected
by its minimal-sufficient statistics and relabelling. -/
theorem evans_frangakis_proposition5
    {I J : PackedFiniteInferenceBase.{u, v} Theta}
    (hSC : packedFiniteReducedStableConditionalityRelation I J) :
    ∃ (T₁ : PackedFiniteStatistic I) (T₂ : PackedFiniteStatistic J)
      (_h : T₂.Codomain ≃ T₁.Codomain),
      packedFiniteSufficiencyRelation (cellBase T₁) (cellBase T₂) := by
  rcases hSC with ⟨T₁, T₂, h, hmin₁, hmin₂, hlam, hobserved⟩
  exact ⟨T₁, T₂, h,
    cellBase_sufficiency_of_reducedStable_witness T₁ T₂ h hmin₁ hmin₂ hlam hobserved⟩


end EF
end VennDiagrams


