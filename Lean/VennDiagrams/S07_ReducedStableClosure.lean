import VennDiagrams.S05_SufficiencyConditionality

/-!
# Transitivity of `SC_red` (`packedFiniteReducedStableConditionalityRelation`)

The repository proves that the packed reduced-first stable conditionality
relation `SC_red` is reflexive and symmetric, that sufficiency is included in
it, and that it is not included in direct conditionality. It does not prove
transitivity. This file supplies that proof.

The mathematical content is the following. If `I ~ J` and `J ~ K`, the two
witnesses for the middle experiment `J` are two *genuinely minimal sufficient*
statistics `T₂` and `S₁` of `J.model`. On an effective finite model two
minimal sufficient statistics have the same fibres
(`finiteMinimalSufficient_implies_likelihoodFiberCriterion`), so their
codomains are identified by `relabelSameFibers` and the induced models agree
*exactly* under that identification (`inducedPMF_relabelSameFibers`). The
laminal conditional PMFs therefore transport along that identification
(`ReducedStable.laminalConditionalPMF_equiv`), and the two laminal clauses
compose. The observed-value clause composes by applying the relabelling to the
observed value in the middle experiment.
-/

open Finset Classical
open scoped BigOperators

namespace VennDiagrams

universe u v w

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]

/-- Two genuinely minimal sufficient statistics on the same effective finite
model have the same fibres, hence a canonical identification of their codomains
under which the induced mass functions agree exactly and which carries the
second statistic to the first. -/
theorem exists_relabel_of_two_minimal_sufficient
    {X : Type v} [Fintype X] [Nonempty X]
    {E : FiniteModel Theta X}
    {Y : Type v} {Z : Type v} [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z]
    {T : X → Y} {U : X → Z}
    (hall : ∀ x, x ∈ effectiveSupport E)
    (hT : FiniteMinimalSufficient E T) (hU : FiniteMinimalSufficient E U)
    (hTsurj : Function.Surjective T) (hUsurj : Function.Surjective U) :
    ∃ e : Z ≃ Y,
      (∀ x, e (U x) = T x) ∧
        (∀ theta z, inducedPMF E T theta (e z) = inducedPMF E U theta z) := by
  have hfib : ∀ x y, T x = T y ↔ U x = U y := by
    intro x y
    exact (finiteMinimalSufficient_implies_likelihoodFiberCriterion E T hall hT x y).trans
      ((finiteMinimalSufficient_implies_likelihoodFiberCriterion E U hall hU x y).symm)
  refine ⟨relabelSameFibers T U hTsurj hUsurj hfib, ?_, ?_⟩
  · intro x
    exact relabelSameFibers_apply T U hTsurj hUsurj hfib x
  · intro theta z
    exact inducedPMF_relabelSameFibers E T U hTsurj hUsurj hfib theta z

/-- `SC_red` is transitive. -/
theorem packedFiniteReducedStableConditionalityRelation_transitive
    {Theta : Type u} [Fintype Theta] [Nonempty Theta] :
    Transitive
      (packedFiniteReducedStableConditionalityRelation.{u, v} (Theta := Theta)) := by
  intro I J K hIJ hJK
  letI : Fintype I.Sample := I.sampleFintype
  letI : Nonempty I.Sample := I.sampleNonempty
  letI : Fintype J.Sample := J.sampleFintype
  letI : Nonempty J.Sample := J.sampleNonempty
  letI : Fintype K.Sample := K.sampleFintype
  letI : Nonempty K.Sample := K.sampleNonempty
  rcases hIJ with ⟨Tᵢ, Tⱼ, hIJ, hminᵢ, hminⱼ, hlamIJ, hobsIJ⟩
  rcases hJK with ⟨Uⱼ, Uₖ, hJK, hminUⱼ, hminₖ, hlamJK, hobsJK⟩
  letI : Fintype Tᵢ.Codomain := Tᵢ.codomainFintype
  letI : Nonempty Tᵢ.Codomain := Tᵢ.codomainNonempty
  letI : Fintype Tⱼ.Codomain := Tⱼ.codomainFintype
  letI : Nonempty Tⱼ.Codomain := Tⱼ.codomainNonempty
  letI : Fintype Uⱼ.Codomain := Uⱼ.codomainFintype
  letI : Nonempty Uⱼ.Codomain := Uⱼ.codomainNonempty
  letI : Fintype Uₖ.Codomain := Uₖ.codomainFintype
  letI : Nonempty Uₖ.Codomain := Uₖ.codomainNonempty
  have hfib : ∀ x y, Tⱼ.statistic x = Tⱼ.statistic y ↔
      Uⱼ.statistic x = Uⱼ.statistic y := by
    intro x y
    exact (finiteMinimalSufficient_implies_likelihoodFiberCriterion
        J.model Tⱼ.statistic J.all_outcomes_effective hminⱼ x y).trans
      ((finiteMinimalSufficient_implies_likelihoodFiberCriterion
        J.model Uⱼ.statistic J.all_outcomes_effective hminUⱼ x y).symm)
  let g : Uⱼ.Codomain ≃ Tⱼ.Codomain :=
    relabelSameFibers Tⱼ.statistic Uⱼ.statistic
      Tⱼ.statistic_surjective Uⱼ.statistic_surjective hfib
  have hg : ∀ x, g (Uⱼ.statistic x) = Tⱼ.statistic x := fun x =>
    relabelSameFibers_apply Tⱼ.statistic Uⱼ.statistic
      Tⱼ.statistic_surjective Uⱼ.statistic_surjective hfib x
  have hmassJ : ∀ (theta : Theta) (z : Uⱼ.Codomain),
      Tⱼ.inducedModel.pmf theta (g z) = Uⱼ.inducedModel.pmf theta z := fun theta z =>
    inducedPMF_relabelSameFibers J.model Tⱼ.statistic Uⱼ.statistic
      Tⱼ.statistic_surjective Uⱼ.statistic_surjective hfib theta z
  let h : Uₖ.Codomain ≃ Tᵢ.Codomain := hJK.trans (g.trans hIJ)
  refine ⟨Tᵢ, Uₖ, h, hminᵢ, hminₖ, ?_, ?_⟩
  · intro theta y
    have hstepB : ∀ z : Uⱼ.Codomain,
        ReducedStable.laminalConditionalPMF Tⱼ.inducedModel
            (Tⱼ.statistic J.outcome) theta (g z) =
          ReducedStable.laminalConditionalPMF Uⱼ.inducedModel
            (Uⱼ.statistic J.outcome) theta z := by
      intro z
      have hh := ReducedStable.laminalConditionalPMF_equiv
        (E1 := Tⱼ.inducedModel) (E2 := Uⱼ.inducedModel) g hmassJ
        (Uⱼ.statistic J.outcome) z theta
      rwa [hg J.outcome] at hh
    calc ReducedStable.laminalConditionalPMF Tᵢ.inducedModel
          (Tᵢ.statistic I.outcome) theta (h y)
        = ReducedStable.laminalConditionalPMF Tᵢ.inducedModel
            (Tᵢ.statistic I.outcome) theta (hIJ (g (hJK y))) := by
          simp only [h, Equiv.trans_apply]
      _ = ReducedStable.laminalConditionalPMF Tⱼ.inducedModel
            (Tⱼ.statistic J.outcome) theta (g (hJK y)) := hlamIJ theta (g (hJK y))
      _ = ReducedStable.laminalConditionalPMF Uⱼ.inducedModel
            (Uⱼ.statistic J.outcome) theta (hJK y) := hstepB (hJK y)
      _ = ReducedStable.laminalConditionalPMF Uₖ.inducedModel
            (Uₖ.statistic K.outcome) theta y := hlamJK theta y
  · have hval : h (Uₖ.statistic K.outcome) =
        hIJ (g (hJK (Uₖ.statistic K.outcome))) := by
      simp only [h, Equiv.trans_apply]
    rw [hval, ← hobsJK, hg J.outcome]
    exact hobsIJ

/-- `SC_red` is an equivalence relation on packed finite inference bases: the
repository's reflexivity and symmetry plus the transitivity proved above. -/
theorem packedFiniteReducedStableConditionalityRelation_isEquivalence
    {Theta : Type u} [Fintype Theta] [Nonempty Theta] :
    Equivalence
      (packedFiniteReducedStableConditionalityRelation.{u, v} (Theta := Theta)) :=
  ⟨packedFiniteReducedStableConditionalityRelation_reflexive,
    fun h => packedFiniteReducedStableConditionalityRelation_symmetric h,
    fun h₁ h₂ => packedFiniteReducedStableConditionalityRelation_transitive h₁ h₂⟩

/-- `SC_red` is contained in the likelihood relation.

This is not immediate from the definition: the existential clause of `SC_red`
identifies the two minimal sufficient statistics only through their *laminal
conditional* PMFs at the observed cell, not through their full induced mass
functions. The step that closes the gap is exactly the laminal machinery: a
laminal cell is ancillary (`laminalCell_ancillary`), so the mass of the
observed laminal cell in each reduced experiment is a positive constant in the
parameter (`laminalCell_mass_pos`), and the observed induced mass is that
constant times the observed laminal conditional mass. The two constants are
absorbed into the proportionality factor. -/
theorem packedFiniteReducedStableConditionalityRelation_le_likelihoodRelation
    {Theta : Type u} [Fintype Theta] [Nonempty Theta] :
    packedFiniteReducedStableConditionalityRelation.{u, v} (Theta := Theta) ≤
      packedFiniteLikelihoodRelation.{u, v} (Theta := Theta) := by
  intro I J hSC
  letI : Fintype I.Sample := I.sampleFintype
  letI : Nonempty I.Sample := I.sampleNonempty
  letI : Fintype J.Sample := J.sampleFintype
  letI : Nonempty J.Sample := J.sampleNonempty
  rcases hSC with ⟨T₁, T₂, h, hmin₁, hmin₂, hlam, hobserved⟩
  letI : Fintype T₁.Codomain := T₁.codomainFintype
  letI : Nonempty T₁.Codomain := T₁.codomainNonempty
  letI : Fintype T₂.Codomain := T₂.codomainFintype
  letI : Nonempty T₂.Codomain := T₂.codomainNonempty
  have hcriterion₁ :=
    finiteMinimalSufficient_implies_likelihoodFiberCriterion
      I.model T₁.statistic I.all_outcomes_effective hmin₁
  have hcriterion₂ :=
    finiteMinimalSufficient_implies_likelihoodFiberCriterion
      J.model T₂.statistic J.all_outcomes_effective hmin₂
  have hI := Evans2013Construction.observed_likelihood_proportional_induced_of_likelihoodFiberCriterion
    I.model T₁.statistic hcriterion₁ I.outcome
  have hJ := Evans2013Construction.observed_likelihood_proportional_induced_of_likelihoodFiberCriterion
    J.model T₂.statistic hcriterion₂ J.outcome
  have hall₁ : ∀ y, y ∈ effectiveSupport T₁.inducedModel :=
    T₁.inducedModel_all_effective
  have hall₂ : ∀ y, y ∈ effectiveSupport T₂.inducedModel :=
    T₂.inducedModel_all_effective
  have hcellpos₁ : ∀ θ, 0 < ReducedStable.eventMass T₁.inducedModel θ
      (ReducedStable.laminalCell T₁.inducedModel (T₁.statistic I.outcome)) :=
    fun θ => ReducedStable.laminalCell_mass_pos T₁.inducedModel hall₁ _ θ
  have hcellpos₂ : ∀ θ, 0 < ReducedStable.eventMass T₂.inducedModel θ
      (ReducedStable.laminalCell T₂.inducedModel (T₂.statistic J.outcome)) :=
    fun θ => ReducedStable.laminalCell_mass_pos T₂.inducedModel hall₂ _ θ
  have hpmf₁ : ∀ θ, T₁.inducedModel.pmf θ (T₁.statistic I.outcome) =
      ReducedStable.eventMass T₁.inducedModel θ
          (ReducedStable.laminalCell T₁.inducedModel (T₁.statistic I.outcome)) *
        ReducedStable.laminalConditionalPMF T₁.inducedModel
          (T₁.statistic I.outcome) θ (T₁.statistic I.outcome) := by
    intro θ
    have hne : ReducedStable.eventMass T₁.inducedModel θ
        (ReducedStable.laminalCell T₁.inducedModel (T₁.statistic I.outcome)) ≠ 0 :=
      ne_of_gt (hcellpos₁ θ)
    simp only [ReducedStable.laminalConditionalPMF,
      ReducedStable.mem_laminalCell_self, if_true]
    field_simp
  have hpmf₂ : ∀ θ, T₂.inducedModel.pmf θ (T₂.statistic J.outcome) =
      ReducedStable.eventMass T₂.inducedModel θ
          (ReducedStable.laminalCell T₂.inducedModel (T₂.statistic J.outcome)) *
        ReducedStable.laminalConditionalPMF T₂.inducedModel
          (T₂.statistic J.outcome) θ (T₂.statistic J.outcome) := by
    intro θ
    have hne : ReducedStable.eventMass T₂.inducedModel θ
        (ReducedStable.laminalCell T₂.inducedModel (T₂.statistic J.outcome)) ≠ 0 :=
      ne_of_gt (hcellpos₂ θ)
    simp only [ReducedStable.laminalConditionalPMF,
      ReducedStable.mem_laminalCell_self, if_true]
    field_simp
  let θ₀ : Theta := Classical.choice inferInstance
  let C₁ : ℝ := ReducedStable.eventMass T₁.inducedModel θ₀
    (ReducedStable.laminalCell T₁.inducedModel (T₁.statistic I.outcome))
  let C₂ : ℝ := ReducedStable.eventMass T₂.inducedModel θ₀
    (ReducedStable.laminalCell T₂.inducedModel (T₂.statistic J.outcome))
  have hC₁ : 0 < C₁ := hcellpos₁ θ₀
  have hC₂ : 0 < C₂ := hcellpos₂ θ₀
  have hC₁eq : ∀ θ, ReducedStable.eventMass T₁.inducedModel θ
      (ReducedStable.laminalCell T₁.inducedModel (T₁.statistic I.outcome)) = C₁ :=
    fun θ => ReducedStable.laminalCell_ancillary T₁.inducedModel _ θ θ₀
  have hC₂eq : ∀ θ, ReducedStable.eventMass T₂.inducedModel θ
      (ReducedStable.laminalCell T₂.inducedModel (T₂.statistic J.outcome)) = C₂ :=
    fun θ => ReducedStable.laminalCell_ancillary T₂.inducedModel _ θ θ₀
  have hobs_lamin : ∀ θ, ReducedStable.laminalConditionalPMF T₁.inducedModel
      (T₁.statistic I.outcome) θ (T₁.statistic I.outcome) =
      ReducedStable.laminalConditionalPMF T₂.inducedModel
        (T₂.statistic J.outcome) θ (T₂.statistic J.outcome) := by
    intro θ
    have hh := hlam θ (T₂.statistic J.outcome)
    rwa [← hobserved] at hh
  have hmiddle : Proportional
      (fun θ ↦ T₁.inducedModel.pmf θ (T₁.statistic I.outcome))
      (fun θ ↦ T₂.inducedModel.pmf θ (T₂.statistic J.outcome)) := by
    refine ⟨C₁ / C₂, div_pos hC₁ hC₂, ?_⟩
    intro θ
    change T₁.inducedModel.pmf θ (T₁.statistic I.outcome) =
      C₁ / C₂ * T₂.inducedModel.pmf θ (T₂.statistic J.outcome)
    rw [hpmf₁ θ, hpmf₂ θ, hC₁eq θ, hC₂eq θ, hobs_lamin θ]
    field_simp
  change Proportional I.likelihood J.likelihood
  exact proportional_trans hI (proportional_trans hmiddle (proportional_symm hJ))

/-- Replacing sufficiency by the larger (and now transitive) relation `SC_red`
does not change the joint equivalence closure: `closure(C ∪ SC_red) = L`. -/
theorem packedFiniteJointClosure_with_reducedStable_eq_likelihoodRelation
    {Theta : Type u} [Fintype Theta] [Nonempty Theta] :
    equivalenceClosure
        (relationUnion packedFiniteConditionalityRelation
          (packedFiniteReducedStableConditionalityRelation.{u, v} (Theta := Theta))) =
      packedFiniteLikelihoodRelation.{u, v} (Theta := Theta) := by
  apply le_antisymm
  · refine equivalenceClosure_minimal (likelihoodRelation_isEquivalence _) ?_
    intro i j hij
    rcases hij with hC | hSC
    · exact packedFiniteConditionalityRelation_le_likelihoodRelation (Theta := Theta) i j hC
    · exact packedFiniteReducedStableConditionalityRelation_le_likelihoodRelation
        (Theta := Theta) i j hSC
  · rw [← packedFiniteJointClosure_eq_likelihoodRelation]
    refine Relation.EqvGen.mono ?_
    intro i j hij
    rcases hij with hC | hS
    · exact Or.inl hC
    · exact Or.inr
        (packedFiniteSufficiencyRelation_le_reducedStableConditionality (Theta := Theta) i j hS)

/-- Procedure-level form: preserving the likelihood relation is equivalent to
preserving both direct conditionality `C` and the stable reduced relation
`SC_red`. This is the Birnbaum/Evans shape of the theorem with `SC_red` in
place of sufficiency, obtained from
`packedFiniteJointClosure_with_reducedStable_eq_likelihoodRelation`. -/
theorem preservingClass_likelihood_eq_conditionality_inter_reducedStable
    (A : Type w) :
    preservingClass A (packedFiniteLikelihoodRelation.{u, v} (Theta := Theta)) =
      preservingClass A (packedFiniteConditionalityRelation.{u, v} (Theta := Theta)) ∩
        preservingClass A
          (packedFiniteReducedStableConditionalityRelation.{u, v} (Theta := Theta)) :=
  joint_preserving_eq_likelihood_preserving
    (packedFiniteJointClosure_with_reducedStable_eq_likelihoodRelation
      (Theta := Theta))

end VennDiagrams
