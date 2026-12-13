import VennDiagrams.S10_EFAncillary

/-!
# The laminal conditional model is already reduced (EF Prop 6, no-reduction step)

Evans and Frangakis (2023, proof of Proposition 6) need the following fact:
for a model whose minimal sufficient statistic is the identity, the laminal
conditional model has the identity as a minimal sufficient statistic as well.
In their words, *there is no reduction*: the evidence function `EvSC` is
idempotent, which is what makes `EvSC = EvM S ∘ EvSC`.

This module certifies that step in the finite setting, on the cell subtype (so
that every outcome of the conditional model is effective, as the packed
inference bases of the repository require):

* `cellModel` : the conditional model of a laminal cell, carried by the cell
  subtype;
* `cellModel_all_effective` : every point of the cell is possible;
* `proportional_conditional_iff` : conditional and unconditional likelihoods
  are proportional simultaneously (the cell mass is a positive constant);
* `cellModel_identity_minimalSufficient` : the identity is a minimal sufficient
  statistic of the conditional model whenever it is one of the original model.
-/

set_option linter.unusedSectionVars false

open Finset Classical
open scoped BigOperators

namespace VennDiagrams
namespace EF

universe u v w z

variable {Theta : Type u} {X : Type v}
variable [Fintype Theta] [Nonempty Theta] [Fintype X] [Nonempty X]

/-! ## The conditional model on a laminal cell -/

/-- The laminal cell of `x₀`, as a type. -/
abbrev Cell (E : FiniteModel Theta X) (x₀ : X) :=
  {y : X // y ∈ ReducedStable.laminalCell E x₀}

noncomputable instance cellNonempty (E : FiniteModel Theta X) (x₀ : X) :
    Nonempty (Cell E x₀) :=
  ⟨⟨x₀, ReducedStable.mem_laminalCell_self E x₀⟩⟩

/-- The conditional model of the laminal cell of `x₀`, carried by the cell
subtype.  This is Evans--Frangakis' `M_{T|L(T(x))}` in finite form. -/
noncomputable def cellModel (E : FiniteModel Theta X)
    (hall : ∀ x, x ∈ effectiveSupport E) (x₀ : X) :
    FiniteModel Theta (Cell E x₀) where
  pmf theta y := ReducedStable.laminalConditionalPMF E x₀ theta y.1
  pmf_nonneg theta y := ReducedStable.laminalConditionalPMF_nonneg E x₀ theta y.1
  pmf_sum_one theta := by
    rw [Finset.sum_coe_sort]
    have hmem : ∀ y ∈ ReducedStable.laminalCell E x₀,
        ReducedStable.laminalConditionalPMF E x₀ theta y =
          E.pmf theta y /
            ReducedStable.eventMass E theta (ReducedStable.laminalCell E x₀) := by
      intro y hy
      simp [ReducedStable.laminalConditionalPMF, hy]
    rw [Finset.sum_congr rfl hmem, ← Finset.sum_div]
    exact div_self (ne_of_gt (ReducedStable.laminalCell_mass_pos E hall x₀ theta))

/-- Every point of a laminal cell is possible under at least one parameter
value, so the conditional model is effective. -/
theorem cellModel_all_effective (E : FiniteModel Theta X)
    (hall : ∀ x, x ∈ effectiveSupport E) (x₀ : X) :
    ∀ y, y ∈ effectiveSupport (cellModel E hall x₀) := by
  classical
  intro y
  obtain ⟨theta, htheta⟩ := hall y.1
  refine ⟨theta, ?_⟩
  have hpos := ReducedStable.laminalCell_mass_pos E hall x₀ theta
  simp only [cellModel, ReducedStable.laminalConditionalPMF, if_pos y.2]
  exact div_pos htheta hpos

/-! ## Proportionality of conditional and unconditional likelihoods -/

/-- Conditional and unconditional likelihoods on a laminal cell are
proportional simultaneously: the cell mass is a parameter-free positive
factor. -/
theorem proportional_conditional_iff (E : FiniteModel Theta X)
    (hall : ∀ x, x ∈ effectiveSupport E) (x₀ : X)
    {y z : X} (hy : y ∈ ReducedStable.laminalCell E x₀)
    (hz : z ∈ ReducedStable.laminalCell E x₀) :
    Proportional (fun theta ↦ (cellModel E hall x₀).pmf theta ⟨y, hy⟩)
        (fun theta ↦ (cellModel E hall x₀).pmf theta ⟨z, hz⟩) ↔
      Proportional (fun theta ↦ E.pmf theta y) (fun theta ↦ E.pmf theta z) := by
  classical
  have hdiv : ∀ (w : X) (hw : w ∈ ReducedStable.laminalCell E x₀) (theta : Theta),
      (cellModel E hall x₀).pmf theta ⟨w, hw⟩ =
        E.pmf theta w /
          ReducedStable.eventMass E theta (ReducedStable.laminalCell E x₀) := by
    intro w hw theta
    simp [cellModel, ReducedStable.laminalConditionalPMF]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun theta ↦ ?_⟩
    have hm : ReducedStable.eventMass E theta (ReducedStable.laminalCell E x₀) ≠ 0 :=
      ne_of_gt (ReducedStable.laminalCell_mass_pos E hall x₀ theta)
    have hθ := h theta
    simp only [hdiv y hy theta, hdiv z hz theta] at hθ
    field_simp [hm] at hθ
    exact hθ
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun theta ↦ ?_⟩
    have hm : ReducedStable.eventMass E theta (ReducedStable.laminalCell E x₀) ≠ 0 :=
      ne_of_gt (ReducedStable.laminalCell_mass_pos E hall x₀ theta)
    simp only [hdiv y hy theta, hdiv z hz theta, h theta]
    field_simp [hm]

/-! ## No reduction -/

/-- **Evans--Frangakis 2023, proof of Proposition 6, no-reduction step.**
If the identity is a minimal sufficient statistic of `E`, then the identity is
a minimal sufficient statistic of every laminal conditional model of `E`. -/
theorem cellModel_identity_minimalSufficient (E : FiniteModel Theta X)
    (hall : ∀ x, x ∈ effectiveSupport E)
    (hid : FiniteMinimalSufficient E id) (x₀ : X) :
    FiniteMinimalSufficient (cellModel E hall x₀) id := by
  classical
  have hallC := cellModel_all_effective E hall x₀
  refine (finite_minimal_sufficiency_iff_likelihoodFiberCriterion
    (cellModel E hall x₀) id hallC).mpr ?_
  intro y z
  constructor
  · rintro rfl
    exact proportional_refl _
  · intro hprop
    have hc := (proportional_conditional_iff E hall x₀ y.2 z.2).mp hprop
    have hfib := (finiteMinimalSufficient_implies_likelihoodFiberCriterion
      E id hall hid) y.1 z.1
    have hid_eq : id y.1 = id z.1 := hfib.mpr hc
    exact Subtype.ext hid_eq

/-! ## The experiment induced by a minimal sufficient statistic is reduced

The second half of the no-reduction step: after reducing a model by a minimal
sufficient statistic `T`, the identity is a minimal sufficient statistic of the
induced model.  Together with `cellModel_identity_minimalSufficient` this says
that the laminal conditional model of a reduced experiment is reduced, which is
exactly the input of Evans--Frangakis' Proposition 6.
-/

/-- Sufficiency gives a *positive* parameter-free factor: on an effective
sample space the conditional mass of an observation inside its statistic fibre
is strictly positive.  (Reusable form of the argument inside
`sufficient_fiber_implies_proportional`.) -/
theorem finiteSufficient_exists_pos_factor (E : FiniteModel Theta X)
    (hall : ∀ x, x ∈ effectiveSupport E) {Y : Type w} {T : X → Y}
    (hS : FiniteSufficient E T) :
    ∃ q : X → ℝ, (∀ x, 0 < q x) ∧
      ∀ theta x, E.pmf theta x = inducedPMF E T theta (T x) * q x := by
  classical
  rcases hS with ⟨q, hq⟩
  refine ⟨q, ?_, hq⟩
  intro z
  obtain ⟨theta, htheta⟩ := hall z
  rw [hq theta z] at htheta
  have hinduced : 0 ≤ inducedPMF E T theta (T z) := inducedPMF_nonneg E T theta (T z)
  nlinarith

/-- The induced model of a minimal sufficient statistic has the identity as a
minimal sufficient statistic: after reduction there is nothing left to
reduce. -/
theorem inducedModel_identity_minimalSufficient (E : FiniteModel Theta X)
    (hall : ∀ x, x ∈ effectiveSupport E) {Y : Type v} [Fintype Y] [Nonempty Y]
    {T : X → Y} (hsurj : Function.Surjective T)
    (hT : FiniteMinimalSufficient E T) :
    FiniteMinimalSufficient (inducedModel E T) id := by
  classical
  have hallE : ∀ y, y ∈ effectiveSupport (inducedModel E T) := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨theta, htheta⟩ := hall x
    refine ⟨theta, ?_⟩
    change 0 < inducedPMF E T theta (T x)
    unfold inducedPMF
    exact lt_of_lt_of_le htheta
      (Finset.single_le_sum (fun z _ ↦ E.pmf_nonneg theta z) (by simp))
  obtain ⟨q, hqpos, hq⟩ := finiteSufficient_exists_pos_factor E hall hT.1
  have hfibT := finiteMinimalSufficient_implies_likelihoodFiberCriterion E T hall hT
  refine (finite_minimal_sufficiency_iff_likelihoodFiberCriterion
    (inducedModel E T) id hallE).mpr ?_
  intro y z
  constructor
  · rintro rfl
    exact proportional_refl _
  · rintro ⟨c, hc, h⟩
    obtain ⟨xy, hxy⟩ := hsurj y
    obtain ⟨xz, hxz⟩ := hsurj z
    have hlik : Proportional (fun theta ↦ E.pmf theta xy) (fun theta ↦ E.pmf theta xz) := by
      refine ⟨c * q xy / q xz, div_pos (mul_pos hc (hqpos xy)) (hqpos xz), ?_⟩
      intro theta
      have hθ := h theta
      simp only [inducedModel] at hθ
      beta_reduce
      rw [hq theta xy, hq theta xz, hxy, hxz, hθ]
      field_simp [ne_of_gt (hqpos xz)]
    exact hxy ▸ hxz ▸ (hfibT xy xz).mpr hlik

end EF
end VennDiagrams
