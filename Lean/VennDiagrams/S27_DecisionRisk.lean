import VennDiagrams.S18_SufficiencyStrictness

set_option pp.fullNames true


/-!
# Decision risk under laminal conditioning (M6)

This module defines the *decision risk* attached to a deterministic action rule
`d : X → A` and a real loss `loss : A → X → ℝ` on a finite experiment
`E : FiniteModel Θ X`, in two different senses:

* `condRisk E x₀ loss d θ` — the risk *conditional on the observed central
  (laminal) cell* of `x₀`, computed against `ReducedStable.laminalConditionalPMF`;
* `totalRisk E loss d θ` — the *unconditional* (mixture over the sample space)
  risk, computed against `E.pmf θ`.

Nothing here uses Kullback–Leibler divergence or any asymptotic notion.

Main results:

* `condRisk_congr`, `condRisk_equiv` : the conditional risk is transported
  *exactly* by an equality of observed laminal conditional PMFs, and along a
  bijection of cells matching them (loss and rule pulled back along the
  bijection);
* `condRisk_pointLoss`, `condRisk_pointLoss_family_eq_iff` : conversely,
  equality of conditional risks for all point-loss decision problems is
  *equivalent* to equality of the laminal conditional PMFs, so the risk is a
  complete invariant of the conditional law; `condRisk_add`, `condRisk_smul`
  record linearity in the loss;
* `eventMass_mul_condRisk`, `totalRisk_eq_eventMass_mul_condRisk_add` : the
  exact split of the conditional risk against the unconditional (mixture) risk,
  with `exists_eventMass_laminalCell_eq` showing the cell mass is `θ`-free; no
  positivity or effectiveness hypothesis is needed for these identities;
* `totalRisk_eq_eventMass_mul_condRisk_of_support` and
  `mixtureRisk_eq_eventMass_mul_mixtureCondRisk_add` : the ancillary mass
  factors out of the total risk and of any Bayes mixture;
* `condRiskOn`, `eventMass_mul_condRiskOn_eq` : the same split for conditioning
  on an arbitrary central event that contains the observed laminal cell;
* `condRisk_invariance_of_laminal_bijection` : the transport in the exact shape
  of the mass clause of `packedFiniteReducedStableConditionalityRelation`
  (`SC_red`), for the induced models of two minimal sufficient statistics;
* `StrictnessSC` corollaries in `DecisionRisk.Witness`: the S18 witness (equal
  laminal conditional PMF, ancillary masses `1/2` versus `1/3`) has *identical*
  conditional risks for every finite decision problem and *different* total
  risks, at every parameter value.
-/

open Finset Classical
open scoped BigOperators

namespace VennDiagrams
namespace DecisionRisk

universe u v w z

variable {Theta : Type u} {X : Type v} {Y : Type w} {A : Type z}

/-! ## Definitions -/

section Defs

variable [Fintype Theta] [Nonempty Theta] [Fintype X] [Nonempty X]

/-- Conditional risk of the action rule `d : X → A` given that the observed
outcome lies in the laminal cell of `x₀`, as a function of the parameter.

This is a finite sum, so no measurability or integrability is involved, and no
positivity of the cell mass is required for the *definition*. -/
noncomputable def condRisk (E : FiniteModel Theta X) (x₀ : X)
    (loss : A → X → ℝ) (d : X → A) (theta : Theta) : ℝ :=
  ∑ y, loss (d y) y * ReducedStable.laminalConditionalPMF E x₀ theta y

/-- Unconditional risk: the expected loss under the full sampling distribution
`E.pmf θ`, i.e. the mixture over all cells of the ancillary partition. -/
noncomputable def totalRisk (E : FiniteModel Theta X)
    (loss : A → X → ℝ) (d : X → A) (theta : Theta) : ℝ :=
  ∑ x, loss (d x) x * E.pmf theta x

/-- Risk accumulated on a fixed event `s`. -/
noncomputable def cellRisk (E : FiniteModel Theta X) (s : Finset X)
    (loss : A → X → ℝ) (d : X → A) (theta : Theta) : ℝ :=
  ∑ x ∈ s, loss (d x) x * E.pmf theta x

end Defs

/-! ## Transport of the conditional risk

The conditional risk is a function of the laminal conditional PMF only.  This
is the exact sense in which the risk of a decision problem is *conditioned* on
the central cell: two experiments whose observed laminal conditional PMFs agree
have the same conditional risk for *every* finite decision problem, whatever
the ancillary cell masses are.  The lemmas below need neither strict positivity
of the model nor effectiveness of the observed outcome. -/

section Transport

variable [Fintype Theta] [Nonempty Theta] [Fintype X] [Nonempty X]
  [Fintype Y] [Nonempty Y]

theorem condRisk_nonneg (E : FiniteModel Theta X) (x₀ : X)
    (loss : A → X → ℝ) (d : X → A) (hloss : ∀ a y, 0 ≤ loss a y)
    (theta : Theta) : 0 ≤ condRisk E x₀ loss d theta :=
  Finset.sum_nonneg fun y _ ↦
    mul_nonneg (hloss _ _) (ReducedStable.laminalConditionalPMF_nonneg E x₀ theta y)

@[simp] theorem condRisk_zero (E : FiniteModel Theta X) (x₀ : X) (d : X → A)
    (theta : Theta) : condRisk E x₀ (fun _ _ ↦ (0 : ℝ)) d theta = 0 := by
  simp [condRisk]

theorem condRisk_add (E : FiniteModel Theta X) (x₀ : X)
    (loss₁ loss₂ : A → X → ℝ) (d : X → A) (theta : Theta) :
    condRisk E x₀ (fun a y ↦ loss₁ a y + loss₂ a y) d theta =
      condRisk E x₀ loss₁ d theta + condRisk E x₀ loss₂ d theta := by
  simp only [condRisk, add_mul, Finset.sum_add_distrib]

theorem condRisk_smul (E : FiniteModel Theta X) (x₀ : X) (c : ℝ)
    (loss : A → X → ℝ) (d : X → A) (theta : Theta) :
    condRisk E x₀ (fun a y ↦ c * loss a y) d theta =
      c * condRisk E x₀ loss d theta := by
  rw [condRisk, condRisk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- The conditional risk of a constant loss is that constant times the total
laminal conditional mass.  Under effectiveness of the observed outcome the
latter is `1`, so a constant loss carries constant risk — this is exactly where
the hypothesis `hall` is used, and nowhere else. -/
theorem condRisk_const (E : FiniteModel Theta X) (x₀ : X) (c : ℝ) (d : X → A)
    (theta : Theta) :
    condRisk E x₀ (fun _ _ ↦ c) d theta =
      c * ∑ y, ReducedStable.laminalConditionalPMF E x₀ theta y := by
  rw [condRisk, Finset.mul_sum]

theorem condRisk_const_of_effective (E : FiniteModel Theta X)
    (hall : ∀ x, x ∈ effectiveSupport E) (x₀ : X) (c : ℝ) (d : X → A)
    (theta : Theta) : condRisk E x₀ (fun _ _ ↦ c) d theta = c := by
  rw [condRisk_const, ReducedStable.laminalConditionalPMF_sum_one E hall x₀ theta,
    mul_one]

/-- A point loss with the identity rule recovers the laminal conditional PMF:
the conditional risk is a *complete* invariant of the conditional law. -/
theorem condRisk_pointLoss (E : FiniteModel Theta X) (x₀ y₀ : X) (theta : Theta) :
    condRisk E x₀ (fun a _ ↦ if a = y₀ then (1 : ℝ) else 0) id theta =
      ReducedStable.laminalConditionalPMF E x₀ theta y₀ := by
  rw [condRisk, Finset.sum_eq_single y₀]
  · simp
  · intro y _ hy
    simp [hy]
  · intro h
    exact absurd (Finset.mem_univ y₀) h

/-- Consequently, equality of conditional risks for all finite decision
problems with point losses is *equivalent* to equality of the laminal
conditional PMFs.  Nothing is lost by passing to risks. -/
theorem condRisk_pointLoss_family_eq_iff (E₁ E₂ : FiniteModel Theta X) (x₁ x₂ : X) :
    (∀ (theta : Theta) (y₀ : X),
        condRisk E₁ x₁ (fun a _ ↦ if a = y₀ then (1 : ℝ) else 0) id theta =
          condRisk E₂ x₂ (fun a _ ↦ if a = y₀ then (1 : ℝ) else 0) id theta) ↔
      ∀ theta y, ReducedStable.laminalConditionalPMF E₁ x₁ theta y =
        ReducedStable.laminalConditionalPMF E₂ x₂ theta y := by
  constructor
  · intro h theta y
    rw [← condRisk_pointLoss E₁ x₁ y theta, ← condRisk_pointLoss E₂ x₂ y theta]
    exact h theta y
  · intro h theta y₀
    rw [condRisk_pointLoss, condRisk_pointLoss, h]

/-- Exact transport of the conditional risk by *pointwise equality* of the
observed laminal conditional PMFs. -/
theorem condRisk_congr (E₁ E₂ : FiniteModel Theta X) (x₁ x₂ : X)
    (loss : A → X → ℝ) (d : X → A) (theta : Theta)
    (hcond : ∀ theta y, ReducedStable.laminalConditionalPMF E₁ x₁ theta y =
      ReducedStable.laminalConditionalPMF E₂ x₂ theta y) :
    condRisk E₁ x₁ loss d theta = condRisk E₂ x₂ loss d theta := by
  rw [condRisk, condRisk]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [hcond theta y]

/-- Exact transport of the conditional risk along a *bijection of cells*
`e : Y ≃ X` that matches the observed laminal conditional PMFs.  The loss and
the action rule are pulled back along `e`; this is the precise sense in which
the conditional risk is a function of the conditional experiment. -/
theorem condRisk_equiv (E₁ : FiniteModel Theta X) (E₂ : FiniteModel Theta Y)
    (x₁ : X) (x₂ : Y) (e : Y ≃ X)
    (hcond : ∀ theta y, ReducedStable.laminalConditionalPMF E₁ x₁ theta (e y) =
      ReducedStable.laminalConditionalPMF E₂ x₂ theta y)
    (loss : A → X → ℝ) (d : X → A) (theta : Theta) :
    condRisk E₂ x₂ (fun a y ↦ loss a (e y)) (fun y ↦ d (e y)) theta =
      condRisk E₁ x₁ loss d theta := by
  rw [condRisk, condRisk,
    ← Equiv.sum_comp e (fun x ↦ loss (d x) x *
      ReducedStable.laminalConditionalPMF E₁ x₁ theta x)]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [hcond theta y]

end Transport

/-! ## The unconditional risk and its split along the observed central cell -/

section Split

variable [Fintype Theta] [Nonempty Theta] [Fintype X] [Nonempty X]

theorem cellRisk_univ (E : FiniteModel Theta X) (loss : A → X → ℝ) (d : X → A)
    (theta : Theta) : cellRisk E univ loss d theta = totalRisk E loss d theta := by
  simp [cellRisk, totalRisk]

theorem cellRisk_empty (E : FiniteModel Theta X) (loss : A → X → ℝ) (d : X → A)
    (theta : Theta) : cellRisk E ∅ loss d theta = 0 := by
  simp [cellRisk]

/-- The unconditional risk only depends on the pointwise PMF table. -/
theorem totalRisk_congr (E₁ E₂ : FiniteModel Theta X) (loss : A → X → ℝ)
    (d : X → A) (h : ∀ theta x, E₁.pmf theta x = E₂.pmf theta x) (theta : Theta) :
    totalRisk E₁ loss d theta = totalRisk E₂ loss d theta := by
  rw [totalRisk, totalRisk]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [h theta x]

/-- The unconditional risk splits exactly into the observed cell and its
complement. -/
theorem totalRisk_eq_cellRisk_add_compl (E : FiniteModel Theta X) (s : Finset X)
    (loss : A → X → ℝ) (d : X → A) (theta : Theta) :
    totalRisk E loss d theta = cellRisk E s loss d theta + cellRisk E sᶜ loss d theta := by
  simp only [cellRisk, totalRisk]
  rw [← Finset.sum_add_sum_compl s (fun x ↦ loss (d x) x * E.pmf theta x)]

/-- A subset carrying zero mass under `θ` carries zero pointwise mass there. -/
theorem pmf_eq_zero_of_eventMass_eq_zero (E : FiniteModel Theta X) (s : Finset X)
    (theta : Theta) (h : ReducedStable.eventMass E theta s = 0) {y : X} (hy : y ∈ s) :
    E.pmf theta y = 0 := by
  have hsum : ∑ x ∈ s, E.pmf theta x = 0 := h
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ ↦ E.pmf_nonneg theta x)).mp hsum
  exact hall y hy

/-- **The mass identity.**  The risk accumulated inside the observed laminal
cell is the (θ-dependent) cell mass times the conditional risk.  No positivity
or effectiveness hypothesis is needed: when the cell has zero mass both sides
vanish, because then every point of the cell has zero mass. -/
theorem eventMass_mul_condRisk (E : FiniteModel Theta X) (x₀ : X)
    (loss : A → X → ℝ) (d : X → A) (theta : Theta) :
    ReducedStable.eventMass E theta (ReducedStable.laminalCell E x₀) *
        condRisk E x₀ loss d theta =
      cellRisk E (ReducedStable.laminalCell E x₀) loss d theta := by
  by_cases hm : ReducedStable.eventMass E theta (ReducedStable.laminalCell E x₀) = 0
  · have hzero : ∀ y ∈ ReducedStable.laminalCell E x₀, E.pmf theta y = 0 :=
      fun y hy ↦ pmf_eq_zero_of_eventMass_eq_zero E _ theta hm hy
    have h1 : cellRisk E (ReducedStable.laminalCell E x₀) loss d theta = 0 := by
      rw [cellRisk]
      exact Finset.sum_eq_zero fun y hy ↦ by rw [hzero y hy, mul_zero]
    have h2 : condRisk E x₀ loss d theta = 0 := by
      rw [condRisk]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [ReducedStable.laminalConditionalPMF]
      by_cases hy : y ∈ ReducedStable.laminalCell E x₀
      · rw [if_pos hy, hzero y hy, zero_div, mul_zero]
      · rw [if_neg hy, mul_zero]
    rw [h1, h2, hm, zero_mul]
  · have hcond : condRisk E x₀ loss d theta =
        cellRisk E (ReducedStable.laminalCell E x₀) loss d theta /
          ReducedStable.eventMass E theta (ReducedStable.laminalCell E x₀) := by
      have hsupp : ∀ y ∈ (Finset.univ : Finset X),
          y ∉ ReducedStable.laminalCell E x₀ →
          loss (d y) y * ReducedStable.laminalConditionalPMF E x₀ theta y = 0 := by
        intro y _ hy
        rw [ReducedStable.laminalConditionalPMF, if_neg hy, mul_zero]
      rw [condRisk, cellRisk, Finset.sum_div,
        ← Finset.sum_subset (Finset.subset_univ _) hsupp]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [ReducedStable.laminalConditionalPMF, if_pos hy, mul_div_assoc]
    rw [hcond, mul_div_cancel₀ _ hm]

/-- **Separation of conditional and unconditional risk.**  The unconditional
risk is the ancillary cell mass times the conditional risk, plus the residual
risk on the complementary cells. -/
theorem totalRisk_eq_eventMass_mul_condRisk_add (E : FiniteModel Theta X) (x₀ : X)
    (loss : A → X → ℝ) (d : X → A) (theta : Theta) :
    totalRisk E loss d theta =
      ReducedStable.eventMass E theta (ReducedStable.laminalCell E x₀) *
          condRisk E x₀ loss d theta +
        cellRisk E (ReducedStable.laminalCell E x₀)ᶜ loss d theta := by
  rw [totalRisk_eq_cellRisk_add_compl E (ReducedStable.laminalCell E x₀) loss d theta,
    eventMass_mul_condRisk]

/-- The laminal cell mass does not depend on the parameter: it is the value of
an ancillary statistic. -/
theorem exists_eventMass_laminalCell_eq (E : FiniteModel Theta X) (x₀ : X) :
    ∃ m : ℝ, ∀ theta : Theta,
      ReducedStable.eventMass E theta (ReducedStable.laminalCell E x₀) = m :=
  ⟨ReducedStable.eventMass E (Classical.arbitrary Theta)
      (ReducedStable.laminalCell E x₀),
    fun theta ↦ ReducedStable.laminalCell_ancillary E x₀ theta
      (Classical.arbitrary Theta)⟩

/-- For decision problems that only pay inside the observed central cell, the
unconditional risk is *exactly* the ancillary cell mass times the conditional
risk.  Since the mass is θ-free, the two functions differ only by that factor. -/
theorem totalRisk_eq_eventMass_mul_condRisk_of_support (E : FiniteModel Theta X)
    (x₀ : X) (loss : A → X → ℝ) (d : X → A)
    (hsupp : ∀ x, x ∉ ReducedStable.laminalCell E x₀ → loss (d x) x = 0)
    (theta : Theta) :
    totalRisk E loss d theta =
      ReducedStable.eventMass E theta (ReducedStable.laminalCell E x₀) *
        condRisk E x₀ loss d theta := by
  rw [totalRisk_eq_eventMass_mul_condRisk_add]
  have h0 : cellRisk E (ReducedStable.laminalCell E x₀)ᶜ loss d theta = 0 := by
    rw [cellRisk]
    exact Finset.sum_eq_zero fun x hx ↦ by
      rw [hsupp x (by simpa using hx), zero_mul]
  rw [h0, add_zero]

end Split

/-! ## Conditioning on an arbitrary central event

The laminal cell is the *smallest* central event containing the observation.
The same algebra works for any central event: the risk conditional on `s` is a
mixture of the laminal conditional risk and the residual inside `s`, with
θ-free weights, because all central masses are ancillary. -/

section Central

variable [Fintype Theta] [Nonempty Theta] [Fintype X] [Nonempty X]

/-- Risk of the decision problem `(loss, d)` conditional on the event `s`, in
the same real-division convention as `ReducedStable.laminalConditionalPMF`
(so the definition is meaningful even for zero-mass events; mass identity
below shows it behaves correctly there too). -/
noncomputable def condRiskOn (E : FiniteModel Theta X) (s : Finset X)
    (loss : A → X → ℝ) (d : X → A) (theta : Theta) : ℝ :=
  ∑ y ∈ s, loss (d y) y * (E.pmf theta y / ReducedStable.eventMass E theta s)

theorem eventMass_mul_condRiskOn (E : FiniteModel Theta X) (s : Finset X)
    (loss : A → X → ℝ) (d : X → A) (theta : Theta) :
    ReducedStable.eventMass E theta s * condRiskOn E s loss d theta =
      cellRisk E s loss d theta := by
  by_cases hm : ReducedStable.eventMass E theta s = 0
  · have hzero : ∀ y ∈ s, E.pmf theta y = 0 :=
      fun y hy ↦ pmf_eq_zero_of_eventMass_eq_zero E s theta hm hy
    have h1 : cellRisk E s loss d theta = 0 := by
      rw [cellRisk]
      exact Finset.sum_eq_zero fun y hy ↦ by rw [hzero y hy, mul_zero]
    have h2 : condRiskOn E s loss d theta = 0 := by
      rw [condRiskOn]
      exact Finset.sum_eq_zero fun y hy ↦ by
        rw [hzero y hy, zero_div, mul_zero]
    rw [h1, h2, hm, zero_mul]
  · rw [condRiskOn, cellRisk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    calc ReducedStable.eventMass E theta s *
          (loss (d y) y * (E.pmf theta y / ReducedStable.eventMass E theta s))
        = loss (d y) y * ((E.pmf theta y / ReducedStable.eventMass E theta s) *
            ReducedStable.eventMass E theta s) := by ring
      _ = loss (d y) y * E.pmf theta y := by rw [div_mul_cancel₀ _ hm]

/-- Conditioning on the observed laminal cell is a special case. -/
theorem condRiskOn_laminalCell (E : FiniteModel Theta X) (x₀ : X)
    (loss : A → X → ℝ) (d : X → A) (theta : Theta) :
    condRiskOn E (ReducedStable.laminalCell E x₀) loss d theta =
      condRisk E x₀ loss d theta := by
  rw [condRiskOn, condRisk]
  have hsupp : ∀ y ∈ (Finset.univ : Finset X), y ∉ ReducedStable.laminalCell E x₀ →
      loss (d y) y * ReducedStable.laminalConditionalPMF E x₀ theta y = 0 := by
    intro y _ hy
    rw [ReducedStable.laminalConditionalPMF, if_neg hy, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ _) hsupp]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [ReducedStable.laminalConditionalPMF, if_pos hy]

/-- **Risk conditional on a central event.**  For an ancillary event `s`
containing the observed laminal cell, the risk carried by `s` splits into the
ancillary cell mass times the laminal conditional risk plus the residual risk on
the other laminal cells inside `s`.  Both masses in front of the conditional
risk are θ-free, so the parameter dependence of the risk conditional on a
central event is *entirely* the parameter dependence of the laminal conditional
risk and of the residual — the event choice itself contributes only weights. -/
theorem eventMass_mul_condRiskOn_eq (E : FiniteModel Theta X) (x₀ : X)
    (s : Finset X) (hsub : ReducedStable.laminalCell E x₀ ⊆ s)
    (loss : A → X → ℝ) (d : X → A) (theta : Theta) :
    ReducedStable.eventMass E theta s * condRiskOn E s loss d theta =
      ReducedStable.eventMass E theta (ReducedStable.laminalCell E x₀) *
          condRisk E x₀ loss d theta +
        cellRisk E (s \ ReducedStable.laminalCell E x₀) loss d theta := by
  have hsplit : cellRisk E s loss d theta =
      cellRisk E (ReducedStable.laminalCell E x₀) loss d theta +
        cellRisk E (s \ ReducedStable.laminalCell E x₀) loss d theta := by
    rw [cellRisk, cellRisk, cellRisk, ← Finset.sum_sdiff hsub, add_comm]
  rw [eventMass_mul_condRiskOn, eventMass_mul_condRisk, hsplit]

end Central

/-! ## Mixtures

A prior `w` on the parameter space turns both risks into numbers.  Because the
laminal mass is ancillary, it factors out of the mixture: the mixture risk is
the ancillary mass times the mixture conditional risk plus the mixture
residual.  This is the formal content of "the ancillary mass is not part of the
conditional problem". -/

section Mixture

variable [Fintype Theta] [Nonempty Theta] [Fintype X] [Nonempty X]

/-- Unconditional (mixture) risk under a weight vector `w` on the parameters.
With `∑ θ, w θ = 1` this is the Bayes risk of the decision problem. -/
noncomputable def mixtureRisk (w : Theta → ℝ) (E : FiniteModel Theta X)
    (loss : A → X → ℝ) (d : X → A) : ℝ :=
  ∑ theta, w theta * totalRisk E loss d theta

/-- Mixture of the conditional risks. -/
noncomputable def mixtureCondRisk (w : Theta → ℝ) (E : FiniteModel Theta X) (x₀ : X)
    (loss : A → X → ℝ) (d : X → A) : ℝ :=
  ∑ theta, w theta * condRisk E x₀ loss d theta

theorem mixtureRisk_eq_eventMass_mul_mixtureCondRisk_add
    (w : Theta → ℝ) (E : FiniteModel Theta X) (x₀ : X)
    (loss : A → X → ℝ) (d : X → A) (m : ℝ)
    (hm : ∀ theta : Theta,
      ReducedStable.eventMass E theta (ReducedStable.laminalCell E x₀) = m) :
    mixtureRisk w E loss d =
      m * mixtureCondRisk w E x₀ loss d +
        ∑ theta, w theta * cellRisk E (ReducedStable.laminalCell E x₀)ᶜ loss d theta := by
  rw [mixtureRisk, mixtureCondRisk, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun theta _ ↦ by
    rw [totalRisk_eq_eventMass_mul_condRisk_add, hm theta]; ring

end Mixture

/-! ## Transport along a bijection of reduced cells (`SC_red`)

The third clause of `packedFiniteReducedStableConditionalityRelation` says that
the observed laminal conditional PMFs of the two reduced experiments agree
through a bijection `h` of the complete minimal-sufficient statistic ranges.
The following two results turn that clause into the decision-theoretic
statement that the conditional risks agree for *every* finite decision problem,
after pulling the loss and the rule back along `h`. -/

section ReducedCells

/- The packed structures carry their finiteness data as fields; registering
them as local instances lets the statements below treat the statistic codomain
as an ordinary finite sample space, exactly as S18 does. -/
attribute [local instance] PackedFiniteInferenceBase.sampleFintype
  PackedFiniteInferenceBase.sampleNonempty PackedFiniteStatistic.codomainFintype
  PackedFiniteStatistic.codomainNonempty

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]

/-- **Transport by a bijection of cells of `SC_red`.**  If the observed laminal
conditional PMFs of the two reduced experiments agree through `h`, then so do
the conditional risks of every finite decision problem. -/
theorem condRisk_invariance_of_laminal_bijection
    {I J : PackedFiniteInferenceBase.{u, v} Theta}
    {T₁ : PackedFiniteStatistic I} {T₂ : PackedFiniteStatistic J}
    (h : T₂.Codomain ≃ T₁.Codomain)
    (hmass : ∀ (theta : Theta) (y : T₂.Codomain),
      ReducedStable.laminalConditionalPMF T₁.inducedModel
          (T₁.statistic I.outcome) theta (h y) =
        ReducedStable.laminalConditionalPMF T₂.inducedModel
          (T₂.statistic J.outcome) theta y)
    (A : Type z) [Fintype A] (loss : A → T₁.Codomain → ℝ)
    (d : T₁.Codomain → A) (theta : Theta) :
    condRisk T₂.inducedModel (T₂.statistic J.outcome)
        (fun a y ↦ loss a (h y)) (fun y ↦ d (h y)) theta =
      condRisk T₁.inducedModel (T₁.statistic I.outcome) loss d theta := by
  letI : Fintype I.Sample := I.sampleFintype
  letI : Nonempty I.Sample := I.sampleNonempty
  letI : Fintype J.Sample := J.sampleFintype
  letI : Nonempty J.Sample := J.sampleNonempty
  letI : Fintype T₁.Codomain := T₁.codomainFintype
  letI : Nonempty T₁.Codomain := T₁.codomainNonempty
  letI : Fintype T₂.Codomain := T₂.codomainFintype
  letI : Nonempty T₂.Codomain := T₂.codomainNonempty
  exact condRisk_equiv T₁.inducedModel T₂.inducedModel (T₁.statistic I.outcome)
    (T₂.statistic J.outcome) h hmass loss d theta

end ReducedCells

/-! ## The witness: equal conditional risk, unequal total risk

The two experiments `modelI`, `modelJ` of S18 share their ancillary partition
`{0,1} | {2,3}` and their conditional experiments, but their ancillary cell
masses are `1/2, 1/2` and `1/3, 2/3`.  They witness `S ⊊ SC_red`.  Here they
witness the decision-theoretic separation: the conditional risk of the observed
central cell is the same function of θ in both experiments, while the
unconditional risk differs, because the ancillary mass is not part of the
conditional problem.

Two decision problems are exhibited:

* `indZero` with the rule `actZero`: pays `1` when the outcome is `0`, i.e.
  entirely inside the observed cell.  Here `totalRisk = mass · condRisk`
  (`totalRisk_eq_eventMass_mul_condRisk_of_support`), with masses `1/2` and
  `1/3` and the common conditional risk `1/4` at `θ = 0`.
* `predLoss` with the rule `betOne`: the zero–one loss of predicting the
  outcome `1`.  Here the conditional risks agree identically in θ, while the
  unconditional risks are `5/8` versus `3/4` at `θ = 0`. -/

namespace Witness

open StrictnessSC

/-- Indicator loss of the outcome `0`: pays `1` exactly on `{0}`. -/
def indZero : Fin 2 → Fin 4 → ℝ := fun _ y ↦ if y = 0 then 1 else 0

/-- The rule that always takes action `0`. -/
def actZero : Fin 4 → Fin 2 := fun _ ↦ 0

/-- Zero–one loss of the prediction `1`: action `1` bets on the outcome `1`. -/
def predLoss : Fin 2 → Fin 4 → ℝ :=
  fun a y ↦ if a = 1 then (if y = 1 then 0 else 1) else if y = 1 then 1 else 0

/-- The rule that always bets on `1`. -/
def betOne : Fin 4 → Fin 2 := fun _ ↦ 1

/-! ### The ancillary cell mass -/

theorem cellMass_modelI (theta : Fin 2) :
    ReducedStable.eventMass modelI theta cell01 = 1 / 2 := by
  simp only [cell01]
  rw [eventMass_pair01]
  fin_cases theta <;> simp [aI, bI] <;> norm_num

theorem cellMass_modelJ (theta : Fin 2) :
    ReducedStable.eventMass modelJ theta cell01 = 1 / 3 := by
  simp only [cell01]
  rw [eventMass_pair01]
  fin_cases theta <;> simp [aJ, bJ] <;> norm_num

/-- The two ancillary cell masses differ, although the conditional experiments
agree. -/
theorem cellMass_ne : (1 / 2 : ℝ) ≠ 1 / 3 := by norm_num

/-- `condCell` vanishes off the observed cell. -/
theorem condCell_two (theta : Fin 2) : condCell theta (2 : Fin 4) = 0 := by
  simp only [condCell]
  rw [if_neg (by decide), if_neg (by decide)]

theorem condCell_three (theta : Fin 2) : condCell theta (3 : Fin 4) = 0 := by
  simp only [condCell]
  rw [if_neg (by decide), if_neg (by decide)]

/-! ### Decision problem inside the observed cell -/

theorem condRisk_indZero_modelI (theta : Fin 2) :
    condRisk modelI 0 indZero actZero theta = condCell theta 0 := by
  rw [condRisk, Fin.sum_univ_four]
  simp [indZero, condI, condCell_two, condCell_three]

theorem condRisk_indZero_modelJ (theta : Fin 2) :
    condRisk modelJ 0 indZero actZero theta = condCell theta 0 := by
  rw [condRisk, Fin.sum_univ_four]
  simp [indZero, condJ, condCell_two, condCell_three]

/-- Both experiments have the same conditional risk for the indicator loss. -/
theorem condRisk_indZero_eq :
    condRisk modelI 0 indZero actZero = condRisk modelJ 0 indZero actZero := by
  funext theta
  rw [condRisk_indZero_modelI, condRisk_indZero_modelJ]

theorem totalRisk_indZero_modelI_zero : totalRisk modelI indZero actZero 0 = 1 / 8 := by
  rw [totalRisk, Fin.sum_univ_four]
  simp [indZero, aI]

theorem totalRisk_indZero_modelJ_zero : totalRisk modelJ indZero actZero 0 = 1 / 12 := by
  rw [totalRisk, Fin.sum_univ_four]
  simp [indZero, aJ]

/-- The unconditional risk of a decision problem carried by the observed cell
is the ancillary mass times the conditional risk: the factor is `1/2` here. -/
theorem totalRisk_indZero_modelI_eq (theta : Fin 2) :
    totalRisk modelI indZero actZero theta =
      (1 / 2) * condRisk modelI 0 indZero actZero theta := by
  have hsupp : ∀ x, x ∉ ReducedStable.laminalCell modelI 0 → indZero (actZero x) x = 0 := by
    intro x hx
    rw [laminalCellI_zero] at hx
    have hne : x ≠ 0 := fun h ↦ hx (h ▸ (mem_cell01 0).mpr (Or.inl rfl))
    simp [indZero, hne]
  rw [totalRisk_eq_eventMass_mul_condRisk_of_support modelI 0 indZero actZero hsupp,
    laminalCellI_zero, cellMass_modelI]

/-- … and `1/3` here, with the same conditional risk. -/
theorem totalRisk_indZero_modelJ_eq (theta : Fin 2) :
    totalRisk modelJ indZero actZero theta =
      (1 / 3) * condRisk modelJ 0 indZero actZero theta := by
  have hsupp : ∀ x, x ∉ ReducedStable.laminalCell modelJ 0 → indZero (actZero x) x = 0 := by
    intro x hx
    rw [laminalCellJ_zero] at hx
    have hne : x ≠ 0 := fun h ↦ hx (h ▸ (mem_cell01 0).mpr (Or.inl rfl))
    simp [indZero, hne]
  rw [totalRisk_eq_eventMass_mul_condRisk_of_support modelJ 0 indZero actZero hsupp,
    laminalCellJ_zero, cellMass_modelJ]

/-! ### The zero–one prediction problem -/

theorem condRisk_pred_modelI (theta : Fin 2) :
    condRisk modelI 0 predLoss betOne theta = condCell theta 0 := by
  rw [condRisk, Fin.sum_univ_four]
  simp [predLoss, betOne, condI, condCell_two, condCell_three]

theorem condRisk_pred_modelJ (theta : Fin 2) :
    condRisk modelJ 0 predLoss betOne theta = condCell theta 0 := by
  rw [condRisk, Fin.sum_univ_four]
  simp [predLoss, betOne, condJ, condCell_two, condCell_three]

/-- Identical conditional risk in both experiments, for every parameter. -/
theorem condRisk_pred_eq :
    condRisk modelI 0 predLoss betOne = condRisk modelJ 0 predLoss betOne := by
  funext theta
  rw [condRisk_pred_modelI, condRisk_pred_modelJ]

theorem totalRisk_pred_modelI_zero : totalRisk modelI predLoss betOne 0 = 5 / 8 := by
  rw [totalRisk, Fin.sum_univ_four]
  simp [predLoss, betOne, aI]
  norm_num

theorem totalRisk_pred_modelJ_zero : totalRisk modelJ predLoss betOne 0 = 3 / 4 := by
  rw [totalRisk, Fin.sum_univ_four]
  simp [predLoss, betOne, aJ]
  norm_num

/-- The complement of the observed cell, concretely. -/
theorem compl_cell01 : cell01ᶜ = ({(2 : Fin 4), 3} : Finset (Fin 4)) := by
  ext x
  simp [cell01]
  fin_cases x <;> simp

/-- Risk accumulated outside the observed cell for the prediction problem at
`θ = 0`: the whole outside mass `1/2` is lost, since both `2` and `3` are not
`1`. -/
theorem cellRisk_compl_pred_modelI_zero :
    cellRisk modelI cell01ᶜ predLoss betOne 0 = 1 / 2 := by
  rw [cellRisk, compl_cell01, Finset.sum_pair (by decide)]
  simp [predLoss, betOne, aI]
  norm_num

/-- The decomposition `totalRisk = mass · condRisk + residual` verified
numerically at `θ = 0`: `5/8 = (1/2)·(1/4) + 1/2`, i.e. the ancillary mass times
the conditional risk plus the residual outside the cell. -/
theorem decomposition_pred_modelI_zero :
    totalRisk modelI predLoss betOne 0 =
      (1 / 2) * condRisk modelI 0 predLoss betOne 0 +
        cellRisk modelI cell01ᶜ predLoss betOne 0 := by
  rw [totalRisk_pred_modelI_zero, cellRisk_compl_pred_modelI_zero, condRisk_pred_modelI]
  simp only [condCell]
  norm_num

/-- The conditional risk is a genuine function of the parameter: conditioning
on an ancillary central event does *not* remove the parameter dependence.  This
guards the invariance statements above from a vacuous reading. -/
theorem condRisk_indZero_varies :
    condRisk modelI 0 indZero actZero 0 ≠ condRisk modelI 0 indZero actZero 1 := by
  rw [condRisk_indZero_modelI, condRisk_indZero_modelI]
  simp only [condCell]
  norm_num

theorem totalRisk_pred_modelI_one : totalRisk modelI predLoss betOne 1 = 3 / 4 := by
  rw [totalRisk, Fin.sum_univ_four]
  simp [predLoss, betOne, bI]
  norm_num

theorem totalRisk_pred_modelJ_one : totalRisk modelJ predLoss betOne 1 = 5 / 6 := by
  rw [totalRisk, Fin.sum_univ_four]
  simp [predLoss, betOne, bJ]
  norm_num

/-- The unconditional risk differs at *every* parameter value, while the
conditional risk agrees identically. -/
theorem totalRisk_pred_ne (theta : Fin 2) :
    totalRisk modelI predLoss betOne theta ≠ totalRisk modelJ predLoss betOne theta := by
  have h2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
  rcases h2 theta with h | h
  · rw [h, totalRisk_pred_modelI_zero, totalRisk_pred_modelJ_zero]; norm_num
  · rw [h, totalRisk_pred_modelI_one, totalRisk_pred_modelJ_one]; norm_num

/-! ### The separation -/

/-- **Equal conditional risk, different unconditional risk.**  The two
experiments of the `S ⊊ SC_red` witness have the same conditional risk for the
prediction problem but different total risk at `θ = 0`. -/
theorem condRisk_eq_totalRisk_ne :
    condRisk modelI 0 predLoss betOne = condRisk modelJ 0 predLoss betOne ∧
      totalRisk modelI predLoss betOne 0 ≠ totalRisk modelJ predLoss betOne 0 :=
  ⟨condRisk_pred_eq, by rw [totalRisk_pred_modelI_zero, totalRisk_pred_modelJ_zero]; norm_num⟩

/-- The same separation for a decision problem carried by the observed cell,
where the total risk is *exactly* the ancillary mass times the conditional
risk: `1/8 = (1/2)·(1/4)` versus `1/12 = (1/3)·(1/4)`. -/
theorem condRisk_indZero_eq_totalRisk_ne :
    condRisk modelI 0 indZero actZero = condRisk modelJ 0 indZero actZero ∧
      totalRisk modelI indZero actZero 0 ≠ totalRisk modelJ indZero actZero 0 :=
  ⟨condRisk_indZero_eq, by
    rw [totalRisk_indZero_modelI_zero, totalRisk_indZero_modelJ_zero]; norm_num⟩

section Packed

attribute [local instance] PackedFiniteInferenceBase.sampleFintype
  PackedFiniteInferenceBase.sampleNonempty PackedFiniteStatistic.codomainFintype
  PackedFiniteStatistic.codomainNonempty

/-- The observed laminal conditional PMFs of the two reduced experiments of the
`SC_red` witness agree; this is the mass clause of `StrictnessSC.SCred_IJ`. -/
theorem laminalConditionalPMF_inducedModelI_eq_inducedModelJ (theta : Fin 2) (y : Fin 4) :
    ReducedStable.laminalConditionalPMF idStatI.inducedModel
        (idStatI.statistic packedI.outcome) theta y =
      ReducedStable.laminalConditionalPMF idStatJ.inducedModel
        (idStatJ.statistic packedJ.outcome) theta y :=
  (laminalConditionalPMF_congr (fun θ x ↦ inducedModelI_pmf θ x)
      (idStatI.statistic packedI.outcome) theta y).trans
    ((condI_eq_condJ theta y).trans
      (laminalConditionalPMF_congr (fun θ x ↦ inducedModelJ_pmf θ x)
        (idStatJ.statistic packedJ.outcome) theta y).symm)

/-- **Decision-risk invariance for the packed `SC_red` witness.** -/
theorem SCred_witness_condRisk_eq (A : Type) [Fintype A]
    (loss : A → Fin 4 → ℝ) (d : Fin 4 → A) (theta : Fin 2) :
    condRisk idStatI.inducedModel (idStatI.statistic packedI.outcome) loss d theta =
      condRisk idStatJ.inducedModel (idStatJ.statistic packedJ.outcome) loss d theta :=
  condRisk_congr _ _ _ _ loss d theta
    (fun theta y ↦ laminalConditionalPMF_inducedModelI_eq_inducedModelJ theta y)

/-- The prediction problem on the packed base: the total risk is `5/8` at
`θ = 0`, because the induced model has the pmf table of `modelI`. -/
theorem totalRisk_inducedModelI_zero :
    totalRisk idStatI.inducedModel predLoss betOne 0 = 5 / 8 :=
  (totalRisk_congr idStatI.inducedModel modelI predLoss betOne
    (fun theta x ↦ inducedModelI_pmf theta x) 0).trans totalRisk_pred_modelI_zero

theorem totalRisk_inducedModelJ_zero :
    totalRisk idStatJ.inducedModel predLoss betOne 0 = 3 / 4 :=
  (totalRisk_congr idStatJ.inducedModel modelJ predLoss betOne
    (fun theta x ↦ inducedModelJ_pmf theta x) 0).trans totalRisk_pred_modelJ_zero

/-- `SC_red` transfers conditional risks but not unconditional ones, on the very
pair of packed experiments which separates `S` from `SC_red`. -/
theorem SCred_witness_condRisk_eq_totalRisk_ne :
    (∀ (A : Type) [Fintype A] (loss : A → Fin 4 → ℝ) (d : Fin 4 → A) (theta : Fin 2),
        condRisk idStatI.inducedModel (idStatI.statistic packedI.outcome) loss d theta =
          condRisk idStatJ.inducedModel (idStatJ.statistic packedJ.outcome) loss d theta) ∧
      totalRisk idStatI.inducedModel predLoss betOne 0 ≠
        totalRisk idStatJ.inducedModel predLoss betOne 0 :=
  ⟨SCred_witness_condRisk_eq, by
    rw [totalRisk_inducedModelI_zero, totalRisk_inducedModelJ_zero]; norm_num⟩

end Packed

/-! The bijection-transport theorem is not vacuous: it fires on the witness with
the identity relabelling (the relabelling used by `StrictnessSC.SCred_IJ`). -/

theorem condRisk_equiv_witness_applies :
    condRisk modelJ 0 (fun a y ↦ predLoss a ((Equiv.refl (Fin 4)) y))
        (fun y ↦ betOne ((Equiv.refl (Fin 4)) y)) 0 =
      condRisk modelI 0 predLoss betOne 0 :=
  condRisk_equiv modelI modelJ 0 0 (Equiv.refl (Fin 4))
    (fun theta y ↦ condI_eq_condJ theta y) predLoss betOne 0

end Witness

end DecisionRisk
end VennDiagrams

/-! ## Axiom audit of the main declarations -/

#print axioms VennDiagrams.DecisionRisk.condRisk_pointLoss_family_eq_iff
#print axioms VennDiagrams.DecisionRisk.condRisk_congr
#print axioms VennDiagrams.DecisionRisk.condRisk_equiv
#print axioms VennDiagrams.DecisionRisk.condRisk_invariance_of_laminal_bijection
#print axioms VennDiagrams.DecisionRisk.eventMass_mul_condRisk
#print axioms VennDiagrams.DecisionRisk.totalRisk_eq_eventMass_mul_condRisk_add
#print axioms VennDiagrams.DecisionRisk.totalRisk_eq_eventMass_mul_condRisk_of_support
#print axioms VennDiagrams.DecisionRisk.exists_eventMass_laminalCell_eq
#print axioms VennDiagrams.DecisionRisk.mixtureRisk_eq_eventMass_mul_mixtureCondRisk_add
#print axioms VennDiagrams.DecisionRisk.eventMass_mul_condRiskOn_eq
#print axioms VennDiagrams.DecisionRisk.Witness.cellMass_modelI
#print axioms VennDiagrams.DecisionRisk.Witness.condRisk_eq_totalRisk_ne
#print axioms VennDiagrams.DecisionRisk.Witness.condRisk_indZero_eq_totalRisk_ne
#print axioms VennDiagrams.DecisionRisk.Witness.totalRisk_pred_ne
#print axioms VennDiagrams.DecisionRisk.Witness.condRisk_indZero_varies
#print axioms VennDiagrams.DecisionRisk.Witness.condRisk_equiv_witness_applies
#print axioms VennDiagrams.DecisionRisk.Witness.SCred_witness_condRisk_eq
#print axioms VennDiagrams.DecisionRisk.Witness.SCred_witness_condRisk_eq_totalRisk_ne
#print axioms VennDiagrams.DecisionRisk.totalRisk_congr
