import VennDiagrams.S22_AncillaryStructure
import VennDiagrams.S23_LaminalReduction
import VennDiagrams.S24_ProductCongruence
import VennDiagrams.S25_ProductSCRedFailure
import VennDiagrams.S26_SpectralNormalForms
import VennDiagrams.S27_DecisionRisk

set_option pp.fullNames true

/-!
# S28 — Exploration atlas: proved boundaries, not blanket closure

This module collects the main generic and finite witnesses of the extension.
Unproved semantic compositions, exact `EvSC` fibre characterisation,
optimal-complexity assertions and arbitrary-support products are deliberately
absent.  A spectral equivalence compares finite tables up to relabelling; it is
not an algorithmic complexity theorem.
-/

open Finset
open scoped BigOperators

namespace VennDiagrams
namespace ExplorationAtlas

universe u v

/-- Coarsenings of the laminal relation, equivalently partitions of its cells. -/
noncomputable def cellCoarsenings {Theta : Type u} [Fintype Theta] [Nonempty Theta]
    {X : Type v} [Fintype X] [Nonempty X] (E : FiniteModel Theta X) :
    {s : Setoid X // EF.laminalSetoid E ≤ s} ≃ Setoid (EF.LaminalCells E) :=
  EF.coarseningEquivCellSetoid E

/-- Neither possible inclusion of raw and reduced laminal cells is general, even
for minimal sufficient statistics. -/
theorem laminal_reduction_has_no_monotonicity :
    (∃ (E : FiniteModel (Fin 2) (Fin 4)) (T : Fin 4 → Fin 3),
        FiniteMinimalSufficient E T ∧
          ∃ x : Fin 4, ¬ (ReducedStable.laminalCell (inducedModel E T) (T x) ⊆
            Finset.image T (ReducedStable.laminalCell E x))) ∧
      (∃ (E : FiniteModel (Fin 2) (Fin 5)) (T : Fin 5 → Fin 4),
        FiniteMinimalSufficient E T ∧
          ∃ x : Fin 5, ¬ (Finset.image T (ReducedStable.laminalCell E x) ⊆
            ReducedStable.laminalCell (inducedModel E T) (T x))) :=
  LaminalAuditM5.no_monotonicity_in_either_direction

/-- The naive product of componentwise minimal sufficient statistics is not
minimal sufficient in the explicit strictly positive product model. -/
theorem product_statistic_can_fail_minimality :
    ¬ FiniteMinimalSufficient (ProductM1.productModel ProductM1.Eex ProductM1.Fex)
      (fun p : Fin 2 × Fin 2 => (id p.1, id p.2)) :=
  ProductM1.productStatistic_not_minimalSufficient

/-- The genuine counterexample to product preservation of reduced stable
conditionality, with both models reduced to five likelihood classes. -/
theorem reducedStable_products_can_be_incompatible :
    ¬ packedFiniteReducedStableConditionalityRelation.{0, 0}
      ProductSC.prodPBase ProductSC.prodQBase :=
  ProductSC.not_reducedStable_prodP_prodQ

/-- Both marked canonical tables characterise the corresponding packed
relations, without assuming raw-laminal naturality. -/
theorem spectral_characterisations {Theta : Type u} [Fintype Theta] [Nonempty Theta]
    (I J : PackedFiniteInferenceBase.{u,v} Theta) :
    ((specS I).Equiv (specS J) ↔ packedFiniteSufficiencyRelation I J) ∧
    ((specSCred I).Equiv (specSCred J) ↔
      packedFiniteReducedStableConditionalityRelation I J) :=
  ⟨specS_equiv_iff_sufficiency I J, specSCred_equiv_iff_reducedStable I J⟩

/-- Equal observed conditional risks need not determine unconditional risk. -/
theorem conditional_risk_does_not_determine_total_risk :
    DecisionRisk.condRisk StrictnessSC.modelI 0 DecisionRisk.Witness.predLoss
        DecisionRisk.Witness.betOne =
      DecisionRisk.condRisk StrictnessSC.modelJ 0 DecisionRisk.Witness.predLoss
        DecisionRisk.Witness.betOne ∧
    DecisionRisk.totalRisk StrictnessSC.modelI DecisionRisk.Witness.predLoss
        DecisionRisk.Witness.betOne 0 ≠
      DecisionRisk.totalRisk StrictnessSC.modelJ DecisionRisk.Witness.predLoss
        DecisionRisk.Witness.betOne 0 :=
  DecisionRisk.Witness.condRisk_eq_totalRisk_ne

end ExplorationAtlas
end VennDiagrams
