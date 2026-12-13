import VennDiagrams.S10_EFAncillary

/-!
# A finite witness: ancillary does not imply stable

Evans and Frangakis (2023) insist that stability is a genuine restriction on
ancillarity.  This module certifies the strictness of the hierarchy
`Ancillary ⊋ Stable = Strong = Minimal` on an explicit two-parameter model, so
that Propositions 1 and 2 (i) of that paper are not vacuous.

The model has `X = Fin 4` and `Θ = Bool` with

| x | P_{θ = false} | P_{θ = true} |
|---|----------------|---------------|
| 0 | 1/4            | 1/8           |
| 1 | 1/4            | 3/8           |
| 2 | 1/4            | 3/8           |
| 3 | 1/4            | 1/8           |

The two margins `A x = (x < 2)` and `B x = (x even)` both have the
parameter-free distribution `(1/2, 1/2)`, while their joint distribution is the
model itself and therefore depends on the parameter.  Hence `A` is ancillary
but `(A, B)` is not, so `A` is neither minimal, stable nor strong.
-/

set_option linter.unusedSectionVars false

open Finset Classical
open scoped BigOperators

namespace VennDiagrams
namespace EF

universe u v w

variable {Theta : Type u} {X : Type v}
variable [Fintype Theta] [Nonempty Theta] [Fintype X] [Nonempty X]

/-- The distribution of `θ = false`. -/
noncomputable def weightFalse : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]

/-- The distribution of `θ = true`. -/
noncomputable def weightTrue : Fin 4 → ℝ := ![1 / 8, 3 / 8, 3 / 8, 1 / 8]

/-- The two-parameter witness model. -/
noncomputable def witnessModel : FiniteModel Bool (Fin 4) where
  pmf theta x := if theta then weightTrue x else weightFalse x
  pmf_nonneg := by
    intro theta x
    cases theta <;> fin_cases x <;> simp [weightFalse, weightTrue] <;> norm_num
  pmf_sum_one := by
    intro theta
    cases theta <;>
      rw [Fin.sum_univ_four] <;> simp [weightFalse, weightTrue] <;> norm_num

/-- The `A` margin. -/
def marginA : Fin 4 → Bool := ![false, false, true, true]

/-- The `B` margin. -/
def marginB : Fin 4 → Bool := ![false, true, false, true]

/-! ## Explicit fibres of the two margins -/

theorem fib_marginA_false : fib marginA false = {0, 1} := by
  ext x
  fin_cases x <;> simp [fib, marginA]

theorem fib_marginA_true : fib marginA true = {2, 3} := by
  ext x
  fin_cases x <;> simp [fib, marginA]

theorem fib_marginB_false : fib marginB false = {0, 2} := by
  ext x
  fin_cases x <;> simp [fib, marginB]

theorem fib_marginB_true : fib marginB true = {1, 3} := by
  ext x
  fin_cases x <;> simp [fib, marginB]

theorem fib_joint_false_false :
    fib (fun x ↦ (marginA x, marginB x)) (false, false) = {0} := by
  ext x
  fin_cases x <;> simp [fib, marginA, marginB]

/-! ## The witness computations -/

theorem witness_marginA_ancillary : Ancillary witnessModel marginA := by
  rw [ancillary_iff_eventMass_fib]
  intro theta psi a
  cases a
  · rw [fib_marginA_false]
    cases theta <;> cases psi <;>
      simp [ReducedStable.eventMass, witnessModel, weightFalse, weightTrue] <;> norm_num
  · rw [fib_marginA_true]
    cases theta <;> cases psi <;>
      simp [ReducedStable.eventMass, witnessModel, weightFalse, weightTrue] <;> norm_num

theorem witness_marginB_ancillary : Ancillary witnessModel marginB := by
  rw [ancillary_iff_eventMass_fib]
  intro theta psi a
  cases a
  · rw [fib_marginB_false]
    cases theta <;> cases psi <;>
      simp [ReducedStable.eventMass, witnessModel, weightFalse, weightTrue] <;> norm_num
  · rw [fib_marginB_true]
    cases theta <;> cases psi <;>
      simp [ReducedStable.eventMass, witnessModel, weightFalse, weightTrue] <;> norm_num

/-- The joint statistic of the two margins is *not* ancillary: it is the model
itself, and the two parameter distributions differ at `x = 0`. -/
theorem witness_joint_not_ancillary :
    ¬ Ancillary witnessModel (fun x ↦ (marginA x, marginB x)) := by
  rw [ancillary_iff_eventMass_fib]
  intro h
  have hp := h false true (false, false)
  rw [fib_joint_false_false] at hp
  simp [ReducedStable.eventMass, witnessModel, weightFalse, weightTrue] at hp

/-- Therefore the `A` margin is ancillary but not minimal. -/
theorem witness_marginA_not_minimal : ¬ MinimalAncillary witnessModel marginA := by
  intro h
  exact witness_joint_not_ancillary
    (h.2 Bool marginB witness_marginB_ancillary)

/-- And it is ancillary but not stable. -/
theorem witness_marginA_not_stable : ¬ StableAncillary witnessModel marginA := by
  intro h
  exact witness_marginA_not_minimal
    ((stableAncillary_iff_minimalAncillary witnessModel marginA).mp h)

/-- And it is ancillary but not strong. -/
theorem witness_marginA_not_strong : ¬ StrongAncillary witnessModel marginA := by
  intro h
  exact witness_marginA_not_stable
    (stableAncillary_of_strongAncillary witnessModel h)

/-- The strictness statement: the minimal (equivalently stable, equivalently
strong) ancillaries are a proper subclass of the ancillary statistics. -/
theorem ancillary_strictly_weaker_than_stable :
    Ancillary witnessModel marginA ∧ ¬ StableAncillary witnessModel marginA :=
  ⟨witness_marginA_ancillary, witness_marginA_not_stable⟩

end EF
end VennDiagrams
