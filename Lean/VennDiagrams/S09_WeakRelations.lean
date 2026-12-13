import VennDiagrams.S01_Relations
import VennDiagrams.S03_LikelihoodProcedures
import VennDiagrams.S04_StatisticalPrimitives
import VennDiagrams.S05_SufficiencyConditionality

/-!
# Weak sufficiency and weak conditionality (thesis §3.2, Lemmas 3.2--3.3, Theorem 3.2)

This module formalizes the *weak* relations of the thesis (Lincovil, §3.2) for
finite experiments whose sample spaces may differ from one inference base to
the next, exactly as the packed universe of `S05` does for `L`, `S` and `C`.

* `SWrel` is the weak sufficiency relation: same experiment and positively
  proportional observed likelihoods.  On a finite effective model the second
  condition is equivalent to equality of the value of a minimal sufficient
  statistic (`SWrel_iff_statistic_eq` and `SWrel_iff_finiteMinimalSufficient`),
  which is the thesis's definition.
* `CWrel` is the weak conditional relation: `M` is a `1/2`-mixture of the two
  components `N` and `E` and the observed outcome of `M` is the observed
  outcome of `N` inside the mixture, or the roles are reversed.  The thesis's
  experimental indicator `(a, x_a)` is the side of the sum type.

Main results, all with hypotheses matching the thesis:

* `SWrel_isEquivalence` : Lemma 3.2(a).
* `CWrel_irrefl`, `CWrel_not_transitive` : Lemma 3.2(b).
* `preservingClass_L_ssubset_SW`, `preservingClass_L_ssubset_CW` : Lemma 3.3.
* `closure_SW_CW_eq_L` and `preservingClass_L_eq_SW_inter_CW` : Theorem 3.2,
  `G_L = G_{SW} ∩ G_{CW}`, for *every* codomain type `A`.

Nothing here assumes the disputed `A.3(a)`; the only facts used from the
repository are the abstract relation lemmas of `S01` and `Proportional` from
`S03`.
-/

open Set Finset
open scoped BigOperators

namespace VennDiagrams
namespace WeakRelations

universe u v w

/-! ## A heterogeneous universe of finite inference bases -/

/-- A finite inference base whose sample space may vary from base to base.
`outcome_effective` records that the observed outcome has positive mass at
some parameter value, exactly the `outcome_effective` field of the packed
inference bases of `S05`. -/
structure WBase (Theta : Type u) [Fintype Theta] [Nonempty Theta] where
  Sample : Type v
  [sampleFintype : Fintype Sample]
  pmf : Theta → Sample → ℝ
  pmf_nonneg : ∀ θ x, 0 ≤ pmf θ x
  pmf_sum_one : ∀ θ, (∑ x, pmf θ x) = 1
  outcome : Sample
  outcome_effective : ∃ θ, 0 < pmf θ outcome

attribute [instance] WBase.sampleFintype

namespace WBase

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]

/-- The observed likelihood of a weak inference base. -/
def likelihood (I : WBase.{u, v} Theta) : Theta → ℝ := fun θ => I.pmf θ I.outcome

theorem exists_likelihood_pos (I : WBase.{u, v} Theta) : ∃ θ, 0 < I.likelihood θ :=
  I.outcome_effective

end WBase

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]

/-- Same experiment, up to a relabelling of the sample space.  When the
relabelling is the identity this is literally `E₁ = E₂`. -/
def SameExperiment (I J : WBase.{u, v} Theta) : Prop :=
  ∃ e : I.Sample ≃ J.Sample, ∀ θ x, I.pmf θ x = J.pmf θ (e x)

theorem sameExperiment_refl (I : WBase.{u, v} Theta) : SameExperiment I I :=
  ⟨Equiv.refl _, fun _ _ => rfl⟩

theorem sameExperiment_symm {I J : WBase.{u, v} Theta}
    (h : SameExperiment I J) : SameExperiment J I := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun θ y => ?_⟩
  have h := he θ (e.symm y)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem sameExperiment_trans {I J K : WBase.{u, v} Theta}
    (h₁ : SameExperiment I J) (h₂ : SameExperiment J K) : SameExperiment I K := by
  obtain ⟨e, he⟩ := h₁
  obtain ⟨f, hf⟩ := h₂
  exact ⟨e.trans f, fun θ x => (he θ x).trans (hf θ (e x))⟩

/-- The likelihood relation of the thesis on this universe. -/
def Lrel (I J : WBase.{u, v} Theta) : Prop := Proportional I.likelihood J.likelihood

theorem Lrel_isEquivalence : Equivalence (Lrel.{u, v} (Theta := Theta)) :=
  likelihoodRelation_isEquivalence _

/-! ## The weak sufficiency relation -/

/-- The weak sufficiency relation: same experiment and proportional observed
likelihoods.  The thesis states the second condition as equality of the value
of a minimal sufficient statistic; `SWrel_iff_statistic_eq` below proves the
two formulations agree. -/
def SWrel (I J : WBase.{u, v} Theta) : Prop :=
  SameExperiment I J ∧ Proportional I.likelihood J.likelihood

theorem SWrel_refl (I : WBase.{u, v} Theta) : SWrel I I :=
  ⟨sameExperiment_refl I, proportional_refl _⟩

theorem SWrel_symm {I J : WBase.{u, v} Theta} (h : SWrel I J) : SWrel J I :=
  ⟨sameExperiment_symm h.1, proportional_symm h.2⟩

theorem SWrel_trans {I J K : WBase.{u, v} Theta}
    (h₁ : SWrel I J) (h₂ : SWrel J K) : SWrel I K :=
  ⟨sameExperiment_trans h₁.1 h₂.1, proportional_trans h₁.2 h₂.2⟩

/-- Lemma 3.2(a): the weak sufficiency relation is an equivalence relation. -/
theorem SWrel_isEquivalence : Equivalence (SWrel.{u, v} (Theta := Theta)) :=
  ⟨SWrel_refl, fun h => SWrel_symm h, fun h₁ h₂ => SWrel_trans h₁ h₂⟩

theorem SWrel_le_L : SWrel.{u, v} (Theta := Theta) ≤ Lrel := fun _ _ h => h.2

/-- The `SWrel`-class of `I` is the piece of the `L`-class of `I` formed by the
inference bases of the same experiment (thesis, §3.2, right after the
definition of the weak sufficiency relation). -/
theorem SWrel_class_eq (I : WBase.{u, v} Theta) :
    relationClass SWrel I = {J | SameExperiment I J} ∩ relationClass Lrel I := by
  ext J
  exact Iff.rfl

/-- The base obtained by observing a different outcome of the same experiment.
The weak sufficiency step of the weak Birnbaum chain moves inside a fixed
model with this operation. -/
def reobserve (M : WBase.{u, v} Theta) (x : M.Sample) (hx : ∃ θ, 0 < M.pmf θ x) :
    WBase.{u, v} Theta where
  Sample := M.Sample
  sampleFintype := M.sampleFintype
  pmf := M.pmf
  pmf_nonneg := M.pmf_nonneg
  pmf_sum_one := M.pmf_sum_one
  outcome := x
  outcome_effective := hx

@[simp] theorem reobserve_likelihood (M : WBase.{u, v} Theta) (x : M.Sample)
    (hx : ∃ θ, 0 < M.pmf θ x) (θ : Theta) :
    (reobserve M x hx).likelihood θ = M.pmf θ x := rfl

theorem sameExperiment_reobserve (M : WBase.{u, v} Theta) (x : M.Sample)
    (hx : ∃ θ, 0 < M.pmf θ x) : SameExperiment M (reobserve M x hx) :=
  ⟨Equiv.refl _, fun _ _ => rfl⟩

/-! ## The weak conditional relation -/

/-- The mixture model with components `A` and `B` and mixture probability
`p = 1/2`.  An outcome is either a first-component outcome, carrying mass
`1/2 * A.pmf θ x`, or a second-component outcome, carrying
`1/2 * B.pmf θ y`. -/
noncomputable def mixture (A B : WBase.{u, v} Theta) : WBase.{u, v} Theta where
  Sample := A.Sample ⊕ B.Sample
  sampleFintype := by
    letI : Fintype A.Sample := A.sampleFintype
    letI : Fintype B.Sample := B.sampleFintype
    exact inferInstance
  pmf θ s := Sum.elim (fun x => (1 / 2 : ℝ) * A.pmf θ x)
    (fun y => (1 / 2 : ℝ) * B.pmf θ y) s
  pmf_nonneg θ s := by
    cases s with
    | inl x => exact mul_nonneg (by norm_num) (A.pmf_nonneg θ x)
    | inr y => exact mul_nonneg (by norm_num) (B.pmf_nonneg θ y)
  pmf_sum_one θ := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.mul_sum, ← Finset.mul_sum, A.pmf_sum_one θ, B.pmf_sum_one θ]
    norm_num
  outcome := Sum.inl A.outcome
  outcome_effective := by
    obtain ⟨θ, hθ⟩ := A.outcome_effective
    exact ⟨θ, by
      show (0 : ℝ) < (1 / 2) * A.pmf θ A.outcome
      exact mul_pos (by norm_num) hθ⟩

@[simp] theorem mixture_pmf_inl (A B : WBase.{u, v} Theta) (θ : Theta) (x : A.Sample) :
    (mixture A B).pmf θ (Sum.inl x) = (1 / 2) * A.pmf θ x := rfl

@[simp] theorem mixture_pmf_inr (A B : WBase.{u, v} Theta) (θ : Theta) (y : B.Sample) :
    (mixture A B).pmf θ (Sum.inr y) = (1 / 2) * B.pmf θ y := rfl

@[simp] theorem mixture_outcome (A B : WBase.{u, v} Theta) :
    (mixture A B).outcome = Sum.inl A.outcome := rfl

/-- The observed likelihood of the mixture is one half of the observed
likelihood of the component in the observed slot. -/
@[simp] theorem mixture_likelihood (A B : WBase.{u, v} Theta) (θ : Theta) :
    (mixture A B).likelihood θ = (1 / 2) * A.likelihood θ := rfl

/-- `M` is the `1/2`-mixture of `N` (first component, in the observed slot of
`M`) with `E` (second component). -/
def CWmix (M N : WBase.{u, v} Theta) : Prop :=
  ∃ (E : WBase.{u, v} Theta) (e : M.Sample ≃ N.Sample ⊕ E.Sample),
    (∀ θ x, M.pmf θ (e.symm (Sum.inl x)) = (1 / 2) * N.pmf θ x) ∧
      (∀ θ y, M.pmf θ (e.symm (Sum.inr y)) = (1 / 2) * E.pmf θ y) ∧
        M.outcome = e.symm (Sum.inl N.outcome)

/-- The weak conditional relation: the mixture relation in one direction or
with the roles of the two inference bases reversed. -/
def CWrel (M N : WBase.{u, v} Theta) : Prop := CWmix M N ∨ CWmix N M

theorem CWrel_symm {M N : WBase.{u, v} Theta} (h : CWrel M N) : CWrel N M :=
  Or.symm h

theorem CWrel_comm {M N : WBase.{u, v} Theta} : CWrel M N ↔ CWrel N M :=
  ⟨CWrel_symm, CWrel_symm⟩

/-- A mixture and the component in the observed slot have observed likelihoods
in the exact ratio `1 : 2`. -/
theorem CWmix_likelihood {M N : WBase.{u, v} Theta} (h : CWmix M N) (θ : Theta) :
    M.likelihood θ = (1 / 2) * N.likelihood θ := by
  obtain ⟨E, e, h1, -, hout⟩ := h
  rw [WBase.likelihood, hout, h1 θ N.outcome, WBase.likelihood]

theorem CWmix_proportional {M N : WBase.{u, v} Theta} (h : CWmix M N) :
    Proportional M.likelihood N.likelihood :=
  ⟨1 / 2, by norm_num, CWmix_likelihood h⟩

theorem CWrel_le_L : CWrel.{u, v} (Theta := Theta) ≤ Lrel := by
  intro M N h
  rcases h with h | h
  · exact CWmix_proportional h
  · exact proportional_symm (CWmix_proportional h)

/-- Cardinality invariant of a mixture step: the mixture has as many outcomes
as the two components together. -/
theorem CWmix_card {M N : WBase.{u, v} Theta} (h : CWmix M N) :
    ∃ E : WBase.{u, v} Theta,
      Fintype.card M.Sample = Fintype.card N.Sample + Fintype.card E.Sample := by
  obtain ⟨E, e, -⟩ := h
  exact ⟨E, by rw [Fintype.card_congr e, Fintype.card_sum]⟩

/-! ## The weak Birnbaum chain `C_W -> S_W -> C_W` and `closure (S_W ∪ C_W) = L` -/

/-- The chain behind Theorem 3.2: two inference bases with proportional
observed likelihoods are connected by three steps, `C_W`, `S_W`, `C_W`.
The mixture of `J` and `I` has an outcome in the `J`-slot (`M`) and one in the
`I`-slot (`MI`); the two are related by `S_W` because they are outcomes of the
same experiment whose likelihoods differ by the proportionality constant, and
each sits in the observed slot of its own component. -/
theorem L_le_closure : Lrel.{u, v} (Theta := Theta) ≤
    equivalenceClosure (relationUnion SWrel CWrel) := by
  intro I J hL
  obtain ⟨k, hk, hfg⟩ := hL
  let M : WBase.{u, v} Theta := mixture J I
  have hpos : ∃ θ, 0 < M.pmf θ (Sum.inr I.outcome) := by
    obtain ⟨θ, hθ⟩ := I.outcome_effective
    exact ⟨θ, by
      show (0 : ℝ) < (1 / 2) * I.pmf θ I.outcome
      exact mul_pos (by norm_num) hθ⟩
  let MI : WBase.{u, v} Theta := reobserve M (Sum.inr I.outcome) hpos
  have hMIlik : ∀ θ, MI.likelihood θ = (1 / 2) * I.likelihood θ := fun θ => rfl
  have hMlik : ∀ θ, M.likelihood θ = (1 / 2) * J.likelihood θ := fun θ => rfl
  have hCWMI : CWmix MI I := by
    refine ⟨J, Equiv.sumComm _ _, ?_, ?_, ?_⟩
    · intro θ x
      show M.pmf θ ((Equiv.sumComm J.Sample I.Sample).symm (Sum.inl x)) = (1 / 2) * I.pmf θ x
      rfl
    · intro θ y
      show M.pmf θ ((Equiv.sumComm J.Sample I.Sample).symm (Sum.inr y)) = (1 / 2) * J.pmf θ y
      rfl
    · show Sum.inr I.outcome = (Equiv.sumComm J.Sample I.Sample).symm (Sum.inl I.outcome)
      rfl
  have hCWMJ : CWmix M J :=
    ⟨I, Equiv.refl _, fun θ x => rfl, fun θ y => rfl, rfl⟩
  have hSW : SWrel M MI := by
    refine ⟨⟨Equiv.refl _, fun θ x => rfl⟩, k⁻¹, inv_pos.mpr hk, fun θ => ?_⟩
    rw [hMlik θ, hMIlik θ, hfg θ]
    have hk0 : k ≠ 0 := ne_of_gt hk
    field_simp
  have s1 : equivalenceClosure (relationUnion SWrel CWrel) I MI :=
    Relation.EqvGen.rel _ _ (Or.inr (Or.inr hCWMI))
  have s2 : equivalenceClosure (relationUnion SWrel CWrel) MI M :=
    Relation.EqvGen.rel _ _ (Or.inl (SWrel_symm hSW))
  have s3 : equivalenceClosure (relationUnion SWrel CWrel) M J :=
    Relation.EqvGen.rel _ _ (Or.inr (Or.inl hCWMJ))
  exact Relation.EqvGen.trans I MI J s1 (Relation.EqvGen.trans MI M J s2 s3)

/-- The weak sufficiency and weak conditional relations generate the likelihood
relation: Theorem 3.2 at the level of relations. -/
theorem closure_SW_CW_eq_L :
    equivalenceClosure (relationUnion SWrel CWrel) = Lrel.{u, v} (Theta := Theta) := by
  apply le_antisymm
  · refine equivalenceClosure_minimal Lrel_isEquivalence ?_
    intro i j hij
    rcases hij with h | h
    · exact SWrel_le_L i j h
    · exact CWrel_le_L i j h
  · exact L_le_closure

/-- Theorem 3.2: a statistical report preserves the likelihood relation if and
only if it preserves both the weak sufficiency and the weak conditional
relations, for every codomain type `A`. -/
theorem preservingClass_L_eq_SW_inter_CW (A : Type w) :
    preservingClass A (Lrel.{u, v} (Theta := Theta)) =
      preservingClass A (SWrel.{u, v} (Theta := Theta)) ∩
        preservingClass A (CWrel.{u, v} (Theta := Theta)) :=
  joint_preserving_eq_likelihood_preserving closure_SW_CW_eq_L

/-- The joint form of Lemma 3.2(b) of `S01`: preserving `S_W` and `C_W`
jointly is the same as preserving their union. -/
theorem preservingClass_SW_inter_CW (A : Type w) :
    preservingClass A (SWrel.{u, v} (Theta := Theta)) ∩
        preservingClass A (CWrel.{u, v} (Theta := Theta)) =
      preservingClass A (relationUnion SWrel CWrel) :=
  (preservingClass_union (A := A) SWrel CWrel).symm

/-! ## Lemma 3.2(b): `C_W` is neither reflexive nor transitive

The refutations only use the exact `1 : 2` ratio of observed likelihoods across
a mixture step (`CWmix_likelihood`), so they are independent of the parameter
dependence of the models. -/

/-- A base on a uniform finite sample space with uniform mass `1/n`.  The
sample type is lifted so that the base lives in any universe level. -/
noncomputable def uniformBase (n : ℕ) (hn : n ≠ 0) : WBase.{u, v} Theta where
  Sample := ULift.{v, 0} (Fin n)
  sampleFintype := inferInstance
  pmf _ _ := (n : ℝ)⁻¹
  pmf_nonneg _ _ := by positivity
  pmf_sum_one _ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_ulift, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hn)
  outcome := ULift.up ⟨0, Nat.pos_of_ne_zero hn⟩
  outcome_effective :=
    ⟨Classical.arbitrary Theta,
      inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)⟩

@[simp] theorem uniformBase_likelihood (n : ℕ) (hn : n ≠ 0) (θ : Theta) :
    (uniformBase (Theta := Theta) n hn).likelihood θ = (n : ℝ)⁻¹ := rfl

/-- `C_W` is irreflexive: a mixture step halves the observed likelihood, and
observed likelihoods are positive. -/
theorem CWrel_irrefl (M : WBase.{u, v} Theta) : ¬ CWrel M M := by
  obtain ⟨θ, hθ⟩ := M.exists_likelihood_pos
  intro h
  have hhalf : M.likelihood θ = (1 / 2) * M.likelihood θ := by
    rcases h with h | h
    · exact CWmix_likelihood h θ
    · exact CWmix_likelihood h θ
  linarith

/-- The first element of the three-element chain: a base with a single outcome. -/
noncomputable def chain0 : WBase.{u, v} Theta := uniformBase 1 (by norm_num)

/-- The second element: a mixture of `chain0` with itself. -/
noncomputable def chain1 : WBase.{u, v} Theta := mixture chain0 chain0

/-- The third element: a mixture of `chain1` with itself, i.e. a super mixture
model in the sense of §3.3 whose components are themselves mixtures. -/
noncomputable def chain2 : WBase.{u, v} Theta := mixture chain1 chain1

theorem chain0_mix_chain1 : CWmix (Theta := Theta) chain1 chain0 := by
  refine ⟨chain0, Equiv.refl _, ?_, ?_, ?_⟩
  · intro θ x
    rfl
  · intro θ y
    rfl
  · rfl

theorem chain1_mix_chain2 : CWmix (Theta := Theta) chain2 chain1 := by
  refine ⟨chain1, Equiv.refl _, ?_, ?_, ?_⟩
  · intro θ x
    rfl
  · intro θ y
    rfl
  · rfl

theorem chain_likelihood_zero (θ : Theta) : chain0.likelihood θ = 1 := by
  simp [chain0]

theorem chain_likelihood_one (θ : Theta) : chain1.likelihood θ = 1 / 2 := by
  simp [chain1, chain0]

theorem chain_likelihood_two (θ : Theta) : chain2.likelihood θ = 1 / 4 := by
  simp [chain2, chain1, chain0]
  norm_num

/-- The two ends of the chain are not `C_W`-related: their observed likelihoods
stand in ratio `1 : 4`, whereas a mixture step relates `1 : 2`. -/
theorem chain0_not_CWrel_chain2 :
    ¬ CWrel (Theta := Theta) (chain0 : WBase.{u, v} Theta) (chain2 : WBase.{u, v} Theta) := by
  let θ : Theta := Classical.arbitrary Theta
  rintro (h | h)
  · have hh := CWmix_likelihood h θ
    rw [chain_likelihood_zero θ, chain_likelihood_two θ] at hh
    norm_num at hh
  · have hh := CWmix_likelihood h θ
    rw [chain_likelihood_two θ, chain_likelihood_zero θ] at hh
    norm_num at hh

/-- Lemma 3.2(b), second half: `C_W` is not transitive. -/
theorem CWrel_not_transitive :
    ¬ ∀ a b c : WBase.{u, v} Theta,
      CWrel (Theta := Theta) a b → CWrel (Theta := Theta) b c →
        CWrel (Theta := Theta) a c := by
  intro hT
  have h01 : CWrel (Theta := Theta) chain0 chain1 := Or.inr chain0_mix_chain1
  have h12 : CWrel (Theta := Theta) chain1 chain2 := Or.inr chain1_mix_chain2
  exact chain0_not_CWrel_chain2 (hT chain0 chain1 chain2 h01 h12)

/-- Lemma 3.2(b) in one statement: `C_W` is not an equivalence relation. -/
theorem CWrel_not_equivalence : ¬ Equivalence (CWrel.{u, v} (Theta := Theta)) :=
  fun h => CWrel_irrefl (Theta := Theta) (uniformBase 1 (by norm_num)) (h.1 _)

/-! ## Lemma 3.3(a): `G_L ⊊ G_{S_W}` -/

/-- The one-outcome and the three-outcome uniform bases have proportional
observed likelihoods. -/
theorem Lrel_uniform_one_three (hn1 : (1 : ℕ) ≠ 0) (hn3 : (3 : ℕ) ≠ 0) :
    Lrel (uniformBase (Theta := Theta) 1 hn1 : WBase.{u, v} Theta)
      (uniformBase 3 hn3 : WBase.{u, v} Theta) := by
  refine ⟨3, by norm_num, fun θ => ?_⟩
  rw [uniformBase_likelihood, uniformBase_likelihood]
  norm_num

/-- The same two bases are *not* weakly sufficient for each other: weak
sufficiency forces an identification of the sample spaces. -/
theorem not_SWrel_uniform_one_three (hn1 : (1 : ℕ) ≠ 0) (hn3 : (3 : ℕ) ≠ 0) :
    ¬ SWrel (uniformBase (Theta := Theta) 1 hn1 : WBase.{u, v} Theta)
      (uniformBase 3 hn3 : WBase.{u, v} Theta) := by
  rintro ⟨⟨e, -⟩, -⟩
  have hcard : Fintype.card (ULift.{v, 0} (Fin 1)) = Fintype.card (ULift.{v, 0} (Fin 3)) :=
    Fintype.card_congr e
  simp at hcard

/-- There are bases with proportional observed likelihoods that are not related
by weak sufficiency: a one-outcome and a three-outcome experiment. -/
theorem SWrel_strict : ∃ I J : WBase.{u, v} Theta, Lrel I J ∧ ¬ SWrel I J :=
  ⟨uniformBase 1 (by norm_num), uniformBase 3 (by norm_num),
    Lrel_uniform_one_three _ _, not_SWrel_uniform_one_three _ _⟩

/-- Lemma 3.3(a): every report preserving `L` preserves `S_W`, and for every
nonempty codomain the inclusion of preserving classes is strict. -/
theorem preservingClass_L_ssubset_SW (A : Type w) [Nonempty A] :
    preservingClass A (Lrel.{u, v} (Theta := Theta)) ⊂
      preservingClass A (SWrel.{u, v} (Theta := Theta)) :=
  preservingClass_strict_antitone (A := A) SWrel_isEquivalence SWrel_le_L SWrel_strict

/-! ## Lemma 3.3(b): `G_L ⊊ G_{C_W}`

A weak conditional step relates the observed likelihoods of its two bases by
the exact factor `2` (`CWmix_likelihood`), so along a `C_W`-chain the observed
likelihoods are related by an integral power of `2`.  That invariant separates
the closure of `C_W` from `L`. -/

/-- Observed likelihoods related by an integral power of `2`. -/
def Pow2Rel (I J : WBase.{u, v} Theta) : Prop :=
  ∃ m n : ℕ, ∀ θ, (2 : ℝ) ^ m * I.likelihood θ = (2 : ℝ) ^ n * J.likelihood θ

theorem pow2Rel_refl (I : WBase.{u, v} Theta) : Pow2Rel I I :=
  ⟨0, 0, fun _ => by simp⟩

theorem pow2Rel_symm {I J : WBase.{u, v} Theta} (h : Pow2Rel I J) : Pow2Rel J I := by
  obtain ⟨m, n, hmn⟩ := h
  exact ⟨n, m, fun θ => (hmn θ).symm⟩

theorem pow2Rel_trans {I J K : WBase.{u, v} Theta}
    (h₁ : Pow2Rel I J) (h₂ : Pow2Rel J K) : Pow2Rel I K := by
  obtain ⟨m, n, hmn⟩ := h₁
  obtain ⟨p, q, hpq⟩ := h₂
  refine ⟨m + p, n + q, fun θ => ?_⟩
  rw [pow_add, pow_add]
  calc (2 : ℝ) ^ m * (2 : ℝ) ^ p * I.likelihood θ
      = (2 : ℝ) ^ p * ((2 : ℝ) ^ m * I.likelihood θ) := by ring
    _ = (2 : ℝ) ^ p * ((2 : ℝ) ^ n * J.likelihood θ) := by rw [hmn θ]
    _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ p * J.likelihood θ) := by ring
    _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ q * K.likelihood θ) := by rw [hpq θ]
    _ = (2 : ℝ) ^ n * (2 : ℝ) ^ q * K.likelihood θ := by ring

theorem pow2Rel_isEquivalence : Equivalence (Pow2Rel.{u, v} (Theta := Theta)) :=
  ⟨pow2Rel_refl, fun h => pow2Rel_symm h, fun h₁ h₂ => pow2Rel_trans h₁ h₂⟩

theorem CWrel_le_pow2Rel : CWrel.{u, v} (Theta := Theta) ≤ Pow2Rel := by
  intro M N h
  rcases h with h | h
  · refine ⟨1, 0, fun θ => ?_⟩
    rw [pow_one, pow_zero, CWmix_likelihood h θ]
    ring
  · refine ⟨0, 1, fun θ => ?_⟩
    rw [pow_zero, pow_one, CWmix_likelihood h θ]
    ring

theorem closure_CW_le_pow2Rel :
    equivalenceClosure (CWrel.{u, v} (Theta := Theta)) ≤ Pow2Rel :=
  equivalenceClosure_minimal pow2Rel_isEquivalence CWrel_le_pow2Rel

theorem closure_CW_le_L :
    equivalenceClosure (CWrel.{u, v} (Theta := Theta)) ≤ Lrel :=
  equivalenceClosure_minimal Lrel_isEquivalence CWrel_le_L

/-- No integral power of `2` relates `1` and `1/3`: the arithmetic core of the
separation `C̄_W ⊊ L`. -/
theorem three_mul_pow_two_ne_pow_two {m n : ℕ} : 3 * 2 ^ m ≠ 2 ^ n := by
  intro h
  have hdvd : 3 ∣ 2 ^ n := ⟨2 ^ m, by rw [← h, mul_comm]⟩
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hdvd
  norm_num at h32

/-- The one-outcome and the three-outcome uniform bases are not related by the
closure of `C_W`: their likelihood ratio `3` is not a power of `2`. -/
theorem not_closureCW_uniform_one_three (hn1 : (1 : ℕ) ≠ 0) (hn3 : (3 : ℕ) ≠ 0) :
    ¬ equivalenceClosure (CWrel.{u, v} (Theta := Theta))
      (uniformBase 1 hn1 : WBase.{u, v} Theta)
      (uniformBase 3 hn3 : WBase.{u, v} Theta) := by
  intro h
  obtain ⟨m, n, hmn⟩ := closure_CW_le_pow2Rel _ _ h
  have hθ := hmn (Classical.arbitrary Theta)
  rw [uniformBase_likelihood, uniformBase_likelihood] at hθ
  have h3 : (2 : ℝ) ^ m * 3 = (2 : ℝ) ^ n := by
    have h3' : (2 : ℝ) ^ m = (2 : ℝ) ^ n * (3 : ℝ)⁻¹ := by simpa using hθ
    have h3ne : (3 : ℝ) ≠ 0 := by norm_num
    field_simp at h3' ⊢
    linarith
  have hnat : 2 ^ m * 3 = 2 ^ n := by exact_mod_cast h3
  exact three_mul_pow_two_ne_pow_two (m := m) (n := n) (by rw [← hnat]; ring)

/-- Two bases with proportional observed likelihoods whose likelihood ratio is
not a power of `2`; hence not related by the closure of `C_W`. -/
theorem CWrel_strict : ∃ I J : WBase.{u, v} Theta,
    Lrel I J ∧ ¬ equivalenceClosure (CWrel.{u, v} (Theta := Theta)) I J :=
  ⟨uniformBase 1 (by norm_num), uniformBase 3 (by norm_num),
    Lrel_uniform_one_three _ _, not_closureCW_uniform_one_three _ _⟩

/-- Lemma 3.3(b): every report preserving `L` preserves `C_W`, and for every
nonempty codomain the inclusion of preserving classes is strict. -/
theorem preservingClass_L_ssubset_CW (A : Type w) [Nonempty A] :
    preservingClass A (Lrel.{u, v} (Theta := Theta)) ⊂
      preservingClass A (CWrel.{u, v} (Theta := Theta)) := by
  have h := preservingClass_strict_antitone (A := A)
    (equivalenceClosure_isEquivalence (CWrel.{u, v} (Theta := Theta)))
    closure_CW_le_L CWrel_strict
  rw [← preservingClass_equivalenceClosure] at h
  exact h

/-! ## Faithfulness of `S_W` with respect to minimal sufficiency

The thesis defines `(I₁, I₂) ∈ S_W` by `E₁ = E₂` together with the existence of
a minimal sufficient statistic `T` with `T(x₁) = T(x₂)`, and observes right
after the definition that this is the same as `f_{E,θ}(x₁) ∝ f_{E,θ}(x₂)`.
The results below make that observation a theorem in the repository's own
finite-model vocabulary (`FiniteModel`, `LikelihoodFiberCriterion`,
`FiniteMinimalSufficient`). -/

/-- The inference base carried by a finite model at an outcome of positive
mass, as an element of the weak universe. -/
def ofModel {X : Type v} [Fintype X] [Nonempty X] (E : FiniteModel Theta X) (x : X)
    (hx : x ∈ effectiveSupport E) : WBase.{u, v} Theta where
  Sample := X
  sampleFintype := inferInstance
  pmf := E.pmf
  pmf_nonneg := E.pmf_nonneg
  pmf_sum_one := E.pmf_sum_one
  outcome := x
  outcome_effective := hx

@[simp] theorem ofModel_likelihood {X : Type v} [Fintype X] [Nonempty X]
    (E : FiniteModel Theta X) (x : X) (hx : x ∈ effectiveSupport E) (θ : Theta) :
    (ofModel E x hx).likelihood θ = E.pmf θ x := rfl

theorem sameExperiment_ofModel {X : Type v} [Fintype X] [Nonempty X]
    (E : FiniteModel Theta X) (x y : X)
    (hx : x ∈ effectiveSupport E) (hy : y ∈ effectiveSupport E) :
    SameExperiment (ofModel E x hx) (ofModel E y hy) :=
  ⟨Equiv.refl _, fun _ _ => rfl⟩

/-- On one fixed finite model, weak sufficiency is exactly positive
proportionality of the observed likelihoods. -/
theorem SWrel_ofModel_iff {X : Type v} [Fintype X] [Nonempty X]
    (E : FiniteModel Theta X) (x y : X)
    (hx : x ∈ effectiveSupport E) (hy : y ∈ effectiveSupport E) :
    SWrel (ofModel E x hx) (ofModel E y hy) ↔
      Proportional (fun θ => E.pmf θ x) (fun θ => E.pmf θ y) := by
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨sameExperiment_ofModel E x y hx hy, h⟩

/-- Weak sufficiency is equality of the value of any statistic satisfying the
likelihood-fiber criterion. -/
theorem SWrel_iff_statistic_eq {X : Type v} [Fintype X] [Nonempty X]
    {Y : Type w} (E : FiniteModel Theta X) (T : X → Y)
    (hT : LikelihoodFiberCriterion (fun x θ => E.pmf θ x) T) (x y : X)
    (hx : x ∈ effectiveSupport E) (hy : y ∈ effectiveSupport E) :
    SWrel (ofModel E x hx) (ofModel E y hy) ↔ T x = T y := by
  rw [SWrel_ofModel_iff]
  exact (hT x y).symm

/-- Weak sufficiency is equality of the value of a genuinely minimal sufficient
statistic on a finite effective model: the thesis's definition of `S_W`. -/
theorem SWrel_iff_finiteMinimalSufficient {X : Type v} [Fintype X] [Nonempty X]
    {Y : Type v} (E : FiniteModel Theta X) (T : X → Y)
    (hall : ∀ x, x ∈ effectiveSupport E) (hT : FiniteMinimalSufficient E T)
    (x y : X) (hx : x ∈ effectiveSupport E) (hy : y ∈ effectiveSupport E) :
    SWrel (ofModel E x hx) (ofModel E y hy) ↔ T x = T y :=
  SWrel_iff_statistic_eq E T
    (finiteMinimalSufficient_implies_likelihoodFiberCriterion E T hall hT) x y hx hy

/-! ## Aggregate certificate -/

/-- Lemma 3.2 and Theorem 3.2 in one statement: `S_W` is an equivalence
relation, `C_W` is neither reflexive nor transitive, the two weak relations
generate the likelihood relation, and a report preserves `L` exactly when it
preserves both weak relations. -/
theorem weak_relations_certificate :
    Equivalence (SWrel.{u, v} (Theta := Theta)) ∧
      (∃ M : WBase.{u, v} Theta, ¬ CWrel M M) ∧
      (¬ ∀ a b c : WBase.{u, v} Theta,
        CWrel (Theta := Theta) a b → CWrel (Theta := Theta) b c →
          CWrel (Theta := Theta) a c) ∧
      equivalenceClosure (relationUnion SWrel CWrel) = Lrel.{u, v} (Theta := Theta) :=
  ⟨SWrel_isEquivalence, ⟨uniformBase 1 (by norm_num), CWrel_irrefl _⟩,
    CWrel_not_transitive, closure_SW_CW_eq_L⟩

/-! ## Lemma 3.2(c) and (d): strict containment in `L` -/

/-- Lemma 3.2(c): the equivalence closure of the weak conditional relation is
strictly inside the likelihood relation. -/
theorem closure_CW_ssubset_L :
    equivalenceClosure (CWrel.{u, v} (Theta := Theta)) ≤ Lrel ∧
      ∃ I J : WBase.{u, v} Theta,
        Lrel I J ∧ ¬ equivalenceClosure (CWrel.{u, v} (Theta := Theta)) I J :=
  ⟨closure_CW_le_L, CWrel_strict⟩

/-- Lemma 3.2(d): adjoining the weak sufficiency relation to the closure of the
weak conditional relation still does not exhaust the likelihood relation. -/
theorem SW_union_closureCW_ssubset_L :
    (fun I J => SWrel I J ∨ equivalenceClosure (CWrel.{u, v} (Theta := Theta)) I J) ≤
        Lrel ∧
      ∃ I J : WBase.{u, v} Theta, Lrel I J ∧
        ¬ (SWrel I J ∨ equivalenceClosure (CWrel.{u, v} (Theta := Theta)) I J) := by
  refine ⟨?_, ?_⟩
  · intro I J h
    rcases h with h | h
    · exact SWrel_le_L I J h
    · exact closure_CW_le_L I J h
  · exact ⟨uniformBase 1 (by norm_num), uniformBase 3 (by norm_num),
      Lrel_uniform_one_three _ _,
      fun h => h.elim (not_SWrel_uniform_one_three _ _) (not_closureCW_uniform_one_three _ _)⟩

/-! ## Bridge to the packed universe of `S05`: `S_W ⊆ S`

Every packed finite inference base is a weak base, and the two likelihood
relations agree definitionally.  Inside a single packed model, two outcomes
with the same minimal sufficient statistic value are related by the
repository's sufficiency relation `packedFiniteSufficiencyRelation`, which is
the thesis's inclusion `S_W ⊆ S` for inference bases sharing their sample
space. -/

section PackedBridge

attribute [local instance] PackedFiniteInferenceBase.sampleFintype
  PackedFiniteInferenceBase.sampleNonempty

/-- The probability mass of a packed base at one of its outcomes.  Stated as
a function so that hypotheses can mention it without instance arguments. -/
noncomputable def packedPmfAt (I : PackedFiniteInferenceBase.{u, v} Theta)
    (θ : Theta) (x : I.Sample) : ℝ := by
  letI : Fintype I.Sample := I.sampleFintype
  letI : Nonempty I.Sample := I.sampleNonempty
  exact I.model.pmf θ x

/-- A packed finite inference base, seen as a weak inference base. -/
def ofPacked (I : PackedFiniteInferenceBase.{u, v} Theta) : WBase.{u, v} Theta := by
  letI : Fintype I.Sample := I.sampleFintype
  letI : Nonempty I.Sample := I.sampleNonempty
  exact
    { Sample := I.Sample
      sampleFintype := I.sampleFintype
      pmf := fun θ x => I.model.pmf θ x
      pmf_nonneg := fun θ x => I.model.pmf_nonneg θ x
      pmf_sum_one := fun θ => I.model.pmf_sum_one θ
      outcome := I.outcome
      outcome_effective := I.outcome_effective }

@[simp] theorem ofPacked_likelihood (I : PackedFiniteInferenceBase.{u, v} Theta)
    (θ : Theta) : (ofPacked I).likelihood θ = I.likelihood θ := rfl

/-- On the repository's packed universe the weak likelihood relation is the
repository's `L`. -/
theorem ofPacked_Lrel_iff (I J : PackedFiniteInferenceBase.{u, v} Theta) :
    Lrel (ofPacked I) (ofPacked J) ↔ packedFiniteLikelihoodRelation I J :=
  Iff.rfl

/-- The same packed experiment with a different observed outcome. -/
def packedReobserve (I : PackedFiniteInferenceBase.{u, v} Theta)
    (x : I.Sample) (hx : ∃ θ, 0 < packedPmfAt I θ x) :
    PackedFiniteInferenceBase.{u, v} Theta where
  Sample := I.Sample
  sampleFintype := I.sampleFintype
  sampleNonempty := I.sampleNonempty
  outcomeCode := I.outcomeCode
  outcomeCode_injective := I.outcomeCode_injective
  model := I.model
  outcome := x
  outcome_effective := hx
  all_outcomes_effective := I.all_outcomes_effective

/-- The thesis's inclusion `S_W ⊆ S`, in the case of one fixed finite model:
two outcomes of the same model having the same minimal sufficient statistic
value are related by the sufficiency relation. -/
theorem packedFiniteSufficiencyRelation_reobserve
    (I : PackedFiniteInferenceBase.{u, v} Theta)
    (T : PackedFiniteStatistic I) (hmin : FiniteMinimalSufficient I.model T.statistic)
    (x : I.Sample) (hx : ∃ θ, 0 < packedPmfAt I θ x)
    (hTx : T.statistic I.outcome = T.statistic x) :
    packedFiniteSufficiencyRelation I (packedReobserve I x hx) := by
  letI : Fintype I.Sample := I.sampleFintype
  letI : Nonempty I.Sample := I.sampleNonempty
  letI : Fintype T.Codomain := T.codomainFintype
  letI : Nonempty T.Codomain := T.codomainNonempty
  refine ⟨T, ⟨T.Codomain, T.codomainFintype, T.codomainNonempty, T.statistic,
    T.statistic_surjective⟩, Equiv.refl _, hmin, hmin, ?_, ?_⟩
  · intro θ y
    rfl
  · simpa [packedReobserve] using hTx

/-- Packed form of the faithfulness statement: two outcomes of one packed model
are weakly sufficient for each other exactly when they have the same value
under a minimal sufficient statistic. -/
theorem ofPacked_SWrel_iff_statistic_eq (I : PackedFiniteInferenceBase.{u, v} Theta)
    {Y : Type w} (f : I.Sample → Y)
    (hf : LikelihoodFiberCriterion (fun x θ => packedPmfAt I θ x) f)
    (x y : I.Sample) (hx : ∃ θ, 0 < packedPmfAt I θ x)
    (hy : ∃ θ, 0 < packedPmfAt I θ y) :
    SWrel (ofPacked (packedReobserve I x hx)) (ofPacked (packedReobserve I y hy)) ↔ f x = f y := by
  have hiff := SWrel_ofModel_iff I.model x y
    (show x ∈ effectiveSupport I.model from hx)
    (show y ∈ effectiveSupport I.model from hy)
  exact hiff.trans (hf x y).symm

end PackedBridge

end WeakRelations
end VennDiagrams

-- @@END@@
