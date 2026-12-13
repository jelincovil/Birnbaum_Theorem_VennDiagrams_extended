import VennDiagrams.S07_ReducedStableClosure

set_option pp.fullNames true


/-!
# S21 candidate — canonical spectral forms for `S` and `SC_red`

This file gives the canonical (normal-form) presentation of the two evidence
relations of the repository on the packed finite universe
`PackedFiniteInferenceBase Theta`.

For an experiment `I` let `T_I` be the canonical minimal sufficient statistic
of the corpus, i.e. the map sending a sample point to its positive
likelihood-proportionality class (`packedCanonicalMinimalSufficientStatistic`).
`T_I` is genuinely minimal sufficient and surjective on the effective sample
space.

* `specS I` is the **spectral table of `I`**: the carrier is the codomain of
  `T_I` (the likelihood-orbit set, a finite type), the table is the mass
  function `theta ↦ (T_I).inducedModel.pmf theta` of the induced experiment
  (`inducedTable`), and `marked` is the orbit of the observed outcome.
* `specSCred I` is the same carrier and the same marked orbit, with the
  **laminal conditional table** of the induced experiment at the observed
  orbit (`laminalConditionalPMF`), i.e. the table used by the definition of
  `packedFiniteReducedStableConditionalityRelation`.

`EvidentialSpectrum.Equiv` compares two such finite objects up to a
bijection of carriers that preserves every table entry and the marked entry.

Main results:

* `specS_equiv_iff_sufficiency : specS I ≈ specS J ↔ packedFiniteSufficiencyRelation I J`
* `specSCred_equiv_iff_reducedStable`:
  `specSCred I ≈ specSCred J ↔ packedFiniteReducedStableConditionalityRelation I J`

The non-trivial direction of each is a *normalisation of witnesses*: any pair
of minimal sufficient statistics with the required table equality is
replaced, without loss, by the canonical likelihood-class statistics.  That
step is `exists_relabel_canonicalStat` (for `S`) and
`exists_relabel_canonicalStat_laminal` (for `SC_red`); both are proved from
`exists_relabel_of_two_minimal_sufficient` (S07) and, for the laminal table,
from the exact equivariance of `laminalConditionalPMF` under a model
bijection (`ReducedStable.laminalConditionalPMF_equiv`, S05).

No use is made of the *false* commutation of the laminal cell of the original
model with a minimal sufficient reduction: `specSCred` is computed on the
induced model, exactly as `packedFiniteReducedStableConditionalityRelation`
defines it.
-/

open Finset
open scoped BigOperators Classical

namespace VennDiagrams

universe u v

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]

/-! ## Spectra: finite tables with a marked entry -/

/-- A spectral table for the parameter type `Theta`: a finite carrier, a real
table indexed by `(theta, carrier)` and a marked carrier element. -/
structure EvidentialSpectrum (Theta : Type u) where
  Carrier : Type v
  carrierFintype : Fintype Carrier
  carrierNonempty : Nonempty Carrier
  table : Theta → Carrier → ℝ
  marked : Carrier

namespace EvidentialSpectrum

variable {S T U : EvidentialSpectrum.{u, v} Theta}

/-- Equality of spectral tables up to relabelling of the carrier: a bijection
that preserves every table entry and the marked entry. -/
def Equiv (S T : EvidentialSpectrum.{u, v} Theta) : Prop :=
  ∃ h : T.Carrier ≃ S.Carrier,
    (∀ theta a, S.table theta (h a) = T.table theta a) ∧ S.marked = h T.marked

theorem equiv_refl (S : EvidentialSpectrum.{u, v} Theta) : S.Equiv S :=
  ⟨Equiv.refl _, fun _ _ => rfl, rfl⟩

theorem equiv_symm {S T : EvidentialSpectrum.{u, v} Theta} (h : S.Equiv T) :
    T.Equiv S := by
  obtain ⟨e, htab, hmark⟩ := h
  refine ⟨e.symm, ?_, ?_⟩
  · intro theta b
    have hb := htab theta (e.symm b)
    rw [Equiv.apply_symm_apply] at hb
    exact hb.symm
  · rw [hmark, Equiv.symm_apply_apply]

theorem equiv_trans {S T U : EvidentialSpectrum.{u, v} Theta}
    (hST : S.Equiv T) (hTU : T.Equiv U) : S.Equiv U := by
  obtain ⟨e₁, htab₁, hmark₁⟩ := hST
  obtain ⟨e₂, htab₂, hmark₂⟩ := hTU
  refine ⟨e₂.trans e₁, ?_, ?_⟩
  · intro theta c
    rw [Equiv.trans_apply, htab₁, htab₂]
  · rw [Equiv.trans_apply, hmark₁, hmark₂]

end EvidentialSpectrum

/-! ## The canonical statistic and the tables attached to a statistic -/

/-- The canonical minimal sufficient statistic of a packed base: the map to
its positive likelihood-proportionality classes. -/
noncomputable def canonicalStat (I : PackedFiniteInferenceBase.{u, v} Theta) :
    PackedFiniteStatistic I :=
  packedCanonicalMinimalSufficientStatistic I

/-- Genuine minimal sufficiency of packed statistics, with the instance
arguments of the packed sample type discharged internally. -/
noncomputable def PackedFiniteStatistic.IsMinimal
    {I : PackedFiniteInferenceBase.{u, v} Theta} (T : PackedFiniteStatistic I) : Prop := by
  letI : Fintype I.Sample := I.sampleFintype
  letI : Nonempty I.Sample := I.sampleNonempty
  exact FiniteMinimalSufficient I.model T.statistic

/-- The induced mass table of the experiment reduced by a statistic. -/
noncomputable def inducedTable {I : PackedFiniteInferenceBase.{u, v} Theta}
    (T : PackedFiniteStatistic I) : Theta → T.Codomain → ℝ := by
  letI : Fintype T.Codomain := T.codomainFintype
  letI : Nonempty T.Codomain := T.codomainNonempty
  exact fun theta y => T.inducedModel.pmf theta y

/-- The laminal conditional table of the experiment reduced by a statistic,
at the observed value of the statistic. -/
noncomputable def laminalTable {I : PackedFiniteInferenceBase.{u, v} Theta}
    (T : PackedFiniteStatistic I) : Theta → T.Codomain → ℝ := by
  letI : Fintype T.Codomain := T.codomainFintype
  letI : Nonempty T.Codomain := T.codomainNonempty
  exact fun theta y => ReducedStable.laminalConditionalPMF T.inducedModel
    (T.statistic I.outcome) theta y

/-- The spectral table of the experiment induced by a statistic: carrier the
statistic range, table its induced mass function, marked entry the observed
statistic value. -/
noncomputable def spectrumOfStat {I : PackedFiniteInferenceBase.{u, v} Theta}
    (T : PackedFiniteStatistic I) : EvidentialSpectrum.{u, v} Theta where
  Carrier := T.Codomain
  carrierFintype := T.codomainFintype
  carrierNonempty := T.codomainNonempty
  table := inducedTable T
  marked := T.statistic I.outcome

/-- The laminal spectral table of the experiment induced by a statistic. -/
noncomputable def laminalSpectrumOfStat {I : PackedFiniteInferenceBase.{u, v} Theta}
    (T : PackedFiniteStatistic I) : EvidentialSpectrum.{u, v} Theta where
  Carrier := T.Codomain
  carrierFintype := T.codomainFintype
  carrierNonempty := T.codomainNonempty
  table := laminalTable T
  marked := T.statistic I.outcome

/-- The spectral table of `S` attached to an experiment: the canonical
likelihood-class statistic, its induced mass function and the observed orbit. -/
noncomputable def specS (I : PackedFiniteInferenceBase.{u, v} Theta) :
    EvidentialSpectrum.{u, v} Theta :=
  spectrumOfStat (canonicalStat I)

/-- The laminal spectral table of `SC_red` attached to an experiment. -/
noncomputable def specSCred (I : PackedFiniteInferenceBase.{u, v} Theta) :
    EvidentialSpectrum.{u, v} Theta :=
  laminalSpectrumOfStat (canonicalStat I)

@[simp] theorem specS_carrier (I : PackedFiniteInferenceBase.{u, v} Theta) :
    (specS I).Carrier = (canonicalStat I).Codomain := rfl

@[simp] theorem specS_table (I : PackedFiniteInferenceBase.{u, v} Theta) (theta : Theta)
    (q : (specS I).Carrier) :
    (specS I).table theta q = inducedTable (canonicalStat I) theta q := rfl

@[simp] theorem specS_marked (I : PackedFiniteInferenceBase.{u, v} Theta) :
    (specS I).marked = (canonicalStat I).statistic I.outcome := rfl

@[simp] theorem specSCred_table (I : PackedFiniteInferenceBase.{u, v} Theta) (theta : Theta)
    (q : (specSCred I).Carrier) :
    (specSCred I).table theta q = laminalTable (canonicalStat I) theta q := rfl

@[simp] theorem specSCred_marked (I : PackedFiniteInferenceBase.{u, v} Theta) :
    (specSCred I).marked = (canonicalStat I).statistic I.outcome := rfl

/-! ## Normalisation of minimal sufficient statistics -/

/-- The canonical statistic is genuinely minimal sufficient. -/
theorem canonicalStat_isMinimal (I : PackedFiniteInferenceBase.{u, v} Theta) :
    (canonicalStat I).IsMinimal := by
  letI : Fintype I.Sample := I.sampleFintype
  letI : Nonempty I.Sample := I.sampleNonempty
  exact canonicalMinimalSufficient_isFiniteMinimalSufficient I.model I.all_outcomes_effective

/-- **Normal form of minimal sufficient statistics.** Any genuinely minimal
sufficient statistic of an experiment is carried to the canonical
likelihood-class statistic by a bijection of ranges which matches the two
statistics pointwise and the two induced mass functions exactly. -/
theorem exists_relabel_canonicalStat (I : PackedFiniteInferenceBase.{u, v} Theta)
    (T : PackedFiniteStatistic I) (hmin : T.IsMinimal) :
    ∃ e : T.Codomain ≃ (canonicalStat I).Codomain,
      (∀ x, e (T.statistic x) = (canonicalStat I).statistic x) ∧
        (∀ theta z,
          inducedTable (canonicalStat I) theta (e z) = inducedTable T theta z) := by
  letI : Fintype I.Sample := I.sampleFintype
  letI : Nonempty I.Sample := I.sampleNonempty
  letI : Fintype T.Codomain := T.codomainFintype
  letI : Nonempty T.Codomain := T.codomainNonempty
  letI : Fintype (canonicalStat I).Codomain := (canonicalStat I).codomainFintype
  letI : Nonempty (canonicalStat I).Codomain := (canonicalStat I).codomainNonempty
  have hcanon : FiniteMinimalSufficient I.model (canonicalStat I).statistic :=
    canonicalMinimalSufficient_isFiniteMinimalSufficient I.model I.all_outcomes_effective
  have hT : FiniteMinimalSufficient I.model T.statistic := hmin
  obtain ⟨e, he, hmass⟩ := exists_relabel_of_two_minimal_sufficient
    I.all_outcomes_effective hcanon hT (canonicalStat I).statistic_surjective
    T.statistic_surjective
  exact ⟨e, he, hmass⟩

/-- **Normal form of the laminal table.** Under the bijection of the previous
theorem the laminal conditional tables at the observed value agree too. -/
theorem exists_relabel_canonicalStat_laminal
    (I : PackedFiniteInferenceBase.{u, v} Theta)
    (T : PackedFiniteStatistic I) (hmin : T.IsMinimal) :
    ∃ e : T.Codomain ≃ (canonicalStat I).Codomain,
      (∀ x, e (T.statistic x) = (canonicalStat I).statistic x) ∧
        (∀ theta z,
          laminalTable (canonicalStat I) theta (e z) = laminalTable T theta z) := by
  obtain ⟨e, he, hmass⟩ := exists_relabel_canonicalStat I T hmin
  refine ⟨e, he, ?_⟩
  letI : Fintype T.Codomain := T.codomainFintype
  letI : Nonempty T.Codomain := T.codomainNonempty
  letI : Fintype (canonicalStat I).Codomain := (canonicalStat I).codomainFintype
  letI : Nonempty (canonicalStat I).Codomain := (canonicalStat I).codomainNonempty
  intro theta z
  have h := ReducedStable.laminalConditionalPMF_equiv
    (E1 := (canonicalStat I).inducedModel) (E2 := T.inducedModel) e hmass
    (T.statistic I.outcome) z theta
  rw [he I.outcome] at h
  exact h

/-! ## The two characterisations -/

/-- **`S` has the canonical spectral form.** Two packed inference bases are
related by sufficiency exactly when their canonical spectra agree up to a
relabelling of the orbit carriers that preserves the induced tables and the
observed orbit. -/
theorem specS_equiv_iff_sufficiency (I J : PackedFiniteInferenceBase.{u, v} Theta) :
    (specS I).Equiv (specS J) ↔ packedFiniteSufficiencyRelation I J := by
  constructor
  · rintro ⟨h, htab, hmark⟩
    letI : Fintype I.Sample := I.sampleFintype
    letI : Nonempty I.Sample := I.sampleNonempty
    letI : Fintype J.Sample := J.sampleFintype
    letI : Nonempty J.Sample := J.sampleNonempty
    letI : Fintype (canonicalStat I).Codomain := (canonicalStat I).codomainFintype
    letI : Nonempty (canonicalStat I).Codomain := (canonicalStat I).codomainNonempty
    letI : Fintype (canonicalStat J).Codomain := (canonicalStat J).codomainFintype
    letI : Nonempty (canonicalStat J).Codomain := (canonicalStat J).codomainNonempty
    exact ⟨canonicalStat I, canonicalStat J, h,
      canonicalMinimalSufficient_isFiniteMinimalSufficient I.model I.all_outcomes_effective,
      canonicalMinimalSufficient_isFiniteMinimalSufficient J.model J.all_outcomes_effective,
      htab, hmark⟩
  · rintro ⟨T₁, T₂, h, hmin₁, hmin₂, htab, hobs⟩
    letI : Fintype I.Sample := I.sampleFintype
    letI : Nonempty I.Sample := I.sampleNonempty
    letI : Fintype J.Sample := J.sampleFintype
    letI : Nonempty J.Sample := J.sampleNonempty
    letI : Fintype T₁.Codomain := T₁.codomainFintype
    letI : Nonempty T₁.Codomain := T₁.codomainNonempty
    letI : Fintype T₂.Codomain := T₂.codomainFintype
    letI : Nonempty T₂.Codomain := T₂.codomainNonempty
    have hmin₁' : T₁.IsMinimal := hmin₁
    have hmin₂' : T₂.IsMinimal := hmin₂
    have hrel : ∀ theta y, inducedTable T₁ theta (h y) = inducedTable T₂ theta y := htab
    obtain ⟨e₁, he₁, htab₁⟩ := exists_relabel_canonicalStat I T₁ hmin₁'
    obtain ⟨e₂, he₂, htab₂⟩ := exists_relabel_canonicalStat J T₂ hmin₂'
    refine ⟨e₂.symm.trans (h.trans e₁), ?_, ?_⟩
    · intro theta a
      show (specS I).table theta (e₁ (h (e₂.symm a))) = (specS J).table theta a
      have hstep₁ : inducedTable (canonicalStat I) theta (e₁ (h (e₂.symm a)))
          = inducedTable T₁ theta (h (e₂.symm a)) :=
        htab₁ theta (h (e₂.symm a))
      have hstep₂ : inducedTable T₂ theta (e₂.symm a)
          = inducedTable (canonicalStat J) theta a := by
        have hz := htab₂ theta (e₂.symm a)
        rw [Equiv.apply_symm_apply] at hz
        exact hz.symm
      rw [specS_table, specS_table, hstep₁, hrel theta (e₂.symm a), hstep₂]
    · show (specS I).marked = e₁ (h (e₂.symm (specS J).marked))
      have hval : e₂.symm ((specS J).marked) = T₂.statistic J.outcome := by
        rw [specS_marked, ← he₂ J.outcome, Equiv.symm_apply_apply]
      rw [hval, ← hobs, specS_marked]
      exact (he₁ I.outcome).symm

/-- **`SC_red` has the canonical laminal spectral form.** Two packed inference
bases are related by reduced-first stable conditionality exactly when their
canonical laminal spectra agree up to a relabelling of the orbit carriers that
preserves the laminal conditional tables and the observed orbit. -/
theorem specSCred_equiv_iff_reducedStable (I J : PackedFiniteInferenceBase.{u, v} Theta) :
    (specSCred I).Equiv (specSCred J) ↔
      packedFiniteReducedStableConditionalityRelation I J := by
  constructor
  · rintro ⟨h, htab, hmark⟩
    letI : Fintype I.Sample := I.sampleFintype
    letI : Nonempty I.Sample := I.sampleNonempty
    letI : Fintype J.Sample := J.sampleFintype
    letI : Nonempty J.Sample := J.sampleNonempty
    letI : Fintype (canonicalStat I).Codomain := (canonicalStat I).codomainFintype
    letI : Nonempty (canonicalStat I).Codomain := (canonicalStat I).codomainNonempty
    letI : Fintype (canonicalStat J).Codomain := (canonicalStat J).codomainFintype
    letI : Nonempty (canonicalStat J).Codomain := (canonicalStat J).codomainNonempty
    exact ⟨canonicalStat I, canonicalStat J, h,
      canonicalMinimalSufficient_isFiniteMinimalSufficient I.model I.all_outcomes_effective,
      canonicalMinimalSufficient_isFiniteMinimalSufficient J.model J.all_outcomes_effective,
      htab, hmark⟩
  · rintro ⟨T₁, T₂, h, hmin₁, hmin₂, htab, hobs⟩
    letI : Fintype I.Sample := I.sampleFintype
    letI : Nonempty I.Sample := I.sampleNonempty
    letI : Fintype J.Sample := J.sampleFintype
    letI : Nonempty J.Sample := J.sampleNonempty
    letI : Fintype T₁.Codomain := T₁.codomainFintype
    letI : Nonempty T₁.Codomain := T₁.codomainNonempty
    letI : Fintype T₂.Codomain := T₂.codomainFintype
    letI : Nonempty T₂.Codomain := T₂.codomainNonempty
    have hmin₁' : T₁.IsMinimal := hmin₁
    have hmin₂' : T₂.IsMinimal := hmin₂
    have hrel : ∀ theta y, laminalTable T₁ theta (h y) = laminalTable T₂ theta y := htab
    obtain ⟨e₁, he₁, htab₁⟩ := exists_relabel_canonicalStat_laminal I T₁ hmin₁'
    obtain ⟨e₂, he₂, htab₂⟩ := exists_relabel_canonicalStat_laminal J T₂ hmin₂'
    refine ⟨e₂.symm.trans (h.trans e₁), ?_, ?_⟩
    · intro theta a
      show (specSCred I).table theta (e₁ (h (e₂.symm a))) = (specSCred J).table theta a
      have hstep₁ : laminalTable (canonicalStat I) theta (e₁ (h (e₂.symm a)))
          = laminalTable T₁ theta (h (e₂.symm a)) :=
        htab₁ theta (h (e₂.symm a))
      have hstep₂ : laminalTable T₂ theta (e₂.symm a)
          = laminalTable (canonicalStat J) theta a := by
        have hz := htab₂ theta (e₂.symm a)
        rw [Equiv.apply_symm_apply] at hz
        exact hz.symm
      rw [specSCred_table, specSCred_table, hstep₁, hrel theta (e₂.symm a), hstep₂]
    · show (specSCred I).marked = e₁ (h (e₂.symm (specSCred J).marked))
      have hval : e₂.symm ((specSCred J).marked) = T₂.statistic J.outcome := by
        rw [specSCred_marked, ← he₂ J.outcome, Equiv.symm_apply_apply]
      rw [hval, ← hobs, specSCred_marked]
      exact (he₁ I.outcome).symm

end VennDiagrams

namespace VennDiagrams

universe u v

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]

/-! ## The multiset reading of the spectrum

The empirical content of "the multiset of induced columns together with the
observed column" is the multiplicity function `profile` below plus the column
of the marked point.  For finite carriers, equality of `profile` is exactly
equality of the multisets of columns (a multiset over a finite type is
determined by its multiplicities), and `equiv_iff_profile` shows that the
existential definition of `EvidentialSpectrum.Equiv` is equivalent to this
literal multiset-and-mark comparison.
-/

namespace EvidentialSpectrum

/-- Multiplicity of a table entry for an explicitly given finite carrier:
the number of carrier points whose column equals `b`.  This is the
multiplicity function of the multiset of columns of the table. -/
noncomputable def profileWith (S : EvidentialSpectrum.{u, v} Theta)
    [Fintype S.Carrier] [DecidableEq (Theta → ℝ)] (b : Theta → ℝ) : ℕ :=
  (Finset.univ.filter (fun a => Function.swap S.table a = b)).card

/-- Multiplicity profile of a spectrum, using the finite carrier it carries. -/
noncomputable def profile (S : EvidentialSpectrum.{u, v} Theta) : (Theta → ℝ) → ℕ := by
  letI : Fintype S.Carrier := S.carrierFintype
  letI : DecidableEq (Theta → ℝ) := Classical.decEq _
  exact profileWith S

/-- The observed column: the table entry at the marked carrier point. -/
noncomputable def markedColumn (S : EvidentialSpectrum.{u, v} Theta) : Theta → ℝ :=
  Function.swap S.table S.marked

/-- Value-preserving bijection of finite types from equal fibre cardinalities.
Only the two index types are required to be finite; the value type is
arbitrary. -/
theorem exists_equiv_of_fiber_card_eq {β ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq β] (v : ι → β) (w : κ → β)
    (h : ∀ b, (Finset.univ.filter (fun i => v i = b)).card =
      (Finset.univ.filter (fun j => w j = b)).card) :
    ∃ e : ι ≃ κ, ∀ i, v i = w (e i) := by
  classical
  have hcard : ∀ b, Fintype.card {i : ι // v i = b} = Fintype.card {j : κ // w j = b} := by
    intro b
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h b
  let fib : ∀ b, {i : ι // v i = b} ≃ {j : κ // w j = b} :=
    fun b => Fintype.equivOfCardEq (hcard b)
  let e : ι ≃ κ := (Equiv.sigmaFiberEquiv v).symm.trans
    ((Equiv.sigmaCongrRight fib).trans (Equiv.sigmaFiberEquiv w))
  refine ⟨e, ?_⟩
  intro i
  have key : w (e i) = v i := by
    have h1 : (Equiv.sigmaFiberEquiv v).symm i = ⟨v i, ⟨i, rfl⟩⟩ := rfl
    have h2 : (Equiv.sigmaCongrRight fib) ⟨v i, ⟨i, rfl⟩⟩ =
        ⟨v i, fib (v i) ⟨i, rfl⟩⟩ := rfl
    have hstep : e i = (Equiv.sigmaFiberEquiv w)
        ((Equiv.sigmaCongrRight fib) ((Equiv.sigmaFiberEquiv v).symm i)) := rfl
    rw [hstep, h1, h2]
    exact (fib (v i) ⟨i, rfl⟩).2
  exact key.symm

/-- Marked version: the value-preserving bijection can be chosen to send the
marked point to the marked point when the marked values agree. -/
theorem exists_equiv_fixing_of_fiber_card_eq {β ι κ : Type*}
    [Fintype ι] [Fintype κ] (v : ι → β) (w : κ → β) (i₀ : ι) (j₀ : κ)
    (hval : v i₀ = w j₀)
    (h : ∀ b, (Finset.univ.filter (fun i => v i = b)).card =
      (Finset.univ.filter (fun j => w j = b)).card) :
    ∃ e : ι ≃ κ, e i₀ = j₀ ∧ ∀ i, v i = w (e i) := by
  classical
  obtain ⟨e₀, he₀⟩ := exists_equiv_of_fiber_card_eq v w h
  by_cases hfix : e₀ i₀ = j₀
  · exact ⟨e₀, hfix, he₀⟩
  · have hw : w (e₀ i₀) = w j₀ := by rw [← he₀ i₀, hval]
    have hswap : ∀ j : κ, w (Equiv.swap (e₀ i₀) j₀ j) = w j := by
      intro j
      rcases eq_or_ne j (e₀ i₀) with hj | hj
      · subst hj
        simp [hw]
      · rcases eq_or_ne j j₀ with hj' | hj'
        · subst hj'
          simp [hw]
        · rw [Equiv.swap_apply_of_ne_of_ne hj hj']
    refine ⟨e₀.trans (Equiv.swap (e₀ i₀) j₀), ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
    · intro i
      rw [Equiv.trans_apply, hswap, he₀ i]

/-- **The spectrum determines the multiset of columns and the observed
column.** Every relabelling of carriers that preserves the table and the mark
preserves all column multiplicities and the observed column. -/
theorem equiv_imp_profile (S T : EvidentialSpectrum.{u, v} Theta) (h : S.Equiv T) :
    (∀ b : Theta → ℝ, S.profile b = T.profile b) ∧
      S.markedColumn = T.markedColumn := by
  obtain ⟨e, htab, hmark⟩ := h
  constructor
  · intro b
    letI : Fintype S.Carrier := S.carrierFintype
    letI : Fintype T.Carrier := T.carrierFintype
    letI : DecidableEq (Theta → ℝ) := Classical.decEq _
    show profileWith S b = profileWith T b
    refine Finset.card_bij (fun a _ => e.symm a) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcol : Function.swap S.table a = Function.swap T.table (e.symm a) := by
        funext theta
        have hh := htab theta (e.symm a)
        rw [Equiv.apply_symm_apply] at hh
        exact hh
      rw [← hcol]
      exact ha.2
    · intro a₁ _ a₂ _ hh
      exact e.symm.injective hh
    · intro t ht
      rw [Finset.mem_filter] at ht
      refine ⟨e t, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      funext theta
      exact (htab theta t).trans (congrFun ht.2 theta)
  · funext theta
    rw [markedColumn, markedColumn, hmark]
    exact htab theta T.marked

/-- **Converse: the multiset of columns plus the observed column determine a
spectrum up to relabelling.** -/
theorem equiv_of_profile (S T : EvidentialSpectrum.{u, v} Theta)
    (hprof : ∀ b : Theta → ℝ, S.profile b = T.profile b)
    (hcol : S.markedColumn = T.markedColumn) : S.Equiv T := by
  letI : Fintype S.Carrier := S.carrierFintype
  letI : Fintype T.Carrier := T.carrierFintype
  letI : DecidableEq (Theta → ℝ) := Classical.decEq _
  have hprof' : ∀ b, (Finset.univ.filter (fun i : S.Carrier =>
        Function.swap S.table i = b)).card =
      (Finset.univ.filter (fun j : T.Carrier =>
        Function.swap T.table j = b)).card := hprof
  obtain ⟨e, hemark, hetab⟩ := exists_equiv_fixing_of_fiber_card_eq
    (β := Theta → ℝ) (ι := S.Carrier) (κ := T.Carrier)
    (Function.swap S.table) (Function.swap T.table) S.marked T.marked hcol hprof'
  refine ⟨e.symm, ?_, ?_⟩
  · intro theta c
    have hh := congrFun (hetab (e.symm c)) theta
    simpa using hh
  · rw [← hemark, Equiv.symm_apply_apply]

/-- **The spectrum is a multiset plus a marked column.** -/
theorem equiv_iff_profile (S T : EvidentialSpectrum.{u, v} Theta) :
    S.Equiv T ↔
      ((∀ b : Theta → ℝ, S.profile b = T.profile b) ∧
        S.markedColumn = T.markedColumn) :=
  ⟨equiv_imp_profile S T, fun h => equiv_of_profile S T h.1 h.2⟩

end EvidentialSpectrum

/-- **Multiset invariance of `S`.** The multiset of induced columns of the
canonical reduction together with the observed column is a complete invariant
at the level of ``Equiv``: equal spectra give equal multiplicities and equal
observed columns. -/
theorem specS_imp_profile (I J : PackedFiniteInferenceBase.{u, v} Theta)
    (h : packedFiniteSufficiencyRelation I J) :
    (∀ b : Theta → ℝ, (specS I).profile b = (specS J).profile b) ∧
      (specS I).markedColumn = (specS J).markedColumn :=
  EvidentialSpectrum.equiv_imp_profile _ _
    ((specS_equiv_iff_sufficiency I J).mpr h)

/-- **Multiset invariance of `SC_red`.** The multiset of laminal columns of
the induced experiments together with the observed laminal column is a
`SC_red`-invariant. -/
theorem specSCred_imp_profile (I J : PackedFiniteInferenceBase.{u, v} Theta)
    (h : packedFiniteReducedStableConditionalityRelation I J) :
    (∀ b : Theta → ℝ, (specSCred I).profile b = (specSCred J).profile b) ∧
      (specSCred I).markedColumn = (specSCred J).markedColumn :=
  EvidentialSpectrum.equiv_imp_profile _ _
    ((specSCred_equiv_iff_reducedStable I J).mpr h)

/-- **Multiset form of `S`.** The multiset of induced columns of the canonical
reduction together with the observed column decides the sufficiency relation. -/
theorem specS_profile_iff_sufficiency (I J : PackedFiniteInferenceBase.{u, v} Theta) :
    ((∀ b : Theta → ℝ, (specS I).profile b = (specS J).profile b) ∧
        (specS I).markedColumn = (specS J).markedColumn) ↔
      packedFiniteSufficiencyRelation I J :=
  (EvidentialSpectrum.equiv_iff_profile (specS I) (specS J)).symm.trans
    (specS_equiv_iff_sufficiency I J)

/-- **Multiset form of `SC_red`.** The multiset of laminal columns of the
induced experiments together with the observed laminal column decides the
reduced-first stable conditionality relation. -/
theorem specSCred_profile_iff_reducedStable
    (I J : PackedFiniteInferenceBase.{u, v} Theta) :
    ((∀ b : Theta → ℝ, (specSCred I).profile b = (specSCred J).profile b) ∧
        (specSCred I).markedColumn = (specSCred J).markedColumn) ↔
      packedFiniteReducedStableConditionalityRelation I J :=
  (EvidentialSpectrum.equiv_iff_profile (specSCred I) (specSCred J)).symm.trans
    (specSCred_equiv_iff_reducedStable I J)

/-! ## Non-vacuity checks

These instantiate the characterisations at an arbitrary packed base through the
reflexivity of the two relations already proved in the corpus.  They guard
against a vacuous formulation of the spectral equivalences. -/

example (I : PackedFiniteInferenceBase.{u, v} Theta) : (specS I).Equiv (specS I) :=
  (specS_equiv_iff_sufficiency I I).mpr (packedFiniteSufficiencyRelation_reflexive I)

example (I : PackedFiniteInferenceBase.{u, v} Theta) :
    (specSCred I).Equiv (specSCred I) :=
  (specSCred_equiv_iff_reducedStable I I).mpr
    (packedFiniteReducedStableConditionalityRelation_reflexive I)

/-! ## Coherence with the inclusion `S ⊆ SC_red` -/

/-- Coherence check: the spectral form of `S` refines that of `SC_red`, in
accordance with `packedFiniteSufficiencyRelation_le_reducedStableConditionality`.
This is a consistency consequence of the two characterisations, not new
mathematical content. -/
theorem specS_equiv_implies_specSCred_equiv
    {I J : PackedFiniteInferenceBase.{u, v} Theta}
    (h : (specS I).Equiv (specS J)) : (specSCred I).Equiv (specSCred J) :=
  (specSCred_equiv_iff_reducedStable I J).mpr
    (packedFiniteSufficiencyRelation_le_reducedStableConditionality I J
      ((specS_equiv_iff_sufficiency I J).mp h))

end VennDiagrams


/-! ## Statement check (kept for the report) -/

#check @VennDiagrams.specS_equiv_iff_sufficiency
#check @VennDiagrams.specSCred_equiv_iff_reducedStable
#check @VennDiagrams.exists_relabel_canonicalStat
#check @VennDiagrams.exists_relabel_canonicalStat_laminal
#check @VennDiagrams.EvidentialSpectrum.equiv_iff_profile
#check @VennDiagrams.specS_profile_iff_sufficiency
#check @VennDiagrams.specSCred_profile_iff_reducedStable
#check @VennDiagrams.EvidentialSpectrum.equiv_imp_profile
#check @VennDiagrams.specS_imp_profile
#check @VennDiagrams.specSCred_imp_profile
#check @VennDiagrams.specS_equiv_implies_specSCred_equiv
#check @VennDiagrams.EvidentialSpectrum.exists_equiv_fixing_of_fiber_card_eq

/-! ## Axiom audit -/

#print axioms VennDiagrams.specS_equiv_iff_sufficiency
#print axioms VennDiagrams.specSCred_equiv_iff_reducedStable
#print axioms VennDiagrams.exists_relabel_canonicalStat
#print axioms VennDiagrams.exists_relabel_canonicalStat_laminal
#print axioms VennDiagrams.EvidentialSpectrum.equiv_of_profile
#print axioms VennDiagrams.EvidentialSpectrum.equiv_iff_profile
#print axioms VennDiagrams.specS_profile_iff_sufficiency
#print axioms VennDiagrams.specSCred_profile_iff_reducedStable
#print axioms VennDiagrams.specS_imp_profile
#print axioms VennDiagrams.specSCred_imp_profile
#print axioms VennDiagrams.EvidentialSpectrum.equiv_imp_profile
#print axioms VennDiagrams.EvidentialSpectrum.exists_equiv_fixing_of_fiber_card_eq
#print axioms VennDiagrams.canonicalStat_isMinimal
