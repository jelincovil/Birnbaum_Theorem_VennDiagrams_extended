import VennDiagrams.S07_ReducedStableClosure

/-!
# m2 — Direction D: `SC_red < L` for every nontrivial finite parameter type

`M2_SCredLtL.lean` separates `L` from `SC_red` at a two-point parameter space
by two experiments with two and three likelihood classes; the obstruction is
that `SC_red` asks for a bijection between the codomains of genuine minimal
sufficient statistics, whose cardinality is the number of likelihood classes.

Here the same construction is carried out for an arbitrary finite parameter
type with at least two elements.  The coordinator lifted both the samples and
statistic codomains with `ULift`, so the separation is polymorphic in the
sample universe. the mass functions only distinguish one
parameter value `t1` from all the others, `t0 ≠ t1` supplies the second pivot,
and the same cardinality obstruction applies.  The result has the same shape
as the root's `packedFiniteSufficiencyRelation_lt_likelihoodRelation`.
-/

open Finset Classical
open scoped BigOperators

namespace VennDiagrams

universe u v

/-! ## The obstruction, restated for this file -/

/-- The likelihood-class quotient of a packed finite inference base. -/
abbrev GClassQuotient {Theta : Type u} [Fintype Theta] [Nonempty Theta]
    (I : PackedFiniteInferenceBase.{u, v} Theta) : Type v :=
  Quotient (likelihoodProportionalitySetoid I.likelihoodFamily)

theorem gNonempty_equiv_classQuotient
    {Theta : Type u} [Fintype Theta] [Nonempty Theta]
    {I : PackedFiniteInferenceBase.{u, v} Theta} {Y : Type v}
    (T : I.Sample → Y) (hsurj : Function.Surjective T)
    (hfib : LikelihoodFiberCriterion I.likelihoodFamily T) :
    Nonempty (GClassQuotient I ≃ Y) := by
  letI : Fintype I.Sample := I.sampleFintype
  classical
  let φ : GClassQuotient I → Y :=
    Quotient.lift T (fun x y hxy => (hfib x y).mpr hxy)
  have hφ : ∀ x : I.Sample, φ (Quotient.mk _ x) = T x := fun x =>
    Quotient.lift_mk T (fun x y hxy => (hfib x y).mpr hxy) x
  have hinj : Function.Injective φ := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y hxy
    rw [hφ x, hφ y] at hxy
    exact Quotient.sound ((hfib x y).mp hxy)
  have hsurj' : Function.Surjective φ := by
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨Quotient.mk _ x, by rw [hφ]; exact hx⟩
  exact ⟨Equiv.ofBijective φ ⟨hinj, hsurj'⟩⟩

theorem gNonempty_equiv_classQuotient_of_reducedStable
    {Theta : Type u} [Fintype Theta] [Nonempty Theta]
    {I J : PackedFiniteInferenceBase.{u, v} Theta}
    (h : packedFiniteReducedStableConditionalityRelation.{u, v} (Theta := Theta) I J) :
    Nonempty (GClassQuotient I ≃ GClassQuotient J) := by
  letI : Fintype I.Sample := I.sampleFintype
  letI : Nonempty I.Sample := I.sampleNonempty
  letI : Fintype J.Sample := J.sampleFintype
  letI : Nonempty J.Sample := J.sampleNonempty
  rcases h with ⟨T₁, T₂, e, hmin₁, hmin₂, _hlam, _hobs⟩
  letI : Fintype T₁.Codomain := T₁.codomainFintype
  letI : Nonempty T₁.Codomain := T₁.codomainNonempty
  letI : Fintype T₂.Codomain := T₂.codomainFintype
  letI : Nonempty T₂.Codomain := T₂.codomainNonempty
  have hfib₁ : LikelihoodFiberCriterion I.likelihoodFamily T₁.statistic :=
    finiteMinimalSufficient_implies_likelihoodFiberCriterion I.model T₁.statistic
      I.all_outcomes_effective hmin₁
  have hfib₂ : LikelihoodFiberCriterion J.likelihoodFamily T₂.statistic :=
    finiteMinimalSufficient_implies_likelihoodFiberCriterion J.model T₂.statistic
      J.all_outcomes_effective hmin₂
  obtain ⟨e₁⟩ := gNonempty_equiv_classQuotient
    T₁.statistic T₁.statistic_surjective hfib₁
  obtain ⟨e₂⟩ := gNonempty_equiv_classQuotient
    T₂.statistic T₂.statistic_surjective hfib₂
  exact ⟨e₁.trans (e.symm.trans e₂.symm)⟩

/-! ## Two lifted sample spaces -/

abbrev S2 := ULift.{v} (Fin 2)
abbrev S3 := ULift.{v} (Fin 3)


theorem sumS2 {R : Type*} [AddCommMonoid R] (f : S2.{v} → R) :
    (∑ x, f x) = f (ULift.up (0 : Fin 2) : S2.{v}) + f (ULift.up (1 : Fin 2) : S2.{v}) := by
  rw [show (univ : Finset S2.{v}) = {(ULift.up (0 : Fin 2) : S2.{v}), (ULift.up (1 : Fin 2) : S2.{v})} by decide]
  simp

theorem sumS3 {R : Type*} [AddCommMonoid R] (f : S3.{v} → R) :
    (∑ x, f x) = f (ULift.up (0 : Fin 3) : S3.{v}) + f (ULift.up (1 : Fin 3) : S3.{v}) + f (ULift.up (2 : Fin 3) : S3.{v}) := by
  rw [show (univ : Finset S3.{v}) = {(ULift.up (0 : Fin 3) : S3.{v}), (ULift.up (1 : Fin 3) : S3.{v}), (ULift.up (2 : Fin 3) : S3.{v})} by decide]
  simp [add_assoc]

/-! ## The two experiments, with `t1` distinguished from all other values -/

noncomputable def gpmfX {Theta : Type u} (t1 : Theta) (theta : Theta) (x : S2.{v}) : ℝ :=
  if theta = t1 then (if x = (ULift.up (0 : Fin 2) : S2.{v}) then 1 / 4 else 3 / 4) else 1 / 2

noncomputable def gpmfY {Theta : Type u} (t1 : Theta) (theta : Theta) (x : S3.{v}) : ℝ :=
  if theta = t1 then (if x = (ULift.up (0 : Fin 3) : S3.{v}) then 1 / 6 else if x = (ULift.up (1 : Fin 3) : S3.{v}) then 1 / 3 else 1 / 2)
    else 1 / 3

noncomputable def gmodelX {Theta : Type u} [Fintype Theta] [Nonempty Theta]
    (t1 : Theta) : FiniteModel Theta S2.{v} where
  pmf := gpmfX t1
  pmf_nonneg := by
    intro theta x
    rcases x with ⟨x⟩; fin_cases x <;> by_cases h : theta = t1 <;> simp [gpmfX, h] <;> norm_num
  pmf_sum_one := by
    intro theta
    rw [sumS2]
    by_cases h : theta = t1 <;> simp [gpmfX, h] <;> norm_num

noncomputable def gmodelY {Theta : Type u} [Fintype Theta] [Nonempty Theta]
    (t1 : Theta) : FiniteModel Theta S3.{v} where
  pmf := gpmfY t1
  pmf_nonneg := by
    intro theta x
    rcases x with ⟨x⟩; fin_cases x <;> by_cases h : theta = t1 <;> simp [gpmfY, h] <;> norm_num
  pmf_sum_one := by
    intro theta
    rw [sumS3]
    by_cases h : theta = t1 <;> simp [gpmfY, h] <;> norm_num

def code2 : S2.{v} → Nat := fun x ↦ x.down.val

theorem code2_injective : Function.Injective code2 := by
  intro x y h
  exact ULift.ext _ _ (Fin.val_injective h)

def code3 : S3.{v} → Nat := fun x ↦ x.down.val

theorem code3_injective : Function.Injective code3 := by
  intro x y h
  exact ULift.ext _ _ (Fin.val_injective h)

noncomputable def gbaseX {Theta : Type u} [Fintype Theta] [Nonempty Theta]
    (t1 : Theta) : PackedFiniteInferenceBase.{u, v} Theta where
  Sample := S2.{v}
  sampleFintype := inferInstance
  sampleNonempty := inferInstance
  outcomeCode := code2
  outcomeCode_injective := code2_injective
  model := gmodelX t1
  outcome := ULift.up 0
  outcome_effective := ⟨t1, by simp [gmodelX, gpmfX]⟩
  all_outcomes_effective := by
    intro x
    exact ⟨t1, by rcases x with ⟨x⟩; fin_cases x <;> simp [gmodelX, gpmfX]⟩

noncomputable def gbaseY {Theta : Type u} [Fintype Theta] [Nonempty Theta]
    (t1 : Theta) : PackedFiniteInferenceBase.{u, v} Theta where
  Sample := S3.{v}
  sampleFintype := inferInstance
  sampleNonempty := inferInstance
  outcomeCode := code3
  outcomeCode_injective := code3_injective
  model := gmodelY t1
  outcome := ULift.up 0
  outcome_effective := ⟨t1, by simp [gmodelY, gpmfY]⟩
  all_outcomes_effective := by
    intro x
    exact ⟨t1, by rcases x with ⟨x⟩; fin_cases x <;> simp [gmodelY, gpmfY]⟩

/-- The observed likelihood of the first base is `3/2` times that of the
second, for every value of the distinguished parameter. -/
theorem gbaseX_gbaseY_likelihood {Theta : Type u} [Fintype Theta] [Nonempty Theta]
    (t1 : Theta) :
    packedFiniteLikelihoodRelation.{u, v} (gbaseX.{u, v} t1) (gbaseY.{u, v} t1) := by
  refine ⟨3 / 2, by norm_num, ?_⟩
  intro theta
  change gpmfX t1 theta (ULift.up (0 : Fin 2) : S2.{v}) = 3 / 2 * gpmfY t1 theta (ULift.up (0 : Fin 3) : S3.{v})
  by_cases h : theta = t1 <;> simp [gpmfX, gpmfY, h] <;> norm_num

/-! ## The two likelihood-class counts -/

def gstatX : S2.{v} → ULift.{v} (Fin 2) := fun x ↦ ULift.up x.down

theorem gstatX_surjective : Function.Surjective gstatX := by
  intro i
  exact ⟨⟨i.down⟩, rfl⟩

def gstatY : S3.{v} → ULift.{v} (Fin 3) := fun x ↦ ULift.up x.down

theorem gstatY_surjective : Function.Surjective gstatY := by
  intro i
  exact ⟨⟨i.down⟩, rfl⟩

theorem gstatX_injective : Function.Injective gstatX := by
  intro x y h
  exact ULift.ext _ _ (congrArg ULift.down h)

theorem gstatX_fiber {Theta : Type u} {t0 t1 : Theta} (hne : t0 ≠ t1) (x y : S2.{v}) :
    gstatX x = gstatX y ↔
      Proportional (fun theta => gpmfX t1 theta x) (fun theta => gpmfX t1 theta y) := by
  constructor
  · intro hxy
    have hxy' : x = y := gstatX_injective hxy
    subst hxy'
    exact proportional_refl _
  · rintro ⟨k, _hk, hk⟩
    have h1 : gpmfX t1 t1 x = k * gpmfX t1 t1 y := hk t1
    have h0 : gpmfX t1 t0 x = k * gpmfX t1 t0 y := hk t0
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    fin_cases x <;> fin_cases y <;> simp [gpmfX, gstatX, hne] at h1 h0 ⊢
    all_goals norm_num at h1 h0
    all_goals linarith

theorem gstatY_injective : Function.Injective gstatY := by
  intro x y h
  exact ULift.ext _ _ (congrArg ULift.down h)

theorem gstatY_fiber {Theta : Type u} {t0 t1 : Theta} (hne : t0 ≠ t1) (x y : S3.{v}) :
    gstatY x = gstatY y ↔
      Proportional (fun theta => gpmfY t1 theta x) (fun theta => gpmfY t1 theta y) := by
  constructor
  · intro hxy
    have hxy' : x = y := gstatY_injective hxy
    subst hxy'
    exact proportional_refl _
  · rintro ⟨k, _hk, hk⟩
    have h1 : gpmfY t1 t1 x = k * gpmfY t1 t1 y := hk t1
    have h0 : gpmfY t1 t0 x = k * gpmfY t1 t0 y := hk t0
    rcases x with ⟨x⟩
    rcases y with ⟨y⟩
    fin_cases x <;> fin_cases y <;> simp [gpmfY, gstatY, hne] at h1 h0 ⊢
    all_goals norm_num at h1 h0
    all_goals linarith

theorem gstatX_fiber' {Theta : Type u} [Fintype Theta] [Nonempty Theta]
    {t0 t1 : Theta} (hne : t0 ≠ t1) :
    LikelihoodFiberCriterion (gbaseX.{u, v} t1).likelihoodFamily gstatX :=
  fun x y => gstatX_fiber hne x y

theorem gstatY_fiber' {Theta : Type u} [Fintype Theta] [Nonempty Theta]
    {t0 t1 : Theta} (hne : t0 ≠ t1) :
    LikelihoodFiberCriterion (gbaseY.{u, v} t1).likelihoodFamily gstatY :=
  fun x y => gstatY_fiber hne x y

theorem gequivX {Theta : Type u} [Fintype Theta] [Nonempty Theta]
    {t0 t1 : Theta} (hne : t0 ≠ t1) :
    Nonempty (GClassQuotient (gbaseX.{u, v} t1) ≃ ULift.{v} (Fin 2)) :=
  gNonempty_equiv_classQuotient (I := gbaseX.{u, v} t1) (Y := ULift.{v} (Fin 2))
    gstatX gstatX_surjective (gstatX_fiber' hne)

theorem gequivY {Theta : Type u} [Fintype Theta] [Nonempty Theta]
    {t0 t1 : Theta} (hne : t0 ≠ t1) :
    Nonempty (GClassQuotient (gbaseY.{u, v} t1) ≃ ULift.{v} (Fin 3)) :=
  gNonempty_equiv_classQuotient (I := gbaseY.{u, v} t1) (Y := ULift.{v} (Fin 3))
    gstatY gstatY_surjective (gstatY_fiber' hne)

theorem gno_equiv {Theta : Type u} [Fintype Theta] [Nonempty Theta]
    {t0 t1 : Theta} (hne : t0 ≠ t1) :
    ¬ Nonempty (GClassQuotient (gbaseX.{u, v} t1) ≃ GClassQuotient (gbaseY.{u, v} t1)) := by
  rintro ⟨e⟩
  obtain ⟨eX⟩ := gequivX hne
  obtain ⟨eY⟩ := gequivY hne
  have hcard : Fintype.card (ULift.{v} (Fin 2)) = Fintype.card (ULift.{v} (Fin 3)) :=
    Fintype.card_congr (eX.symm.trans (e.trans eY))
  simp only [Fintype.card_ulift, Fintype.card_fin] at hcard
  omega

theorem gbaseX_gbaseY_not_reducedStable {Theta : Type u} [Fintype Theta] [Nonempty Theta]
    {t0 t1 : Theta} (hne : t0 ≠ t1) :
    ¬ packedFiniteReducedStableConditionalityRelation.{u, v} (gbaseX.{u, v} t1) (gbaseY.{u, v} t1) :=
  fun h => gno_equiv hne (gNonempty_equiv_classQuotient_of_reducedStable h)

/-- `SC_red` is strictly contained in `L` for every finite parameter type with
at least two elements. -/
theorem reducedStable_lt_likelihood {Theta : Type u} [Fintype Theta] [Nonempty Theta]
    [Nontrivial Theta] :
    packedFiniteReducedStableConditionalityRelation.{u, v} (Theta := Theta) <
      packedFiniteLikelihoodRelation.{u, v} (Theta := Theta) := by
  obtain ⟨t0, t1, hne⟩ := exists_pair_ne Theta
  rw [lt_iff_le_and_ne]
  refine ⟨packedFiniteReducedStableConditionalityRelation_le_likelihoodRelation, ?_⟩
  intro heq
  exact gbaseX_gbaseY_not_reducedStable hne (heq ▸ gbaseX_gbaseY_likelihood t1)

end VennDiagrams

#print axioms VennDiagrams.gNonempty_equiv_classQuotient_of_reducedStable
#print axioms VennDiagrams.gbaseX_gbaseY_likelihood
#print axioms VennDiagrams.gbaseX_gbaseY_not_reducedStable
#print axioms VennDiagrams.reducedStable_lt_likelihood
