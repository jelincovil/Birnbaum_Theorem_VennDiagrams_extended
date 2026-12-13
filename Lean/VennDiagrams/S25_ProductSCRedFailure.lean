import VennDiagrams.S07_ReducedStableClosure

set_option pp.fullNames true


/-!
# M2 — `SC_red` is not a congruence for independent products

`P = I ⊗ J` and `Q = I' ⊗ J` (the witness of
`.ultramath/smxgwtz5z/m6/prod_search5.py`) have five likelihood classes each,
so the *counting* obstruction that separates `SC_red` from `L`
(`S17_ReducedStableStrictness.lean`) cannot apply.  The failure is laminal:
after reduction the observed laminal cell of `P` has four points and that of
`Q` three, and every `SC_red` witness supplies a bijection between the two
observed laminal cells.

This file works with the two reduced five-point experiments `predModel`,
`qredModel`, computes their ancillary and central events by exact integer
differences over all 32 subsets (`decide` on `ℤ`, kernel-checked), reads off
the observed laminal cells (`{0,1,2,4}` and `{0,1,4}`), and proves
`¬ packedFiniteReducedStableConditionalityRelation predBase qredBase`,
together with the product form `¬ ... prodPBase prodQBase` for the genuine
independent products `I ⊗ J` and `I' ⊗ J` (five likelihood classes each).
-/

open Finset Classical
open scoped BigOperators

namespace VennDiagrams
namespace ProductSC

/-! ## Sums over `Fin 5` -/

theorem sum_fin_five {R : Type*} [AddCommMonoid R] (f : Fin 5 → R) :
    (∑ x, f x) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show (univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} by decide]
  simp [add_assoc]

/-! ## The two reduced experiments

`predModel` is the likelihood-class reduction of `P = I ⊗ J`, `qredModel`
that of `Q = I' ⊗ J`; classes are indexed by their least element.  Both mass
functions are strictly positive, so every outcome is in the effective support.
-/

/-- Mass function of the reduced product `P = I ⊗ J` (five classes). -/
noncomputable def pmfPred : Fin 2 → Fin 5 → ℝ := fun θ x =>
  if θ.val = 0 then
    (if x.val = 0 then 1 / 5 else if x.val = 1 then 2 / 15 else if x.val = 2 then 1 / 15
      else if x.val = 3 then 1 / 5 else 2 / 5)
  else
    (if x.val = 0 then 3 / 10 else if x.val = 1 then 1 / 10 else if x.val = 2 then 1 / 5
      else if x.val = 3 then 1 / 5 else 1 / 5)

/-- Mass function of the reduced product `Q = I' ⊗ J` (five classes). -/
noncomputable def pmfQred : Fin 2 → Fin 5 → ℝ := fun θ x =>
  if θ.val = 0 then
    (if x.val = 0 then 1 / 15 else if x.val = 1 then 4 / 15 else if x.val = 2 then 4 / 15
      else if x.val = 3 then 2 / 15 else 4 / 15)
  else
    (if x.val = 0 then 1 / 10 else if x.val = 1 then 1 / 5 else if x.val = 2 then 1 / 10
      else if x.val = 3 then 3 / 10 else 3 / 10)

theorem pmfPred_pos (θ : Fin 2) (x : Fin 5) : 0 < pmfPred θ x := by
  fin_cases θ <;> fin_cases x <;> simp only [pmfPred] <;> norm_num

theorem pmfQred_pos (θ : Fin 2) (x : Fin 5) : 0 < pmfQred θ x := by
  fin_cases θ <;> fin_cases x <;> simp only [pmfQred] <;> norm_num

theorem pmfPred_sum_one (θ : Fin 2) : ∑ x, pmfPred θ x = 1 := by
  rw [sum_fin_five]
  fin_cases θ <;> simp only [pmfPred] <;> norm_num

theorem pmfQred_sum_one (θ : Fin 2) : ∑ x, pmfQred θ x = 1 := by
  rw [sum_fin_five]
  fin_cases θ <;> simp only [pmfQred] <;> norm_num

/-- The reduced experiment of `P = I ⊗ J`. -/
noncomputable def predModel : FiniteModel (Fin 2) (Fin 5) where
  pmf := pmfPred
  pmf_nonneg θ x := le_of_lt (pmfPred_pos θ x)
  pmf_sum_one := pmfPred_sum_one

/-- The reduced experiment of `Q = I' ⊗ J`. -/
noncomputable def qredModel : FiniteModel (Fin 2) (Fin 5) where
  pmf := pmfQred
  pmf_nonneg θ x := le_of_lt (pmfQred_pos θ x)
  pmf_sum_one := pmfQred_sum_one

theorem predModel_pmf (θ : Fin 2) (x : Fin 5) : predModel.pmf θ x = pmfPred θ x := rfl
theorem qredModel_pmf (θ : Fin 2) (x : Fin 5) : qredModel.pmf θ x = pmfQred θ x := rfl

theorem predModel_all_effective : ∀ x : Fin 5, x ∈ effectiveSupport predModel :=
  fun x => ⟨0, pmfPred_pos 0 x⟩

theorem qredModel_all_effective : ∀ x : Fin 5, x ∈ effectiveSupport qredModel :=
  fun x => ⟨0, pmfQred_pos 0 x⟩

/-! ## Exact integer differences

For a two-point parameter space an event is ancillary exactly when the
difference of its masses at the two parameters vanishes.  Scaling the exact
rational differences by the common denominator `30` gives integer data, and
the twenty-eight non-vanishing subset sums are then kernel-checked by `decide`.
-/

/-- `30 * (pmfPred 0 - pmfPred 1)`, as exact integers. -/
def diffPred : Fin 5 → ℤ := fun x =>
  if x.val = 0 then -3 else if x.val = 1 then 1 else if x.val = 2 then -4
    else if x.val = 3 then 0 else 6

/-- `30 * (pmfQred 0 - pmfQred 1)`, as exact integers. -/
def diffQred : Fin 5 → ℤ := fun x =>
  if x.val = 0 then -1 else if x.val = 1 then 2 else if x.val = 2 then 5
    else if x.val = 3 then -5 else -1

theorem pmfPred_diff (x : Fin 5) :
    pmfPred 0 x - pmfPred 1 x = (diffPred x : ℝ) / 30 := by
  fin_cases x <;> norm_num [pmfPred, diffPred]

theorem pmfQred_diff (x : Fin 5) :
    pmfQred 0 x - pmfQred 1 x = (diffQred x : ℝ) / 30 := by
  fin_cases x <;> norm_num [pmfQred, diffQred]

/-- The mass difference of an event is the scaled integer difference sum. -/
theorem eventMass_sub_pred (s : Finset (Fin 5)) :
    ReducedStable.eventMass predModel 0 s - ReducedStable.eventMass predModel 1 s
      = ((∑ x ∈ s, diffPred x : ℤ) : ℝ) / 30 := by
  rw [ReducedStable.eventMass, ReducedStable.eventMass, ← Finset.sum_sub_distrib]
  have h1 : ∀ x ∈ s, predModel.pmf 0 x - predModel.pmf 1 x = (diffPred x : ℝ) / 30 :=
    fun x _ => by rw [predModel_pmf, predModel_pmf]; exact pmfPred_diff x
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
  push_cast
  ring

theorem eventMass_sub_qred (s : Finset (Fin 5)) :
    ReducedStable.eventMass qredModel 0 s - ReducedStable.eventMass qredModel 1 s
      = ((∑ x ∈ s, diffQred x : ℤ) : ℝ) / 30 := by
  rw [ReducedStable.eventMass, ReducedStable.eventMass, ← Finset.sum_sub_distrib]
  have h1 : ∀ x ∈ s, qredModel.pmf 0 x - qredModel.pmf 1 x = (diffQred x : ℝ) / 30 :=
    fun x _ => by rw [qredModel_pmf, qredModel_pmf]; exact pmfQred_diff x
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
  push_cast
  ring

/-- Ancillarity is the vanishing of the exact integer difference sum. -/
theorem ancillaryPred_iff (s : Finset (Fin 5)) :
    ReducedStable.AncillaryEvent predModel s ↔ (∑ x ∈ s, diffPred x) = 0 := by
  have hkey := eventMass_sub_pred s
  constructor
  · intro h
    have h0 : ReducedStable.eventMass predModel 0 s - ReducedStable.eventMass predModel 1 s
        = 0 := by rw [h 0 1, sub_self]
    rw [hkey, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact_mod_cast h0
    · norm_num at h0
  · intro h θ ψ
    have hsub : ReducedStable.eventMass predModel 0 s - ReducedStable.eventMass predModel 1 s
        = 0 := by
      rw [hkey]
      have hcast : ((∑ x ∈ s, diffPred x : ℤ) : ℝ) = 0 := by exact_mod_cast h
      rw [hcast]; simp
    have h01 : ReducedStable.eventMass predModel 0 s = ReducedStable.eventMass predModel 1 s := by
      linarith
    fin_cases θ <;> fin_cases ψ <;> simp_all

/-- Ancillarity is the vanishing of the exact integer difference sum. -/
theorem ancillaryQred_iff (s : Finset (Fin 5)) :
    ReducedStable.AncillaryEvent qredModel s ↔ (∑ x ∈ s, diffQred x) = 0 := by
  have hkey := eventMass_sub_qred s
  constructor
  · intro h
    have h0 : ReducedStable.eventMass qredModel 0 s - ReducedStable.eventMass qredModel 1 s
        = 0 := by rw [h 0 1, sub_self]
    rw [hkey, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact_mod_cast h0
    · norm_num at h0
  · intro h θ ψ
    have hsub : ReducedStable.eventMass qredModel 0 s - ReducedStable.eventMass qredModel 1 s
        = 0 := by
      rw [hkey]
      have hcast : ((∑ x ∈ s, diffQred x : ℤ) : ℝ) = 0 := by exact_mod_cast h
      rw [hcast]; simp
    have h01 : ReducedStable.eventMass qredModel 0 s = ReducedStable.eventMass qredModel 1 s := by
      linarith
    fin_cases θ <;> fin_cases ψ <;> simp_all

/-! ## The ancillary and central events, subset by subset -/

/-- The four ancillary events of the reduced experiment `P`. -/
def centralListP : Finset (Finset (Fin 5)) := {∅, {3}, {0, 1, 2, 4}, univ}

/-- The four ancillary events of the reduced experiment `Q`. -/
def centralListQ : Finset (Finset (Fin 5)) := {∅, {2, 3}, {0, 1, 4}, univ}

/-- Exhaustive kernel check over all 32 subsets of `P`. -/
theorem sum_diffPred_zero_iff :
    ∀ s : Finset (Fin 5), (∑ x ∈ s, diffPred x) = 0 ↔ s ∈ centralListP := by
  decide

/-- Exhaustive kernel check over all 32 subsets of `Q`. -/
theorem sum_diffQred_zero_iff :
    ∀ s : Finset (Fin 5), (∑ x ∈ s, diffQred x) = 0 ↔ s ∈ centralListQ := by
  decide

theorem ancillaryEvent_pred_iff (s : Finset (Fin 5)) :
    ReducedStable.AncillaryEvent predModel s ↔ s ∈ centralListP :=
  (ancillaryPred_iff s).trans (sum_diffPred_zero_iff s)

theorem ancillaryEvent_qred_iff (s : Finset (Fin 5)) :
    ReducedStable.AncillaryEvent qredModel s ↔ s ∈ centralListQ :=
  (ancillaryQred_iff s).trans (sum_diffQred_zero_iff s)

/-! ## Central events and observed laminal cells -/

/-- The structural definition `ReducedStable.CentralEvent` was elaborated with
the classical `DecidableEq` instance on the sample type; this identifies its
intersections with the computable ones used below. -/
theorem inter_propDecidable_eq (s t : Finset (Fin 5)) :
    @Inter.inter (Finset (Fin 5)) (@instInter (Fin 5) (fun a b => propDecidable (a = b))) s t
      = s ∩ t := by
  ext x; simp [Finset.mem_inter]

theorem centralEvent_pred_iff (s : Finset (Fin 5)) :
    ReducedStable.CentralEvent predModel s ↔ s ∈ centralListP := by
  classical
  constructor
  · intro hs; exact (ancillaryEvent_pred_iff s).mp hs.1
  · intro hs
    refine ⟨(ancillaryEvent_pred_iff s).mpr hs, ?_⟩
    intro t ht
    have ht' : t ∈ centralListP := (ancillaryEvent_pred_iff t).mp ht
    rw [inter_propDecidable_eq]
    apply (ancillaryPred_iff (s ∩ t)).mpr
    simp only [centralListP, Finset.mem_insert, Finset.mem_singleton] at hs ht'
    rcases hs with rfl | rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl | rfl <;> decide

theorem centralEvent_qred_iff (s : Finset (Fin 5)) :
    ReducedStable.CentralEvent qredModel s ↔ s ∈ centralListQ := by
  classical
  constructor
  · intro hs; exact (ancillaryEvent_qred_iff s).mp hs.1
  · intro hs
    refine ⟨(ancillaryEvent_qred_iff s).mpr hs, ?_⟩
    intro t ht
    have ht' : t ∈ centralListQ := (ancillaryEvent_qred_iff t).mp ht
    rw [inter_propDecidable_eq]
    apply (ancillaryQred_iff (s ∩ t)).mpr
    simp only [centralListQ, Finset.mem_insert, Finset.mem_singleton] at hs ht'
    rcases hs with rfl | rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl | rfl <;> decide

theorem mem_laminalCell_iff_forall_central (a y : Fin 5) :
    y ∈ ReducedStable.laminalCell predModel a ↔
      ∀ s, ReducedStable.CentralEvent predModel s → (a ∈ s ↔ y ∈ s) := by
  simp [ReducedStable.laminalCell]

theorem mem_laminalCell_iff_forall_central_q (a y : Fin 5) :
    y ∈ ReducedStable.laminalCell qredModel a ↔
      ∀ s, ReducedStable.CentralEvent qredModel s → (a ∈ s ↔ y ∈ s) := by
  simp [ReducedStable.laminalCell]

theorem pred_central_members (s : Finset (Fin 5))
    (hs : ReducedStable.CentralEvent predModel s) :
    (0 ∈ s ↔ 1 ∈ s) ∧ (0 ∈ s ↔ 2 ∈ s) ∧ (0 ∈ s ↔ 4 ∈ s) := by
  rw [centralEvent_pred_iff] at hs
  simp only [centralListP, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> simp

theorem qred_central_members (s : Finset (Fin 5))
    (hs : ReducedStable.CentralEvent qredModel s) :
    (0 ∈ s ↔ 1 ∈ s) ∧ (0 ∈ s ↔ 4 ∈ s) := by
  rw [centralEvent_qred_iff] at hs
  simp only [centralListQ, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> simp

theorem forall_central_iff_pred (x : Fin 5) :
    (∀ s, ReducedStable.CentralEvent predModel s → (0 ∈ s ↔ x ∈ s)) ↔
      x ∈ ({0, 1, 2, 4} : Finset (Fin 5)) := by
  constructor
  · intro h
    by_contra hx
    have hx3 : x = 3 := by fin_cases x <;> simp_all
    subst hx3
    have hc : ReducedStable.CentralEvent predModel ({3} : Finset (Fin 5)) :=
      (centralEvent_pred_iff _).mpr (by simp [centralListP])
    have hmem := h _ hc
    simp at hmem
  · intro hx s hs
    obtain ⟨h1, _, _⟩ := pred_central_members s hs
    by_cases hx3 : x = 3
    · subst hx3
      exact absurd hx (by decide)
    · fin_cases x <;> simp_all

theorem forall_central_iff_qred (x : Fin 5) :
    (∀ s, ReducedStable.CentralEvent qredModel s → (0 ∈ s ↔ x ∈ s)) ↔
      x ∈ ({0, 1, 4} : Finset (Fin 5)) := by
  constructor
  · intro h
    by_contra hx
    have hx23 : x = 2 ∨ x = 3 := by fin_cases x <;> simp_all
    have hc : ReducedStable.CentralEvent qredModel ({2, 3} : Finset (Fin 5)) :=
      (centralEvent_qred_iff _).mpr (by simp [centralListQ])
    have hmem := h _ hc
    rcases hx23 with rfl | rfl <;> simp at hmem
  · intro hx s hs
    obtain ⟨h1, h4⟩ := qred_central_members s hs
    by_cases hx2 : x = 2
    · subst hx2; exact absurd hx (by decide)
    by_cases hx3 : x = 3
    · subst hx3; exact absurd hx (by decide)
    · fin_cases x <;> simp_all

theorem laminalCell_pred_zero : ReducedStable.laminalCell predModel 0 = {0, 1, 2, 4} := by
  ext x
  rw [mem_laminalCell_iff_forall_central]
  exact forall_central_iff_pred x

theorem laminalCell_qred_zero : ReducedStable.laminalCell qredModel 0 = {0, 1, 4} := by
  ext x
  rw [mem_laminalCell_iff_forall_central_q]
  exact forall_central_iff_qred x

theorem card_laminalCell_pred_zero :
    (ReducedStable.laminalCell predModel 0).card = 4 := by
  rw [laminalCell_pred_zero]; decide

theorem card_laminalCell_qred_zero :
    (ReducedStable.laminalCell qredModel 0).card = 3 := by
  rw [laminalCell_qred_zero]; decide

/-! ## Both five-point experiments are reduced

Their five likelihood vectors are pairwise non-proportional, so every genuine
minimal sufficient statistic is injective. -/

theorem proportional_cross {f g : Fin 2 → ℝ} (h : Proportional f g) :
    f 0 * g 1 = f 1 * g 0 := by
  obtain ⟨k, _, hfk⟩ := h
  rw [hfk 0, hfk 1]; ring

theorem pred_not_proportional {x y : Fin 5} (hxy : x ≠ y) :
    ¬ Proportional (fun θ => predModel.pmf θ x) (fun θ => predModel.pmf θ y) := by
  intro h
  have hc : predModel.pmf 0 x * predModel.pmf 1 y = predModel.pmf 1 x * predModel.pmf 0 y :=
    proportional_cross h
  clear h
  revert hxy hc
  fin_cases x <;> fin_cases y <;> norm_num [predModel, pmfPred]

theorem qred_not_proportional {x y : Fin 5} (hxy : x ≠ y) :
    ¬ Proportional (fun θ => qredModel.pmf θ x) (fun θ => qredModel.pmf θ y) := by
  intro h
  have hc : qredModel.pmf 0 x * qredModel.pmf 1 y = qredModel.pmf 1 x * qredModel.pmf 0 y :=
    proportional_cross h
  clear h
  revert hxy hc
  fin_cases x <;> fin_cases y <;> norm_num [qredModel, pmfQred]

theorem pred_eq_of_proportional {x y : Fin 5}
    (h : Proportional (fun θ => predModel.pmf θ x) (fun θ => predModel.pmf θ y)) : x = y := by
  by_contra hxy
  exact pred_not_proportional hxy h

theorem qred_eq_of_proportional {x y : Fin 5}
    (h : Proportional (fun θ => qredModel.pmf θ x) (fun θ => qredModel.pmf θ y)) : x = y := by
  by_contra hxy
  exact qred_not_proportional hxy h

theorem pred_injective_of_fiberCriterion {Y : Type*} (T : Fin 5 → Y)
    (hT : LikelihoodFiberCriterion (fun x θ => predModel.pmf θ x) T) :
    Function.Injective T :=
  fun x y hxy => pred_eq_of_proportional ((hT x y).mp hxy)

theorem qred_injective_of_fiberCriterion {Y : Type*} (T : Fin 5 → Y)
    (hT : LikelihoodFiberCriterion (fun x θ => qredModel.pmf θ x) T) :
    Function.Injective T :=
  fun x y hxy => qred_eq_of_proportional ((hT x y).mp hxy)

/-! ## Three general finite-model lemmas used by the contradiction -/

/-- For an injective statistic the induced mass of a singleton fibre is the
original mass. -/
theorem inducedPMF_eq_of_injective {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (E : FiniteModel (Fin 2) X) (T : X → Y) (hinj : Function.Injective T)
    (θ : Fin 2) (x : X) :
    inducedPMF E T θ (T x) = E.pmf θ x := by
  classical
  unfold inducedPMF
  rw [Finset.sum_eq_single x]
  · intro z hz hzx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    exact absurd (hinj hz) hzx
  · intro hx
    simp at hx

/-- Surjectivity plus strict positivity makes every induced mass positive. -/
theorem inducedPMF_pos_of_surjective {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (E : FiniteModel (Fin 2) X) (hpos : ∀ θ x, 0 < E.pmf θ x)
    (T : X → Y) (hsurj : Function.Surjective T) (θ : Fin 2) (y : Y) :
    0 < inducedPMF E T θ y := by
  classical
  obtain ⟨x, rfl⟩ := hsurj y
  unfold inducedPMF
  exact lt_of_lt_of_le (hpos θ x)
    (Finset.single_le_sum (fun z _ => le_of_lt (hpos θ z)) (by simp))

/-- On a laminal cell the laminal conditional mass is positive. -/
theorem laminalConditionalPMF_pos {X : Type*} [Fintype X] [Nonempty X]
    (E : FiniteModel (Fin 2) X) (a : X) (θ : Fin 2) {y : X}
    (hy : y ∈ ReducedStable.laminalCell E a) (hpos : 0 < E.pmf θ y) :
    0 < ReducedStable.laminalConditionalPMF E a θ y := by
  classical
  rw [ReducedStable.laminalConditionalPMF]
  simp only [hy, if_true]
  refine div_pos hpos ?_
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun z _ => E.pmf_nonneg θ z) hy)

/-- Outside the laminal cell the laminal conditional mass vanishes. -/
theorem laminalConditionalPMF_eq_zero {X : Type*} [Fintype X] [Nonempty X]
    (E : FiniteModel (Fin 2) X) (a : X) (θ : Fin 2) {y : X}
    (hy : y ∉ ReducedStable.laminalCell E a) :
    ReducedStable.laminalConditionalPMF E a θ y = 0 := by
  classical
  simp [ReducedStable.laminalConditionalPMF, hy]

/-! ## The two packed inference bases -/

/-- The reduced experiment of `P = I ⊗ J` observed at the class of `0`. -/
noncomputable def predBase : PackedFiniteInferenceBase (Fin 2) where
  Sample := Fin 5
  sampleFintype := inferInstance
  sampleNonempty := inferInstance
  outcomeCode := fun x => x.val
  outcomeCode_injective := fun _ _ h => Fin.ext h
  model := predModel
  outcome := 0
  outcome_effective := predModel_all_effective 0
  all_outcomes_effective := predModel_all_effective

/-- The reduced experiment of `Q = I' ⊗ J` observed at the class of `0`. -/
noncomputable def qredBase : PackedFiniteInferenceBase (Fin 2) where
  Sample := Fin 5
  sampleFintype := inferInstance
  sampleNonempty := inferInstance
  outcomeCode := fun x => x.val
  outcomeCode_injective := fun _ _ h => Fin.ext h
  model := qredModel
  outcome := 0
  outcome_effective := qredModel_all_effective 0
  all_outcomes_effective := qredModel_all_effective

/-! ## `SC_red` fails for the two reduced products -/

/-- **The counterexample.**  `SC_red` does not relate the two reduced product
experiments: any witness would transport the three-point observed laminal cell
of `Q` onto the four-point observed laminal cell of `P`. -/
theorem not_reducedStable_pred_qred :
    ¬ packedFiniteReducedStableConditionalityRelation.{0, 0} predBase qredBase := by
  intro hSC
  rcases hSC with ⟨T₁, T₂, e, hmin₁, hmin₂, hlam, _hobs⟩
  letI : Fintype predBase.Sample := predBase.sampleFintype
  letI : Nonempty predBase.Sample := predBase.sampleNonempty
  letI : Fintype qredBase.Sample := qredBase.sampleFintype
  letI : Nonempty qredBase.Sample := qredBase.sampleNonempty
  letI : Fintype T₁.Codomain := T₁.codomainFintype
  letI : Nonempty T₁.Codomain := T₁.codomainNonempty
  letI : Fintype T₂.Codomain := T₂.codomainFintype
  letI : Nonempty T₂.Codomain := T₂.codomainNonempty
  have hfib₁ : LikelihoodFiberCriterion predBase.likelihoodFamily T₁.statistic :=
    finiteMinimalSufficient_implies_likelihoodFiberCriterion predBase.model T₁.statistic
      predBase.all_outcomes_effective hmin₁
  have hfib₂ : LikelihoodFiberCriterion qredBase.likelihoodFamily T₂.statistic :=
    finiteMinimalSufficient_implies_likelihoodFiberCriterion qredBase.model T₂.statistic
      qredBase.all_outcomes_effective hmin₂
  have hinj₁ : Function.Injective T₁.statistic :=
    pred_injective_of_fiberCriterion T₁.statistic hfib₁
  have hinj₂ : Function.Injective T₂.statistic :=
    qred_injective_of_fiberCriterion T₂.statistic hfib₂
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : Fin 5 ≃ T₁.Codomain, ∀ x : Fin 5, e₁ x = T₁.statistic x :=
    ⟨Equiv.ofBijective T₁.statistic ⟨hinj₁, T₁.statistic_surjective⟩, fun x => rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : Fin 5 ≃ T₂.Codomain, ∀ x : Fin 5, e₂ x = T₂.statistic x :=
    ⟨Equiv.ofBijective T₂.statistic ⟨hinj₂, T₂.statistic_surjective⟩, fun x => rfl⟩
  have hmass₁ : ∀ (θ : Fin 2) (y : Fin 5),
      T₁.inducedModel.pmf θ (e₁ y) = predModel.pmf θ y := by
    intro θ y
    rw [he₁ y]
    exact inducedPMF_eq_of_injective predBase.model T₁.statistic hinj₁ θ y
  have hmass₂ : ∀ (θ : Fin 2) (y : Fin 5),
      T₂.inducedModel.pmf θ (e₂ y) = qredModel.pmf θ y := by
    intro θ y
    rw [he₂ y]
    exact inducedPMF_eq_of_injective qredBase.model T₂.statistic hinj₂ θ y
  have hcell₁ : ∀ y : T₁.Codomain,
      (y ∈ ReducedStable.laminalCell T₁.inducedModel (e₁ predBase.outcome) ↔
        e₁.symm y ∈ ReducedStable.laminalCell predModel predBase.outcome) := by
    intro y
    have h := ReducedStable.mem_laminalCell_equiv (E1 := T₁.inducedModel) (E2 := predModel)
      e₁ hmass₁ predBase.outcome (e₁.symm y)
    simpa [Equiv.apply_symm_apply] using h
  have hcell₂ : ∀ y : T₂.Codomain,
      (y ∈ ReducedStable.laminalCell T₂.inducedModel (e₂ qredBase.outcome) ↔
        e₂.symm y ∈ ReducedStable.laminalCell qredModel qredBase.outcome) := by
    intro y
    have h := ReducedStable.mem_laminalCell_equiv (E1 := T₂.inducedModel) (E2 := qredModel)
      e₂ hmass₂ qredBase.outcome (e₂.symm y)
    simpa [Equiv.apply_symm_apply] using h
  have hcellQ : ReducedStable.laminalCell qredModel qredBase.outcome = {0, 1, 4} :=
    laminalCell_qred_zero
  have hcellP : ReducedStable.laminalCell predModel predBase.outcome = {0, 1, 2, 4} :=
    laminalCell_pred_zero
  have hnot : ∀ x : Fin 5, x ∉ ReducedStable.laminalCell qredModel qredBase.outcome →
      e₁.symm (e (e₂ x)) ∉ ReducedStable.laminalCell predModel predBase.outcome := by
    intro x hx
    have hx₂ : e₂ x ∉ ReducedStable.laminalCell T₂.inducedModel (e₂ qredBase.outcome) := by
      intro hmem
      exact hx (by simpa using ((hcell₂ (e₂ x)).mp hmem))
    have hzero₂ : ReducedStable.laminalConditionalPMF T₂.inducedModel (e₂ qredBase.outcome) 0 (e₂ x)
        = 0 :=
      laminalConditionalPMF_eq_zero _ _ 0 hx₂
    have hzero₁ : ReducedStable.laminalConditionalPMF T₁.inducedModel (e₁ predBase.outcome) 0
        (e (e₂ x)) = 0 := by
      rw [he₁ predBase.outcome, hlam 0 (e₂ x), ← he₂ qredBase.outcome]
      exact hzero₂
    have hnot₁ : e (e₂ x) ∉ ReducedStable.laminalCell T₁.inducedModel (e₁ predBase.outcome) := by
      intro hmem
      have hpos : 0 < T₁.inducedModel.pmf 0 (e (e₂ x)) :=
        inducedPMF_pos_of_surjective predBase.model (fun θ y => pmfPred_pos θ y)
          T₁.statistic T₁.statistic_surjective 0 _
      have hgt := laminalConditionalPMF_pos T₁.inducedModel _ 0 hmem hpos
      rw [hzero₁] at hgt
      exact lt_irrefl 0 hgt
    intro hcell
    exact hnot₁ ((hcell₁ (e (e₂ x))).mpr hcell)
  have key : ∀ z : Fin 5, z ∉ ReducedStable.laminalCell predModel predBase.outcome → z = 3 := by
    intro z hz
    rw [hcellP] at hz
    fin_cases z
    · exact absurd (by decide) hz
    · exact absurd (by decide) hz
    · exact absurd (by decide) hz
    · rfl
    · exact absurd (by decide) hz
  have h2 : e₁.symm (e (e₂ (2 : Fin 5))) = 3 :=
    key _ (hnot 2 (by rw [hcellQ]; decide))
  have h3 : e₁.symm (e (e₂ (3 : Fin 5))) = 3 :=
    key _ (hnot 3 (by rw [hcellQ]; decide))
  have heq : (2 : Fin 5) = 3 := by
    apply e₂.injective
    apply e.injective
    apply e₁.symm.injective
    rw [h2, h3]
  exact absurd heq (by decide)


/-! ## The pair is likelihood-equivalent but not `S`- nor `SC_red`-equivalent

Both experiments have **five** likelihood classes, so this separates `SC_red`
from `L` in a way the class-counting argument of
`S17_ReducedStableStrictness.lean` cannot see. -/

/-- The observed likelihoods are proportional with ratio `3`. -/
theorem likelihood_pred_qred : packedFiniteLikelihoodRelation.{0, 0} predBase qredBase := by
  refine ⟨3, by norm_num, ?_⟩
  intro θ
  change predModel.pmf θ predBase.outcome = 3 * qredModel.pmf θ qredBase.outcome
  rw [show predBase.outcome = (0 : Fin 5) from rfl,
    show qredBase.outcome = (0 : Fin 5) from rfl]
  fin_cases θ <;> norm_num [predModel, qredModel, pmfPred, pmfQred]

/-- Sufficiency fails for the pair (it is contained in `SC_red`). -/
theorem not_sufficiency_pred_qred :
    ¬ packedFiniteSufficiencyRelation.{0, 0} predBase qredBase :=
  fun h => not_reducedStable_pred_qred
    (packedFiniteSufficiencyRelation_le_reducedStableConditionality predBase qredBase h)


/-! ## Product provenance: the two reduced experiments are the reductions of
`I ⊗ J` and `I' ⊗ J`

This section records that `predModel` and `qredModel` are the experiments
induced from the genuine independent products by their likelihood-class
statistics, so the counterexample is a statement about products. -/

/-- Mass function of the three-point experiment `I`. -/
noncomputable def pmfI : Fin 2 → Fin 3 → ℝ := fun θ x =>
  if θ.val = 0 then (if x.val = 0 then 1 / 5 else if x.val = 1 then 1 / 5 else 3 / 5)
  else (if x.val = 0 then 1 / 5 else if x.val = 1 then 2 / 5 else 2 / 5)

/-- Mass function of the three-point experiment `I'`. -/
noncomputable def pmfIp : Fin 2 → Fin 3 → ℝ := fun θ x =>
  if θ.val = 0 then (if x.val = 0 then 1 / 5 else if x.val = 1 then 2 / 5 else 2 / 5)
  else (if x.val = 0 then 1 / 5 else if x.val = 1 then 1 / 5 else 3 / 5)

/-- Mass function of the two-point experiment `J`. -/
noncomputable def pmfJ : Fin 2 → Fin 2 → ℝ := fun θ x =>
  if θ.val = 0 then (if x.val = 0 then 1 / 3 else 2 / 3)
  else (if x.val = 0 then 1 / 2 else 1 / 2)

theorem pmfI_pos (θ : Fin 2) (x : Fin 3) : 0 < pmfI θ x := by
  fin_cases θ <;> fin_cases x <;> simp only [pmfI] <;> norm_num

theorem pmfIp_pos (θ : Fin 2) (x : Fin 3) : 0 < pmfIp θ x := by
  fin_cases θ <;> fin_cases x <;> simp only [pmfIp] <;> norm_num

theorem pmfJ_pos (θ : Fin 2) (x : Fin 2) : 0 < pmfJ θ x := by
  fin_cases θ <;> fin_cases x <;> simp only [pmfJ] <;> norm_num

theorem sum_fin_three {R : Type*} [AddCommMonoid R] (f : Fin 3 → R) :
    (∑ x, f x) = f 0 + f 1 + f 2 := by
  rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  simp [add_assoc]

theorem sum_fin_two {R : Type*} [AddCommMonoid R] (f : Fin 2 → R) :
    (∑ x, f x) = f 0 + f 1 := by
  rw [show (univ : Finset (Fin 2)) = {0, 1} by decide]
  simp

theorem pmfI_sum_one (θ : Fin 2) : ∑ x, pmfI θ x = 1 := by
  rw [sum_fin_three]
  fin_cases θ <;> norm_num [pmfI]

theorem pmfIp_sum_one (θ : Fin 2) : ∑ x, pmfIp θ x = 1 := by
  rw [sum_fin_three]
  fin_cases θ <;> norm_num [pmfIp]

theorem pmfJ_sum_one (θ : Fin 2) : ∑ x, pmfJ θ x = 1 := by
  rw [sum_fin_two]
  fin_cases θ <;> norm_num [pmfJ]

noncomputable def modelI : FiniteModel (Fin 2) (Fin 3) where
  pmf := pmfI
  pmf_nonneg θ x := le_of_lt (pmfI_pos θ x)
  pmf_sum_one := pmfI_sum_one

noncomputable def modelIp : FiniteModel (Fin 2) (Fin 3) where
  pmf := pmfIp
  pmf_nonneg θ x := le_of_lt (pmfIp_pos θ x)
  pmf_sum_one := pmfIp_sum_one

noncomputable def modelJ : FiniteModel (Fin 2) (Fin 2) where
  pmf := pmfJ
  pmf_nonneg θ x := le_of_lt (pmfJ_pos θ x)
  pmf_sum_one := pmfJ_sum_one

/-- Independent product of two finite experiments over the same parameter
space (copied from `ProductExperiments.productModel`, proved here for
self-containedness). -/
noncomputable def prodModel {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (E : FiniteModel (Fin 2) X) (F : FiniteModel (Fin 2) Y) : FiniteModel (Fin 2) (X × Y) where
  pmf θ p := E.pmf θ p.1 * F.pmf θ p.2
  pmf_nonneg θ p := mul_nonneg (E.pmf_nonneg θ p.1) (F.pmf_nonneg θ p.2)
  pmf_sum_one θ := by
    classical
    rw [← Finset.univ_product_univ, Finset.sum_product]
    calc ∑ x, ∑ y, E.pmf θ x * F.pmf θ y
        = ∑ x, E.pmf θ x * (∑ y, F.pmf θ y) :=
          Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
      _ = ∑ x, E.pmf θ x * 1 := by rw [F.pmf_sum_one θ]
      _ = 1 := by simp [E.pmf_sum_one θ]

noncomputable def prodP : FiniteModel (Fin 2) (Fin 3 × Fin 2) := prodModel modelI modelJ
noncomputable def prodQ : FiniteModel (Fin 2) (Fin 3 × Fin 2) := prodModel modelIp modelJ

theorem prodP_pos (θ : Fin 2) (p : Fin 3 × Fin 2) : 0 < prodP.pmf θ p :=
  mul_pos (pmfI_pos θ p.1) (pmfJ_pos θ p.2)

theorem prodQ_pos (θ : Fin 2) (p : Fin 3 × Fin 2) : 0 < prodQ.pmf θ p :=
  mul_pos (pmfIp_pos θ p.1) (pmfJ_pos θ p.2)

theorem prodP_all_effective : ∀ p : Fin 3 × Fin 2, p ∈ effectiveSupport prodP :=
  fun p => ⟨0, prodP_pos 0 p⟩

theorem prodQ_all_effective : ∀ p : Fin 3 × Fin 2, p ∈ effectiveSupport prodQ :=
  fun p => ⟨0, prodQ_pos 0 p⟩

/-- Likelihood-class map of `P = I ⊗ J`. -/
def classMapP : Fin 3 × Fin 2 → Fin 5 := fun x =>
  if x.1.val = 0 then (if x.2.val = 0 then 0 else 1)
  else if x.1.val = 1 then (if x.2.val = 0 then 2 else 0)
  else (if x.2.val = 0 then 3 else 4)

/-- Likelihood-class map of `Q = I' ⊗ J`. -/
def classMapQ : Fin 3 × Fin 2 → Fin 5 := fun x =>
  if x.1.val = 0 then (if x.2.val = 0 then 0 else 1)
  else if x.1.val = 1 then (if x.2.val = 0 then 1 else 2)
  else (if x.2.val = 0 then 3 else 4)

theorem classMapP_surjective : Function.Surjective classMapP := by
  intro k
  fin_cases k
  · exact ⟨(0, 0), by decide⟩
  · exact ⟨(0, 1), by decide⟩
  · exact ⟨(1, 0), by decide⟩
  · exact ⟨(2, 0), by decide⟩
  · exact ⟨(2, 1), by decide⟩

theorem classMapQ_surjective : Function.Surjective classMapQ := by
  intro k
  fin_cases k
  · exact ⟨(0, 0), by decide⟩
  · exact ⟨(0, 1), by decide⟩
  · exact ⟨(1, 1), by decide⟩
  · exact ⟨(2, 0), by decide⟩
  · exact ⟨(2, 1), by decide⟩

/-! ### Exact integer data for the two products -/

/-- `30 * prodP.pmf 0` at the six outcomes (ordered `(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)`). -/
def wPz : Fin 3 × Fin 2 → ℤ := fun x =>
  if x.1.val = 0 then (if x.2.val = 0 then 2 else 4)
  else if x.1.val = 1 then (if x.2.val = 0 then 2 else 4)
  else (if x.2.val = 0 then 6 else 12)

/-- `30 * prodP.pmf 1`. -/
def uPz : Fin 3 × Fin 2 → ℤ := fun x =>
  if x.1.val = 0 then 3 else if x.1.val = 1 then 6 else 6

/-- `30 * prodQ.pmf 0`. -/
def wQz : Fin 3 × Fin 2 → ℤ := fun x =>
  if x.1.val = 0 then (if x.2.val = 0 then 2 else 4)
  else if x.1.val = 1 then (if x.2.val = 0 then 4 else 8)
  else (if x.2.val = 0 then 4 else 8)

/-- `30 * prodQ.pmf 1`. -/
def uQz : Fin 3 × Fin 2 → ℤ := fun x =>
  if x.1.val = 0 then 3 else if x.1.val = 1 then 3 else 9

theorem prodP_pmf_zero (x : Fin 3 × Fin 2) : prodP.pmf 0 x = (wPz x : ℝ) / 30 := by
  obtain ⟨i, j⟩ := x
  fin_cases i <;> fin_cases j <;>
    norm_num [prodP, prodModel, modelI, modelJ, pmfI, pmfJ, wPz]

theorem prodP_pmf_one (x : Fin 3 × Fin 2) : prodP.pmf 1 x = (uPz x : ℝ) / 30 := by
  obtain ⟨i, j⟩ := x
  fin_cases i <;> fin_cases j <;>
    norm_num [prodP, prodModel, modelI, modelJ, pmfI, pmfJ, uPz]

theorem prodQ_pmf_zero (x : Fin 3 × Fin 2) : prodQ.pmf 0 x = (wQz x : ℝ) / 30 := by
  obtain ⟨i, j⟩ := x
  fin_cases i <;> fin_cases j <;>
    norm_num [prodQ, prodModel, modelIp, modelJ, pmfIp, pmfJ, wQz]

theorem prodQ_pmf_one (x : Fin 3 × Fin 2) : prodQ.pmf 1 x = (uQz x : ℝ) / 30 := by
  obtain ⟨i, j⟩ := x
  fin_cases i <;> fin_cases j <;>
    norm_num [prodQ, prodModel, modelIp, modelJ, pmfIp, pmfJ, uQz]

/-- Kernel check of the likelihood classes of `P = I ⊗ J` in integer form. -/
theorem classMapP_cross :
    ∀ x y : Fin 3 × Fin 2, (classMapP x = classMapP y ↔ wPz x * uPz y = uPz x * wPz y) := by
  decide

/-- Kernel check of the likelihood classes of `Q = I' ⊗ J` in integer form. -/
theorem classMapQ_cross :
    ∀ x y : Fin 3 × Fin 2, (classMapQ x = classMapQ y ↔ wQz x * uQz y = uQz x * wQz y) := by
  decide

/-- Cross-multiplication criterion for proportionality of two-parameter
likelihoods with strictly positive values. -/
theorem proportional_of_cross {f g : Fin 2 → ℝ} (hf : ∀ θ, 0 < f θ) (hg : ∀ θ, 0 < g θ)
    (h : f 0 * g 1 = f 1 * g 0) : Proportional f g := by
  refine ⟨f 0 / g 0, div_pos (hf 0) (hg 0), fun θ => ?_⟩
  fin_cases θ
  · show f 0 = f 0 / g 0 * g 0
    rw [div_mul_cancel₀ (f 0) (ne_of_gt (hg 0))]
  · show f 1 = f 0 / g 0 * g 1
    have hg0 : g 0 ≠ 0 := ne_of_gt (hg 0)
    field_simp
    linarith [h]

theorem classMapP_fiber (x y : Fin 3 × Fin 2) :
    classMapP x = classMapP y ↔
      Proportional (fun θ => prodP.pmf θ x) (fun θ => prodP.pmf θ y) := by
  rw [classMapP_cross x y]
  constructor
  · intro h
    refine proportional_of_cross (fun θ => prodP_pos θ x) (fun θ => prodP_pos θ y) ?_
    rw [prodP_pmf_zero, prodP_pmf_zero, prodP_pmf_one, prodP_pmf_one]
    have hcast : ((wPz x * uPz y : ℤ) : ℝ) = ((uPz x * wPz y : ℤ) : ℝ) := by
      exact_mod_cast h
    push_cast at hcast ⊢
    field_simp
    linarith [hcast]
  · intro h
    have hc := proportional_cross h
    rw [prodP_pmf_zero, prodP_pmf_zero, prodP_pmf_one, prodP_pmf_one] at hc
    have hcast : ((wPz x * uPz y : ℤ) : ℝ) = ((uPz x * wPz y : ℤ) : ℝ) := by
      push_cast
      field_simp at hc
      field_simp
      linarith [hc]
    exact_mod_cast hcast

theorem classMapQ_fiber (x y : Fin 3 × Fin 2) :
    classMapQ x = classMapQ y ↔
      Proportional (fun θ => prodQ.pmf θ x) (fun θ => prodQ.pmf θ y) := by
  rw [classMapQ_cross x y]
  constructor
  · intro h
    refine proportional_of_cross (fun θ => prodQ_pos θ x) (fun θ => prodQ_pos θ y) ?_
    rw [prodQ_pmf_zero, prodQ_pmf_zero, prodQ_pmf_one, prodQ_pmf_one]
    have hcast : ((wQz x * uQz y : ℤ) : ℝ) = ((uQz x * wQz y : ℤ) : ℝ) := by
      exact_mod_cast h
    push_cast at hcast ⊢
    field_simp
    linarith [hcast]
  · intro h
    have hc := proportional_cross h
    rw [prodQ_pmf_zero, prodQ_pmf_zero, prodQ_pmf_one, prodQ_pmf_one] at hc
    have hcast : ((wQz x * uQz y : ℤ) : ℝ) = ((uQz x * wQz y : ℤ) : ℝ) := by
      push_cast
      field_simp at hc
      field_simp
      linarith [hc]
    exact_mod_cast hcast

theorem prodP_finiteMinimalSufficient : FiniteMinimalSufficient prodP classMapP :=
  likelihoodFiberCriterion_implies_finiteMinimalSufficient prodP classMapP prodP_all_effective
    (fun x y => classMapP_fiber x y)

theorem prodQ_finiteMinimalSufficient : FiniteMinimalSufficient prodQ classMapQ :=
  likelihoodFiberCriterion_implies_finiteMinimalSufficient prodQ classMapQ prodQ_all_effective
    (fun x y => classMapQ_fiber x y)

theorem pred_id_fiber (x y : Fin 5) :
    (id x = id y) ↔
      Proportional (fun θ => predModel.pmf θ x) (fun θ => predModel.pmf θ y) := by
  constructor
  · intro h
    have hxy : x = y := h
    subst hxy
    exact proportional_refl _
  · intro h
    exact pred_eq_of_proportional h

theorem pred_finiteMinimalSufficient_id : FiniteMinimalSufficient predModel id :=
  likelihoodFiberCriterion_implies_finiteMinimalSufficient predModel id predModel_all_effective
    (fun x y => pred_id_fiber x y)

theorem qred_id_fiber (x y : Fin 5) :
    (id x = id y) ↔
      Proportional (fun θ => qredModel.pmf θ x) (fun θ => qredModel.pmf θ y) := by
  constructor
  · intro h
    have hxy : x = y := h
    subst hxy
    exact proportional_refl _
  · intro h
    exact qred_eq_of_proportional h

theorem qred_finiteMinimalSufficient_id : FiniteMinimalSufficient qredModel id :=
  likelihoodFiberCriterion_implies_finiteMinimalSufficient qredModel id qredModel_all_effective
    (fun x y => qred_id_fiber x y)

/-! ### The two class maps induce the reduced experiments -/

theorem sum_prod_six {R : Type*} [AddCommMonoid R] (f : Fin 3 × Fin 2 → R) :
    (∑ x, f x) = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) + f (2, 0) + f (2, 1) := by
  rw [← Finset.univ_product_univ, Finset.sum_product, sum_fin_three]
  simp only [sum_fin_two]
  ac_rfl

theorem inducedPMF_classMapP (θ : Fin 2) (k : Fin 5) :
    inducedPMF prodP classMapP θ k = predModel.pmf θ k := by
  classical
  rw [inducedPMF, Finset.sum_filter, sum_prod_six]
  fin_cases θ <;> fin_cases k <;>
    simp only [classMapP, predModel, pmfPred, prodP, prodModel, modelI, modelJ, pmfI, pmfJ,
      Fin.ext_iff] <;>
    norm_num

theorem inducedPMF_classMapQ (θ : Fin 2) (k : Fin 5) :
    inducedPMF prodQ classMapQ θ k = qredModel.pmf θ k := by
  classical
  rw [inducedPMF, Finset.sum_filter, sum_prod_six]
  fin_cases θ <;> fin_cases k <;>
    simp only [classMapQ, qredModel, pmfQred, prodQ, prodModel, modelIp, modelJ, pmfIp, pmfJ,
      Fin.ext_iff] <;>
    norm_num

/-! ### The packed product bases, their class statistics and the `SC_red` links -/

noncomputable def prodPBase : PackedFiniteInferenceBase (Fin 2) where
  Sample := Fin 3 × Fin 2
  sampleFintype := inferInstance
  sampleNonempty := inferInstance
  outcomeCode := fun x => (Fintype.equivFin (Fin 3 × Fin 2) x).val
  outcomeCode_injective := fun a b h =>
    (Fintype.equivFin (Fin 3 × Fin 2)).injective (Fin.val_injective h)
  model := prodP
  outcome := (0, 0)
  outcome_effective := prodP_all_effective (0, 0)
  all_outcomes_effective := prodP_all_effective

noncomputable def prodQBase : PackedFiniteInferenceBase (Fin 2) where
  Sample := Fin 3 × Fin 2
  sampleFintype := inferInstance
  sampleNonempty := inferInstance
  outcomeCode := fun x => (Fintype.equivFin (Fin 3 × Fin 2) x).val
  outcomeCode_injective := fun a b h =>
    (Fintype.equivFin (Fin 3 × Fin 2)).injective (Fin.val_injective h)
  model := prodQ
  outcome := (0, 0)
  outcome_effective := prodQ_all_effective (0, 0)
  all_outcomes_effective := prodQ_all_effective

/-- `P = I ⊗ J` and its reduction are `SC_red`-equivalent. -/
theorem reducedStable_prodP_pred :
    packedFiniteReducedStableConditionalityRelation.{0, 0} prodPBase predBase := by
  let T₁ : PackedFiniteStatistic prodPBase :=
    { Codomain := Fin 5
      codomainFintype := inferInstance
      codomainNonempty := inferInstance
      statistic := classMapP
      statistic_surjective := classMapP_surjective }
  let T₂ : PackedFiniteStatistic predBase :=
    { Codomain := Fin 5
      codomainFintype := inferInstance
      codomainNonempty := inferInstance
      statistic := id
      statistic_surjective := fun y => ⟨y, rfl⟩ }
  letI : Fintype prodPBase.Sample := prodPBase.sampleFintype
  letI : Nonempty prodPBase.Sample := prodPBase.sampleNonempty
  letI : Fintype predBase.Sample := predBase.sampleFintype
  letI : Nonempty predBase.Sample := predBase.sampleNonempty
  letI : Fintype T₁.Codomain := T₁.codomainFintype
  letI : Nonempty T₁.Codomain := T₁.codomainNonempty
  letI : Fintype T₂.Codomain := T₂.codomainFintype
  letI : Nonempty T₂.Codomain := T₂.codomainNonempty
  have hmin₁ : FiniteMinimalSufficient prodPBase.model T₁.statistic :=
    prodP_finiteMinimalSufficient
  have hmin₂ : FiniteMinimalSufficient predBase.model T₂.statistic :=
    pred_finiteMinimalSufficient_id
  have hmass : ∀ (θ : Fin 2) (z : Fin 5),
      T₁.inducedModel.pmf θ (Equiv.refl (Fin 5) z) = predModel.pmf θ z :=
    fun θ z => inducedPMF_classMapP θ z
  have hmass2 : ∀ (θ : Fin 2) (z : Fin 5),
      T₂.inducedModel.pmf θ (Equiv.refl (Fin 5) z) = predModel.pmf θ z :=
    fun θ z => inducedPMF_eq_of_injective predBase.model id Function.injective_id θ z
  have hL : ∀ (θ : Fin 2) (y : Fin 5),
      ReducedStable.laminalConditionalPMF T₁.inducedModel (T₁.statistic prodPBase.outcome) θ y
        = ReducedStable.laminalConditionalPMF predModel (T₁.statistic prodPBase.outcome) θ y := by
    intro θ y
    have h := ReducedStable.laminalConditionalPMF_equiv (E1 := T₁.inducedModel)
      (E2 := predModel) (Equiv.refl (Fin 5)) hmass (T₁.statistic prodPBase.outcome) y θ
    exact h
  have hR : ∀ (θ : Fin 2) (y : Fin 5),
      ReducedStable.laminalConditionalPMF T₂.inducedModel (T₂.statistic predBase.outcome) θ y
        = ReducedStable.laminalConditionalPMF predModel (T₂.statistic predBase.outcome) θ y := by
    intro θ y
    have h := ReducedStable.laminalConditionalPMF_equiv (E1 := T₂.inducedModel)
      (E2 := predModel) (Equiv.refl (Fin 5)) hmass2 (T₂.statistic predBase.outcome) y θ
    exact h
  refine ⟨T₁, T₂, Equiv.refl (Fin 5), hmin₁, hmin₂, ?_, ?_⟩
  · intro θ y
    change ReducedStable.laminalConditionalPMF T₁.inducedModel (T₁.statistic prodPBase.outcome) θ y
      = ReducedStable.laminalConditionalPMF T₂.inducedModel (T₂.statistic predBase.outcome) θ y
    exact (hL θ y).trans (hR θ y).symm
  · change classMapP (0, 0) = id (0 : Fin 5)
    decide

/-- `Q = I' ⊗ J` and its reduction are `SC_red`-equivalent. -/
theorem reducedStable_prodQ_qred :
    packedFiniteReducedStableConditionalityRelation.{0, 0} prodQBase qredBase := by
  let T₁ : PackedFiniteStatistic prodQBase :=
    { Codomain := Fin 5
      codomainFintype := inferInstance
      codomainNonempty := inferInstance
      statistic := classMapQ
      statistic_surjective := classMapQ_surjective }
  let T₂ : PackedFiniteStatistic qredBase :=
    { Codomain := Fin 5
      codomainFintype := inferInstance
      codomainNonempty := inferInstance
      statistic := id
      statistic_surjective := fun y => ⟨y, rfl⟩ }
  letI : Fintype prodQBase.Sample := prodQBase.sampleFintype
  letI : Nonempty prodQBase.Sample := prodQBase.sampleNonempty
  letI : Fintype qredBase.Sample := qredBase.sampleFintype
  letI : Nonempty qredBase.Sample := qredBase.sampleNonempty
  letI : Fintype T₁.Codomain := T₁.codomainFintype
  letI : Nonempty T₁.Codomain := T₁.codomainNonempty
  letI : Fintype T₂.Codomain := T₂.codomainFintype
  letI : Nonempty T₂.Codomain := T₂.codomainNonempty
  have hmin₁ : FiniteMinimalSufficient prodQBase.model T₁.statistic :=
    prodQ_finiteMinimalSufficient
  have hmin₂ : FiniteMinimalSufficient qredBase.model T₂.statistic :=
    qred_finiteMinimalSufficient_id
  have hmass : ∀ (θ : Fin 2) (z : Fin 5),
      T₁.inducedModel.pmf θ (Equiv.refl (Fin 5) z) = qredModel.pmf θ z :=
    fun θ z => inducedPMF_classMapQ θ z
  have hmass2 : ∀ (θ : Fin 2) (z : Fin 5),
      T₂.inducedModel.pmf θ (Equiv.refl (Fin 5) z) = qredModel.pmf θ z :=
    fun θ z => inducedPMF_eq_of_injective qredBase.model id Function.injective_id θ z
  have hL : ∀ (θ : Fin 2) (y : Fin 5),
      ReducedStable.laminalConditionalPMF T₁.inducedModel (T₁.statistic prodQBase.outcome) θ y
        = ReducedStable.laminalConditionalPMF qredModel (T₁.statistic prodQBase.outcome) θ y := by
    intro θ y
    exact ReducedStable.laminalConditionalPMF_equiv (E1 := T₁.inducedModel)
      (E2 := qredModel) (Equiv.refl (Fin 5)) hmass (T₁.statistic prodQBase.outcome) y θ
  have hR : ∀ (θ : Fin 2) (y : Fin 5),
      ReducedStable.laminalConditionalPMF T₂.inducedModel (T₂.statistic qredBase.outcome) θ y
        = ReducedStable.laminalConditionalPMF qredModel (T₂.statistic qredBase.outcome) θ y := by
    intro θ y
    exact ReducedStable.laminalConditionalPMF_equiv (E1 := T₂.inducedModel)
      (E2 := qredModel) (Equiv.refl (Fin 5)) hmass2 (T₂.statistic qredBase.outcome) y θ
  refine ⟨T₁, T₂, Equiv.refl (Fin 5), hmin₁, hmin₂, ?_, ?_⟩
  · intro θ y
    change ReducedStable.laminalConditionalPMF T₁.inducedModel (T₁.statistic prodQBase.outcome) θ y
      = ReducedStable.laminalConditionalPMF T₂.inducedModel (T₂.statistic qredBase.outcome) θ y
    exact (hL θ y).trans (hR θ y).symm
  · change classMapQ (0, 0) = id (0 : Fin 5)
    decide

/-- **The product statement.**  `SC_red` is not a congruence for independent
products: the products `I ⊗ J` and `I' ⊗ J` are not `SC_red`-related, although
each is `SC_red`-related to its own reduction. -/
theorem not_reducedStable_prodP_prodQ :
    ¬ packedFiniteReducedStableConditionalityRelation.{0, 0} prodPBase prodQBase := by
  intro h
  have h1 : packedFiniteReducedStableConditionalityRelation.{0, 0} predBase qredBase :=
    packedFiniteReducedStableConditionalityRelation_transitive
      (packedFiniteReducedStableConditionalityRelation_transitive
        (packedFiniteReducedStableConditionalityRelation_symmetric reducedStable_prodP_pred) h)
      reducedStable_prodQ_qred
  exact not_reducedStable_pred_qred h1

/-- Both reduced experiments have **five** likelihood classes: the identity,
with codomain `Fin 5`, is a genuine minimal sufficient statistic on each
(five-point) experiment, so all five classes are singletons.  This is why the
class-counting obstruction of `S17_ReducedStableStrictness.lean` cannot
separate them. -/
theorem both_have_five_classes :
    FiniteMinimalSufficient predModel id ∧ FiniteMinimalSufficient qredModel id :=
  ⟨pred_finiteMinimalSufficient_id, qred_finiteMinimalSufficient_id⟩

/-! ## Axiom audit -/

#print axioms VennDiagrams.ProductSC.sum_diffPred_zero_iff
#print axioms VennDiagrams.ProductSC.sum_diffQred_zero_iff
#print axioms VennDiagrams.ProductSC.centralEvent_pred_iff
#print axioms VennDiagrams.ProductSC.centralEvent_qred_iff
#print axioms VennDiagrams.ProductSC.laminalCell_pred_zero
#print axioms VennDiagrams.ProductSC.card_laminalCell_pred_zero
#print axioms VennDiagrams.ProductSC.laminalCell_qred_zero
#print axioms VennDiagrams.ProductSC.card_laminalCell_qred_zero
#print axioms VennDiagrams.ProductSC.not_reducedStable_pred_qred
#print axioms VennDiagrams.ProductSC.likelihood_pred_qred
#print axioms VennDiagrams.ProductSC.not_sufficiency_pred_qred
#print axioms VennDiagrams.ProductSC.classMapP_cross
#print axioms VennDiagrams.ProductSC.classMapQ_cross
#print axioms VennDiagrams.ProductSC.prodP_finiteMinimalSufficient
#print axioms VennDiagrams.ProductSC.prodQ_finiteMinimalSufficient
#print axioms VennDiagrams.ProductSC.inducedPMF_classMapP
#print axioms VennDiagrams.ProductSC.inducedPMF_classMapQ
#print axioms VennDiagrams.ProductSC.reducedStable_prodP_pred
#print axioms VennDiagrams.ProductSC.reducedStable_prodQ_qred
#print axioms VennDiagrams.ProductSC.not_reducedStable_prodP_prodQ
#print axioms VennDiagrams.ProductSC.both_have_five_classes
