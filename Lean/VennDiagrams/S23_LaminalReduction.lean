import VennDiagrams.S21_ConditionalityIndependence

set_option pp.fullNames true

/-!
# S23 — Laminal conditioning before and after reduction

The image of an original laminal cell need not equal the cell of the induced
model.  This module proves two explicit counterexamples with minimal sufficient
statistics, one creating laminal structure and one destroying it, and isolates
sufficient hypotheses for each inclusion.  Neither inclusion is generally true.
The reduced-first definition of `SC_red` is therefore intentional; its
equivalence under relabelling of minimal sufficient statistics does not rely on
raw-cell naturality.
-/

/-!
# Non-naturality of the laminal cell under minimal-sufficient reduction (witness model)

`Theta = Fin 2`, `X = Fin 4`,
  K(theta=0) = (1/4, 1/2, 1/8, 1/8),  K(theta=1) = (1/8, 1/4, 1/4, 3/8).
-/

open Finset Classical
open scoped BigOperators
open VennDiagrams

namespace LaminalNonNatural

/-! ## The witness model -/

def W0 : Fin 4 → ℤ := ![2, 4, 1, 1]
def W1 : Fin 4 → ℤ := ![1, 2, 2, 3]

noncomputable def massK (θ : Fin 2) (x : Fin 4) : ℝ :=
  if θ = 0 then (W0 x : ℝ) / 8 else (W1 x : ℝ) / 8

theorem W0_nonneg (x : Fin 4) : (0 : ℤ) ≤ W0 x := by fin_cases x <;> decide

theorem W1_nonneg (x : Fin 4) : (0 : ℤ) ≤ W1 x := by fin_cases x <;> decide

theorem W0_sum : (∑ x : Fin 4, W0 x) = 8 := by decide

theorem W1_sum : (∑ x : Fin 4, W1 x) = 8 := by decide

theorem massK_nonneg (θ : Fin 2) (x : Fin 4) : 0 ≤ massK θ x := by
  unfold massK
  split_ifs
  · exact div_nonneg (by exact_mod_cast W0_nonneg x) (by norm_num)
  · exact div_nonneg (by exact_mod_cast W1_nonneg x) (by norm_num)

theorem sum_div_eight (W : Fin 4 → ℤ) (hW : (∑ x : Fin 4, W x) = 8) :
    (∑ x : Fin 4, (W x : ℝ) / 8) = 1 := by
  rw [← Finset.sum_div]
  have : (∑ x : Fin 4, (W x : ℝ)) = ((∑ x : Fin 4, W x : ℤ) : ℝ) := by push_cast; rfl
  rw [this, hW]
  norm_num

theorem massK_sum (θ : Fin 2) : (∑ x : Fin 4, massK θ x) = 1 := by
  by_cases h : θ = 0
  · have hsum : (∑ x : Fin 4, massK θ x) = ∑ x : Fin 4, (W0 x : ℝ) / 8 := by
      apply Finset.sum_congr rfl
      intro x _
      simp [massK, h]
    rw [hsum]
    exact sum_div_eight W0 W0_sum
  · have hsum : (∑ x : Fin 4, massK θ x) = ∑ x : Fin 4, (W1 x : ℝ) / 8 := by
      apply Finset.sum_congr rfl
      intro x _
      simp [massK, h]
    rw [hsum]
    exact sum_div_eight W1 W1_sum

noncomputable def K : FiniteModel (Fin 2) (Fin 4) where
  pmf := massK
  pmf_nonneg := massK_nonneg
  pmf_sum_one := massK_sum

/-! ## Ancillarity in `K` is one linear equation -/

theorem eventMass_K_zero (s : Finset (Fin 4)) :
    ReducedStable.eventMass K 0 s = ((∑ x ∈ s, W0 x : ℤ) : ℝ) / 8 := by
  unfold ReducedStable.eventMass
  change (∑ x ∈ s, massK 0 x) = _
  have hpt : ∀ x : Fin 4, massK 0 x = (W0 x : ℝ) / 8 := by
    intro x; simp [massK]
  simp only [hpt]
  rw [← Finset.sum_div]
  push_cast
  rfl

theorem eventMass_K_one (s : Finset (Fin 4)) :
    ReducedStable.eventMass K 1 s = ((∑ x ∈ s, W1 x : ℤ) : ℝ) / 8 := by
  unfold ReducedStable.eventMass
  change (∑ x ∈ s, massK 1 x) = _
  have hpt : ∀ x : Fin 4, massK 1 x = (W1 x : ℝ) / 8 := by
    intro x; simp [massK]
  simp only [hpt]
  rw [← Finset.sum_div]
  push_cast
  rfl

theorem ancillary_K_iff (s : Finset (Fin 4)) :
    ReducedStable.AncillaryEvent K s ↔ (∑ x ∈ s, (W0 x - W1 x)) = 0 := by
  constructor
  · intro h
    have h01 := h 0 1
    rw [eventMass_K_zero, eventMass_K_one] at h01
    have hreal : ((∑ x ∈ s, W0 x : ℤ) : ℝ) = ((∑ x ∈ s, W1 x : ℤ) : ℝ) := by
      rw [div_eq_div_iff (by norm_num) (by norm_num)] at h01
      linarith
    have hint : (∑ x ∈ s, W0 x) = (∑ x ∈ s, W1 x) := by exact_mod_cast hreal
    rw [Finset.sum_sub_distrib, hint, sub_self]
  · intro h θ ψ
    have h01 : (∑ x ∈ s, W0 x) = (∑ x ∈ s, W1 x) := by
      rw [Finset.sum_sub_distrib] at h
      linarith
    fin_cases θ <;> fin_cases ψ <;> simp [eventMass_K_zero, eventMass_K_one, h01]

/-! ## The exact ancillary and central events of `K` -/

theorem ancillary_K_cases : ∀ s : Finset (Fin 4), (∑ x ∈ s, (W0 x - W1 x)) = 0 →
    s = ∅ ∨ s = ({0, 2} : Finset (Fin 4)) ∨ s = ({1, 3} : Finset (Fin 4)) ∨ s = univ := by
  decide

theorem ancillary_K_enum (s : Finset (Fin 4)) (h : ReducedStable.AncillaryEvent K s) :
    s = ∅ ∨ s = ({0, 2} : Finset (Fin 4)) ∨ s = ({1, 3} : Finset (Fin 4)) ∨
      s = univ :=
  ancillary_K_cases s ((ancillary_K_iff s).mp h)

theorem central_K_enum (s : Finset (Fin 4)) (h : ReducedStable.CentralEvent K s) :
    s = ∅ ∨ s = ({0, 2} : Finset (Fin 4)) ∨ s = ({1, 3} : Finset (Fin 4)) ∨
      s = univ :=
  ancillary_K_enum s h.1

theorem ancillary_K_02 : ReducedStable.AncillaryEvent K ({0, 2} : Finset (Fin 4)) := by
  rw [ancillary_K_iff]
  decide

theorem ancillary_K_empty : ReducedStable.AncillaryEvent K (∅ : Finset (Fin 4)) := by
  rw [ancillary_K_iff]
  simp

/-- Instance-generic membership in a finset intersection (cf. S18). -/
theorem mem_inter_gen {α : Type} (inst : DecidableEq α) {a : α} {s t : Finset α} :
    a ∈ (@Inter.inter (Finset α) (@instInter α inst) s t) ↔ a ∈ s ∧ a ∈ t :=
  @Finset.mem_inter α inst a s t

/-- Ancillarity transfers along an equality of member sets. -/
theorem ancillaryEvent_of_mem_iff {E : FiniteModel (Fin 2) (Fin 4)} {s s' : Finset (Fin 4)}
    (h : ∀ a, a ∈ s ↔ a ∈ s') (hs : ReducedStable.AncillaryEvent E s) :
    ReducedStable.AncillaryEvent E s' := by
  have heq : s = s' := Finset.ext h
  rw [← heq]
  exact hs

theorem central_K_02 : ReducedStable.CentralEvent K ({0, 2} : Finset (Fin 4)) := by
  classical
  refine ⟨ancillary_K_02, ?_⟩
  intro t ht
  rcases ancillary_K_enum t ht with rfl | rfl | rfl | rfl
  · refine ancillaryEvent_of_mem_iff (s := (∅ : Finset (Fin 4))) ?_ ancillary_K_empty
    intro a
    rw [mem_inter_gen]
    simp
  · refine ancillaryEvent_of_mem_iff (s := ({0, 2} : Finset (Fin 4))) ?_ ancillary_K_02
    intro a
    rw [mem_inter_gen]
    simp
  · refine ancillaryEvent_of_mem_iff (s := (∅ : Finset (Fin 4))) ?_ ancillary_K_empty
    intro a
    rw [mem_inter_gen]
    fin_cases a <;> simp
  · refine ancillaryEvent_of_mem_iff (s := ({0, 2} : Finset (Fin 4))) ?_ ancillary_K_02
    intro a
    rw [mem_inter_gen]
    simp

/-- The laminal cell of the *unreduced* model at the observation `0`. -/
theorem laminalCell_K_zero : ReducedStable.laminalCell K 0 = ({0, 2} : Finset (Fin 4)) := by
  refine Finset.Subset.antisymm ?_ ?_
  · intro z hz
    exact ReducedStable.laminalCell_subset_central K 0 {0, 2} central_K_02 (by decide) hz
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ReducedStable.mem_laminalCell_self K 0
    · rw [ReducedStable.mem_laminalCell_iff]
      intro s hs
      rcases central_K_enum s hs with rfl | rfl | rfl | rfl
      all_goals simp

/-! ## The minimal sufficient statistic and the induced model -/

/-- Likelihood-class statistic: the classes are `{0,1}`, `{2}`, `{3}`. -/
def T : Fin 4 → Fin 3 := ![0, 0, 1, 2]

def V0 : Fin 3 → ℤ := ![6, 1, 1]
def V1 : Fin 3 → ℤ := ![3, 2, 3]

noncomputable def massE (θ : Fin 2) (q : Fin 3) : ℝ :=
  if θ = 0 then (V0 q : ℝ) / 8 else (V1 q : ℝ) / 8

theorem V0_sum : (∑ q : Fin 3, V0 q) = 8 := by decide

theorem V1_sum : (∑ q : Fin 3, V1 q) = 8 := by decide

/-- The reduced model is literally the model induced by `T`. -/
noncomputable def ET : FiniteModel (Fin 2) (Fin 3) := inducedModel K T

theorem ET_pmf_eq (θ : Fin 2) (q : Fin 3) : ET.pmf θ q = massE θ q := by
  unfold ET inducedModel
  change inducedPMF K T θ q = massE θ q
  unfold inducedPMF
  rw [Finset.sum_filter, Fin.sum_univ_four]
  fin_cases θ <;> fin_cases q <;>
    simp [T, K, massK, W0, W1, V0, V1, massE] <;> norm_num

theorem eventMass_ET_zero (s : Finset (Fin 3)) :
    ReducedStable.eventMass ET 0 s = ((∑ q ∈ s, V0 q : ℤ) : ℝ) / 8 := by
  unfold ReducedStable.eventMass
  have hpt : ∀ q : Fin 3, ET.pmf 0 q = (V0 q : ℝ) / 8 := by
    intro q; rw [ET_pmf_eq]; simp [massE]
  simp only [hpt]
  rw [← Finset.sum_div]
  push_cast
  rfl

theorem eventMass_ET_one (s : Finset (Fin 3)) :
    ReducedStable.eventMass ET 1 s = ((∑ q ∈ s, V1 q : ℤ) : ℝ) / 8 := by
  unfold ReducedStable.eventMass
  have hpt : ∀ q : Fin 3, ET.pmf 1 q = (V1 q : ℝ) / 8 := by
    intro q; rw [ET_pmf_eq]; simp [massE]
  simp only [hpt]
  rw [← Finset.sum_div]
  push_cast
  rfl

theorem ancillary_ET_iff (s : Finset (Fin 3)) :
    ReducedStable.AncillaryEvent ET s ↔ (∑ q ∈ s, (V0 q - V1 q)) = 0 := by
  constructor
  · intro h
    have h01 := h 0 1
    rw [eventMass_ET_zero, eventMass_ET_one] at h01
    have hreal : ((∑ q ∈ s, V0 q : ℤ) : ℝ) = ((∑ q ∈ s, V1 q : ℤ) : ℝ) := by
      rw [div_eq_div_iff (by norm_num) (by norm_num)] at h01
      linarith
    have hint : (∑ q ∈ s, V0 q) = (∑ q ∈ s, V1 q) := by exact_mod_cast hreal
    rw [Finset.sum_sub_distrib, hint, sub_self]
  · intro h θ ψ
    have h01 : (∑ q ∈ s, V0 q) = (∑ q ∈ s, V1 q) := by
      rw [Finset.sum_sub_distrib] at h
      linarith
    fin_cases θ <;> fin_cases ψ <;> simp [eventMass_ET_zero, eventMass_ET_one, h01]

/-- The reduced model has *no* nontrivial ancillary event. -/
theorem ancillary_ET_cases : ∀ s : Finset (Fin 3), (∑ q ∈ s, (V0 q - V1 q)) = 0 →
    s = ∅ ∨ s = univ := by
  decide

theorem laminalCell_ET (q : Fin 3) : ReducedStable.laminalCell ET q = univ := by
  refine Finset.Subset.antisymm (Finset.subset_univ _) ?_
  intro y _
  rw [ReducedStable.mem_laminalCell_iff]
  intro s hs
  have hcases : s = ∅ ∨ s = univ := ancillary_ET_cases s ((ancillary_ET_iff s).mp hs.1)
  rcases hcases with rfl | rfl <;> simp

/-! ## The counterexample -/

theorem image_T_laminal : Finset.image T (ReducedStable.laminalCell K 0)
    = ({0, 1} : Finset (Fin 3)) := by
  rw [laminalCell_K_zero]
  ext q
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl <;> simp [T]
  · intro hq
    rcases hq with rfl | rfl
    · exact ⟨0, by simp, by simp [T]⟩
    · exact ⟨2, by simp, by simp [T]⟩

/-- **The laminal cell does not commute with minimal-sufficient reduction**:
the image of the laminal cell of the original model is a proper subset of the
laminal cell of the induced model. -/
theorem laminal_naturality_fails :
    Finset.image T (ReducedStable.laminalCell K 0) ≠
      ReducedStable.laminalCell ET (T 0) := by
  rw [image_T_laminal, laminalCell_ET]
  intro h
  have : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by rw [h]; simp
  simp at this


/-! ## `T` is genuinely minimal sufficient -/

theorem prop_step (a b : Fin 4) (k : ℝ) (hk : 0 < k)
    (h : ∀ θ : Fin 2, K.pmf θ a = k * K.pmf θ b) :
    Proportional (fun θ => K.pmf θ a) (fun θ => K.pmf θ b) := ⟨k, hk, h⟩

theorem likelihoodFiber_K :
    LikelihoodFiberCriterion (fun x (θ : Fin 2) => K.pmf θ x) T := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [T]
  case «0».«0» =>
    exact prop_step 0 0 1 (by norm_num) (by intro θ; fin_cases θ <;> simp [K, massK, W0, W1])
  case «1».«1» =>
    exact prop_step 1 1 1 (by norm_num) (by intro θ; fin_cases θ <;> simp [K, massK, W0, W1])
  case «2».«2» =>
    exact prop_step 2 2 1 (by norm_num) (by intro θ; fin_cases θ <;> simp [K, massK, W0, W1])
  case «3».«3» =>
    exact prop_step 3 3 1 (by norm_num) (by intro θ; fin_cases θ <;> simp [K, massK, W0, W1])
  case «0».«1» =>
    exact prop_step 0 1 (1/2) (by norm_num)
      (by intro θ; fin_cases θ <;> simp [K, massK, W0, W1] <;> norm_num)
  case «1».«0» =>
    exact prop_step 1 0 2 (by norm_num)
      (by intro θ; fin_cases θ <;> simp [K, massK, W0, W1] <;> norm_num)
  all_goals
    (rintro ⟨k, hk, hh⟩
     have h0 := hh 0
     have h1 := hh 1
     simp [K, massK, W0, W1] at h0 h1
     linarith)

theorem effectiveSupport_K (x : Fin 4) : x ∈ effectiveSupport K := by
  rw [mem_effectiveSupport_iff]
  refine ⟨0, ?_⟩
  have h : (0:ℤ) < W0 x := by fin_cases x <;> decide
  have h' : (0:ℝ) < (W0 x : ℝ) := by exact_mod_cast h
  simp [K, massK]
  linarith

/-- `T` is a genuinely minimal sufficient statistic for `K`. -/
theorem T_minimal : FiniteMinimalSufficient K T :=
  (finite_minimal_sufficiency_iff_likelihoodFiberCriterion K T effectiveSupport_K).mpr
    likelihoodFiber_K

/-! ## Axiom audit -/

#print axioms laminal_naturality_fails
#print axioms laminalCell_K_zero
#print axioms laminalCell_ET
#print axioms T_minimal

end LaminalNonNatural

/-!
# Laminal cells under a statistic: which inclusion can hold?

For a finite model `E` on `X` and a statistic `T : X → Y`, the reduced model
`inducedModel E T` has its own laminal ancillary `ReducedStable.laminalCell`
(Evans--Frangakis 2023, Prop. 2 (ii), formalised in `S05`/`S11`).

This file isolates how much of the original laminal structure can survive the
reduction: two independent sufficient conditions for the two inclusions, the
positive case of models with trivial ancillary structure, and (in the companion
file) two witnesses showing that neither inclusion is a theorem.  Three groups
of facts.

* `eventMass_preimage`, `ancillaryEvent_preimage`: the induced mass of a set
  `s ⊆ Y` is the mass of its preimage `T ⁻¹(s)`, and preimages of ancillary
  events are ancillary.  No hypothesis.

* `image_laminalCell_subset_of_factors_laminal`: if `T` is **constant on laminal
  cells** (the laminal statistic factors through `T`), then the *reduced* laminal
  cell is contained in the image of the original one.

* `image_laminalCell_subset_of_ancillary_union_laminal`: if every **ancillary**
  event of `E` is a union of laminal cells, then the image of a laminal cell is
  contained in the reduced laminal cell.

`image_laminalCell_eq_of_both` combines them: naturality holds under the two
hypotheses.  The hypotheses are not redundant (the companion file
`LaminalCreates.lean` satisfies the first and violates the second), and **neither
inclusion is a theorem**: `LaminalCreates.lean` formalises a strict violation of
the second one, while `smxgwtz5z/m4/lean/LaminalNonNatural.lean` formalises a
strict violation of the first one (the image is *not* the reduced cell there).

`image_laminalCell_eq_of_trivial_ancillary` gives the positive counterpart: when
the original model has no nontrivial ancillary event, naturality holds for
*every* statistic.

Corollary for minimal sufficiency: for a minimal sufficient statistic with all
outcomes effective, the first hypothesis says precisely that every laminal cell
of `E` is a union of likelihood classes.

Finally, `exists_relabel_laminalConditionalPMF` records the normal form used by
`SC_red`: two minimal sufficient statistics of the same effective model give the
same laminal conditional experiment up to a canonical relabelling, so the
existential data of `SC_red` do not depend on the chosen statistic.

As in the packed corpus, `Theta`, `X` and the codomains of statistics are taken in
a common sample universe; the repository lemma
`finite_minimal_sufficiency_iff_likelihoodFiberCriterion` requires it.
-/

set_option linter.unusedSectionVars false

open Finset Classical
open scoped BigOperators

namespace VennDiagrams
namespace LaminalInduced

universe u v

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]
variable {X : Type v} [Fintype X] [Nonempty X]
variable {Y : Type v} [Fintype Y] [Nonempty Y]

/-! ## §1 Masses of preimages -/

/-- Unfolding lemma: the mass function of the induced model is `inducedPMF`. -/
theorem eventMass_inducedModel (E : FiniteModel Theta X) (T : X → Y) (s : Finset Y)
    (theta : Theta) :
    ReducedStable.eventMass (inducedModel E T) theta s = ∑ y ∈ s, inducedPMF E T theta y :=
  rfl

/-- The induced mass of a set of values is the mass of its preimage. -/
theorem eventMass_preimage (E : FiniteModel Theta X) (T : X → Y) (s : Finset Y)
    (theta : Theta) :
    ReducedStable.eventMass E theta (univ.filter fun x => T x ∈ s) =
      ∑ y ∈ s, inducedPMF E T theta y := by
  classical
  have hfib : ∀ y ∈ s,
      (univ.filter (fun x => T x ∈ s)).filter (fun x => T x = y)
        = univ.filter (fun x => T x = y) := by
    intro y hy
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      exact ⟨by rw [h]; exact hy, h⟩
  have hmain := Finset.sum_fiberwise_of_maps_to
    (s := univ.filter (fun x => T x ∈ s)) (t := s) (g := T)
    (f := fun x => E.pmf theta x) (fun x hx => (Finset.mem_filter.mp hx).2)
  rw [ReducedStable.eventMass, ← hmain]
  refine Finset.sum_congr rfl ?_
  intro y hy
  rw [hfib y hy]
  unfold inducedPMF
  rfl

/-- Preimages of ancillary events of the induced model are ancillary. -/
theorem ancillaryEvent_preimage (E : FiniteModel Theta X) {T : X → Y} {t : Finset Y}
    (ht : ReducedStable.AncillaryEvent (inducedModel E T) t) :
    ReducedStable.AncillaryEvent E (univ.filter fun x => T x ∈ t) := by
  intro theta psi
  rw [eventMass_preimage E T t theta, eventMass_preimage E T t psi]
  exact ht theta psi

/-- The ancillary half of the previous statement for central events.  (Central
events do **not** pull back to central events in general; only to ancillary ones.) -/
theorem ancillaryEvent_preimage_central (E : FiniteModel Theta X) {T : X → Y}
    {t : Finset Y} (ht : ReducedStable.CentralEvent (inducedModel E T) t) :
    ReducedStable.AncillaryEvent E (univ.filter fun x => T x ∈ t) :=
  ancillaryEvent_preimage E ht.1

/-! ## §2 Saturation of laminal cells -/

/-- If the laminal statistic factors through `T` with factorization `L`, then each
laminal cell is `T`-saturated: a point with the same `T`-value as a member of the
cell belongs to the cell. -/
theorem laminalCell_saturated_of_factors (E : FiniteModel Theta X) {T : X → Y}
    (L : Y → Finset X) (hL : ∀ x, ReducedStable.laminalCell E x = L (T x))
    (x y : X) (hy : T y ∈ Finset.image T (ReducedStable.laminalCell E x)) :
    y ∈ ReducedStable.laminalCell E x := by
  classical
  obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hy
  have hzcell : ReducedStable.laminalCell E z = ReducedStable.laminalCell E x :=
    ReducedStable.laminalCell_eq_of_mem E (ReducedStable.mem_laminalCell_symm E hz)
  have hyz : y ∈ ReducedStable.laminalCell E z := by
    have h1 : ReducedStable.laminalCell E y = L (T y) := hL y
    have h2 : ReducedStable.laminalCell E z = L (T z) := hL z
    have h3 : L (T y) = L (T z) := by rw [hzy]
    have h4 : ReducedStable.laminalCell E y = ReducedStable.laminalCell E z :=
      h1.trans (h3.trans h2.symm)
    rw [← h4]
    exact ReducedStable.mem_laminalCell_self E y
  rwa [hzcell] at hyz

/-! ## §3 The two inclusions -/

/-- **First inclusion.**  If `T` is constant on laminal cells, the reduced laminal
cell is contained in the image of the original laminal cell. -/
theorem image_laminalCell_subset_of_factors_laminal (E : FiniteModel Theta X)
    {T : X → Y} (hT : ∃ L : Y → Finset X, ∀ x, ReducedStable.laminalCell E x = L (T x))
    (x : X) :
    ReducedStable.laminalCell (inducedModel E T) (T x) ⊆
      Finset.image T (ReducedStable.laminalCell E x) := by
  classical
  obtain ⟨L, hL⟩ := hT
  set S : Finset X := ReducedStable.laminalCell E x with hS
  have hsat : ∀ y : X, T y ∈ Finset.image T S → y ∈ S := by
    intro y hy
    exact laminalCell_saturated_of_factors E L hL x y hy
  have hpre : univ.filter (fun y => T y ∈ Finset.image T S) = S := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hsat y, fun hy => Finset.mem_image_of_mem T hy⟩
  have hcentral : ReducedStable.CentralEvent (inducedModel E T) (Finset.image T S) := by
    constructor
    · intro theta psi
      rw [eventMass_inducedModel, eventMass_inducedModel,
        ← eventMass_preimage E T (Finset.image T S) theta,
        ← eventMass_preimage E T (Finset.image T S) psi, hpre]
      exact ReducedStable.laminalCell_ancillary E x theta psi
    · intro t ht
      have hpre2 : univ.filter (fun y => T y ∈ Finset.image T S ∩ t)
          = S ∩ univ.filter (fun y => T y ∈ t) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨hsat y h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨Finset.mem_image_of_mem T h1, h2⟩
      intro theta psi
      rw [eventMass_inducedModel, eventMass_inducedModel,
        ← eventMass_preimage E T (Finset.image T S ∩ t) theta,
        ← eventMass_preimage E T (Finset.image T S ∩ t) psi, hpre2]
      exact (ReducedStable.laminalCell_central E x).2 _
        (ancillaryEvent_preimage E ht) theta psi
  intro q hq
  have hxS : x ∈ S := ReducedStable.mem_laminalCell_self E x
  have hTmem : T x ∈ Finset.image T S := Finset.mem_image_of_mem T hxS
  have hiff := (ReducedStable.mem_laminalCell_iff (inducedModel E T) (T x) q).mp hq
    (Finset.image T S) hcentral
  exact hiff.mp hTmem

/-- **Second inclusion.**  If every ancillary event of `E` is a union of laminal
cells, then the image of a laminal cell is contained in the reduced laminal cell. -/
theorem image_laminalCell_subset_of_ancillary_union_laminal (E : FiniteModel Theta X)
    (T : X → Y)
    (hA : ∀ s : Finset X, ReducedStable.AncillaryEvent E s → ∀ x ∈ s,
      ReducedStable.laminalCell E x ⊆ s)
    (x : X) :
    Finset.image T (ReducedStable.laminalCell E x) ⊆
      ReducedStable.laminalCell (inducedModel E T) (T x) := by
  classical
  intro q hq
  obtain ⟨y, hy, hyq⟩ := Finset.mem_image.mp hq
  rw [ReducedStable.mem_laminalCell_iff]
  intro t ht
  have hpre : ReducedStable.AncillaryEvent E (univ.filter fun z => T z ∈ t) :=
    ancillaryEvent_preimage E ht.1
  have hprec : ReducedStable.AncillaryEvent E (univ.filter fun z => T z ∈ tᶜ) := by
    have hc : ReducedStable.AncillaryEvent (inducedModel E T) tᶜ :=
      ReducedStable.ancillaryEvent_compl (inducedModel E T) t ht.1
    exact ancillaryEvent_preimage E hc
  constructor
  · intro hxt
    have hxmem : x ∈ univ.filter (fun z => T z ∈ t) := by simpa using hxt
    have hy' : y ∈ univ.filter (fun z => T z ∈ t) := hA _ hpre x hxmem hy
    have hTy : T y ∈ t := (Finset.mem_filter.mp hy').2
    rwa [hyq] at hTy
  · intro hqt
    by_contra hxt
    have hxmem : x ∈ univ.filter (fun z => T z ∈ tᶜ) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      exact hxt
    have hy' : y ∈ univ.filter (fun z => T z ∈ tᶜ) := hA _ hprec x hxmem hy
    have hTy : T y ∈ tᶜ := (Finset.mem_filter.mp hy').2
    rw [hyq] at hTy
    exact (Finset.mem_compl.mp hTy) hqt

/-- Naturality of the laminal cell holds when both hypotheses hold. -/
theorem image_laminalCell_eq_of_both (E : FiniteModel Theta X) {T : X → Y}
    (hT : ∃ L : Y → Finset X, ∀ x, ReducedStable.laminalCell E x = L (T x))
    (hA : ∀ s : Finset X, ReducedStable.AncillaryEvent E s → ∀ x ∈ s,
      ReducedStable.laminalCell E x ⊆ s)
    (x : X) :
    Finset.image T (ReducedStable.laminalCell E x) =
      ReducedStable.laminalCell (inducedModel E T) (T x) :=
  Finset.Subset.antisymm
    (image_laminalCell_subset_of_ancillary_union_laminal E T hA x)
    (image_laminalCell_subset_of_factors_laminal E hT x)

/-! ## §3b Models with trivial ancillary structure -/

/-- If the original model has no nontrivial ancillary event, every laminal cell is
the whole sample space. -/
theorem laminalCell_eq_univ_of_trivial_ancillary (E : FiniteModel Theta X)
    (htriv : ∀ s : Finset X, ReducedStable.AncillaryEvent E s → s = ∅ ∨ s = univ)
    (x : X) :
    ReducedStable.laminalCell E x = univ := by
  refine Finset.Subset.antisymm (Finset.subset_univ _) ?_
  intro y _
  rw [ReducedStable.mem_laminalCell_iff]
  intro s hs
  rcases htriv s hs.1 with rfl | rfl <;> simp

/-- **Positive case.**  If the original model has no nontrivial ancillary event, the
laminal cell is natural under reduction by *every* statistic: the failure of
naturality is a phenomenon of nontrivial ancillary structure only. -/
theorem image_laminalCell_eq_of_trivial_ancillary (E : FiniteModel Theta X) {T : X → Y}
    (htriv : ∀ s : Finset X, ReducedStable.AncillaryEvent E s → s = ∅ ∨ s = univ)
    (x : X) :
    Finset.image T (ReducedStable.laminalCell E x) =
      ReducedStable.laminalCell (inducedModel E T) (T x) := by
  refine image_laminalCell_eq_of_both E
    ⟨fun _ => univ, fun y => laminalCell_eq_univ_of_trivial_ancillary E htriv y⟩ ?_ x
  intro s hs z hz
  rcases htriv s hs with rfl | rfl
  · simp at hz
  · exact Finset.subset_univ _

/-! ## §4 The minimal-sufficient case -/

/-- For a minimal sufficient statistic (all outcomes effective), the hypothesis
"`T` is constant on laminal cells" is exactly "every laminal cell is a union of
likelihood classes". -/
theorem laminalFactorsThrough_of_likelihoodClasses (E : FiniteModel Theta X)
    {T : X → Y} (hall : ∀ x, x ∈ effectiveSupport E)
    (hmin : FiniteMinimalSufficient E T)
    (hlike : ∀ x y : X, Proportional (fun theta => E.pmf theta x)
      (fun theta => E.pmf theta y) → ReducedStable.laminalCell E x = ReducedStable.laminalCell E y) :
    ∃ L : Y → Finset X, ∀ x, ReducedStable.laminalCell E x = L (T x) := by
  classical
  have hfib := finiteMinimalSufficient_implies_likelihoodFiberCriterion E T hall hmin
  refine ⟨fun a => if h : ∃ x, T x = a then ReducedStable.laminalCell E h.choose else univ, ?_⟩
  intro x
  have hex : ∃ z, T z = T x := ⟨x, rfl⟩
  simp only [dif_pos hex]
  exact (hlike _ _ ((hfib _ _).mp hex.choose_spec)).symm

/-- Corollary: for a minimal sufficient statistic, the reduced laminal cell is
contained in the image of the original one as soon as every laminal cell is a
union of likelihood classes. -/
theorem image_laminalCell_subset_of_likelihoodClasses (E : FiniteModel Theta X)
    {T : X → Y} (hall : ∀ x, x ∈ effectiveSupport E)
    (hmin : FiniteMinimalSufficient E T)
    (hlike : ∀ x y : X, Proportional (fun theta => E.pmf theta x)
      (fun theta => E.pmf theta y) → ReducedStable.laminalCell E x = ReducedStable.laminalCell E y)
    (x : X) :
    ReducedStable.laminalCell (inducedModel E T) (T x) ⊆
      Finset.image T (ReducedStable.laminalCell E x) :=
  image_laminalCell_subset_of_factors_laminal E
    (laminalFactorsThrough_of_likelihoodClasses E hall hmin hlike) x

/-! ## §5 Normal form of the data of `SC_red`

`SC_red` existentially quantifies a minimal sufficient statistic on each side.
Two minimal sufficient statistics of the same effective model have the same
fibres, hence are identified by a canonical bijection that transports induced
masses (`S07`) and therefore laminal conditional PMFs (`S05`).  So the data of
`SC_red` are independent of the chosen minimal sufficient statistics. -/

/-- Two minimal sufficient statistics of the same effective finite model give the
same laminal conditional experiment at the observed value, up to a canonical
relabelling of their codomains. -/
theorem exists_relabel_laminalConditionalPMF (E : FiniteModel Theta X)
    {Y' : Type v} [Fintype Y'] [Nonempty Y']
    (hall : ∀ x, x ∈ effectiveSupport E)
    {T : X → Y} {T' : X → Y'}
    (hT : FiniteMinimalSufficient E T) (hT' : FiniteMinimalSufficient E T')
    (hTsurj : Function.Surjective T) (hT'surj : Function.Surjective T')
    (x : X) :
    ∃ e : Y' ≃ Y,
      (∀ z, e (T' z) = T z) ∧
        ∀ (z : X) (theta : Theta),
          ReducedStable.laminalConditionalPMF (inducedModel E T) (T x) theta (e (T' z)) =
            ReducedStable.laminalConditionalPMF (inducedModel E T') (T' x) theta (T' z) := by
  classical
  have hfib : ∀ z w : X, T z = T w ↔ T' z = T' w := by
    intro z w
    exact (finiteMinimalSufficient_implies_likelihoodFiberCriterion E T hall hT z w).trans
      ((finiteMinimalSufficient_implies_likelihoodFiberCriterion E T' hall hT' z w).symm)
  refine ⟨relabelSameFibers T T' hTsurj hT'surj hfib, ?_, ?_⟩
  · intro z
    exact relabelSameFibers_apply T T' hTsurj hT'surj hfib z
  · intro z theta
    have h := ReducedStable.laminalConditionalPMF_equiv (inducedModel E T) (inducedModel E T')
      (relabelSameFibers T T' hTsurj hT'surj hfib)
      (fun theta b => inducedPMF_relabelSameFibers E T T' hTsurj hT'surj hfib theta b)
      (T' x) (T' z) theta
    rw [relabelSameFibers_apply T T' hTsurj hT'surj hfib z]
    rw [relabelSameFibers_apply T T' hTsurj hT'surj hfib x,
      relabelSameFibers_apply T T' hTsurj hT'surj hfib z] at h
    exact h

#print axioms eventMass_preimage
#print axioms ancillaryEvent_preimage
#print axioms laminalCell_saturated_of_factors
#print axioms image_laminalCell_subset_of_factors_laminal
#print axioms image_laminalCell_subset_of_ancillary_union_laminal
#print axioms image_laminalCell_eq_of_both
#print axioms image_laminalCell_eq_of_trivial_ancillary
#print axioms image_laminalCell_subset_of_likelihoodClasses
#print axioms exists_relabel_laminalConditionalPMF

end LaminalInduced
end VennDiagrams

/-!
# Minimal-sufficient reduction can *create* laminal structure

`m4/LaminalNonNatural.lean` shows that the laminal cell of a model is **not**
carried to the laminal cell of the minimal-sufficient reduction: there
`T '' laminalCell_K(0) = {0,1} ⊊ univ = laminalCell_{E_T}(T 0)`, i.e. the reduced
laminal cell is strictly *larger*.

This file formalises the opposite phenomenon, on a five-point model: the reduced
laminal cell is strictly *smaller* than the image of the original one.  The
statistic used here is the projection onto likelihood classes, so it is a
genuinely minimal sufficient statistic (`T_minimal`).

| θ | x=0 | x=1 | x=2 | x=3 | x=4 |
|---|---|---|---|---|---|
| 0 | 1/10 | 1/10 | 2/10 | 2/10 | 4/10 |
| 1 | 2/10 | 3/10 | 1/10 | 1/10 | 3/10 |

* `E` has no nontrivial central event, so `laminalCell_E x = univ` for every `x`.
* Likelihood ratios `p₁/p₀` are `2, 3, 1/2, 1/2, 3/4`, so the likelihood classes
  are `{0}`, `{1}`, `{2,3}`, `{4}` and `T = ![0,1,2,2,3]` is minimal sufficient.
* The reduced model has masses `(1,1,4,4)/10` and `(2,3,2,3)/10`; its central
  events are `∅`, `{0,3}`, `{1,2}`, `univ`, so `laminalCell_F 0 = {0,3}`.
* Hence `T '' laminalCell_E 0 = univ ⊋ {0,3} = laminalCell_F (T 0)`.

Together with `m4`, this shows that **no monotonicity holds in either
direction**: reduction can destroy and can create laminal/ancillary structure.
(`REPORTE.md` of `m4`, §3, announces this second witness only as an unformalised
exact computation; the present file certifies a witness in Lean.)

All the set computations are performed on integer numerators divided by `10`;
`decide` evaluates them.  Centrality is reduced to a single integer condition via
a computable intersection `cap` (`central_E_iff_int`, `central_F_iff_int`), since
the `Finset.inter` of the repository definition carries a classical decidable
equality instance that `decide` cannot reduce.
-/

set_option linter.unusedSectionVars false

open Finset Classical
open scoped BigOperators
open VennDiagrams

namespace LaminalCreates

/-! ## The model `E` on `Fin 5` -/

/-- Numerator of the mass function at `θ = 0`. -/
def W0 : Fin 5 → ℤ := ![1, 1, 2, 2, 4]

/-- Numerator of the mass function at `θ = 1`. -/
def W1 : Fin 5 → ℤ := ![2, 3, 1, 1, 3]

/-- Computable intersection of finsets (the repository's `∩` is classical). -/
def cap5 (s t : Finset (Fin 5)) : Finset (Fin 5) := s.filter (fun x => x ∈ t)

/-- Instance-generic membership in a finset intersection. -/
theorem mem_inter_gen {α : Type} (inst : DecidableEq α) {a : α} {s t : Finset α} :
    a ∈ (@Inter.inter (Finset α) (@instInter α inst) s t) ↔ a ∈ s ∧ a ∈ t :=
  @Finset.mem_inter α inst a s t

/-- Ancillarity transfers along an equality of member sets. -/
theorem ancillaryEvent_of_mem_iff {E : FiniteModel (Fin 2) (Fin 5)}
    {s s' : Finset (Fin 5)} (h : ∀ a, a ∈ s ↔ a ∈ s')
    (hs : ReducedStable.AncillaryEvent E s) : ReducedStable.AncillaryEvent E s' := by
  have heq : s = s' := Finset.ext h
  rw [← heq]
  exact hs

theorem W0_nonneg (x : Fin 5) : (0 : ℤ) ≤ W0 x := by fin_cases x <;> decide

theorem W1_nonneg (x : Fin 5) : (0 : ℤ) ≤ W1 x := by fin_cases x <;> decide

theorem W0_pos (x : Fin 5) : (0 : ℤ) < W0 x := by fin_cases x <;> decide

theorem W1_pos (x : Fin 5) : (0 : ℤ) < W1 x := by fin_cases x <;> decide

theorem W0_sum : (∑ x : Fin 5, W0 x) = 10 := by decide

theorem W1_sum : (∑ x : Fin 5, W1 x) = 10 := by decide

/-- The mass function of the witness model. -/
noncomputable def massE (θ : Fin 2) (x : Fin 5) : ℝ :=
  if θ = 0 then (W0 x : ℝ) / 10 else (W1 x : ℝ) / 10

theorem massE_nonneg (θ : Fin 2) (x : Fin 5) : 0 ≤ massE θ x := by
  unfold massE
  split_ifs
  · exact div_nonneg (by exact_mod_cast W0_nonneg x) (by norm_num)
  · exact div_nonneg (by exact_mod_cast W1_nonneg x) (by norm_num)

theorem massE_pos (θ : Fin 2) (x : Fin 5) : 0 < massE θ x := by
  unfold massE
  split_ifs
  · exact div_pos (by exact_mod_cast W0_pos x) (by norm_num)
  · exact div_pos (by exact_mod_cast W1_pos x) (by norm_num)

theorem sum_div_ten (W : Fin 5 → ℤ) (hW : (∑ x : Fin 5, W x) = 10) :
    (∑ x : Fin 5, (W x : ℝ) / 10) = 1 := by
  rw [← Finset.sum_div]
  have h : (∑ x : Fin 5, (W x : ℝ)) = ((∑ x : Fin 5, W x : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [h, hW]
  norm_num

theorem massE_sum (θ : Fin 2) : (∑ x : Fin 5, massE θ x) = 1 := by
  by_cases h : θ = 0
  · have hsum : (∑ x : Fin 5, massE θ x) = ∑ x : Fin 5, (W0 x : ℝ) / 10 := by
      apply Finset.sum_congr rfl
      intro x _
      simp [massE, h]
    rw [hsum]
    exact sum_div_ten W0 W0_sum
  · have hsum : (∑ x : Fin 5, massE θ x) = ∑ x : Fin 5, (W1 x : ℝ) / 10 := by
      apply Finset.sum_congr rfl
      intro x _
      simp [massE, h]
    rw [hsum]
    exact sum_div_ten W1 W1_sum

/-- The witness model on five points. -/
noncomputable def E : FiniteModel (Fin 2) (Fin 5) where
  pmf := massE
  pmf_nonneg := massE_nonneg
  pmf_sum_one := massE_sum

/-! ## Ancillarity and centrality in `E` -/

theorem eventMass_E_zero (s : Finset (Fin 5)) :
    ReducedStable.eventMass E 0 s = ((∑ x ∈ s, W0 x : ℤ) : ℝ) / 10 := by
  unfold ReducedStable.eventMass
  change (∑ x ∈ s, massE 0 x) = _
  have hpt : ∀ x : Fin 5, massE 0 x = (W0 x : ℝ) / 10 := by
    intro x
    simp [massE]
  simp only [hpt]
  rw [← Finset.sum_div]
  push_cast
  rfl

theorem eventMass_E_one (s : Finset (Fin 5)) :
    ReducedStable.eventMass E 1 s = ((∑ x ∈ s, W1 x : ℤ) : ℝ) / 10 := by
  unfold ReducedStable.eventMass
  change (∑ x ∈ s, massE 1 x) = _
  have hpt : ∀ x : Fin 5, massE 1 x = (W1 x : ℝ) / 10 := by
    intro x
    simp [massE]
  simp only [hpt]
  rw [← Finset.sum_div]
  push_cast
  rfl

/-- Ancillarity in `E` is the integer linear equation `∑_{x∈s} (W0 - W1) = 0`. -/
theorem ancillary_E_iff (s : Finset (Fin 5)) :
    ReducedStable.AncillaryEvent E s ↔ (∑ x ∈ s, (W0 x - W1 x)) = 0 := by
  constructor
  · intro h
    have h01 := h 0 1
    rw [eventMass_E_zero, eventMass_E_one] at h01
    have hreal : ((∑ x ∈ s, W0 x : ℤ) : ℝ) = ((∑ x ∈ s, W1 x : ℤ) : ℝ) := by
      rw [div_eq_div_iff (by norm_num) (by norm_num)] at h01
      linarith
    have hint : (∑ x ∈ s, W0 x) = (∑ x ∈ s, W1 x) := by exact_mod_cast hreal
    rw [Finset.sum_sub_distrib, hint, sub_self]
  · intro h θ ψ
    have h01 : (∑ x ∈ s, W0 x) = (∑ x ∈ s, W1 x) := by
      rw [Finset.sum_sub_distrib] at h
      linarith
    fin_cases θ <;> fin_cases ψ <;> simp [eventMass_E_zero, eventMass_E_one, h01]

theorem cap5_eq_inter (s t : Finset (Fin 5)) : cap5 s t = s ∩ t := by
  ext x
  simp [cap5, Finset.mem_inter]

/-- Centrality of `E` in purely integer, computable form. -/
theorem central_E_iff_int (s : Finset (Fin 5)) :
    ReducedStable.CentralEvent E s ↔
      (∑ x ∈ s, (W0 x - W1 x)) = 0 ∧
        ∀ t : Finset (Fin 5), (∑ x ∈ t, (W0 x - W1 x)) = 0 →
          (∑ x ∈ cap5 s t, (W0 x - W1 x)) = 0 := by
  constructor
  · intro hs
    refine ⟨(ancillary_E_iff s).mp hs.1, ?_⟩
    intro t ht
    have hcap : ReducedStable.AncillaryEvent E (cap5 s t) :=
      ancillaryEvent_of_mem_iff (fun a => by simp [cap5, Finset.mem_inter])
        (hs.2 t ((ancillary_E_iff t).mpr ht))
    exact (ancillary_E_iff (cap5 s t)).mp hcap
  · rintro ⟨h1, h2⟩
    refine ⟨(ancillary_E_iff s).mpr h1, ?_⟩
    intro t ht
    have hcap : ReducedStable.AncillaryEvent E (cap5 s t) :=
      (ancillary_E_iff (cap5 s t)).mpr (h2 t ((ancillary_E_iff t).mp ht))
    exact ancillaryEvent_of_mem_iff (fun a => by simp [cap5, Finset.mem_inter]) hcap

/-- Enumeration of the central events of `E`: there are none but `∅` and `univ`. -/
theorem central_E_cases : ∀ s : Finset (Fin 5),
    (∑ x ∈ s, (W0 x - W1 x)) = 0 →
      (∀ t : Finset (Fin 5), (∑ x ∈ t, (W0 x - W1 x)) = 0 →
        (∑ x ∈ cap5 s t, (W0 x - W1 x)) = 0) →
      s = ∅ ∨ s = univ := by
  decide

/-- The witness model has **no** nontrivial central event. -/
theorem central_E_only (s : Finset (Fin 5)) (h : ReducedStable.CentralEvent E s) :
    s = ∅ ∨ s = univ := by
  obtain ⟨h1, h2⟩ := (central_E_iff_int s).mp h
  exact central_E_cases s h1 h2

/-- Every laminal cell of `E` is the whole sample space. -/
theorem laminalCell_E (x : Fin 5) : ReducedStable.laminalCell E x = univ := by
  refine Finset.Subset.antisymm (Finset.subset_univ _) ?_
  intro y _
  rw [ReducedStable.mem_laminalCell_iff]
  intro s hs
  rcases central_E_only s hs with rfl | rfl <;> simp

/-! ## The minimal sufficient statistic -/

/-- Projection onto likelihood classes: `{0}`, `{1}`, `{2,3}`, `{4}`. -/
def T : Fin 5 → Fin 4 := ![0, 1, 2, 2, 3]

/-- The reduced model is the model induced by `T`. -/
noncomputable def F : FiniteModel (Fin 2) (Fin 4) := inducedModel E T

/-- Computable intersection of finsets over `Fin 4`. -/
def cap4 (s t : Finset (Fin 4)) : Finset (Fin 4) := s.filter (fun x => x ∈ t)

/-- Ancillarity transfers along an equality of member sets (reduced model). -/
theorem ancillaryEvent_of_mem_iff4 {s s' : Finset (Fin 4)} (h : ∀ a, a ∈ s ↔ a ∈ s')
    (hs : ReducedStable.AncillaryEvent F s) : ReducedStable.AncillaryEvent F s' := by
  have heq : s = s' := Finset.ext h
  rw [← heq]
  exact hs

/-- Numerator of the reduced mass at `θ = 0`. -/
def V0 : Fin 4 → ℤ := ![1, 1, 4, 4]

/-- Numerator of the reduced mass at `θ = 1`. -/
def V1 : Fin 4 → ℤ := ![2, 3, 2, 3]

noncomputable def massF (θ : Fin 2) (q : Fin 4) : ℝ :=
  if θ = 0 then (V0 q : ℝ) / 10 else (V1 q : ℝ) / 10

/-- Computation: the reduced model has masses `(1,1,4,4)/10` and `(2,3,2,3)/10`. -/
theorem F_pmf_eq (θ : Fin 2) (q : Fin 4) : F.pmf θ q = massF θ q := by
  unfold F inducedModel
  change inducedPMF E T θ q = massF θ q
  unfold inducedPMF
  rw [Finset.sum_filter, Fin.sum_univ_five]
  fin_cases θ <;> fin_cases q <;>
    simp [T, E, massE, W0, W1, V0, V1, massF] <;> norm_num

theorem eventMass_F_zero (s : Finset (Fin 4)) :
    ReducedStable.eventMass F 0 s = ((∑ q ∈ s, V0 q : ℤ) : ℝ) / 10 := by
  unfold ReducedStable.eventMass
  have hpt : ∀ q : Fin 4, F.pmf 0 q = (V0 q : ℝ) / 10 := by
    intro q
    rw [F_pmf_eq]
    simp [massF]
  simp only [hpt]
  rw [← Finset.sum_div]
  push_cast
  rfl

theorem eventMass_F_one (s : Finset (Fin 4)) :
    ReducedStable.eventMass F 1 s = ((∑ q ∈ s, V1 q : ℤ) : ℝ) / 10 := by
  unfold ReducedStable.eventMass
  have hpt : ∀ q : Fin 4, F.pmf 1 q = (V1 q : ℝ) / 10 := by
    intro q
    rw [F_pmf_eq]
    simp [massF]
  simp only [hpt]
  rw [← Finset.sum_div]
  push_cast
  rfl

theorem ancillary_F_iff (s : Finset (Fin 4)) :
    ReducedStable.AncillaryEvent F s ↔ (∑ q ∈ s, (V0 q - V1 q)) = 0 := by
  constructor
  · intro h
    have h01 := h 0 1
    rw [eventMass_F_zero, eventMass_F_one] at h01
    have hreal : ((∑ q ∈ s, V0 q : ℤ) : ℝ) = ((∑ q ∈ s, V1 q : ℤ) : ℝ) := by
      rw [div_eq_div_iff (by norm_num) (by norm_num)] at h01
      linarith
    have hint : (∑ q ∈ s, V0 q) = (∑ q ∈ s, V1 q) := by exact_mod_cast hreal
    rw [Finset.sum_sub_distrib, hint, sub_self]
  · intro h θ ψ
    have h01 : (∑ q ∈ s, V0 q) = (∑ q ∈ s, V1 q) := by
      rw [Finset.sum_sub_distrib] at h
      linarith
    fin_cases θ <;> fin_cases ψ <;> simp [eventMass_F_zero, eventMass_F_one, h01]

/-- Centrality of the reduced model in integer, computable form. -/
theorem central_F_iff_int (s : Finset (Fin 4)) :
    ReducedStable.CentralEvent F s ↔
      (∑ q ∈ s, (V0 q - V1 q)) = 0 ∧
        ∀ t : Finset (Fin 4), (∑ q ∈ t, (V0 q - V1 q)) = 0 →
          (∑ q ∈ cap4 s t, (V0 q - V1 q)) = 0 := by
  constructor
  · intro hs
    refine ⟨(ancillary_F_iff s).mp hs.1, ?_⟩
    intro t ht
    have hcap : ReducedStable.AncillaryEvent F (cap4 s t) :=
      ancillaryEvent_of_mem_iff4 (fun a => by simp [cap4, Finset.mem_inter])
        (hs.2 t ((ancillary_F_iff t).mpr ht))
    exact (ancillary_F_iff (cap4 s t)).mp hcap
  · rintro ⟨h1, h2⟩
    refine ⟨(ancillary_F_iff s).mpr h1, ?_⟩
    intro t ht
    have hcap : ReducedStable.AncillaryEvent F (cap4 s t) :=
      (ancillary_F_iff (cap4 s t)).mpr (h2 t ((ancillary_F_iff t).mp ht))
    exact ancillaryEvent_of_mem_iff4 (fun a => by simp [cap4, Finset.mem_inter]) hcap

/-- The central events of the reduced model: `∅`, `{0,3}`, `{1,2}`, `univ`. -/
theorem central_F_cases : ∀ s : Finset (Fin 4),
    (∑ q ∈ s, (V0 q - V1 q)) = 0 →
      (∀ t : Finset (Fin 4), (∑ q ∈ t, (V0 q - V1 q)) = 0 →
        (∑ q ∈ cap4 s t, (V0 q - V1 q)) = 0) →
      s = ∅ ∨ s = ({0, 3} : Finset (Fin 4)) ∨ s = ({1, 2} : Finset (Fin 4)) ∨
        s = univ := by
  decide

theorem central_F_03 : ReducedStable.CentralEvent F ({0, 3} : Finset (Fin 4)) :=
  (central_F_iff_int {0, 3}).mpr ⟨by decide, by decide⟩

/-- The observed laminal cell of the reduced model at `0` is `{0,3}`. -/
theorem laminalCell_F_zero : ReducedStable.laminalCell F 0 = ({0, 3} : Finset (Fin 4)) := by
  classical
  refine Finset.Subset.antisymm ?_ ?_
  · intro z hz
    exact ReducedStable.laminalCell_subset_central F 0 {0, 3} central_F_03 (by decide) hz
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ReducedStable.mem_laminalCell_self F 0
    · rw [ReducedStable.mem_laminalCell_iff]
      intro s hs
      obtain ⟨h1, h2⟩ := (central_F_iff_int s).mp hs
      rcases central_F_cases s h1 h2 with rfl | rfl | rfl | rfl <;> decide

theorem T_zero : T 0 = (0 : Fin 4) := rfl

/-- The image of the original laminal cell is the whole reduced sample. -/
theorem image_T_laminalCell_E_zero :
    Finset.image T (ReducedStable.laminalCell E 0) = univ := by
  rw [laminalCell_E]
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro _
    trivial
  · intro _
    fin_cases q
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩

/-- **Creation.**  The image of the laminal cell of `E` is not contained in the
laminal cell of the reduced model: reduction has produced a new laminal
separation, even for a minimal sufficient statistic. -/
theorem not_subset_laminalCell_induced :
    ¬ (Finset.image T (ReducedStable.laminalCell E 0) ⊆ ReducedStable.laminalCell F (T 0)) := by
  intro h
  have h1 : Finset.image T (ReducedStable.laminalCell E 0) = univ := image_T_laminalCell_E_zero
  have h2 : ReducedStable.laminalCell F (T 0) = ({0, 3} : Finset (Fin 4)) := by
    rw [T_zero]
    exact laminalCell_F_zero
  have hmem : (1 : Fin 4) ∈ Finset.image T (ReducedStable.laminalCell E 0) := by
    rw [h1]
    simp
  have := h hmem
  rw [h2] at this
  simp at this

/-! ## `T` is genuinely minimal sufficient -/

theorem prop_step (a b : Fin 5) (k : ℝ) (hk : 0 < k)
    (h : ∀ θ : Fin 2, E.pmf θ a = k * E.pmf θ b) :
    Proportional (fun θ => E.pmf θ a) (fun θ => E.pmf θ b) := ⟨k, hk, h⟩

theorem likelihoodFiber_E : LikelihoodFiberCriterion (fun x (θ : Fin 2) => E.pmf θ x) T := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [T]
  case «0».«0» =>
    exact prop_step 0 0 1 (by norm_num) (by intro θ; fin_cases θ <;> simp [E, massE, W0, W1])
  case «1».«1» =>
    exact prop_step 1 1 1 (by norm_num) (by intro θ; fin_cases θ <;> simp [E, massE, W0, W1])
  case «2».«2» =>
    exact prop_step 2 2 1 (by norm_num) (by intro θ; fin_cases θ <;> simp [E, massE, W0, W1])
  case «3».«3» =>
    exact prop_step 3 3 1 (by norm_num) (by intro θ; fin_cases θ <;> simp [E, massE, W0, W1])
  case «4».«4» =>
    exact prop_step 4 4 1 (by norm_num) (by intro θ; fin_cases θ <;> simp [E, massE, W0, W1])
  case «2».«3» =>
    exact prop_step 2 3 1 (by norm_num)
      (by intro θ; fin_cases θ <;> simp [E, massE, W0, W1] <;> norm_num)
  case «3».«2» =>
    exact prop_step 3 2 1 (by norm_num)
      (by intro θ; fin_cases θ <;> simp [E, massE, W0, W1] <;> norm_num)
  all_goals
    (rintro ⟨k, hk, hh⟩
     have h0 := hh 0
     have h1 := hh 1
     simp [E, massE, W0, W1] at h0 h1
     linarith)

theorem effectiveSupport_E (x : Fin 5) : x ∈ effectiveSupport E := by
  rw [mem_effectiveSupport_iff]
  exact ⟨0, massE_pos 0 x⟩

/-- `T` is a genuinely minimal sufficient statistic for `E`. -/
theorem T_minimal : FiniteMinimalSufficient E T :=
  (finite_minimal_sufficiency_iff_likelihoodFiberCriterion E T effectiveSupport_E).mpr
    likelihoodFiber_E

/-! ## Relation with the two inclusions of `LaminalInduced`

In this model the laminal statistic is constant, so the first hypothesis of
`LaminalInduced` holds; the conclusion of
`image_laminalCell_subset_of_factors_laminal` is therefore a theorem here, and it
is exactly the inclusion that survives.  The second hypothesis fails, which is
why the other inclusion does not hold. -/

theorem factors_laminal_E : ∃ L : Fin 4 → Finset (Fin 5),
    ∀ x, ReducedStable.laminalCell E x = L (T x) :=
  ⟨fun _ => univ, fun x => laminalCell_E x⟩

/-- The general positive theorem applied to this witness: the reduced laminal cell
*is* contained in the image (stated with explicit witnesses to avoid the
`DecidableEq` instance of `Finset.image`). -/
theorem induced_subset_image_via_theorem (q : Fin 4)
    (hq : q ∈ ReducedStable.laminalCell F (T 0)) :
    ∃ x ∈ ReducedStable.laminalCell E 0, T x = q := by
  have h := LaminalInduced.image_laminalCell_subset_of_factors_laminal E factors_laminal_E 0 hq
  simpa only [Finset.mem_image] using h

/-- The second hypothesis of `LaminalInduced` fails here: `{0,2}` is ancillary but
is not a union of laminal cells (which are all of `Fin 5`). -/
theorem ancillary_union_hypothesis_fails :
    ¬ ∀ s : Finset (Fin 5), ReducedStable.AncillaryEvent E s → ∀ x ∈ s,
      ReducedStable.laminalCell E x ⊆ s := by
  intro h
  have h2 : ReducedStable.AncillaryEvent E ({0, 2} : Finset (Fin 5)) := by
    rw [ancillary_E_iff]
    decide
  have hsub := h {0, 2} h2 0 (by decide)
  rw [laminalCell_E] at hsub
  have hmem : (1 : Fin 5) ∈ ({0, 2} : Finset (Fin 5)) := hsub (by simp)
  simp at hmem

/-- Packaged form: there are a finite model and a **minimal sufficient** statistic
for which the image of a laminal cell is not contained in the laminal cell of the
reduced model. -/
theorem exists_minimalSufficient_image_not_subset :
    ∃ (E' : FiniteModel (Fin 2) (Fin 5)) (T' : Fin 5 → Fin 4),
      FiniteMinimalSufficient E' T' ∧
        ∃ x : Fin 5, ¬ (Finset.image T' (ReducedStable.laminalCell E' x) ⊆
          ReducedStable.laminalCell (inducedModel E' T') (T' x)) :=
  ⟨E, T, T_minimal, 0, not_subset_laminalCell_induced⟩

#print axioms laminalCell_E
#print axioms laminalCell_F_zero
#print axioms T_minimal
#print axioms not_subset_laminalCell_induced
#print axioms exists_minimalSufficient_image_not_subset
#print axioms factors_laminal_E
#print axioms induced_subset_image_via_theorem
#print axioms ancillary_union_hypothesis_fails

end LaminalCreates

/-!
# Bridge m5 ↔ m8: `|X| ≤ 3` gives one of the two inclusions for free

`m8`'s `ReducedStable.laminalCell_subset_ancillary_of_card_le_three` says that on
at most three sample points every ancillary event is a union of laminal cells.
That is exactly the hypothesis (4) of
`LaminalInduced.image_laminalCell_subset_of_ancillary_union_laminal`, so for
`|X| ≤ 3` the *image of the original laminal cell is always contained in the
reduced laminal cell*, with no hypothesis on the statistic.

The converse inclusion is **not** automatic at `|X| ≤ 3`: the factorisation
hypothesis (3) of `image_laminalCell_subset_of_factors_laminal` can fail.  Take
the parameter-free model on `Fin 3` with masses `(1/3,1/3,1/3)` under both
parameter values: every event is ancillary and central, so the laminal cells are
the singletons, while the minimal sufficient statistic is constant (all
likelihoods are proportional).  Then `T 0 = T 1` but `laminalCell E 0 = {0} ≠ {1}
= laminalCell E 1`, so (3) fails (naturality still holds there, but for the
degenerate reason that the reduced model has a single point).

So the honest statement at `|X| ≤ 3` is the one proved below, not unconditional
naturality.
-/

set_option linter.unusedSectionVars false

open Finset Classical
open scoped BigOperators
open VennDiagrams

namespace LaminalBridgeM5M8

universe u v w

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]
variable {X : Type v} [Fintype X] [Nonempty X]
variable {Y : Type v} [Fintype Y] [Nonempty Y]

/-- **`|X| ≤ 3`.**  The image of a laminal cell is always contained in the laminal
cell of the reduced model. -/
theorem image_subset_laminalCell_of_card_le_three (E : FiniteModel Theta X) (T : X → Y)
    (hX : Fintype.card X ≤ 3) (x : X) :
    Finset.image T (ReducedStable.laminalCell E x) ⊆
      ReducedStable.laminalCell (inducedModel E T) (T x) :=
  LaminalInduced.image_laminalCell_subset_of_ancillary_union_laminal E T
    (fun s hs z hz => ReducedStable.laminalCell_subset_ancillary_of_card_le_three E hX hs hz) x

/-- Conversely, at `|X| ≤ 3` the reduced laminal cell is contained in the image as
soon as the laminal statistic factors through `T` (hypothesis (3)); this is not
automatic, see the module comment. -/
theorem laminalCell_subset_image_of_card_le_three_of_factors (E : FiniteModel Theta X)
    {T : X → Y} (_hX : Fintype.card X ≤ 3)
    (hT : ∃ L : Y → Finset X, ∀ x, ReducedStable.laminalCell E x = L (T x)) (x : X) :
    ReducedStable.laminalCell (inducedModel E T) (T x) ⊆
      Finset.image T (ReducedStable.laminalCell E x) :=
  LaminalInduced.image_laminalCell_subset_of_factors_laminal E hT x

#print axioms image_subset_laminalCell_of_card_le_three
#print axioms laminalCell_subset_image_of_card_le_three_of_factors

end LaminalBridgeM5M8
set_option linter.unusedSectionVars false

open Finset Classical
open scoped BigOperators
open VennDiagrams


/-!
# M8 (corrección) — `|X| ≤ 3` does **not** make the laminal-factorisation hypothesis automatic

`LimitCases.lean` proves that with `|X| ≤ 3` every ancillary event is central,
so every laminal cell is contained in every ancillary event through its point
(`laminalCell_subset_ancillary_of_card_le_three`).  That is hypothesis (4) of
`image_laminalCell_eq_of_both` in the M5 module: hence for `|X| ≤ 3` the
inclusion `image (laminalCell E x) ⊆ laminalCell (inducedModel E T) (T x)`
holds with **no** hypothesis on `T`.

The converse inclusion needs hypothesis (3), the factorisation
`∃ L, ∀ x, laminalCell E x = L (T x)`, and **that is not automatic**, not even
for a minimal sufficient `T`.  This module refutes the unconditional version
in Lean.

Counterexample: the parameter-free model on `Fin 3` with masses `1/3`.  Every
event is ancillary (the parameter type is a singleton), hence central, so the
laminal cells are the singletons.  Every likelihood is equal, so the constant
statistic `T3` is minimal sufficient.  But a factorisation through the
constant `T3` would force all laminal cells to coincide, and `{0} ≠ {1}`.

Consequently the honest statement at `|X| ≤ 3` is m5's
`image_subset_laminalCell_of_card_le_three` (one inclusion, unconditional),
not unconditional naturality.  Naturality still holds in this particular
example, but only for the degenerate reason that the reduced model has a
single point.
-/

open Finset Classical
open scoped BigOperators

namespace VennDiagrams
namespace NoFactorCardThree

/-- Parameter-free model on three points with masses `1/3`. -/
noncomputable def E3 : FiniteModel PUnit (Fin 3) where
  pmf := fun _ _ => 1 / 3
  pmf_nonneg := by intro θ x; norm_num
  pmf_sum_one := by intro θ; rw [Fin.sum_univ_three]; norm_num

/-- The constant statistic; its codomain is a singleton. -/
def T3 : Fin 3 → PUnit := fun _ => PUnit.unit

/-- With a singleton parameter type every event is ancillary. -/
theorem ancillaryEvent_all (s : Finset (Fin 3)) : ReducedStable.AncillaryEvent E3 s := by
  intro θ ψ
  rw [Subsingleton.elim θ ψ]

/-- With a singleton parameter type every event is central. -/
theorem centralEvent_all (s : Finset (Fin 3)) : ReducedStable.CentralEvent E3 s := by
  refine ⟨ancillaryEvent_all s, ?_⟩
  intro t _
  exact ancillaryEvent_all _

/-- The laminal cells of the parameter-free three-point model are singletons. -/
theorem laminalCell_eq_singleton (x : Fin 3) :
    ReducedStable.laminalCell E3 x = {x} := by
  classical
  ext y
  rw [ReducedStable.mem_laminalCell_iff]
  constructor
  · intro h
    have h' := h {x} (centralEvent_all {x})
    simpa using h'
  · intro hy
    rw [Finset.mem_singleton] at hy
    subst hy
    intro s _
    rfl

/-- The constant statistic is minimal sufficient: the model does not depend on
the parameter, so the only sufficient information is none. -/
theorem constant_minimalSufficient : FiniteMinimalSufficient E3 T3 := by
  constructor
  · refine ⟨fun _ => 1 / 3, ?_⟩
    intro θ x
    simp [inducedPMF, E3]
  · intro Z S _
    exact ⟨fun _ => PUnit.unit, fun x => rfl⟩

/-- **The factorisation hypothesis fails.**  No `L` can factor the laminal
cells through the constant minimal sufficient statistic, because the cells are
distinct singletons. -/
theorem not_factors_laminalCell :
    ¬ ∃ L : PUnit → Finset (Fin 3), ∀ x, ReducedStable.laminalCell E3 x = L (T3 x) := by
  rintro ⟨L, hL⟩
  have h0 : ReducedStable.laminalCell E3 (0 : Fin 3) = L (T3 0) := hL 0
  have h1 : ReducedStable.laminalCell E3 (1 : Fin 3) = L (T3 1) := hL 1
  rw [laminalCell_eq_singleton] at h0
  rw [laminalCell_eq_singleton] at h1
  have h : ({(0 : Fin 3)} : Finset (Fin 3)) = {1} := by rw [h0, h1]
  simp at h

/-- **Summary of the correction.**  Three sample points, a minimal sufficient
constant statistic, and yet the laminal factorisation hypothesis is false. -/
theorem card_le_three_minimal_not_factor :
    Fintype.card (Fin 3) ≤ 3 ∧ FiniteMinimalSufficient E3 T3 ∧
      ¬ ∃ L : PUnit → Finset (Fin 3),
        ∀ x, ReducedStable.laminalCell E3 x = L (T3 x) :=
  ⟨le_refl 3, constant_minimalSufficient, not_factors_laminalCell⟩

#print axioms VennDiagrams.NoFactorCardThree.laminalCell_eq_singleton
#print axioms VennDiagrams.NoFactorCardThree.constant_minimalSufficient
#print axioms VennDiagrams.NoFactorCardThree.not_factors_laminalCell
#print axioms VennDiagrams.NoFactorCardThree.card_le_three_minimal_not_factor

end NoFactorCardThree
end VennDiagrams

namespace LaminalAuditM5

/-! ## 1. `m4` violates the repair hypothesis -/

/-- The laminal statistic of `m4`'s witness does not factor through its minimal
sufficient statistic: `0` and `1` are in the same likelihood class but in
different laminal cells. -/
theorem m4_hypothesis_fails :
    ¬ ∃ L : Fin 3 → Finset (Fin 4),
      ∀ x, ReducedStable.laminalCell LaminalNonNatural.K x = L (LaminalNonNatural.T x) := by
  rintro ⟨L, hL⟩
  have hT01 : LaminalNonNatural.T 1 = LaminalNonNatural.T 0 := rfl
  have h01 : ReducedStable.laminalCell LaminalNonNatural.K 1 =
      ReducedStable.laminalCell LaminalNonNatural.K 0 := by
    rw [hL 1, hL 0, hT01]
  have hmem : (1 : Fin 4) ∈ ReducedStable.laminalCell LaminalNonNatural.K 1 :=
    ReducedStable.mem_laminalCell_self _ 1
  rw [h01, LaminalNonNatural.laminalCell_K_zero] at hmem
  simp at hmem

/-- In `m4`'s witness the reduced laminal cell is strictly larger than the image. -/
theorem m4_strictly_larger :
    ∃ x : Fin 4, ¬ (ReducedStable.laminalCell LaminalNonNatural.ET (LaminalNonNatural.T x) ⊆
      Finset.image LaminalNonNatural.T (ReducedStable.laminalCell LaminalNonNatural.K x)) := by
  refine ⟨0, ?_⟩
  intro hsub
  have h2 : (2 : Fin 3) ∈ ReducedStable.laminalCell LaminalNonNatural.ET (LaminalNonNatural.T 0) := by
    rw [LaminalNonNatural.laminalCell_ET]
    simp
  have h3 := hsub h2
  rw [LaminalNonNatural.image_T_laminal] at h3
  simp at h3

/-! ## 2. No monotonicity in either direction -/

/-- **Neither inclusion holds in general**, even for minimal sufficient
statistics: reduction can enlarge and can shrink the laminal cell. -/
theorem no_monotonicity_in_either_direction :
    (∃ (E : FiniteModel (Fin 2) (Fin 4)) (T : Fin 4 → Fin 3),
        FiniteMinimalSufficient E T ∧
          ∃ x : Fin 4, ¬ (ReducedStable.laminalCell (inducedModel E T) (T x) ⊆
            Finset.image T (ReducedStable.laminalCell E x))) ∧
      (∃ (E : FiniteModel (Fin 2) (Fin 5)) (T : Fin 5 → Fin 4),
        FiniteMinimalSufficient E T ∧
          ∃ x : Fin 5, ¬ (Finset.image T (ReducedStable.laminalCell E x) ⊆
            ReducedStable.laminalCell (inducedModel E T) (T x))) := by
  refine ⟨?_, LaminalCreates.exists_minimalSufficient_image_not_subset⟩
  obtain ⟨x, hx⟩ := m4_strictly_larger
  exact ⟨LaminalNonNatural.K, LaminalNonNatural.T, LaminalNonNatural.T_minimal, x, hx⟩

