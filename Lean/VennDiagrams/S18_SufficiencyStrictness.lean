import VennDiagrams.S07_ReducedStableClosure
import VennDiagrams.S16_EFProp5

open Finset Classical
open scoped BigOperators

namespace VennDiagrams
namespace StrictnessSC

/-!
# Strictness of `S` inside `SC_red` on packed finite inference bases

Both experiments have the same ancillary partition `{0,1} | {2,3}` and the
same conditional experiments inside the two cells, but different cell weights
(`1/2, 1/2` versus `1/3, 2/3`).  Hence they satisfy the reduced-first stable
conditionality relation, but not the sufficiency relation.
-/

noncomputable def aI : Fin 4 → ℝ :=
  fun x => if x = 0 then 1 / 8 else if x = 1 then 3 / 8 else if x = 2 then 1 / 4 else 1 / 4

noncomputable def bI : Fin 4 → ℝ :=
  fun x => if x = 0 then 1 / 4 else if x = 1 then 1 / 4 else if x = 2 then 1 / 16 else 7 / 16

noncomputable def aJ : Fin 4 → ℝ :=
  fun x => if x = 0 then 1 / 12 else if x = 1 then 1 / 4 else if x = 2 then 1 / 3 else 1 / 3

noncomputable def bJ : Fin 4 → ℝ :=
  fun x => if x = 0 then 1 / 6 else if x = 1 then 1 / 6 else if x = 2 then 1 / 12 else 7 / 12

/-- The scaled difference table of the first experiment: `(a - b) * 16`. -/
def dZI : Fin 4 → ℤ :=
  fun x => if x = 0 then -2 else if x = 1 then 2 else if x = 2 then 3 else -3

/-- The scaled difference table of the second experiment: `(a - b) * 12`. -/
def dZJ : Fin 4 → ℤ :=
  fun x => if x = 0 then -1 else if x = 1 then 1 else if x = 2 then 3 else -3

section Values

theorem aI_0 : aI 0 = 1 / 8 := by simp [aI]
theorem aI_1 : aI 1 = 3 / 8 := by simp [aI]
theorem aI_2 : aI 2 = 1 / 4 := by simp [aI]
theorem aI_3 : aI 3 = 1 / 4 := by simp [aI]

theorem bI_0 : bI 0 = 1 / 4 := by simp [bI]
theorem bI_1 : bI 1 = 1 / 4 := by simp [bI]
theorem bI_2 : bI 2 = 1 / 16 := by simp [bI]
theorem bI_3 : bI 3 = 7 / 16 := by simp [bI]

theorem aJ_0 : aJ 0 = 1 / 12 := by simp [aJ]
theorem aJ_1 : aJ 1 = 1 / 4 := by simp [aJ]
theorem aJ_2 : aJ 2 = 1 / 3 := by simp [aJ]
theorem aJ_3 : aJ 3 = 1 / 3 := by simp [aJ]

theorem bJ_0 : bJ 0 = 1 / 6 := by simp [bJ]
theorem bJ_1 : bJ 1 = 1 / 6 := by simp [bJ]
theorem bJ_2 : bJ 2 = 1 / 12 := by simp [bJ]
theorem bJ_3 : bJ 3 = 7 / 12 := by simp [bJ]

end Values

/-- The two-point likelihood table of a two-parameter experiment. -/
noncomputable def pmfOf (a b : Fin 4 → ℝ) : Fin 2 → Fin 4 → ℝ :=
  fun θ => Fin.cases a (fun _ => b) θ

@[simp] theorem pmfOf_zero (a b : Fin 4 → ℝ) : pmfOf a b 0 = a := rfl

@[simp] theorem pmfOf_one (a b : Fin 4 → ℝ) : pmfOf a b 1 = b := rfl

noncomputable def modelI : FiniteModel (Fin 2) (Fin 4) where
  pmf := pmfOf aI bI
  pmf_nonneg := by
    intro θ x
    fin_cases θ
    · show 0 ≤ aI x
      fin_cases x <;> simp [aI] <;> norm_num
    · show 0 ≤ bI x
      fin_cases x <;> simp [bI] <;> norm_num
  pmf_sum_one := by
    intro θ
    fin_cases θ
    · show ∑ x : Fin 4, aI x = 1
      rw [Fin.sum_univ_four, aI_0, aI_1, aI_2, aI_3]
      norm_num
    · show ∑ x : Fin 4, bI x = 1
      rw [Fin.sum_univ_four, bI_0, bI_1, bI_2, bI_3]
      norm_num

noncomputable def modelJ : FiniteModel (Fin 2) (Fin 4) where
  pmf := pmfOf aJ bJ
  pmf_nonneg := by
    intro θ x
    fin_cases θ
    · show 0 ≤ aJ x
      fin_cases x <;> simp [aJ] <;> norm_num
    · show 0 ≤ bJ x
      fin_cases x <;> simp [bJ] <;> norm_num
  pmf_sum_one := by
    intro θ
    fin_cases θ
    · show ∑ x : Fin 4, aJ x = 1
      rw [Fin.sum_univ_four, aJ_0, aJ_1, aJ_2, aJ_3]
      norm_num
    · show ∑ x : Fin 4, bJ x = 1
      rw [Fin.sum_univ_four, bJ_0, bJ_1, bJ_2, bJ_3]
      norm_num

@[simp] theorem modelI_pmf_zero (x : Fin 4) : modelI.pmf 0 x = aI x := rfl

@[simp] theorem modelI_pmf_one (x : Fin 4) : modelI.pmf 1 x = bI x := rfl

@[simp] theorem modelJ_pmf_zero (x : Fin 4) : modelJ.pmf 0 x = aJ x := rfl

@[simp] theorem modelJ_pmf_one (x : Fin 4) : modelJ.pmf 1 x = bJ x := rfl

/-! ## Ancillarity, centre atoms and laminal cells -/

section Key

theorem keyI : ∀ s : Finset (Fin 4), (∑ i ∈ s, dZI i = 0) →
    (((0 : Fin 4) ∈ s ↔ 1 ∈ s) ∧ ((2 : Fin 4) ∈ s ↔ 3 ∈ s)) := by
  decide

theorem keyJ : ∀ s : Finset (Fin 4), (∑ i ∈ s, dZJ i = 0) →
    (((0 : Fin 4) ∈ s ↔ 1 ∈ s) ∧ ((2 : Fin 4) ∈ s ↔ 3 ∈ s)) := by
  decide

end Key

theorem diffI (x : Fin 4) : aI x - bI x = (dZI x : ℝ) / 16 := by
  fin_cases x <;> simp [aI, bI, dZI] <;> norm_num

theorem diffJ (x : Fin 4) : aJ x - bJ x = (dZJ x : ℝ) / 12 := by
  fin_cases x <;> simp [aJ, bJ, dZJ] <;> norm_num

/-- In a two-parameter four-point experiment, a subset is ancillary exactly
when its scaled log-likelihood difference sums to zero.  If the only zero-sum
subsets pair `0` with `1` and `2` with `3`, no ancillary event separates the
members of a cell. -/
theorem ancillary_no_separation {E : FiniteModel (Fin 2) (Fin 4)}
    (a b : Fin 4 → ℝ) (dZ : Fin 4 → ℤ) (K : ℤ)
    (ha : ∀ x, E.pmf 0 x = a x) (hb : ∀ x, E.pmf 1 x = b x)
    (hK : (K : ℝ) ≠ 0)
    (hd : ∀ x, a x - b x = (dZ x : ℝ) / (K : ℝ))
    (hkey : ∀ s : Finset (Fin 4), (∑ i ∈ s, dZ i = 0) →
      (((0 : Fin 4) ∈ s ↔ 1 ∈ s) ∧ ((2 : Fin 4) ∈ s ↔ 3 ∈ s)))
    {s : Finset (Fin 4)} (hs : ReducedStable.AncillaryEvent E s) :
    (((0 : Fin 4) ∈ s ↔ 1 ∈ s) ∧ ((2 : Fin 4) ∈ s ↔ 3 ∈ s)) := by
  have h1 : ∑ x ∈ s, E.pmf 0 x = ∑ x ∈ s, a x :=
    Finset.sum_congr rfl (fun x _ => ha x)
  have h2 : ∑ x ∈ s, E.pmf 1 x = ∑ x ∈ s, b x :=
    Finset.sum_congr rfl (fun x _ => hb x)
  have hsum : ∑ x ∈ s, (a x - b x) = 0 := by
    have h := hs 0 1
    unfold ReducedStable.eventMass at h
    rw [h1, h2] at h
    rw [Finset.sum_sub_distrib]
    linarith
  have hdiv : ∑ x ∈ s, (dZ x : ℝ) / (K : ℝ) = 0 := by
    rw [← hsum]
    exact Finset.sum_congr rfl (fun x _ => (hd x).symm)
  have hreal : ∑ x ∈ s, (dZ x : ℝ) = 0 := by
    rw [← Finset.sum_div] at hdiv
    rcases div_eq_zero_iff.mp hdiv with h | h
    · exact h
    · exact absurd h hK
  have hZ : ∑ x ∈ s, dZ x = 0 := by
    have hcast : (((∑ x ∈ s, dZ x : ℤ)) : ℝ) = 0 := by
      push_cast
      exact hreal
    exact_mod_cast hcast
  exact hkey s hZ

theorem sepI {s : Finset (Fin 4)} (hs : ReducedStable.AncillaryEvent modelI s) :
    (((0 : Fin 4) ∈ s ↔ 1 ∈ s) ∧ ((2 : Fin 4) ∈ s ↔ 3 ∈ s)) :=
  ancillary_no_separation (E := modelI) aI bI dZI 16 (fun _ => rfl) (fun _ => rfl)
    (by norm_num) diffI keyI hs

theorem sepJ {s : Finset (Fin 4)} (hs : ReducedStable.AncillaryEvent modelJ s) :
    (((0 : Fin 4) ∈ s ↔ 1 ∈ s) ∧ ((2 : Fin 4) ∈ s ↔ 3 ∈ s)) :=
  ancillary_no_separation (E := modelJ) aJ bJ dZJ 12 (fun _ => rfl) (fun _ => rfl)
    (by norm_num) diffJ keyJ hs

theorem eventMass_pair01 (E : FiniteModel (Fin 2) (Fin 4)) (θ : Fin 2) :
    ReducedStable.eventMass E θ ({(0 : Fin 4), 1} : Finset (Fin 4)) =
      E.pmf θ 0 + E.pmf θ 1 := by
  rw [ReducedStable.eventMass, Finset.sum_pair (by decide)]

theorem eventMass_pair23 (E : FiniteModel (Fin 2) (Fin 4)) (θ : Fin 2) :
    ReducedStable.eventMass E θ ({(2 : Fin 4), 3} : Finset (Fin 4)) =
      E.pmf θ 2 + E.pmf θ 3 := by
  rw [ReducedStable.eventMass, Finset.sum_pair (by decide)]

theorem eventMass_empty (E : FiniteModel (Fin 2) (Fin 4)) (θ : Fin 2) :
    ReducedStable.eventMass E θ (∅ : Finset (Fin 4)) = 0 := by
  simp [ReducedStable.eventMass]

theorem ancillaryI01 : ReducedStable.AncillaryEvent modelI ({(0 : Fin 4), 1}) := by
  have h : ∀ τ : Fin 2, ReducedStable.eventMass modelI τ ({(0 : Fin 4), 1}) = 1 / 2 := by
    intro τ
    rw [eventMass_pair01]
    fin_cases τ <;> simp [aI, bI] <;> norm_num
  intro θ ψ
  rw [h θ, h ψ]

theorem ancillaryI23 : ReducedStable.AncillaryEvent modelI ({(2 : Fin 4), 3}) := by
  have h : ∀ τ : Fin 2, ReducedStable.eventMass modelI τ ({(2 : Fin 4), 3}) = 1 / 2 := by
    intro τ
    rw [eventMass_pair23]
    fin_cases τ <;> simp [aI, bI] <;> norm_num
  intro θ ψ
  rw [h θ, h ψ]

theorem ancillaryJ01 : ReducedStable.AncillaryEvent modelJ ({(0 : Fin 4), 1}) := by
  have h : ∀ τ : Fin 2, ReducedStable.eventMass modelJ τ ({(0 : Fin 4), 1}) = 1 / 3 := by
    intro τ
    rw [eventMass_pair01]
    fin_cases τ <;> simp [aJ, bJ] <;> norm_num
  intro θ ψ
  rw [h θ, h ψ]

theorem ancillaryJ23 : ReducedStable.AncillaryEvent modelJ ({(2 : Fin 4), 3}) := by
  have h : ∀ τ : Fin 2, ReducedStable.eventMass modelJ τ ({(2 : Fin 4), 3}) = 2 / 3 := by
    intro τ
    rw [eventMass_pair23]
    fin_cases τ <;> simp [aJ, bJ] <;> norm_num
  intro θ ψ
  rw [h θ, h ψ]
/-! ## Centre atoms and the observed laminal cell

The library definition of `CentralEvent` builds its intersection with the
classical `DecidableEq` instance of the generic sample type.  All the set
manipulations below therefore take the cell as an abstract `Finset` and use
membership characterisations, which are instance-free. -/

theorem ancillaryEvent_of_mem_iff {E : FiniteModel (Fin 2) (Fin 4)}
    {s s' : Finset (Fin 4)} (h : ∀ a, a ∈ s ↔ a ∈ s')
    (hs : ReducedStable.AncillaryEvent E s') :
    ReducedStable.AncillaryEvent E s := by
  have heq : s = s' := Finset.ext h
  rw [heq]
  exact hs

theorem ancillaryEvent_empty' (E : FiniteModel (Fin 2) (Fin 4)) :
    ReducedStable.AncillaryEvent E (∅ : Finset (Fin 4)) := by
  intro θ ψ
  simp [ReducedStable.eventMass]

/-- `Finset.mem_inter` with the `DecidableEq` instance as an explicit variable, so
that it unifies with the classical instance used inside the library definition
of `CentralEvent` instead of being re-synthesised. -/
theorem mem_inter_gen {α : Type} (inst : DecidableEq α) {a : α} {s t : Finset α} :
    a ∈ (@Inter.inter (Finset α) (@instInter α inst) s t) ↔ a ∈ s ∧ a ∈ t :=
  @Finset.mem_inter α inst a s t

/-- A complementary pair of ancillary cells is central: no ancillary event can
split either cell. -/
theorem central_of_cells {E : FiniteModel (Fin 2) (Fin 4)} (A : Finset (Fin 4))
    (hA : ∀ a : Fin 4, a ∈ A ↔ (a = 0 ∨ a = 1))
    (h01 : ReducedStable.AncillaryEvent E A)
    (hsep : ∀ s : Finset (Fin 4), ReducedStable.AncillaryEvent E s →
      (((0 : Fin 4) ∈ s ↔ 1 ∈ s) ∧ ((2 : Fin 4) ∈ s ↔ 3 ∈ s))) :
    ReducedStable.CentralEvent E A := by
  classical
  refine ⟨h01, ?_⟩
  intro t ht
  have hsep' := hsep t ht
  have h0 : (0 : Fin 4) ∈ t ↔ (1 : Fin 4) ∈ t := hsep'.1
  by_cases hc : (0 : Fin 4) ∈ t
  · refine ancillaryEvent_of_mem_iff ?_ h01
    intro a
    rw [mem_inter_gen]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [hA a] at h
    rcases h with rfl | rfl
    · exact hc
    · exact h0.mp hc
  · have h1 : (1 : Fin 4) ∉ t := fun h => hc (h0.mpr h)
    refine ancillaryEvent_of_mem_iff ?_ (ancillaryEvent_empty' E)
    intro a
    rw [mem_inter_gen]
    refine ⟨fun h => ?_, fun h => by simp at h⟩
    rw [hA a] at h
    rcases h with ⟨rfl | rfl, h2⟩
    · exact absurd h2 hc
    · exact absurd h2 h1

/-- The observed laminal cell is the complementary ancillary cell containing
the observed value. -/
theorem laminalCell_eq_of_cells {E : FiniteModel (Fin 2) (Fin 4)} (A : Finset (Fin 4))
    (hA : ∀ a : Fin 4, a ∈ A ↔ (a = 0 ∨ a = 1))
    (hcentral : ReducedStable.CentralEvent E A)
    (hsep : ∀ s : Finset (Fin 4), ReducedStable.AncillaryEvent E s →
      (((0 : Fin 4) ∈ s ↔ 1 ∈ s) ∧ ((2 : Fin 4) ∈ s ↔ 3 ∈ s))) :
    ReducedStable.laminalCell E 0 = A := by
  have h0A : (0 : Fin 4) ∈ A := (hA 0).mpr (Or.inl rfl)
  refine Finset.Subset.antisymm ?_ ?_
  · intro z hz
    exact ReducedStable.laminalCell_subset_central E 0 A hcentral h0A hz
  · intro z hz
    rw [hA z] at hz
    rcases hz with hz | hz
    · rw [hz]
      exact ReducedStable.mem_laminalCell_self E 0
    · rw [hz, ReducedStable.mem_laminalCell_iff]
      intro s hs
      exact (hsep s hs.1).1

/-- The cell `{0,1}` as a `Finset`. -/
noncomputable def cell01 : Finset (Fin 4) := {(0 : Fin 4), 1}

theorem mem_cell01 (a : Fin 4) : a ∈ cell01 ↔ (a = 0 ∨ a = 1) := by
  simp [cell01]

theorem ancillaryI_cell : ReducedStable.AncillaryEvent modelI cell01 := by
  have h : ∀ τ : Fin 2, ReducedStable.eventMass modelI τ cell01 = 1 / 2 := by
    intro τ
    simp only [cell01]
    rw [eventMass_pair01]
    fin_cases τ <;> simp [aI, bI] <;> norm_num
  intro θ ψ
  rw [h θ, h ψ]

theorem ancillaryJ_cell : ReducedStable.AncillaryEvent modelJ cell01 := by
  have h : ∀ τ : Fin 2, ReducedStable.eventMass modelJ τ cell01 = 1 / 3 := by
    intro τ
    simp only [cell01]
    rw [eventMass_pair01]
    fin_cases τ <;> simp [aJ, bJ] <;> norm_num
  intro θ ψ
  rw [h θ, h ψ]

theorem centralI_cell : ReducedStable.CentralEvent modelI cell01 :=
  central_of_cells cell01 mem_cell01 ancillaryI_cell (fun _ hs => sepI hs)

theorem centralJ_cell : ReducedStable.CentralEvent modelJ cell01 :=
  central_of_cells cell01 mem_cell01 ancillaryJ_cell (fun _ hs => sepJ hs)

theorem laminalCellI_zero : ReducedStable.laminalCell modelI 0 = cell01 :=
  laminalCell_eq_of_cells cell01 mem_cell01 centralI_cell (fun _ hs => sepI hs)

theorem laminalCellJ_zero : ReducedStable.laminalCell modelJ 0 = cell01 :=
  laminalCell_eq_of_cells cell01 mem_cell01 centralJ_cell (fun _ hs => sepJ hs)

/-- The common observed laminal conditional pmf of both experiments at the
observed outcome `0`. -/
noncomputable def condCell (θ : Fin 2) (y : Fin 4) : ℝ :=
  if y = 0 then (if θ = 0 then 1 / 4 else 1 / 2)
  else if y = 1 then (if θ = 0 then 3 / 4 else 1 / 2) else 0

theorem condI (θ : Fin 2) (y : Fin 4) :
    ReducedStable.laminalConditionalPMF modelI 0 θ y = condCell θ y := by
  have hden : ∀ τ : Fin 2, ReducedStable.eventMass modelI τ cell01 = 1 / 2 := by
    intro τ
    simp only [cell01]
    rw [eventMass_pair01]
    fin_cases τ <;> simp [aI, bI] <;> norm_num
  rw [ReducedStable.laminalConditionalPMF, laminalCellI_zero]
  by_cases hy : y ∈ cell01
  · rw [if_pos hy, hden]
    rw [mem_cell01] at hy
    rcases hy with rfl | rfl
    · fin_cases θ <;> simp [condCell, aI, bI] <;> norm_num
    · fin_cases θ <;> simp [condCell, aI, bI] <;> norm_num
  · rw [if_neg hy, mem_cell01] at *
    simp only [not_or] at hy
    simp [condCell, hy.1, hy.2]

theorem condJ (θ : Fin 2) (y : Fin 4) :
    ReducedStable.laminalConditionalPMF modelJ 0 θ y = condCell θ y := by
  have hden : ∀ τ : Fin 2, ReducedStable.eventMass modelJ τ cell01 = 1 / 3 := by
    intro τ
    simp only [cell01]
    rw [eventMass_pair01]
    fin_cases τ <;> simp [aJ, bJ] <;> norm_num
  rw [ReducedStable.laminalConditionalPMF, laminalCellJ_zero]
  by_cases hy : y ∈ cell01
  · rw [if_pos hy, hden]
    rw [mem_cell01] at hy
    rcases hy with rfl | rfl
    · fin_cases θ <;> simp [condCell, aJ, bJ] <;> norm_num
    · fin_cases θ <;> simp [condCell, aJ, bJ] <;> norm_num
  · rw [if_neg hy, mem_cell01] at *
    simp only [not_or] at hy
    simp [condCell, hy.1, hy.2]

/-- The observed laminal conditional pmfs of the two experiments agree. -/
theorem condI_eq_condJ (θ : Fin 2) (y : Fin 4) :
    ReducedStable.laminalConditionalPMF modelI 0 θ y =
      ReducedStable.laminalConditionalPMF modelJ 0 θ y := by
  rw [condI, condJ]

/-- The laminal conditional pmf only depends on the pmf table. -/
theorem laminalConditionalPMF_congr {E F : FiniteModel (Fin 2) (Fin 4)}
    (h : ∀ θ x, E.pmf θ x = F.pmf θ x) (x : Fin 4) (θ : Fin 2) (y : Fin 4) :
    ReducedStable.laminalConditionalPMF E x θ y =
      ReducedStable.laminalConditionalPMF F x θ y := by
  have hmass : ∀ (s : Finset (Fin 4)) (τ : Fin 2),
      ReducedStable.eventMass E τ s = ReducedStable.eventMass F τ s := by
    intro s τ
    exact Finset.sum_congr rfl (fun z _ => h τ z)
  have hanc : ∀ s, ReducedStable.AncillaryEvent E s ↔ ReducedStable.AncillaryEvent F s := by
    intro s
    constructor
    · intro hs τ υ
      rw [← hmass s τ, ← hmass s υ]
      exact hs τ υ
    · intro hs τ υ
      rw [hmass s τ, hmass s υ]
      exact hs τ υ
  have hcent : ∀ s, ReducedStable.CentralEvent E s ↔ ReducedStable.CentralEvent F s := by
    intro s
    constructor
    · intro hs
      exact ⟨(hanc s).mp hs.1,
        fun t ht => (hanc _).mp (hs.2 t ((hanc t).mpr ht))⟩
    · intro hs
      exact ⟨(hanc s).mpr hs.1,
        fun t ht => (hanc _).mpr (hs.2 t ((hanc t).mp ht))⟩
  have hcell : ∀ x, ReducedStable.laminalCell E x = ReducedStable.laminalCell F x := by
    intro x
    ext z
    rw [ReducedStable.mem_laminalCell_iff, ReducedStable.mem_laminalCell_iff]
    constructor
    · intro hz s hs
      exact hz s ((hcent s).mpr hs)
    · intro hz s hs
      exact hz s ((hcent s).mp hs)
  rw [ReducedStable.laminalConditionalPMF, ReducedStable.laminalConditionalPMF,
    hcell x, hmass (ReducedStable.laminalCell F x) θ, h θ y]
/-! ## Availabilities and the identity statistic -/

theorem modelI_pos : ∀ x : Fin 4, (0 : Fin 2) ∈ (Set.univ : Set (Fin 2)) ∧
    0 < modelI.pmf 0 x := by
  intro x
  exact ⟨trivial, by simp [aI]; fin_cases x <;> norm_num⟩

theorem all_effective_I : ∀ x : Fin 4, x ∈ effectiveSupport modelI := by
  intro x
  exact ⟨0, by simp [aI]; fin_cases x <;> norm_num⟩

theorem all_effective_J : ∀ x : Fin 4, x ∈ effectiveSupport modelJ := by
  intro x
  exact ⟨0, by simp [aJ]; fin_cases x <;> norm_num⟩

theorem inducedPMF_id' (E : FiniteModel (Fin 2) (Fin 4)) (θ : Fin 2) (y : Fin 4) :
    inducedPMF E id θ y = E.pmf θ y := by
  classical
  simp [inducedPMF, Finset.sum_filter]

/-- Distinct outcomes of both experiments have non-proportional likelihoods:
the likelihood ratios are `2, 2/3, 1/4, 7/4` in both cases. -/
theorem eq_of_prop_I {x y : Fin 4}
    (h : Proportional (fun θ => modelI.pmf θ x) (fun θ => modelI.pmf θ y)) : x = y := by
  rcases h with ⟨c, hcpos, hc⟩
  have h0 := hc 0
  have h1 := hc 1
  simp only at h0 h1
  have key : modelI.pmf 1 x * modelI.pmf 0 y = modelI.pmf 1 y * modelI.pmf 0 x := by
    rw [h1, h0, mul_comm c]
    ring
  simp only [modelI_pmf_zero, modelI_pmf_one] at key
  fin_cases x <;> fin_cases y <;> simp [aI, bI] at key ⊢ <;> norm_num at key

theorem eq_of_prop_J {x y : Fin 4}
    (h : Proportional (fun θ => modelJ.pmf θ x) (fun θ => modelJ.pmf θ y)) : x = y := by
  rcases h with ⟨c, hcpos, hc⟩
  have h0 := hc 0
  have h1 := hc 1
  simp only at h0 h1
  have key : modelJ.pmf 1 x * modelJ.pmf 0 y = modelJ.pmf 1 y * modelJ.pmf 0 x := by
    rw [h1, h0, mul_comm c]
    ring
  simp only [modelJ_pmf_zero, modelJ_pmf_one] at key
  fin_cases x <;> fin_cases y <;> simp [aJ, bJ] at key ⊢ <;> norm_num at key

theorem minimal_I : FiniteMinimalSufficient modelI id := by
  apply likelihoodFiberCriterion_implies_finiteMinimalSufficient modelI id all_effective_I
  intro x y
  refine ⟨fun h => ?_, fun h => eq_of_prop_I h⟩
  simp only [id] at h
  rw [h]
  exact proportional_refl _

theorem minimal_J : FiniteMinimalSufficient modelJ id := by
  apply likelihoodFiberCriterion_implies_finiteMinimalSufficient modelJ id all_effective_J
  intro x y
  refine ⟨fun h => ?_, fun h => eq_of_prop_J h⟩
  simp only [id] at h
  rw [h]
  exact proportional_refl _

/-! ## The two packed inference bases -/

noncomputable def packedI : PackedFiniteInferenceBase (Fin 2) where
  Sample := Fin 4
  sampleFintype := inferInstance
  sampleNonempty := inferInstance
  outcomeCode := fun x => x.val
  outcomeCode_injective := fun a b h => Fin.ext h
  model := modelI
  outcome := 0
  outcome_effective := all_effective_I 0
  all_outcomes_effective := all_effective_I

noncomputable def packedJ : PackedFiniteInferenceBase (Fin 2) where
  Sample := Fin 4
  sampleFintype := inferInstance
  sampleNonempty := inferInstance
  outcomeCode := fun x => x.val
  outcomeCode_injective := fun a b h => Fin.ext h
  model := modelJ
  outcome := 0
  outcome_effective := all_effective_J 0
  all_outcomes_effective := all_effective_J

noncomputable def idStatI : PackedFiniteStatistic packedI where
  Codomain := Fin 4
  codomainFintype := inferInstance
  codomainNonempty := inferInstance
  statistic := id
  statistic_surjective := fun y => ⟨y, rfl⟩

noncomputable def idStatJ : PackedFiniteStatistic packedJ where
  Codomain := Fin 4
  codomainFintype := inferInstance
  codomainNonempty := inferInstance
  statistic := id
  statistic_surjective := fun y => ⟨y, rfl⟩

attribute [local instance] PackedFiniteInferenceBase.sampleFintype
  PackedFiniteInferenceBase.sampleNonempty PackedFiniteStatistic.codomainFintype
  PackedFiniteStatistic.codomainNonempty

theorem inducedModelI_pmf (θ : Fin 2) (y : Fin 4) :
    idStatI.inducedModel.pmf θ y = modelI.pmf θ y :=
  inducedPMF_id' modelI θ y

theorem inducedModelJ_pmf (θ : Fin 2) (y : Fin 4) :
    idStatJ.inducedModel.pmf θ y = modelJ.pmf θ y :=
  inducedPMF_id' modelJ θ y
/-! ## The strictness theorem -/

theorem SCred_IJ :
    packedFiniteReducedStableConditionalityRelation.{0, 0} packedI packedJ := by
  refine ⟨idStatI, idStatJ, Equiv.refl (Fin 4), minimal_I, minimal_J, ?_, rfl⟩
  intro θ y
  exact (laminalConditionalPMF_congr (fun θ x => inducedModelI_pmf θ x) 0 θ y).trans
    ((condI_eq_condJ θ y).trans
      (laminalConditionalPMF_congr (fun θ x => inducedModelJ_pmf θ x) 0 θ y).symm)

/-- The first experiment's zero-parameter mass takes the value `1/3` only at
outcome `1`. -/
theorem modelI_zero_eq_third {z : Fin 4} (hz : modelI.pmf 0 z = 1 / 3) : z = 1 := by
  fin_cases z <;> simp [aI] at hz ⊢ <;> norm_num at hz

theorem not_S_IJ : ¬ packedFiniteSufficiencyRelation.{0, 0} packedI packedJ := by
  rintro ⟨T₁, T₂, h, hmin₁, hmin₂, hmass, hobs⟩
  obtain ⟨e₁, he₁, hm₁⟩ := exists_relabel_of_two_minimal_sufficient
    (E := modelI) (T := id) (U := T₁.statistic) (hall := all_effective_I)
    minimal_I hmin₁ (fun x => ⟨x, rfl⟩) T₁.statistic_surjective
  obtain ⟨e₂, he₂, hm₂⟩ := exists_relabel_of_two_minimal_sufficient
    (E := modelJ) (T := id) (U := T₂.statistic) (hall := all_effective_J)
    minimal_J hmin₂ (fun x => ⟨x, rfl⟩) T₂.statistic_surjective
  have hmass' : ∀ (θ : Fin 2) (z : T₂.Codomain),
      inducedPMF modelI T₁.statistic θ (h z) = inducedPMF modelJ T₂.statistic θ z :=
    fun θ z => hmass θ z
  let g : Fin 4 ≃ Fin 4 := e₂.symm.trans (h.trans e₁)
  have hgf : ∀ (θ : Fin 2) (x : Fin 4), modelI.pmf θ (g x) = modelJ.pmf θ x := by
    intro θ x
    have hg : g x = e₁ (h (e₂.symm x)) := rfl
    rw [hg, ← inducedPMF_id' modelI θ (e₁ (h (e₂.symm x))), hm₁ θ (h (e₂.symm x)),
      hmass' θ (e₂.symm x), ← hm₂ θ (e₂.symm x)]
    rw [Equiv.apply_symm_apply, inducedPMF_id']
  have h2 : modelI.pmf 0 (g 2) = 1 / 3 := by
    rw [hgf 0 2]
    exact aJ_2
  have h3 : modelI.pmf 0 (g 3) = 1 / 3 := by
    rw [hgf 0 3]
    exact aJ_3
  have hcontra : (2 : Fin 4) = 3 :=
    g.injective (by rw [modelI_zero_eq_third h2, modelI_zero_eq_third h3])
  exact absurd hcontra (by decide)

/-- The explicit witness: two packed finite inference bases related by `SC_red`
but not by `S`. -/
theorem exists_SCred_not_Suff :
    ∃ I J : PackedFiniteInferenceBase.{0, 0} (Fin 2),
      packedFiniteReducedStableConditionalityRelation.{0, 0} I J ∧
        ¬ packedFiniteSufficiencyRelation.{0, 0} I J :=
  ⟨packedI, packedJ, SCred_IJ, not_S_IJ⟩

theorem not_SCred_le_Suff :
    ¬ packedFiniteReducedStableConditionalityRelation.{0, 0} (Theta := Fin 2) ≤
      packedFiniteSufficiencyRelation.{0, 0} (Theta := Fin 2) :=
  fun hle => not_S_IJ (hle packedI packedJ SCred_IJ)

/-- `S` is strictly contained in `SC_red` on the packed finite inference bases
of a two-parameter model. -/
theorem packedFiniteSufficiencyRelation_lt_reducedStable :
    packedFiniteSufficiencyRelation.{0, 0} (Theta := Fin 2) <
      packedFiniteReducedStableConditionalityRelation.{0, 0} (Theta := Fin 2) :=
  lt_of_le_not_ge
    (packedFiniteSufficiencyRelation_le_reducedStableConditionality (Theta := Fin 2))
    (fun hle => not_S_IJ (hle packedI packedJ SCred_IJ))

theorem S_ne_SCred :
    packedFiniteSufficiencyRelation.{0, 0} (Theta := Fin 2) ≠
      packedFiniteReducedStableConditionalityRelation.{0, 0} (Theta := Fin 2) :=
  ne_of_lt packedFiniteSufficiencyRelation_lt_reducedStable

/-! ## The strictness is a two-parameter phenomenon

With a single parameter both relations are universal (the root file proves
this), so the witness above needs (at least) two parameter values. -/

theorem Suff_iff_redStable_of_singleton
    {Theta : Type} [Fintype Theta] [Nonempty Theta] [Subsingleton Theta] :
    packedFiniteSufficiencyRelation.{0, 0} (Theta := Theta) =
      packedFiniteReducedStableConditionalityRelation.{0, 0} (Theta := Theta) := by
  funext I J
  exact propext ⟨fun h => packedFiniteSufficiencyRelation_le_reducedStableConditionality I J h,
    fun _ => packed_sufficiency_universal_of_subsingleton_parameter I J⟩

end StrictnessSC
end VennDiagrams

/-! ## Axiom audit of the main declarations -/

#print axioms VennDiagrams.StrictnessSC.packedFiniteSufficiencyRelation_lt_reducedStable
#print axioms VennDiagrams.StrictnessSC.S_ne_SCred
#print axioms VennDiagrams.StrictnessSC.exists_SCred_not_Suff
#print axioms VennDiagrams.StrictnessSC.not_SCred_le_Suff
#print axioms VennDiagrams.StrictnessSC.SCred_IJ
#print axioms VennDiagrams.StrictnessSC.not_S_IJ
#print axioms VennDiagrams.StrictnessSC.Suff_iff_redStable_of_singleton
#print axioms VennDiagrams.StrictnessSC.laminalCellI_zero
#print axioms VennDiagrams.StrictnessSC.keyI


/-! ## Polymorphic sample-universe lift -/

namespace VennDiagrams
namespace StrictnessSCLift

universe v

attribute [local instance] PackedFiniteInferenceBase.sampleFintype
  PackedFiniteInferenceBase.sampleNonempty PackedFiniteStatistic.codomainFintype
  PackedFiniteStatistic.codomainNonempty

/-- A packed base on the lifted sample space, retaining the original outcome
code and every probability mass. -/
noncomputable def liftBase (I : PackedFiniteInferenceBase.{0, 0} (Fin 2)) :
    PackedFiniteInferenceBase.{0, v} (Fin 2) where
  Sample := ULift.{v} I.Sample
  sampleFintype := inferInstance
  sampleNonempty := inferInstance
  outcomeCode := fun x ↦ I.outcomeCode x.down
  outcomeCode_injective := by
    intro x y hxy
    apply ULift.ext
    exact I.outcomeCode_injective hxy
  model :=
    { pmf := fun θ x ↦ I.model.pmf θ x.down
      pmf_nonneg := fun θ x ↦ I.model.pmf_nonneg θ x.down
      pmf_sum_one := by
        intro θ
        simpa using (Fintype.sum_equiv (Equiv.ulift : ULift.{v} I.Sample ≃ I.Sample)
          (fun x ↦ I.model.pmf θ x.down) (I.model.pmf θ) (fun _ ↦ rfl)).trans
          (I.model.pmf_sum_one θ) }
  outcome := ULift.up I.outcome
  outcome_effective := I.outcome_effective
  all_outcomes_effective := by
    intro x
    exact I.all_outcomes_effective x.down

/-- Identity minimality is preserved by the exact lifted PMF. -/
theorem liftBase_identity_minimal
    (I : PackedFiniteInferenceBase.{0, 0} (Fin 2))
    (hmin : FiniteMinimalSufficient I.model id) :
    FiniteMinimalSufficient (liftBase.{v} I).model id := by
  have hfib := finiteMinimalSufficient_implies_likelihoodFiberCriterion
    I.model id I.all_outcomes_effective hmin
  apply (finite_minimal_sufficiency_iff_likelihoodFiberCriterion
    (liftBase.{v} I).model id (liftBase.{v} I).all_outcomes_effective).mpr
  intro x y
  constructor
  · intro hxy
    exact (hfib x.down y.down).mp (congrArg ULift.down hxy)
  · intro hprop
    apply ULift.ext
    exact (hfib x.down y.down).mpr hprop

/-- The induced identity model of a lift has the original masses. -/
theorem lift_inducedPMF (I : PackedFiniteInferenceBase.{0, 0} (Fin 2))
    (theta : Fin 2) (y : (liftBase.{v} I).Sample) :
    (EF.identityStatistic (liftBase.{v} I)).inducedModel.pmf theta y =
      I.model.pmf theta y.down := by
  change inducedPMF (liftBase.{v} I).model id theta y = I.model.pmf theta y.down
  rw [EF.inducedPMF_id]
  rfl

/-- The lift of the identity's conditional laminal PMF agrees with the
original one. -/
theorem laminal_lift_eq_original (I : PackedFiniteInferenceBase.{0, 0} (Fin 2))
    (theta : Fin 2) (y : (liftBase.{v} I).Sample) :
    ReducedStable.laminalConditionalPMF
        (EF.identityStatistic (liftBase.{v} I)).inducedModel
        ((EF.identityStatistic (liftBase.{v} I)).statistic (liftBase.{v} I).outcome)
        theta y =
      ReducedStable.laminalConditionalPMF I.model I.outcome theta y.down := by
  symm
  exact ReducedStable.laminalConditionalPMF_equiv I.model
    (EF.identityStatistic (liftBase.{v} I)).inducedModel Equiv.ulift
    (fun theta' x ↦ (lift_inducedPMF.{v} I theta' x).symm)
    (ULift.up I.outcome) y theta

/-- The separation of `SC_red` from `S` transports to an arbitrary sample
universe. -/
theorem strictness_witness_lift :
    packedFiniteReducedStableConditionalityRelation.{0, v}
        (liftBase.{v} StrictnessSC.packedI) (liftBase.{v} StrictnessSC.packedJ) ∧
      ¬ packedFiniteSufficiencyRelation.{0, v}
        (liftBase.{v} StrictnessSC.packedI) (liftBase.{v} StrictnessSC.packedJ) := by
  constructor
  · refine ⟨EF.identityStatistic _, EF.identityStatistic _, Equiv.refl _,
      liftBase_identity_minimal _ StrictnessSC.minimal_I,
      liftBase_identity_minimal _ StrictnessSC.minimal_J, ?_, rfl⟩
    intro theta y
    exact (laminal_lift_eq_original StrictnessSC.packedI theta y).trans
      ((StrictnessSC.condI_eq_condJ theta y.down).trans
        (laminal_lift_eq_original StrictnessSC.packedJ theta y).symm)
  · rintro ⟨T₁, T₂, h, hmin₁, hmin₂, hmass, hobs⟩
    letI := (liftBase.{v} StrictnessSC.packedI).sampleFintype
    letI := (liftBase.{v} StrictnessSC.packedJ).sampleFintype
    obtain ⟨e₁, he₁, hm₁⟩ := exists_relabel_of_two_minimal_sufficient
      (E := (liftBase.{v} StrictnessSC.packedI).model) (T := id) (U := T₁.statistic)
      (hall := (liftBase.{v} StrictnessSC.packedI).all_outcomes_effective)
      (liftBase_identity_minimal _ StrictnessSC.minimal_I) hmin₁
      (fun x ↦ ⟨x, rfl⟩) T₁.statistic_surjective
    obtain ⟨e₂, he₂, hm₂⟩ := exists_relabel_of_two_minimal_sufficient
      (E := (liftBase.{v} StrictnessSC.packedJ).model) (T := id) (U := T₂.statistic)
      (hall := (liftBase.{v} StrictnessSC.packedJ).all_outcomes_effective)
      (liftBase_identity_minimal _ StrictnessSC.minimal_J) hmin₂
      (fun x ↦ ⟨x, rfl⟩) T₂.statistic_surjective
    have hmass' : ∀ (θ : Fin 2) (z : T₂.Codomain),
        inducedPMF (liftBase.{v} StrictnessSC.packedI).model T₁.statistic θ (h z) =
          inducedPMF (liftBase.{v} StrictnessSC.packedJ).model T₂.statistic θ z :=
      fun θ z ↦ hmass θ z
    let g : (liftBase.{v} StrictnessSC.packedJ).Sample ≃
        (liftBase.{v} StrictnessSC.packedI).Sample := e₂.symm.trans (h.trans e₁)
    have hgf : ∀ (θ : Fin 2) (x : (liftBase.{v} StrictnessSC.packedJ).Sample),
        (liftBase.{v} StrictnessSC.packedI).model.pmf θ (g x) =
          (liftBase.{v} StrictnessSC.packedJ).model.pmf θ x := by
      intro θ x
      have hg : g x = e₁ (h (e₂.symm x)) := rfl
      rw [hg]
      calc
        (liftBase.{v} StrictnessSC.packedI).model.pmf θ (e₁ (h (e₂.symm x))) =
            (EF.identityStatistic (liftBase.{v} StrictnessSC.packedI)).inducedModel.pmf θ
              (e₁ (h (e₂.symm x))) :=
          (lift_inducedPMF StrictnessSC.packedI θ (e₁ (h (e₂.symm x)))).symm
        _ = inducedPMF (liftBase.{v} StrictnessSC.packedI).model T₁.statistic θ
              (h (e₂.symm x)) := hm₁ θ (h (e₂.symm x))
        _ = inducedPMF (liftBase.{v} StrictnessSC.packedJ).model T₂.statistic θ
              (e₂.symm x) := hmass' θ (e₂.symm x)
        _ = inducedPMF (liftBase.{v} StrictnessSC.packedJ).model id θ
              (e₂ (e₂.symm x)) := (hm₂ θ (e₂.symm x)).symm
        _ = inducedPMF (liftBase.{v} StrictnessSC.packedJ).model id θ x := by
          rw [Equiv.apply_symm_apply]
        _ = (liftBase.{v} StrictnessSC.packedJ).model.pmf θ x :=
          lift_inducedPMF StrictnessSC.packedJ θ x
    have h2 : StrictnessSC.modelI.pmf 0 (g (ULift.up (2 : Fin 4))).down = 1 / 3 := by
      have hh := hgf 0 (ULift.up (2 : Fin 4))
      exact hh.trans StrictnessSC.aJ_2
    have h3 : StrictnessSC.modelI.pmf 0 (g (ULift.up (3 : Fin 4))).down = 1 / 3 := by
      have hh := hgf 0 (ULift.up (3 : Fin 4))
      exact hh.trans StrictnessSC.aJ_3
    have hu2 : g (ULift.up (2 : Fin 4)) = ULift.up (1 : Fin 4) := by
      apply ULift.ext
      exact StrictnessSC.modelI_zero_eq_third h2
    have hu3 : g (ULift.up (3 : Fin 4)) = ULift.up (1 : Fin 4) := by
      apply ULift.ext
      exact StrictnessSC.modelI_zero_eq_third h3
    have hcontra : (ULift.up (2 : Fin 4)) = (ULift.up 3) :=
      g.injective (hu2.trans hu3.symm)
    exact absurd hcontra (by decide)

/-- `S ⊊ SC_red` at two parameter values, in every sample universe. -/
theorem packedFiniteSufficiencyRelation_lt_reducedStable :
    packedFiniteSufficiencyRelation.{0, v} (Theta := Fin 2) <
      packedFiniteReducedStableConditionalityRelation.{0, v} (Theta := Fin 2) := by
  exact lt_of_le_not_ge
    (packedFiniteSufficiencyRelation_le_reducedStableConditionality (Theta := Fin 2))
    (fun hle ↦ strictness_witness_lift.2 (hle _ _ strictness_witness_lift.1))

end StrictnessSCLift
end VennDiagrams

#print axioms VennDiagrams.StrictnessSCLift.liftBase_identity_minimal
#print axioms VennDiagrams.StrictnessSCLift.strictness_witness_lift
#print axioms VennDiagrams.StrictnessSCLift.packedFiniteSufficiencyRelation_lt_reducedStable
