import VennDiagrams.S05_SufficiencyConditionality

/-!
# Evans--Frangakis (2023) ancillarity notions in the finite setting

Finite, exact definitions of the three ancillarity notions of Evans and
Frangakis (2023, *On resolving problems with conditionality and its
implications for characterizing statistical evidence*, Sankhya A 85-A(2),
1103--1126):

* `Ancillary` (already in `S04`): the induced distribution does not depend on
  the parameter;
* `StableAncillary`: `U` remains ancillary after replacing the marginal
  distribution of *any other* ancillary statistic `V` by arbitrary weights
  (the paper's mixtures `∑ i, p i • M|_{V = i}`);
* `StrongAncillary`: every ancillary statistic remains ancillary after
  replacing the marginal distribution of `U` by arbitrary weights;
* `MinimalAncillary`: `U` is ancillary and `(U, V)` is ancillary for every
  ancillary `V` (Basu's minimal ancillary, in fibre form).

The mixture model is `ReducedStable.reweightedEventMass`, which is exactly the
mass of an event under `∑ i, p i • M|_{V = i}`: it divides the mass of
`{s ∩ V = i}` by the (parameter-free) marginal mass of `{V = i}` and adds the
results with weights `p i`.

Weights are arbitrary real weights.  This is stronger than the paper's
probability weights, so each theorem below implies its probabilistic reading;
it also removes every normalisation side condition from the statements.

Main results (Evans--Frangakis 2023, Propositions 1 and 2 (i)):

* `strongAncillary_iff_stableAncillary` : Proposition 1;
* `stableAncillary_iff_minimalAncillary` : Proposition 2 (i).
-/

set_option linter.unusedSectionVars false

open Finset Classical
open scoped BigOperators

namespace VennDiagrams
namespace EF

universe u v w z

variable {Theta : Type u} {X : Type v}
variable [Fintype Theta] [Nonempty Theta] [Fintype X] [Nonempty X]

/-! ## Fibres and the bridge between `inducedPMF` and event masses -/

/-- The fibre of a statistic at a value, as a finite event.  Defined through
`Classical.decide`, so it does not depend on the ambient `DecidableEq`
instance. -/
noncomputable def fib {Y : Type w} (A : X → Y) (a : Y) : Finset X := by
  classical
  exact univ.filter (fun x ↦ A x = a)

@[simp] theorem mem_fib {Y : Type w} (A : X → Y) (a : Y) (x : X) :
    x ∈ fib A a ↔ A x = a := by
  classical
  simp [fib]

theorem inducedPMF_eq_eventMass {Y : Type w} (E : FiniteModel Theta X) (A : X → Y)
    (theta : Theta) (a : Y) :
    inducedPMF E A theta a = ReducedStable.eventMass E theta (fib A a) := by
  classical
  simp [inducedPMF, ReducedStable.eventMass, fib]

/-- A statistic is ancillary exactly when all its fibres are ancillary events. -/
theorem ancillary_iff_eventMass_fib {Y : Type w} (E : FiniteModel Theta X) (A : X → Y) :
    Ancillary E A ↔
      ∀ theta psi a, ReducedStable.eventMass E theta (fib A a) =
        ReducedStable.eventMass E psi (fib A a) := by
  classical
  simp only [Ancillary, inducedPMF_eq_eventMass]

/-- Fibres of the pair statistic are intersections of the two fibres. -/
theorem fib_pair {Y : Type w} {Z : Type z} (U : X → Y) (A : X → Z) (b : Y) (a : Z) :
    fib (fun x ↦ (U x, A x)) (b, a) = fib U b ∩ fib A a := by
  classical
  ext x
  simp [fib]

/-- Pair ancillarity in fibre-mass form. -/
theorem ancillary_pair_iff {Y : Type w} {Z : Type z}
    (E : FiniteModel Theta X) (U : X → Y) (A : X → Z) :
    Ancillary E (fun x ↦ (U x, A x)) ↔
      ∀ theta psi b a,
        ReducedStable.eventMass E theta (fib U b ∩ fib A a) =
          ReducedStable.eventMass E psi (fib U b ∩ fib A a) := by
  classical
  rw [ancillary_iff_eventMass_fib]
  constructor
  · intro h theta psi b a
    rw [← fib_pair U A b a]
    exact h theta psi (b, a)
  · intro h theta psi ba
    obtain ⟨b, a⟩ := ba
    rw [fib_pair]
    exact h theta psi b a

/-! ## The mixture `∑ i, p i • M|_{A = i}` and the ancillarity notions -/

/-- The mass of `s` under the mixture `∑ a, p a • M|_{A = a}`, i.e. under the
model obtained by replacing the marginal distribution of `A` by the weights
`p`. -/
noncomputable def mixtureMass (E : FiniteModel Theta X) {Z : Type w} [Fintype Z]
    (A : X → Z) (p : Z → ℝ) (theta : Theta) (s : Finset X) : ℝ :=
  ∑ a, p a * (ReducedStable.eventMass E theta (s ∩ fib A a) /
    ReducedStable.eventMass E theta (fib A a))

theorem mixtureMass_eq_reweightedEventMass (E : FiniteModel Theta X)
    {Z : Type w} [Fintype Z] (A : X → Z) (p : Z → ℝ) (theta : Theta)
    (s : Finset X) :
    mixtureMass E A p theta s = ReducedStable.reweightedEventMass E A p theta s := by
  classical
  simp [mixtureMass, ReducedStable.reweightedEventMass, fib]

/-- An event has parameter-free mass in the mixture `∑ a, p a • M|_{A = a}`. -/
def InMixture (E : FiniteModel Theta X) {Z : Type w} [Fintype Z]
    (s : Finset X) (A : X → Z) (p : Z → ℝ) : Prop :=
  ∀ theta psi, mixtureMass E A p theta s = mixtureMass E A p psi s

/-- Evans--Frangakis stable ancillary: ancillary, and ancillary in every
mixture obtained by reweighting the marginal distribution of any ancillary
statistic. -/
def StableAncillary (E : FiniteModel Theta X) {Y : Type w} (U : X → Y) : Prop :=
  Ancillary E U ∧
    ∀ (Z : Type w) [Fintype Z] (A : X → Z), Ancillary E A → ∀ p : Z → ℝ,
      ∀ b : Y, InMixture E (fib U b) A p

/-- Evans--Frangakis strong ancillary: ancillary, and every ancillary statistic
stays ancillary in every mixture obtained by reweighting the marginal
distribution of `U`. -/
def StrongAncillary (E : FiniteModel Theta X) {Y : Type w} [Fintype Y]
    (U : X → Y) : Prop :=
  Ancillary E U ∧
    ∀ (Z : Type w) [Fintype Z] (A : X → Z), Ancillary E A → ∀ p : Y → ℝ,
      ∀ a : Z, InMixture E (fib A a) U p

/-- Basu's minimal ancillary in fibre form: ancillary, and ancillary jointly
with every ancillary statistic. -/
def MinimalAncillary (E : FiniteModel Theta X) {Y : Type w} (U : X → Y) : Prop :=
  Ancillary E U ∧
    ∀ (Z : Type w) [Fintype Z] (A : X → Z), Ancillary E A →
      Ancillary E (fun x ↦ (U x, A x))

/-! ## Elementary real and finite-sum algebra -/

/-- Division by a denominator that dominates a nonnegative numerator can be
undone even at zero: `a = a / b * b` when `0 ≤ a ≤ b`. -/
theorem eq_div_mul_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a = a / b * b := by
  rcases eq_or_lt_of_le (le_trans ha hab) with hb | hb
  · rw [← hb] at hab ⊢
    have h0 : a = 0 := le_antisymm hab ha
    simp [h0]
  · exact (div_mul_cancel₀ a hb.ne').symm

/-- A point mass as a weighting of the components. -/
theorem mixtureMass_pointMass (E : FiniteModel Theta X) {Z : Type w} [Fintype Z]
    (A : X → Z) (a₀ : Z) (theta : Theta) (s : Finset X) :
    mixtureMass E A (fun a ↦ if a = a₀ then 1 else 0) theta s =
      ReducedStable.eventMass E theta (s ∩ fib A a₀) /
        ReducedStable.eventMass E theta (fib A a₀) := by
  classical
  unfold mixtureMass
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ a₀) h

/-- Masses of events are nonnegative. -/
theorem eventMass_nonneg' (E : FiniteModel Theta X) (theta : Theta) (s : Finset X) :
    0 ≤ ReducedStable.eventMass E theta s :=
  ReducedStable.eventMass_nonneg E theta s

/-- Masses shrink with the event. -/
theorem eventMass_mono' (E : FiniteModel Theta X) (theta : Theta) {s t : Finset X}
    (hst : s ⊆ t) :
    ReducedStable.eventMass E theta s ≤ ReducedStable.eventMass E theta t :=
  ReducedStable.eventMass_mono E theta hst

/-- Ancillary statistics have parameter-free fibre masses. -/
theorem eventMass_fib_of_ancillary (E : FiniteModel Theta X) {Z : Type w}
    {A : X → Z} (hA : Ancillary E A) (theta psi : Theta) (a : Z) :
    ReducedStable.eventMass E theta (fib A a) =
      ReducedStable.eventMass E psi (fib A a) :=
  (ancillary_iff_eventMass_fib E A).mp hA theta psi a

/-! ## The mixture is a probability model -/

/-- Mixture masses of a nonnegative weighting are nonnegative. -/
theorem mixtureMass_nonneg (E : FiniteModel Theta X) {Z : Type w} [Fintype Z]
    (A : X → Z) (p : Z → ℝ) (hp : ∀ a, 0 ≤ p a) (theta : Theta) (s : Finset X) :
    0 ≤ mixtureMass E A p theta s := by
  classical
  refine Finset.sum_nonneg ?_
  intro a _
  exact mul_nonneg (hp a)
    (div_nonneg (eventMass_nonneg' E theta _) (eventMass_nonneg' E theta _))

/-- With a weighting that only charges the components of positive mass, the
mixture is a probability model: the whole sample space has mass `∑ a, p a`.
This is the finite form of Evans--Frangakis' `M = ∑ i, P_U({i}) M|_{U=i}`. -/
theorem mixtureMass_univ_eq_sum (E : FiniteModel Theta X) {Z : Type w} [Fintype Z]
    (A : X → Z) (p : Z → ℝ)
    (hpos : ∀ a, p a ≠ 0 → 0 < ReducedStable.eventMass E theta (fib A a)) :
    mixtureMass E A p theta univ = ∑ a, p a := by
  classical
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [Finset.univ_inter]
  by_cases h : ReducedStable.eventMass E theta (fib A a) = 0
  · have hp : p a = 0 := by
      by_contra hne
      exact absurd h (ne_of_gt (hpos a hne))
    simp [h, hp]
  · rw [div_self h, mul_one]

/-- A probability weighting gives a probability model. -/
theorem mixtureMass_univ_eq_one (E : FiniteModel Theta X) {Z : Type w} [Fintype Z]
    (A : X → Z) (p : Z → ℝ) (hsum : ∑ a, p a = 1)
    (hpos : ∀ a, p a ≠ 0 → 0 < ReducedStable.eventMass E theta (fib A a)) :
    mixtureMass E A p theta univ = 1 := by
  rw [mixtureMass_univ_eq_sum E A p hpos, hsum]

/-! ## The mixture as a genuine finite model

Evans--Frangakis define stability as ancillarity *in the mixture model*
`∑ a, p a • M|_{A = a}`.  The results above use parameter-freeness of the
mixture masses of events, which is the same condition once the mixture is
known to be a probability model.  This section constructs that model and
proves the bridge, so the ancillarity notions above are literally the paper's.
-/

/-- Event masses are additive on disjoint events. -/
theorem eventMass_union (E : FiniteModel Theta X) (theta : Theta) {s t : Finset X}
    (h : Disjoint s t) :
    ReducedStable.eventMass E theta (s ∪ t) =
      ReducedStable.eventMass E theta s + ReducedStable.eventMass E theta t :=
  Finset.sum_union h

/-- Mixture masses are additive on disjoint events. -/
theorem mixtureMass_union (E : FiniteModel Theta X) {Z : Type w} [Fintype Z]
    (A : X → Z) (p : Z → ℝ) (theta : Theta) {s t : Finset X} (h : Disjoint s t) :
    mixtureMass E A p theta (s ∪ t) =
      mixtureMass E A p theta s + mixtureMass E A p theta t := by
  classical
  unfold mixtureMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [Finset.union_inter_distrib_right,
    eventMass_union E theta (h.mono Finset.inter_subset_left Finset.inter_subset_left),
    add_div, mul_add]

/-- Mixture masses of events are sums of the mixture masses of their points. -/
theorem mixtureMass_eq_sum_singleton (E : FiniteModel Theta X) {Z : Type w}
    [Fintype Z] (A : X → Z) (p : Z → ℝ) (theta : Theta) (s : Finset X) :
    (∑ x ∈ s, mixtureMass E A p theta {x}) = mixtureMass E A p theta s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mixtureMass, ReducedStable.eventMass]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← mixtureMass_union E A p theta]
    · congr 1
    · exact Finset.disjoint_singleton_left.mpr ha

/-- The mixture model `∑ a, p a • M|_{A = a}` for a probability weighting that
only charges components of positive mass. -/
noncomputable def mixtureModel (E : FiniteModel Theta X) {Z : Type w} [Fintype Z]
    (A : X → Z) (p : Z → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (hpos : ∀ a, p a ≠ 0 → ∀ theta : Theta,
      0 < ReducedStable.eventMass E theta (fib A a)) :
    FiniteModel Theta X where
  pmf theta x := mixtureMass E A p theta {x}
  pmf_nonneg theta x := mixtureMass_nonneg E A p hp theta {x}
  pmf_sum_one theta := by
    rw [mixtureMass_eq_sum_singleton E A p theta univ,
      mixtureMass_univ_eq_one E A p hsum (fun a ha => hpos a ha theta)]

/-- The bridge: the induced mass of a statistic in the mixture model is the
mixture mass of its fibre. -/
theorem inducedPMF_mixtureModel (E : FiniteModel Theta X) {Z : Type w} [Fintype Z]
    (A : X → Z) (p : Z → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (hpos : ∀ a, p a ≠ 0 → ∀ theta : Theta,
      0 < ReducedStable.eventMass E theta (fib A a))
    {Y : Type w} (U : X → Y) (theta : Theta) (b : Y) :
    inducedPMF (mixtureModel E A p hp hsum hpos) U theta b =
      mixtureMass E A p theta (fib U b) := by
  classical
  unfold inducedPMF
  exact mixtureMass_eq_sum_singleton E A p theta (fib U b)

/-- Ancillarity in the mixture model is exactly parameter-freeness of the
mixture masses of the fibres. -/
theorem ancillary_mixtureModel_iff (E : FiniteModel Theta X) {Z : Type w}
    [Fintype Z] (A : X → Z) (p : Z → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hsum : ∑ a, p a = 1)
    (hpos : ∀ a, p a ≠ 0 → ∀ theta : Theta,
      0 < ReducedStable.eventMass E theta (fib A a))
    {Y : Type w} (U : X → Y) :
    Ancillary (mixtureModel E A p hp hsum hpos) U ↔
      ∀ theta psi b, mixtureMass E A p theta (fib U b) =
        mixtureMass E A p psi (fib U b) := by
  classical
  simp only [Ancillary, inducedPMF_mixtureModel E A p hp hsum hpos]

/-- Consequently `StableAncillary` gives exactly Evans--Frangakis' wording:
`U` is ancillary in every mixture model of the model over an ancillary
statistic, for every probability weighting supported on positive-mass
components.  (The definition of `StableAncillary` quantifies over *all* real
weights; probability weights are the special case used by the paper, and the
converse follows from the point masses used in
`minimalAncillary_of_stableAncillary`.) -/
theorem stableAncillary_ancillary_in_mixtureModel (E : FiniteModel Theta X)
    {Y : Type w} [Fintype Y] {U : X → Y} (hU : StableAncillary E U)
    {Z : Type w} [Fintype Z] {A : X → Z} (hA : Ancillary E A)
    (p : Z → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (hpos : ∀ a, p a ≠ 0 → ∀ theta : Theta,
      0 < ReducedStable.eventMass E theta (fib A a)) :
    Ancillary (mixtureModel E A p hp hsum hpos) U := by
  rw [ancillary_mixtureModel_iff]
  exact fun theta psi b => hU.2 Z A hA p b theta psi

/-! ## The four implications -/

/-- A minimal ancillary is stable: joint ancillarity of `(U, A)` makes every
conditional mass `θ ↦ P_θ(s | A = a)` parameter free, and the mixture is a
weighted sum of those. -/
theorem stableAncillary_of_minimalAncillary (E : FiniteModel Theta X)
    {Y : Type w} {U : X → Y} (hU : MinimalAncillary E U) :
    StableAncillary E U := by
  classical
  refine ⟨hU.1, ?_⟩
  intro Z _ A hA p b theta psi
  have hpair := (ancillary_pair_iff E U A).mp (hU.2 Z A hA)
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [hpair theta psi b a, eventMass_fib_of_ancillary E hA theta psi a]

/-- A stable ancillary is minimal: reweighting the ancillary `A` by the point
mass at `a` exhibits the conditional mass `P_θ(s | A = a)` as a mass in a
mixture, so it is parameter free; multiplying back by the parameter-free mass
of the fibre of `A` gives joint ancillarity. -/
theorem minimalAncillary_of_stableAncillary (E : FiniteModel Theta X)
    {Y : Type w} {U : X → Y} (hU : StableAncillary E U) :
    MinimalAncillary E U := by
  classical
  refine ⟨hU.1, ?_⟩
  intro Z _ A hA
  rw [ancillary_pair_iff]
  intro theta psi b a
  have hpm := hU.2 Z A hA (fun a' ↦ if a' = a then 1 else 0) b theta psi
  simp only [mixtureMass_pointMass] at hpm
  have hnumθ : ReducedStable.eventMass E theta (fib U b ∩ fib A a) =
      ReducedStable.eventMass E theta (fib U b ∩ fib A a) /
          ReducedStable.eventMass E theta (fib A a) *
        ReducedStable.eventMass E theta (fib A a) :=
    eq_div_mul_of_le (eventMass_nonneg' E theta _)
      (eventMass_mono' E theta Finset.inter_subset_right)
  have hnumψ : ReducedStable.eventMass E psi (fib U b ∩ fib A a) =
      ReducedStable.eventMass E theta (fib U b ∩ fib A a) /
          ReducedStable.eventMass E theta (fib A a) *
        ReducedStable.eventMass E psi (fib A a) := by
    rw [hpm]
    exact eq_div_mul_of_le (eventMass_nonneg' E psi _)
      (eventMass_mono' E psi Finset.inter_subset_right)
  rw [hnumθ, hnumψ, eventMass_fib_of_ancillary E hA theta psi a]

/-- A stable ancillary is strong: stability of `U` against the ancillary `A`
exhibits `P_θ(A = a | U = c)` as parameter free, hence so is every mixture
mass of a fibre of `A` over the mixture of `U`. -/
theorem strongAncillary_of_stableAncillary (E : FiniteModel Theta X)
    {Y : Type w} [Fintype Y] {U : X → Y} (hU : StableAncillary E U) :
    StrongAncillary E U := by
  classical
  refine ⟨hU.1, ?_⟩
  intro Z _ A hA p a theta psi
  refine Finset.sum_congr rfl ?_
  intro c _
  have hq : ReducedStable.eventMass E theta (fib U c ∩ fib A a) /
      ReducedStable.eventMass E theta (fib A a) =
      ReducedStable.eventMass E psi (fib U c ∩ fib A a) /
        ReducedStable.eventMass E psi (fib A a) := by
    have h := hU.2 Z A hA (fun a' ↦ if a' = a then 1 else 0) c theta psi
    simpa only [mixtureMass_pointMass] using h
  rw [Finset.inter_comm (fib A a) (fib U c)]
  have hnumθ : ReducedStable.eventMass E theta (fib U c ∩ fib A a) =
      ReducedStable.eventMass E theta (fib U c ∩ fib A a) /
          ReducedStable.eventMass E theta (fib A a) *
        ReducedStable.eventMass E theta (fib A a) :=
    eq_div_mul_of_le (eventMass_nonneg' E theta _)
      (eventMass_mono' E theta Finset.inter_subset_right)
  have hnumψ : ReducedStable.eventMass E psi (fib U c ∩ fib A a) =
      ReducedStable.eventMass E theta (fib U c ∩ fib A a) /
          ReducedStable.eventMass E theta (fib A a) *
        ReducedStable.eventMass E psi (fib A a) := by
    rw [hq]
    exact eq_div_mul_of_le (eventMass_nonneg' E psi _)
      (eventMass_mono' E psi Finset.inter_subset_right)
  rw [hnumθ, hnumψ, eventMass_fib_of_ancillary E hA theta psi a,
    eventMass_fib_of_ancillary E hU.1 theta psi c]

/-- A strong ancillary is stable, by the same conditional-mass computation read
in the other direction. -/
theorem stableAncillary_of_strongAncillary (E : FiniteModel Theta X)
    {Y : Type w} [Fintype Y] {U : X → Y} (hU : StrongAncillary E U) :
    StableAncillary E U := by
  classical
  refine ⟨hU.1, ?_⟩
  intro Z _ A hA p b theta psi
  refine Finset.sum_congr rfl ?_
  intro a _
  have hq : ReducedStable.eventMass E theta (fib A a ∩ fib U b) /
      ReducedStable.eventMass E theta (fib U b) =
      ReducedStable.eventMass E psi (fib A a ∩ fib U b) /
        ReducedStable.eventMass E psi (fib U b) := by
    have h := hU.2 Z A hA (fun c ↦ if c = b then 1 else 0) a theta psi
    simpa only [mixtureMass_pointMass] using h
  rw [Finset.inter_comm (fib U b) (fib A a)]
  have hnumθ : ReducedStable.eventMass E theta (fib A a ∩ fib U b) =
      ReducedStable.eventMass E theta (fib A a ∩ fib U b) /
          ReducedStable.eventMass E theta (fib U b) *
        ReducedStable.eventMass E theta (fib U b) :=
    eq_div_mul_of_le (eventMass_nonneg' E theta _)
      (eventMass_mono' E theta Finset.inter_subset_right)
  have hnumψ : ReducedStable.eventMass E psi (fib A a ∩ fib U b) =
      ReducedStable.eventMass E theta (fib A a ∩ fib U b) /
          ReducedStable.eventMass E theta (fib U b) *
        ReducedStable.eventMass E psi (fib U b) := by
    rw [hq]
    exact eq_div_mul_of_le (eventMass_nonneg' E psi _)
      (eventMass_mono' E psi Finset.inter_subset_right)
  rw [hnumθ, hnumψ, eventMass_fib_of_ancillary E hU.1 theta psi b,
    eventMass_fib_of_ancillary E hA theta psi a]

/-! ## Evans--Frangakis Propositions 1 and 2 (i) -/

/-- **Evans--Frangakis 2023, Proposition 1.**  A statistic is a strong
ancillary if and only if it is a stable ancillary. -/
theorem strongAncillary_iff_stableAncillary (E : FiniteModel Theta X)
    {Y : Type w} [Fintype Y] (U : X → Y) :
    StrongAncillary E U ↔ StableAncillary E U :=
  ⟨stableAncillary_of_strongAncillary E, strongAncillary_of_stableAncillary E⟩

/-- **Evans--Frangakis 2023, Proposition 2 (i).**  A statistic is a
stable/strong ancillary if and only if it is a minimal ancillary. -/
theorem stableAncillary_iff_minimalAncillary (E : FiniteModel Theta X)
    {Y : Type w} (U : X → Y) :
    StableAncillary E U ↔ MinimalAncillary E U :=
  ⟨minimalAncillary_of_stableAncillary E, stableAncillary_of_minimalAncillary E⟩

/-- The conjunction form of Propositions 1 and 2 (i). -/
theorem strongAncillary_iff_minimalAncillary (E : FiniteModel Theta X)
    {Y : Type w} [Fintype Y] (U : X → Y) :
    StrongAncillary E U ↔ MinimalAncillary E U :=
  (strongAncillary_iff_stableAncillary E U).trans
    (stableAncillary_iff_minimalAncillary E U)

end EF
end VennDiagrams
