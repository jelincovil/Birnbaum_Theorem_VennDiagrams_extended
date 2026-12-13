import Mathlib.Data.List.Chain
import VennDiagrams.S01_Relations

/-!
# m7 — Weak relations `S_W`, `C_W`, `H_W`: the abstract chain algebra

Sources.  J. E. Lincovil Curivil, *PhD thesis*, §3.2–3.3 (Lemmas 3.2, 3.3,
3.4 and Theorem 3.2) and Appendix A (Lemmas A.1, A.3 and the proofs of Lemma
3.2 and Theorem 3.2).  `attachments/…/PhD-Thesis-Jaime-Lincovil-2.pdf`.

This file isolates the **order-theoretic skeleton** underlying the weak
conditionality relation of §3.2–3.3, so that the concrete statistical work on
`S_W` (weak sufficiency) and `C_W` (weak conditionality) can be done elsewhere
and combined with it without duplication.

## The skeleton

The thesis builds `C_W ⊆ I × I` from mixture models with two components and
mixture probability `p_a = 1/2`: the pair `(E*, (a, x_a))`, `(E_a, x_a)` where
`E_a` is the `a`-th component of `E*`.  Because `p_a = 1/2` is a *known*
constant, the component is recovered from the mixture base at its observed
branch (`E_a(y) = 2 · E*((a, y))`).  Abstracting that: `C_W` is the
symmetrisation of a relation `up` ("`up c m`: `c` is the component base of the
mixture base `m` at its observed branch"), which is a **partial function**
(Lemma A.3(b) is exactly that determinism), and a *hierarchical conditional
chain* (§3.3) is a list whose consecutive entries are `up`-related in one
direction.  We write `weakCond up` for `C_W` and `SameChain up` for
"`i` and `j` are elements of one common chain" (`H_W ∪ Iid`, i.e. `H̄_W`);
`HW up` is the thesis's `H_W` on distinct elements.

## Results formalised here

* **Lemma 3.4 (`C̄_W = H̄_W`) by chain inclusion, without A.3(a)**
  (`eqvGen_sameChain_eq_eqvGen_weakCond`, `tree_lemma34`).  Every `C_W`-step is
  a two-element chain and every chain is a walk of `C_W`-steps; both inclusions
  are immediate.  Sharper, `EqvGen (SameChain R) = EqvGen R` holds for an
  **arbitrary** relation `R` (`eqvGen_sameChain_eq`).  Hence the thesis's route
  through Lemmas A.1/A.3 is not needed for this identity.
* **`G_{C_W} = G_{H_W}` for every codomain** (`preservingClass_sameChain_eq`),
  the "main consequence of Lemma 3.4" quoted in §3.3, together with the
  reduction of Theorem 3.2 (`theorem32_reduction`, `theorem32_with_H`).
* **Lemma 3.2(b)**, at the skeleton level: `C_W` and `H_W` are neither
  reflexive nor transitive (`weakCond_irrefl_of_irrefl`,
  `treeUp_weakCond_not_transitive`, `treeUp_HW_not_transitive`).
* **The inclusion half of Lemma 3.2(c)/(d)**: `C_W ⊆ L` gives `C̄_W ⊆ L`, with
  no use of A.3(a) (`closure_weakCond_le`).  The *strictness* `C̄_W ⊊ L` is
  **not** proved here.
* **Lemma A.3(a) is false.**  `a3a_iff` shows A.3(a) is exactly transitivity of
  `SameChain` on pairs with a common point, and `a3aHW_iff_sameChain_eq_eqvGen`
  shows it is **equivalent to `H_W = C̄_W`**.  Since Lemma 3.4 gives
  `closure(H_W) = closure(C_W)`, A.3(a) says precisely that no closure step is
  needed — which is exactly what Appendix A uses to pass from
  `(I⁰, I⁰⁰) ∉ H_W` to `(I⁰, I⁰⁰) ∉ C̄_W` and hence to `C̄_W ⊊ L`.
  `not_a3a_treeUp` / `not_a3aHW_treeUp` refute it, and `tree_HW_ne_eqvGen`
  exhibits the failure of `H_W = C̄_W` in a relation where Lemma A.3(b)
  (`treeUp_functional`) *does* hold — so A.3(b) does not imply A.3(a).
* **The concrete skeleton**: `treeUp` on words over `Bool` is the binary
  nesting tree of Figure 3.3(a) (the chains (3.1)–(3.2) of §3.3); the two
  branches `[false]`, `[true]` of the root are distinct super-mixtures of one
  component, are joined by `C_W`, and are not in a common chain
  (`treeUp_two_mixtures`, `not_sameChain_branches`, `tree_closure_joins_not_chain`).

## What is not claimed

`S_W ⊆ S`, `C_W ⊆ L`, `S_W ∪ C_W`-to-`L` closure (Theorem 3.2) and the
strictness `C̄_W ⊊ L` are *statistical* statements; they are not proved in this
file and are only assumed where an explicit hypothesis says so.  No statement
about `SC_red`, about `S ≺ SC_red ≺ L`, or about the current repository
discrepancy `SC_red ⊄ C` is made here.  `A3aStatement`/`A3aStateHW` occur only
as refuted propositions, never as hypotheses of a theorem about `C_W`.

## Build

```
export PATH="$HOME/.elan/bin:$PATH"
cd <repo>
lake env lean .ultramath/smxgt2vqg/m7/WeakChainCore.lean
```

Axiom audit: `AxiomAudit.lean` (only `propext`, `Classical.choice`,
`Quot.sound`).
-/

open List

namespace VennDiagrams
namespace WeakChain

universe u v w

variable {α : Type u}

/-! ## Chains and the relation `H_W` -/

/-- `H_W`-skeleton: `x` and `y` are elements of one common `up`-chain.
Adjoining the identity gives the thesis's `H̄_W`; without it, `SameChain` is
`H_W ∪ Iid`. -/
def SameChain (up : α → α → Prop) (x y : α) : Prop :=
  ∃ l : List α, l.IsChain up ∧ x ∈ l ∧ y ∈ l

theorem sameChain_refl (up : α → α → Prop) (x : α) : SameChain up x x :=
  ⟨[x], List.isChain_singleton x, by simp, by simp⟩

theorem sameChain_symm {up : α → α → Prop} {x y : α} (h : SameChain up x y) :
    SameChain up y x := by
  obtain ⟨l, hl, hx, hy⟩ := h
  exact ⟨l, hl, hy, hx⟩

/-- A single `up`-step is a two-element chain. -/
theorem sameChain_of_rel {up : α → α → Prop} {x y : α} (h : up x y) :
    SameChain up x y :=
  ⟨[x, y], List.isChain_pair.mpr h, by simp, by simp⟩

theorem sameChain_of_rel' {up : α → α → Prop} {x y : α} (h : up x y) :
    SameChain up y x :=
  sameChain_symm (sameChain_of_rel h)

/-- Every two elements of an `up`-chain are identified by the equivalence
closure of `up`: a chain is a walk of `up`-steps. -/
theorem eqvGen_of_mem_isChain_aux {up : α → α → Prop} (l : List α) :
    l.IsChain up → ∀ {p q : α}, p ∈ l → q ∈ l → Relation.EqvGen up p q := by
  induction l with
  | nil => intro _ p q hp; simp at hp
  | cons a t ih =>
      intro h p q hp hq
      cases t with
      | nil =>
          rw [List.mem_singleton] at hp hq
          rw [hp, hq]
          exact Relation.EqvGen.refl a
      | cons b l' =>
          have hab : up a b := h.rel
          have htail : List.IsChain up (b :: l') := h.tail
          rw [List.mem_cons] at hp hq
          rcases hp with hp | hp <;> rcases hq with hq | hq
          · rw [hp, hq]; exact Relation.EqvGen.refl a
          · rw [hp]
            exact Relation.EqvGen.trans a b q (Relation.EqvGen.rel a b hab)
              (ih htail (by simp) hq)
          · rw [hq]
            exact Relation.EqvGen.trans p b a (ih htail hp (by simp))
              (Relation.EqvGen.symm a b (Relation.EqvGen.rel a b hab))
          · exact ih htail hp hq

theorem eqvGen_of_mem_isChain {up : α → α → Prop} {l : List α} (h : l.IsChain up)
    {p q : α} (hp : p ∈ l) (hq : q ∈ l) : Relation.EqvGen up p q :=
  eqvGen_of_mem_isChain_aux l h hp hq

/-! ## Lemma 3.4: `closure(H_W) = closure(C_W)` by chain inclusion alone

The thesis proves Lemma 3.4 (`C̄_W = H̄_W`) through Lemmas A.1 and A.3.  At the
skeleton level the identity is a two-line chain inclusion and needs neither:
every `C_W`-step is a two-element `up`-chain, and every `up`-chain is a walk of
`C_W`-steps.  We state it in the sharpest generality, for an arbitrary
relation. -/

theorem isChain_imp {up R : α → α → Prop} (himp : ∀ a b, up a b → R a b) {l : List α}
    (h : l.IsChain up) : l.IsChain R := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  exact himp _ _ (h i hi)

theorem eqvGen_of_mem_isChain_of_imp {up R : α → α → Prop}
    (himp : ∀ a b, up a b → R a b) {l : List α} (h : l.IsChain up)
    {p q : α} (hp : p ∈ l) (hq : q ∈ l) : Relation.EqvGen R p q :=
  eqvGen_of_mem_isChain (isChain_imp himp h) hp hq

/-- Any `up`-chain identifies its endpoints in the equivalence closure of `up`. -/
theorem sameChain_le_eqvGen (up : α → α → Prop) :
    SameChain up ≤ Relation.EqvGen up := by
  intro x y h
  obtain ⟨l, hl, hx, hy⟩ := h
  exact eqvGen_of_mem_isChain hl hx hy

/-- `EqvGen (SameChain R) = EqvGen R` for an **arbitrary** relation `R`. -/
theorem eqvGen_sameChain_eq (up : α → α → Prop) :
    Relation.EqvGen (SameChain up) = Relation.EqvGen up := by
  refine le_antisymm (equivalenceClosure_minimal (Relation.EqvGen.is_equivalence up)
    (sameChain_le_eqvGen up)) ?_
  exact Relation.EqvGen.mono (fun x y h => sameChain_of_rel h)

/-- The thesis's `C_W`: the symmetrization of the reduction `up`
("`(E*, (a, x_a))` is weak-conditionally related to its `a`-th component"). -/
def weakCond (up : α → α → Prop) (x y : α) : Prop :=
  up x y ∨ up y x

theorem sameChain_of_weakCond {up : α → α → Prop} {x y : α} (h : weakCond up x y) :
    SameChain up x y := by
  rcases h with h | h
  · exact sameChain_of_rel h
  · exact sameChain_of_rel' h

theorem weakCond_of_rel {up : α → α → Prop} {x y : α} (h : up x y) :
    weakCond up x y :=
  Or.inl h

theorem weakCond_symm {up : α → α → Prop} {x y : α} (h : weakCond up x y) :
    weakCond up y x :=
  h.symm

/-- **Lemma 3.4 (thesis §3.3), chain-inclusion proof.**  With `C_W` the
symmetrization of the deterministic reduction `up` and `H_W` the "same
hierarchical chain" relation, `closure(C_W) = closure(H_W)`.

Neither Lemma A.1 nor Lemma A.3(a) is used: the two inclusions are
`weakCond up ⊆ SameChain up` (a `C_W`-step is a two-element chain) and
`SameChain up ⊆ EqvGen (weakCond up)` (a chain is a walk of `C_W`-steps). -/
theorem eqvGen_sameChain_eq_eqvGen_weakCond (up : α → α → Prop) :
    Relation.EqvGen (SameChain up) = Relation.EqvGen (weakCond up) := by
  rw [eqvGen_sameChain_eq]
  refine le_antisymm (Relation.EqvGen.mono (fun x y h => weakCond_of_rel h)) ?_
  apply equivalenceClosure_minimal (Relation.EqvGen.is_equivalence up)
  intro x y h
  rcases h with h | h
  · exact Relation.EqvGen.rel x y h
  · exact Relation.EqvGen.symm y x (Relation.EqvGen.rel y x h)

/-- Procedure-level form of Lemma 3.4: `G_{C_W} = G_{H_W}` for every codomain
(thesis: "the main consequence of Lemma 3.4 is the equality `G_{C_W} = G_{H̄_W}`"). -/
theorem preservingClass_sameChain_eq (A : Type v) (up : α → α → Prop) :
    preservingClass A (SameChain up) = preservingClass A (weakCond up) :=
  calc preservingClass A (SameChain up)
      = preservingClass A (Relation.EqvGen (SameChain up)) :=
        preservingClass_equivalenceClosure _
    _ = preservingClass A (Relation.EqvGen (weakCond up)) := by
        rw [eqvGen_sameChain_eq_eqvGen_weakCond]
    _ = preservingClass A (weakCond up) :=
        (preservingClass_equivalenceClosure _).symm

/-! ## The inclusion half of Lemma 3.2(c) and (d), without A.3(a)

`C_W ⊆ L` holds because the mixture weights are *known* (`p_a = 1/2`): the
likelihood of the mixture base at its realised branch is `p_a` times the
likelihood of the component, hence proportional to it.  Consequently
`C̄_W ⊆ L` purely by minimality of the equivalence closure.  Strictness
(`C̄_W ⊊ L`) is *not* asserted here; Appendix A derives it from Lemma A.3(a),
which we refute below. -/

/-- If every `up`-step is an `L`-step and `L` is symmetric, then
`closure(C_W) ⊆ L`. -/
theorem closure_weakCond_le {up Lrel : α → α → Prop}
    (hL : Equivalence Lrel) (hup : ∀ a b, up a b → Lrel a b) :
    Relation.EqvGen (weakCond up) ≤ Lrel := by
  apply equivalenceClosure_minimal hL
  intro x y h
  rcases h with h | h
  · exact hup _ _ h
  · exact hL.2 (hup _ _ h)

/-! ## Appendix A, Lemma A.3: (b) is determinism, (a) is false -/

/-- Appendix A, Lemma A.3(a) at the skeleton level: if `i₁ ≠ i₂` are not in a
common chain, then two chains through `i₁` and `i₂` cannot meet. -/
def A3aStatement (up : α → α → Prop) : Prop :=
  ∀ i₁ i₂ i₃ i₄ : α, i₁ ≠ i₂ → ¬ SameChain up i₁ i₂ →
    SameChain up i₁ i₃ → SameChain up i₂ i₄ → i₃ ≠ i₄

/-- **The exact content of A.3(a)**: `SameChain` is transitive on pairs that
have a common point.  (Equivalently: `H_W` is already an equivalence relation
on each `C_W`-component.) -/
theorem a3a_iff (up : α → α → Prop) :
    A3aStatement up ↔ ∀ i₁ i₂ i₃ : α, i₁ ≠ i₂ → SameChain up i₁ i₃ →
      SameChain up i₂ i₃ → SameChain up i₁ i₂ := by
  constructor
  · intro h i₁ i₂ i₃ hne h₁ h₂
    by_contra hnn
    exact h i₁ i₂ i₃ i₃ hne hnn h₁ h₂ rfl
  · rintro h i₁ i₂ i₃ i₄ hne hnn h₁ h₂ rfl
    exact hnn (h i₁ i₂ i₃ hne h₁ h₂)

/-- **A.3(a) is refuted** by the configuration of Figure 3.3(a): two distinct
mixtures of one common component, not themselves in a common chain.  This is
exactly the situation `I₀ C← I₁† C← I₂†`, `I₀ C← I₁* C← I₂*` of the thesis
(equations (3.1)–(3.2) of §3.3, with `E₁⁰ = E₂⁰`). -/
theorem not_a3a_of_two_mixtures {up : α → α → Prop} {c x y : α}
    (hx : up c x) (hy : up c y) (hne : x ≠ y) (hinc : ¬ SameChain up x y) :
    ¬ A3aStatement up := by
  intro h
  exact hinc (((a3a_iff up).mp h) x y c hne (sameChain_of_rel' hx) (sameChain_of_rel' hy))

/-! ### The faithful form: `H_W` on *distinct* elements -/

/-- The thesis's `H_W`: `x` and `y` are **distinct** elements of one common
hierarchical conditional chain.  (`SameChain` is `H_W ∪ Iid`, the thesis's
`H̄_W`.) -/
def HW (up : α → α → Prop) (x y : α) : Prop := SameChain up x y ∧ x ≠ y

theorem hw_imp_sameChain {up : α → α → Prop} {x y : α} (h : HW up x y) :
    SameChain up x y := h.1

theorem hw_symm {up : α → α → Prop} {x y : α} (h : HW up x y) : HW up y x :=
  ⟨sameChain_symm h.1, h.2.symm⟩

theorem not_hw_self (up : α → α → Prop) (x : α) : ¬ HW up x x := fun h => h.2 rfl

/-- Appendix A, Lemma A.3(a) exactly as stated in the thesis, with `H_W`. -/
def A3aStateHW (up : α → α → Prop) : Prop :=
  ∀ i₁ i₂ i₃ i₄ : α, i₁ ≠ i₂ → ¬ HW up i₁ i₂ →
    HW up i₁ i₃ → HW up i₂ i₄ → i₃ ≠ i₄

/-- The exact content of A.3(a) in its own (`H_W`) form: `H_W` is transitive on
pairs that have a common point. -/
theorem a3aHW_iff (up : α → α → Prop) :
    A3aStateHW up ↔ ∀ i₁ i₂ i₃ : α, i₁ ≠ i₂ → HW up i₁ i₃ → HW up i₂ i₃ →
      HW up i₁ i₂ := by
  constructor
  · intro h i₁ i₂ i₃ hne h₁ h₂
    by_contra hnn
    exact absurd rfl (h i₁ i₂ i₃ i₃ hne hnn h₁ h₂)
  · rintro h i₁ i₂ i₃ i₄ hne hnn h₁ h₂ rfl
    exact hnn (h i₁ i₂ i₃ hne h₁ h₂)

/-- The `H_W` form and the `H̄_W` form of A.3(a) agree. -/
theorem a3aHW_iff_a3a (up : α → α → Prop) :
    A3aStateHW up ↔ A3aStatement up := by
  constructor
  · intro h
    rw [a3a_iff]
    have hconv : ∀ i₁ i₂ i₃ : α, i₁ ≠ i₂ → HW up i₁ i₃ → HW up i₂ i₃ → HW up i₁ i₂ :=
      (a3aHW_iff up).mp h
    intro i₁ i₂ i₃ hne h₁ h₂
    by_cases h31 : i₁ = i₃
    · rw [← h31] at h₂
      exact sameChain_symm h₂
    · by_cases h32 : i₂ = i₃
      · rw [← h32] at h₁
        exact h₁
      · exact (hconv i₁ i₂ i₃ hne ⟨h₁, h31⟩ ⟨h₂, h32⟩).1
  · intro h i₁ i₂ i₃ i₄ hne hnn h₁ h₂
    exact h i₁ i₂ i₃ i₄ hne (fun hs => hnn ⟨hs, hne⟩) h₁.1 h₂.1

/-- **What A.3(a) really says.**  A.3(a) is *equivalent* to `H_W` being already
closed, i.e. to `H_W = closure(C_W)`.  Since Lemma 3.4 gives
`closure(H_W) = closure(C_W)`, A.3(a) says exactly that no further closure step
is needed — which is what Appendix A uses to conclude `(I⁰, I⁰⁰) ∉ C̄_W` from
`(I⁰, I⁰⁰) ∉ H_W`, and hence `C̄_W ⊊ L`.

In the nesting tree this fails (`tree_HW_ne_eqvGen` below), so the thesis's
route to the strictness in Lemma 3.2(c) is not available in this generality. -/
theorem a3aHW_iff_sameChain_eq_eqvGen (up : α → α → Prop) :
    A3aStateHW up ↔ SameChain up = Relation.EqvGen (weakCond up) := by
  constructor
  · intro h
    have hconvHW := (a3aHW_iff up).mp h
    have hconvS : ∀ i₁ i₂ i₃ : α, i₁ ≠ i₂ → SameChain up i₁ i₃ → SameChain up i₂ i₃ →
        SameChain up i₁ i₂ := by
      intro i₁ i₂ i₃ hne h₁ h₂
      by_cases h31 : i₁ = i₃
      · rw [← h31] at h₂
        exact sameChain_symm h₂
      · by_cases h32 : i₂ = i₃
        · rw [← h32] at h₁
          exact h₁
        · exact (hconvHW i₁ i₂ i₃ hne ⟨h₁, h31⟩ ⟨h₂, h32⟩).1
    have hrefl : ∀ x, SameChain up x x := sameChain_refl up
    have hsymm : ∀ x y, SameChain up x y → SameChain up y x := fun x y => sameChain_symm
    have htrans : ∀ x y z, SameChain up x y → SameChain up y z → SameChain up x z := by
      intro x y z hxy hyz
      by_cases hxz : x = z
      · rw [hxz]; exact hrefl z
      · exact hconvS x z y hxz hxy (sameChain_symm hyz)
    have hequiv : Equivalence (SameChain up) := by
      refine ⟨hrefl, ?_, ?_⟩
      · intro x y h
        exact sameChain_symm h
      · intro x y z hxy hyz
        exact htrans x y z hxy hyz
    refine le_antisymm ?_ (equivalenceClosure_minimal hequiv (fun x y h => sameChain_of_weakCond h))
    calc SameChain up ≤ Relation.EqvGen (SameChain up) :=
          fun x y h => Relation.EqvGen.rel x y h
      _ = Relation.EqvGen (weakCond up) := eqvGen_sameChain_eq_eqvGen_weakCond up
  · intro h
    rw [a3aHW_iff]
    intro i₁ i₂ i₃ hne h₁ h₂
    have a : Relation.EqvGen (weakCond up) i₁ i₃ := by rw [← h]; exact h₁.1
    have b : Relation.EqvGen (weakCond up) i₂ i₃ := by rw [← h]; exact h₂.1
    have h1 : SameChain up i₁ i₂ := by
      rw [h]
      exact Relation.EqvGen.trans i₁ i₃ i₂ a (Relation.EqvGen.symm i₂ i₃ b)
    exact ⟨h1, hne⟩

/-- Appendix A, Lemma A.3(b), at the skeleton level: the component of a mixture
base is *determined* by that base (weight `1/2` is known), so the two branches
of a peak cannot reach different components. -/
theorem a3b_of_functional {up : α → α → Prop}
    (hfun : ∀ a b c : α, up a b → up c b → a = c) {i j k : α}
    (hij : up i j) (hkj : up k j) : i = k :=
  hfun i j k hij hkj

/-! ## A second discrepancy: equation (3.3) of §3.3

Equation (3.3) rewrites the class of a non-mixture base `I₀` modulo `H̄_W` as
`{I* : I* = I₀ or (I₀, I*) ∈ H_W}`.  The inclusion `⊆` of the right-hand side
into `C̄_W` is immediate (`SameChain up ⊆ EqvGen (weakCond up)`), but the
equality fails as soon as one mixture base has two distinct components that are
not in a common chain — the generic case, since `C_W` is not injective.  The
extra element is the *other* component of a mixture of `I₀`: it is
`C_W`-connected to `I₀` through that mixture, yet it is neither `I₀` nor
`H_W`-related to it. -/

theorem sameChain_le_eqvGen_weakCond (up : α → α → Prop) :
    SameChain up ≤ Relation.EqvGen (weakCond up) := by
  rw [← eqvGen_sameChain_eq_eqvGen_weakCond]
  exact fun x y h => Relation.EqvGen.rel x y h

/-- Equation (3.3) of §3.3, as an equality, is false: the `C̄_W`-class of the
non-mixture base `c₁` contains `c₂`, a different component of one of its
mixtures, and `c₂` is neither `c₁` nor in `H_W` with `c₁`. -/
theorem eq33_false {up : α → α → Prop} {c₁ c₂ m : α} (h₁ : up c₁ m) (h₂ : up c₂ m)
    (hne : c₁ ≠ c₂) (hnot : ¬ SameChain up c₁ c₂) :
    Relation.EqvGen (weakCond up) c₁ c₂ ∧ c₁ ≠ c₂ ∧ ¬ SameChain up c₁ c₂ :=
  ⟨Relation.EqvGen.trans c₁ m c₂ (Relation.EqvGen.rel c₁ m (Or.inl h₁))
    (Relation.EqvGen.rel m c₂ (Or.inr h₂)), hne, hnot⟩

/-! ## Nesting relations: the transitive case -/

theorem pairwise_of_isChain_of_trans_aux {up : α → α → Prop}
    (htrans : ∀ a b c : α, up a b → up b c → up a c) (l : List α) :
    l.IsChain up → l.Pairwise up := by
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a t ih =>
      intro h
      cases t with
      | nil => exact List.pairwise_singleton up a
      | cons b l' =>
          rw [List.pairwise_cons]
          have htail : (b :: l').IsChain up := h.tail
          have hrel : up a b := h.rel
          have hpb : (b :: l').Pairwise up := ih htail
          refine ⟨?_, hpb⟩
          intro y hy
          rcases List.mem_cons.mp hy with hyb | hy'
          · rw [hyb]; exact hrel
          · exact htrans a b y hrel ((List.pairwise_cons.mp hpb).1 y hy')

/-- For a **transitive** reduction `up` the chains have no new endpoints: a
common chain is the same as a single step (or equality).  This is why A.3(a)
looks plausible: it holds for the *transitive closure* of `C_W`, not for
`C_W` itself. -/
theorem sameChain_iff_of_trans {up : α → α → Prop}
    (htrans : ∀ a b c : α, up a b → up b c → up a c) {x y : α} :
    SameChain up x y ↔ x = y ∨ up x y ∨ up y x := by
  constructor
  · rintro ⟨l, hl, hx, hy⟩
    have hpw : l.Pairwise up := pairwise_of_isChain_of_trans_aux htrans l hl
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.mp hy
    rcases Nat.lt_trichotomy i j with hij | hij | hji
    · right; left
      have h : up l[i] l[j] := (List.pairwise_iff_getElem.mp hpw) i j hi hj hij
      rwa [hix, hjy] at h
    · left
      rw [← hix, ← hjy]
      simp [hij]
    · right; right
      have h : up l[j] l[i] := (List.pairwise_iff_getElem.mp hpw) j i hj hi hji
      rwa [hix, hjy] at h
  · intro h
    rcases h with rfl | h | h
    · exact sameChain_refl up x
    · exact sameChain_of_rel h
    · exact sameChain_of_rel' h

/-! ## Theorem 3.2 at the skeleton level

Theorem 3.2 reads `G_L = G_{S_W} ∩ G_{C_W}`.  The whole content of the
`G`-algebra is the relation identity `closure(S_W ∪ C_W) = L`
(Lemma A.5 of the manuscript: `G_D = G_{closure D}`); we state the reduction
and its `H_W` form, which is the thesis's reformulated WCP. -/

/-- Theorem 3.2, abstract reduction: from `closure(S_W ∪ C_W) = L` the
procedure classes satisfy `G_L = G_{C_W} ∩ G_{S_W}` for **every** codomain. -/
theorem theorem32_reduction {SW CW : α → α → Prop} {Lrel : α → α → Prop}
    (h : Relation.EqvGen (fun x y => CW x y ∨ SW x y) = Lrel) (A : Type v) :
    preservingClass A Lrel = preservingClass A CW ∩ preservingClass A SW :=
  joint_preserving_eq_likelihood_preserving h

/-- Theorem 3.2 with the reformulated WCP: by Lemma 3.4, `C_W` may be replaced
by `H_W` in the statement of the theorem. -/
theorem theorem32_with_H {SW : α → α → Prop} {up : α → α → Prop} {Lrel : α → α → Prop}
    (h : Relation.EqvGen (fun x y => weakCond up x y ∨ SW x y) = Lrel) (A : Type v) :
    preservingClass A Lrel = preservingClass A (SameChain up) ∩ preservingClass A SW := by
  rw [theorem32_reduction h A, preservingClass_sameChain_eq]

/-! ## The binary nesting tree: a concrete skeleton in which A.3(a) fails

`TreePoint` codes a super-mixture base by the word of branch labels leading to
it from a root component base; `treeUp c m` says that `m` is the mixture base
obtained by taking one further branch, which is exactly the reduction used for
`C_W`.  This is the tree of Figure 3.3(a) of the thesis. -/

/-- A point of the nesting tree: the word of branches from the root component. -/
abbrev TreePoint := List Bool

/-- `treeUp c m`: `m` is the base of a super-mixture whose `c`-branch was
realised (`false` = first component, `true` = second component). -/
def treeUp (c m : TreePoint) : Prop := m = c ++ [false] ∨ m = c ++ [true]

/-- The reduction is deterministic — Appendix A, Lemma A.3(b) holds, because the
mixture weight `1/2` is known. -/
theorem treeUp_functional : ∀ a b c : TreePoint, treeUp a b → treeUp c b → a = c := by
  intro a b c hab hcb
  rcases hab with hab | hab <;> rcases hcb with hcb | hcb
  · exact List.append_cancel_right (hab.symm.trans hcb)
  · exact absurd (congrArg (fun l : List Bool => l.getLast?) (hab.symm.trans hcb)) (by simp)
  · exact absurd (congrArg (fun l : List Bool => l.getLast?) (hab.symm.trans hcb)) (by simp)
  · exact List.append_cancel_right (hab.symm.trans hcb)

theorem treeUp_prefix {c m : TreePoint} (h : treeUp c m) : c <+: m := by
  rcases h with h | h
  · rw [h]; exact List.prefix_append c [false]
  · rw [h]; exact List.prefix_append c [true]

theorem isChain_prefix_of_treeUp {l : List TreePoint} (h : l.IsChain treeUp) :
    l.IsChain (· <+: ·) := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  exact treeUp_prefix (h i hi)

theorem pairwise_prefix_of_treeUp {l : List TreePoint} (h : l.IsChain treeUp) :
    l.Pairwise (fun a b : TreePoint => a <+: b) :=
  pairwise_of_isChain_of_trans_aux (up := fun a b : TreePoint => a <+: b)
    (fun _ _ _ hab hbc => List.IsPrefix.trans hab hbc) l (isChain_prefix_of_treeUp h)

theorem prefix_comparable_of_pairwise {l : List TreePoint}
    (hpw : l.Pairwise (fun a b : TreePoint => a <+: b))
    {p q : TreePoint} (hp : p ∈ l) (hq : q ∈ l) : p <+: q ∨ q <+: p := by
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.mp hq
  rcases Nat.lt_trichotomy i j with hij | hij | hji
  · left
    have h : l[i] <+: l[j] := (List.pairwise_iff_getElem.mp hpw) i j hi hj hij
    rwa [hix, hjy] at h
  · left
    rw [← hix, ← hjy]
    simp [hij]
  · right
    have h : l[j] <+: l[i] := (List.pairwise_iff_getElem.mp hpw) j i hj hi hji
    rwa [hix, hjy] at h

/-- Elements of one chain are prefix-comparable, so the two branches `[false]`
and `[true]` of the root component are never in a common chain. -/
theorem not_sameChain_branches : ¬ SameChain treeUp [false] [true] := by
  rintro ⟨l, hl, hx, hy⟩
  have hcomp := prefix_comparable_of_pairwise (pairwise_prefix_of_treeUp hl) hx hy
  rcases hcomp with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- Two distinct super-mixtures of one common component: the configuration of
Figure 3.3(a), equations (3.1)–(3.2) of §3.3. -/
theorem treeUp_two_mixtures :
    treeUp [] [false] ∧ treeUp [] [true] ∧ ([false] : TreePoint) ≠ [true] ∧
      ¬ SameChain treeUp [false] [true] := by
  refine ⟨Or.inl rfl, Or.inr rfl, ?_, not_sameChain_branches⟩
  decide

/-- **Appendix A, Lemma A.3(a) fails** in the nesting tree. -/
theorem not_a3a_treeUp : ¬ A3aStatement treeUp :=
  not_a3a_of_two_mixtures (up := treeUp) (c := ([] : TreePoint)) (x := [false]) (y := [true])
    (Or.inl rfl) (Or.inr rfl) (by decide) not_sameChain_branches

/-- **Appendix A, Lemma A.3(a) fails** in the nesting tree, in the thesis's own
`H_W` formulation (distinct elements of a common chain). -/
theorem not_a3aHW_treeUp : ¬ A3aStateHW treeUp := by
  intro h
  have hnn : ¬ HW treeUp [false] [true] := fun hh => not_sameChain_branches hh.1
  have h₁ : HW treeUp [false] [] := ⟨sameChain_of_rel' (Or.inl rfl), by decide⟩
  have h₂ : HW treeUp [true] [] := ⟨sameChain_of_rel' (Or.inr rfl), by decide⟩
  exact absurd rfl (h [false] [true] [] [] (by decide) hnn h₁ h₂)

/-- The tree satisfies A.3(b) (determinism) and violates A.3(a), in both forms:
what A.3(a) silently assumes is *injectivity* of the reduction, i.e. that no
component has two distinct super-mixtures. -/
theorem treeUp_a3b_yes_a3a_no :
    (∀ a b c : TreePoint, treeUp a b → treeUp c b → a = c) ∧ ¬ A3aStatement treeUp ∧
      ¬ A3aStateHW treeUp :=
  ⟨treeUp_functional, not_a3a_treeUp, not_a3aHW_treeUp⟩

/-- In the nesting tree `H_W` is *not* closed: this is the exact failure of
A.3(a), seen through `a3aHW_iff_sameChain_eq_eqvGen`. -/
theorem tree_HW_ne_eqvGen : SameChain treeUp ≠ Relation.EqvGen (weakCond treeUp) := by
  intro h
  exact not_a3aHW_treeUp ((a3aHW_iff_sameChain_eq_eqvGen treeUp).mpr h)

/-- Lemma 3.4 instantiated on the tree: `closure(H_W) = closure(C_W)`, proved by
chain inclusion. -/
theorem tree_lemma34 :
    Relation.EqvGen (SameChain treeUp) = Relation.EqvGen (weakCond treeUp) :=
  eqvGen_sameChain_eq_eqvGen_weakCond treeUp

/-- The failure is *not* in the closure identity: `[false]` and `[true]` are in
the same `C_W`-component (through the root), yet they are not in a common chain.
Hence `closure(H_W) = closure(C_W)` is true while `H_W` itself is not the
closure — which is precisely what A.3(a) denies. -/
theorem tree_closure_joins_not_chain :
    Relation.EqvGen (weakCond treeUp) [false] [true] ∧
      ¬ SameChain treeUp [false] [true] := by
  refine ⟨?_, not_sameChain_branches⟩
  exact Relation.EqvGen.trans [false] [] [true]
    (Relation.EqvGen.symm [] [false] (Relation.EqvGen.rel [] [false] (Or.inl (Or.inl rfl))))
    (Relation.EqvGen.rel [] [true] (Or.inl (Or.inr rfl)))

/-! ## Lemma 3.2(b) at the skeleton level: `C_W` and `H_W` are not equivalence
relations -/

/-- Lemma 3.2(b), reflexivity: `C_W` is not reflexive as soon as no base is a
mixture of itself (thesis: "any mixed model cannot be a component of itself"). -/
theorem weakCond_irrefl_of_irrefl {up : α → α → Prop} (h : ∀ c : α, ¬ up c c) (c : α) :
    ¬ weakCond up c c := by
  rintro (h' | h')
  exacts [h c h', h c h']

theorem treeUp_irrefl (c : TreePoint) : ¬ treeUp c c := by
  rintro (h | h)
  · have h2 : c.length = (c ++ [false]).length := congrArg List.length h
    rw [List.length_append] at h2
    simp at h2
  · have h2 : c.length = (c ++ [true]).length := congrArg List.length h
    rw [List.length_append] at h2
    simp at h2

/-- Lemma 3.2(b), the counterexample: in the nesting tree the base `[false]` is
weak-conditionally related to the root, the root to `[true]`, but `[false]` and
`[true]` are not weak-conditionally related. -/
theorem treeUp_weakCond_not_transitive :
    weakCond treeUp [false] [] ∧ weakCond treeUp [] [true] ∧
      ¬ weakCond treeUp [false] [true] := by
  refine ⟨Or.inr (Or.inl rfl), Or.inl (Or.inr rfl), ?_⟩
  rintro (h | h)
  · exact absurd h (by simp [treeUp])
  · exact absurd h (by simp [treeUp])

/-- The same for `H_W`: one common point does not make `[false]` and `[true]`
elements of one chain.  This is the thesis's "`H_W` is not transitive". -/
theorem treeUp_HW_not_transitive :
    HW treeUp [false] [] ∧ HW treeUp [] [true] ∧ ¬ HW treeUp [false] [true] :=
  ⟨⟨sameChain_of_rel' (Or.inl rfl), by decide⟩,
    ⟨sameChain_of_rel (Or.inr rfl), by decide⟩,
    fun h => not_sameChain_branches h.1⟩

end WeakChain
end VennDiagrams
