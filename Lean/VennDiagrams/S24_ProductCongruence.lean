import VennDiagrams.S07_ReducedStableClosure

set_option pp.fullNames true


/-!
# M1 — productos de experimentos independientes: reducción exacta y un contraejemplo

`productModel E F` es el experimento cuya observación es el par de observaciones
independientes.  Este módulo contiene:

* `productModel`, su masa, y la congruencia de `L` (`likelihoodRelation_product`).
* `proportional_const_mul_iff`: multiplicar por constantes positivas no cambia la
  proporcionalidad de verosimilitudes.
* `proportional_product_iff_of_factorizations`: **la reducción exacta**.  Si
  `E.pmf θ x = μ θ (T x) * q x` y `F.pmf θ y = ν θ (U y) * r y` con `q, r > 0`,
  entonces las verosimilitudes producto de `(x,y)` y `(x',y')` son proporcionales
  si y sólo si lo son las del producto de los modelos reducidos `μ ⊗ ν` en
  `(T x, U y)` y `(T x', U y')`.
* Consecuencia: la estadística `(x,y) ↦ (T x, U y)` tiene fibras *contenidas* en
  las clases de verosimilitud (es suficiente) y es minimal suficiente exactamente
  cuando el mapa `(a,b) ↦ (θ ↦ μ θ a * ν θ b)` es inyectivo.
* **Contraejemplo**: dos modelos con todas las pmf estrictamente positivas y
  estadísticas minimales suficientes `T`, `U` (la identidad) cuyo producto
  `(x,y) ↦ (T x, U y)` **no** es minimal suficiente.  La ruta que supone la
  minimalidad de la estadística producto bajo positividad estricta es falsa.
* La masa inducida de la estadística producto es el producto de las masas
  inducidas (`inducedPMF_product_statistic`), y la estadística correcta
  (la clase de verosimilitud del par en el producto reducido) sí es minimal
  suficiente.

Nada de esto se importa desde la biblioteca principal; es un módulo candidato.
-/

open Set Finset Classical
open scoped BigOperators

namespace VennDiagrams
namespace ProductM1

universe u v w z

/-! ## El experimento producto -/

section Product

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]
variable {X : Type v} [Fintype X] [Nonempty X]
variable {Y : Type w} [Fintype Y] [Nonempty Y]

/-- Combinación independiente de dos experimentos finitos sobre el mismo espacio
de parámetros: la observación es el par, con masas producto. -/
noncomputable def productModel (E : FiniteModel Theta X) (F : FiniteModel Theta Y) :
    FiniteModel Theta (X × Y) where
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

@[simp] theorem productModel_pmf (E : FiniteModel Theta X) (F : FiniteModel Theta Y)
    (θ : Theta) (p : X × Y) :
    (productModel E F).pmf θ p = E.pmf θ p.1 * F.pmf θ p.2 := rfl

/-- La positividad estricta se conserva por productos. -/
theorem productModel_pmf_pos (E : FiniteModel Theta X) (F : FiniteModel Theta Y)
    (hE : ∀ θ x, 0 < E.pmf θ x) (hF : ∀ θ y, 0 < F.pmf θ y) (θ : Theta) (p : X × Y) :
    0 < (productModel E F).pmf θ p :=
  mul_pos (hE θ p.1) (hF θ p.2)

/-- Si todas las masas son estrictamente positivas, todo punto es efectivo. -/
theorem effective_of_pos (E : FiniteModel Theta X) (h : ∀ θ x, 0 < E.pmf θ x) :
    ∀ x, x ∈ effectiveSupport E := fun x =>
  ⟨Classical.choice inferInstance, h _ x⟩

end Product

/-! ## La relación de verosimilitud `L` es una congruencia -/

section Likelihood

variable {Theta : Type u}

/-- El producto puntual de funciones proporcionales es proporcional. -/
theorem proportional_mul {f f' g g' : Theta → ℝ}
    (hf : Proportional f f') (hg : Proportional g g') :
    Proportional (fun θ => f θ * g θ) (fun θ => f' θ * g' θ) := by
  obtain ⟨k, hk, hfk⟩ := hf
  obtain ⟨c, hc, hgc⟩ := hg
  refine ⟨k * c, mul_pos hk hc, ?_⟩
  intro θ
  show f θ * g θ = k * c * (f' θ * g' θ)
  rw [hfk θ, hgc θ]
  ring

/-- Multiplicar por constantes positivas no altera la proporcionalidad. -/
theorem proportional_const_mul_iff {f g : Theta → ℝ} {c c' : ℝ}
    (hc : 0 < c) (hc' : 0 < c') :
    Proportional (fun θ => c * f θ) (fun θ => c' * g θ) ↔ Proportional f g := by
  constructor
  · rintro ⟨k, hk, hkf⟩
    refine ⟨k * c' / c, div_pos (mul_pos hk hc') hc, ?_⟩
    intro θ
    have h := hkf θ
    field_simp
    linarith [h]
  · rintro ⟨k, hk, hkf⟩
    refine ⟨c * k / c', div_pos (mul_pos hc hk) hc', ?_⟩
    intro θ
    have h := hkf θ
    field_simp
    linarith [h]

end Likelihood

section CongruenceL

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]
variable {X : Type v} [Fintype X] [Nonempty X]
variable {Y : Type w} [Fintype Y] [Nonempty Y]

/-- **`L` es composicional.** -/
theorem likelihoodRelation_product (E E' : FiniteModel Theta X)
    (F F' : FiniteModel Theta Y) (x x' : X) (y y' : Y)
    (hE : Proportional (fun θ => E.pmf θ x) (fun θ => E'.pmf θ x'))
    (hF : Proportional (fun θ => F.pmf θ y) (fun θ => F'.pmf θ y')) :
    Proportional (fun θ => (productModel E F).pmf θ (x, y))
      (fun θ => (productModel E' F').pmf θ (x', y')) := by
  simpa only [productModel_pmf] using proportional_mul hE hF

end CongruenceL

/-! ## La reducción exacta -/

section Reduction

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]
variable {X : Type v} [Fintype X] [Nonempty X]
variable {Y : Type w} [Fintype Y] [Nonempty Y]
variable {A : Type z} {B : Type z}

/-- **Reducción exacta del producto.**  Si `T` y `U` factorizan las masas de `E` y
`F` con factores `q`, `r` estrictamente positivos (es decir, son estadísticas
suficientes con factores positivos, como ocurre con cualquier minimal suficiente
en un modelo efectivo), entonces la proporcionalidad de las verosimilitudes
producto se decide en el producto de los modelos inducidos, evaluado en
`(T x, U y)` y `(T x', U y')`. -/
theorem proportional_product_iff_of_factorizations
    {E : FiniteModel Theta X} {F : FiniteModel Theta Y}
    (T : X → A) (U : Y → B) (q : X → ℝ) (r : Y → ℝ)
    (hq : ∀ x, 0 < q x) (hr : ∀ y, 0 < r y)
    (hE : ∀ θ x, E.pmf θ x = inducedPMF E T θ (T x) * q x)
    (hF : ∀ θ y, F.pmf θ y = inducedPMF F U θ (U y) * r y)
    (x x' : X) (y y' : Y) :
    Proportional (fun θ => E.pmf θ x * F.pmf θ y)
        (fun θ => E.pmf θ x' * F.pmf θ y') ↔
      Proportional (fun θ => inducedPMF E T θ (T x) * inducedPMF F U θ (U y))
        (fun θ => inducedPMF E T θ (T x') * inducedPMF F U θ (U y')) := by
  have hcx : 0 < q x * r y := mul_pos (hq x) (hr y)
  have hcx' : 0 < q x' * r y' := mul_pos (hq x') (hr y')
  have hleft : (fun θ => E.pmf θ x * F.pmf θ y) =
      fun θ => (q x * r y) *
        (inducedPMF E T θ (T x) * inducedPMF F U θ (U y)) := by
    funext θ
    rw [hE θ x, hF θ y]
    ring
  have hleft' : (fun θ => E.pmf θ x' * F.pmf θ y') =
      fun θ => (q x' * r y') *
        (inducedPMF E T θ (T x') * inducedPMF F U θ (U y')) := by
    funext θ
    rw [hE θ x', hF θ y']
    ring
  rw [hleft, hleft']
  exact proportional_const_mul_iff hcx hcx'

end Reduction

/-! ## Masa inducida de la estadística producto

La masa inducida de `(x,y) ↦ (T x, U y)` en el producto es el producto de las
masas inducidas.  Es el cálculo que permite comparar los modelos inducidos de dos
productos. -/

section Mass

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]
variable {X : Type v} [Fintype X] [Nonempty X]
variable {Y : Type w} [Fintype Y] [Nonempty Y]
variable {A : Type z} {B : Type z}

/-- La masa inducida de la estadística producto es el producto de las masas
inducidas.  Es el cálculo que permite comparar los modelos inducidos de dos
productos. -/
theorem inducedPMF_product_statistic (E : FiniteModel Theta X) (F : FiniteModel Theta Y)
    (T : X → A) (U : Y → B) (θ : Theta) (a : A) (b : B) :
    inducedPMF (productModel E F) (fun p : X × Y => (T p.1, U p.2)) θ (a, b) =
      inducedPMF E T θ a * inducedPMF F U θ b := by
  classical
  unfold inducedPMF
  simp only [Finset.sum_filter]
  rw [Finset.sum_mul_sum]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : T x = a <;> by_cases hy : U y = b <;>
    simp [hx, hy, Prod.ext_iff, productModel_pmf]


/-! ## La estadística producto: suficiencia, y el criterio exacto de minimalidad

El producto de dos estadísticas suficientes con factores positivos es suficiente.
Su minimalidad, en cambio, no es automática: es equivalente a que el producto de
los modelos reducidos no tenga dos celdas distintas con verosimilitudes
proporcionales. -/

section ProductStatistic

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]
variable {X : Type v} [Fintype X] [Nonempty X]
variable {Y : Type w} [Fintype Y] [Nonempty Y]
variable {A : Type z} {B : Type z}

/-- **El producto de estadísticas suficientes es suficiente.** -/
theorem productStatistic_finiteSufficient {E : FiniteModel Theta X} {F : FiniteModel Theta Y}
    (T : X → A) (U : Y → B) (q : X → ℝ) (r : Y → ℝ)
    (hE : ∀ θ x, E.pmf θ x = inducedPMF E T θ (T x) * q x)
    (hF : ∀ θ y, F.pmf θ y = inducedPMF F U θ (U y) * r y) :
    FiniteSufficient (productModel E F) (fun p : X × Y => (T p.1, U p.2)) := by
  refine ⟨fun p => q p.1 * r p.2, ?_⟩
  intro θ p
  rw [productModel_pmf, hE θ p.1, hF θ p.2, inducedPMF_product_statistic]
  ring

/-- Criterio exacto de minimalidad para la estadística producto: sus fibras son
las clases de verosimilitud del producto si y sólo si el producto de los modelos
reducidos no identifica dos celdas distintas.  Este es el enunciado correcto que
la ruta directa supone sin demostrar. -/
theorem productStatistic_fiberCriterion_iff {E : FiniteModel Theta X} {F : FiniteModel Theta Y}
    (T : X → A) (U : Y → B) (q : X → ℝ) (r : Y → ℝ)
    (hq : ∀ x, 0 < q x) (hr : ∀ y, 0 < r y)
    (hE : ∀ θ x, E.pmf θ x = inducedPMF E T θ (T x) * q x)
    (hF : ∀ θ y, F.pmf θ y = inducedPMF F U θ (U y) * r y) :
    LikelihoodFiberCriterion (fun p θ => (productModel E F).pmf θ p)
        (fun p : X × Y => (T p.1, U p.2)) ↔
      ∀ (x x' : X) (y y' : Y),
        Proportional (fun θ => inducedPMF E T θ (T x) * inducedPMF F U θ (U y))
            (fun θ => inducedPMF E T θ (T x') * inducedPMF F U θ (U y')) →
          T x = T x' ∧ U y = U y' := by
  constructor
  · intro h x x' y y' hprop
    have hEprop : Proportional (fun θ => E.pmf θ x * F.pmf θ y)
        (fun θ => E.pmf θ x' * F.pmf θ y') :=
      (proportional_product_iff_of_factorizations T U q r hq hr hE hF x x' y y').mpr hprop
    have hstat := (h (x, y) (x', y')).mpr hEprop
    exact ⟨congrArg Prod.fst hstat, congrArg Prod.snd hstat⟩
  · intro h p p'
    constructor
    · intro hstat
      have h1 : T p.1 = T p'.1 := congrArg Prod.fst hstat
      have h2 : U p.2 = U p'.2 := congrArg Prod.snd hstat
      have hμ : Proportional
          (fun θ => inducedPMF E T θ (T p.1) * inducedPMF F U θ (U p.2))
          (fun θ => inducedPMF E T θ (T p'.1) * inducedPMF F U θ (U p'.2)) := by
        rw [h1, h2]
        exact proportional_refl _
      exact (proportional_product_iff_of_factorizations T U q r hq hr hE hF
        p.1 p'.1 p.2 p'.2).mpr hμ
    · intro hprop
      have hμ : Proportional
          (fun θ => inducedPMF E T θ (T p.1) * inducedPMF F U θ (U p.2))
          (fun θ => inducedPMF E T θ (T p'.1) * inducedPMF F U θ (U p'.2)) :=
        (proportional_product_iff_of_factorizations T U q r hq hr hE hF
          p.1 p'.1 p.2 p'.2).mp hprop
      obtain ⟨h1, h2⟩ := h p.1 p'.1 p.2 p'.2 hμ
      show (T p.1, U p.2) = (T p'.1, U p'.2)
      rw [h1, h2]

end ProductStatistic

/-! ## La estadística correcta: la clase de verosimilitud del producto reducido -/

section CanonicalReduced

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]
variable {X : Type v} [Fintype X] [Nonempty X]
variable {Y : Type w} [Fintype Y] [Nonempty Y]
variable {A : Type z} {B : Type z}

/-- El conjunto de pares de valores de las dos estadísticas reducidas, cocientado
por la proporcionalidad de las verosimilitudes del producto de los modelos
inducidos.  Es el tipo de la estadística minimal suficiente correcta del
producto. -/
def reducedProductSetoid (E : FiniteModel Theta X) (F : FiniteModel Theta Y)
    (T : X → A) (U : Y → B) : Setoid (A × B) where
  r p p' := Proportional (fun θ => inducedPMF E T θ p.1 * inducedPMF F U θ p.2)
    (fun θ => inducedPMF E T θ p'.1 * inducedPMF F U θ p'.2)
  iseqv := ⟨fun p => proportional_refl _, fun h => proportional_symm h,
    fun h₁ h₂ => proportional_trans h₁ h₂⟩

/-- La clase de verosimilitud del par en el producto reducido tiene exactamente
las fibras de verosimilitud del producto: es minimal suficiente. -/
theorem quotientProductStatistic_fiberCriterion {E : FiniteModel Theta X}
    {F : FiniteModel Theta Y} (T : X → A) (U : Y → B) (q : X → ℝ) (r : Y → ℝ)
    (hq : ∀ x, 0 < q x) (hr : ∀ y, 0 < r y)
    (hE : ∀ θ x, E.pmf θ x = inducedPMF E T θ (T x) * q x)
    (hF : ∀ θ y, F.pmf θ y = inducedPMF F U θ (U y) * r y) :
    LikelihoodFiberCriterion (fun p θ => (productModel E F).pmf θ p)
      (fun p : X × Y => Quotient.mk (reducedProductSetoid E F T U) (T p.1, U p.2)) := by
  intro p p'
  rw [Quotient.eq]
  exact (proportional_product_iff_of_factorizations T U q r hq hr hE hF
    p.1 p'.1 p.2 p'.2).symm

/-- Por tanto la clase de verosimilitud del producto reducido es una estadística
minimal suficiente del producto, sin hipótesis adicional sobre la inyectividad
del mapa de verosimilitudes reducido. -/
theorem quotientProductStatistic_finiteMinimalSufficient {E : FiniteModel Theta X}
    {F : FiniteModel Theta Y} (T : X → A) (U : Y → B) (q : X → ℝ) (r : Y → ℝ)
    (hq : ∀ x, 0 < q x) (hr : ∀ y, 0 < r y)
    (hE : ∀ θ x, E.pmf θ x = inducedPMF E T θ (T x) * q x)
    (hF : ∀ θ y, F.pmf θ y = inducedPMF F U θ (U y) * r y)
    (hall : ∀ p, p ∈ effectiveSupport (productModel E F)) :
    FiniteMinimalSufficient (productModel E F)
      (fun p : X × Y => Quotient.mk (reducedProductSetoid E F T U) (T p.1, U p.2)) :=
  likelihoodFiberCriterion_implies_finiteMinimalSufficient _
    _ hall (quotientProductStatistic_fiberCriterion T U q r hq hr hE hF)

end CanonicalReduced

end Mass

/-! ## Aritmética del contraejemplo -/

section CounterexampleData

/-- Experimento de dos puntos con filas `(1/2,1/2)` y `(1/3,2/3)`. -/
noncomputable def Eex : FiniteModel (Fin 2) (Fin 2) where
  pmf θ x := if θ = 0 then (![1/2, 1/2] : Fin 2 → ℝ) x
    else (![1/3, 2/3] : Fin 2 → ℝ) x
  pmf_nonneg := by
    intro θ x
    fin_cases θ <;> fin_cases x <;> norm_num
  pmf_sum_one := by
    intro θ
    rw [Fin.sum_univ_two]
    fin_cases θ <;> simp <;> norm_num

/-- Experimento de dos puntos con filas `(1/2,1/2)` y `(2/3,1/3)`. -/
noncomputable def Fex : FiniteModel (Fin 2) (Fin 2) where
  pmf θ x := if θ = 0 then (![1/2, 1/2] : Fin 2 → ℝ) x
    else (![2/3, 1/3] : Fin 2 → ℝ) x
  pmf_nonneg := by
    intro θ x
    fin_cases θ <;> fin_cases x <;> norm_num
  pmf_sum_one := by
    intro θ
    rw [Fin.sum_univ_two]
    fin_cases θ <;> simp <;> norm_num

theorem Eex_pos : ∀ θ x, 0 < Eex.pmf θ x := by
  intro θ x
  fin_cases θ <;> fin_cases x <;> norm_num [Eex]

theorem Fex_pos : ∀ θ x, 0 < Fex.pmf θ x := by
  intro θ x
  fin_cases θ <;> fin_cases x <;> norm_num [Fex]

/-- Las clases de verosimilitud de `Eex` son los puntos: la identidad es la
estadística minimal suficiente canónica. -/
theorem Eex_prop_iff (x y : Fin 2) :
    Proportional (fun θ => Eex.pmf θ x) (fun θ => Eex.pmf θ y) ↔ x = y := by
  constructor
  · rintro ⟨k, hk, hkf⟩
    by_cases h : x = y
    · exact h
    · exfalso
      have h0 := hkf 0
      have h1 := hkf 1
      fin_cases x <;> fin_cases y <;>
        simp [Eex] at h0 h1 h ⊢ <;> norm_num at h0 h1 <;> linarith
  · rintro rfl
    exact proportional_refl _

theorem Fex_prop_iff (x y : Fin 2) :
    Proportional (fun θ => Fex.pmf θ x) (fun θ => Fex.pmf θ y) ↔ x = y := by
  constructor
  · rintro ⟨k, hk, hkf⟩
    by_cases h : x = y
    · exact h
    · exfalso
      have h0 := hkf 0
      have h1 := hkf 1
      fin_cases x <;> fin_cases y <;>
        simp [Fex] at h0 h1 h ⊢ <;> norm_num at h0 h1 <;> linarith
  · rintro rfl
    exact proportional_refl _

/-- La identidad es minimal suficiente para `Eex`. -/
theorem Eex_id_minimal : FiniteMinimalSufficient Eex (id : Fin 2 → Fin 2) := by
  apply (finite_minimal_sufficiency_iff_likelihoodFiberCriterion Eex _
    (effective_of_pos Eex Eex_pos)).mpr
  intro x y
  simpa using (Eex_prop_iff x y).symm

/-- La identidad es minimal suficiente para `Fex`. -/
theorem Fex_id_minimal : FiniteMinimalSufficient Fex (id : Fin 2 → Fin 2) := by
  apply (finite_minimal_sufficiency_iff_likelihoodFiberCriterion Fex _
    (effective_of_pos Fex Fex_pos)).mpr
  intro x y
  simpa using (Fex_prop_iff x y).symm

/-- En el producto, las verosimilitudes de `(0,0)` y `(1,1)` son iguales (luego
proporcionales), aunque los pares son distintos. -/
theorem product_likelihood_eq :
    (fun θ => (productModel Eex Fex).pmf θ ((0, 0) : Fin 2 × Fin 2)) =
      fun θ => (productModel Eex Fex).pmf θ ((1, 1) : Fin 2 × Fin 2) := by
  funext θ
  fin_cases θ <;> simp [productModel_pmf, Eex, Fex] <;> norm_num

/-- La estadística producto de las dos identidades **no** es minimal suficiente,
pese a la positividad estricta de todas las masas. -/
theorem productStatistic_not_minimalSufficient :
    ¬ FiniteMinimalSufficient (productModel Eex Fex)
      (fun p : Fin 2 × Fin 2 => (id p.1, id p.2)) := by
  intro hmin
  have hall := effective_of_pos (productModel Eex Fex)
    (productModel_pmf_pos Eex Fex Eex_pos Fex_pos)
  have hcrit := finiteMinimalSufficient_implies_likelihoodFiberCriterion
    (productModel Eex Fex) (fun p : Fin 2 × Fin 2 => (id p.1, id p.2)) hall hmin
  have hprop : Proportional
      (fun θ => (productModel Eex Fex).pmf θ ((0, 0) : Fin 2 × Fin 2))
      (fun θ => (productModel Eex Fex).pmf θ ((1, 1) : Fin 2 × Fin 2)) := by
    rw [product_likelihood_eq]
    exact proportional_refl _
  have hEq := (hcrit (0, 0) (1, 1)).mpr hprop
  simp at hEq

/-- La identidad **es** suficiente en cualquier modelo de dos puntos: el
contraejemplo separa suficiencia de minimalidad. -/
theorem id_finiteSufficient (E : FiniteModel (Fin 2) (Fin 2)) :
    FiniteSufficient E (id : Fin 2 → Fin 2) := by
  refine ⟨fun _ => 1, ?_⟩
  intro θ x
  rw [mul_one]
  simp only [inducedPMF, id]
  rw [Finset.sum_filter]
  simp

end CounterexampleData

end ProductM1
end VennDiagrams


namespace VennDiagrams
namespace ProductM1

/-! ## La estadística canónica del producto y la reducción de su masa inducida

Estas piezas son las que permiten comparar productos sin suponer que la
estadística producto sea minimal: se usa la clase de verosimilitud del par. -/

section CanonicalMass

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]
variable {X : Type v} [Fintype X] [Nonempty X]
variable {Y : Type w} [Fintype Y] [Nonempty Y]
variable {A : Type z} {B : Type z}

/-- Factorización por la masa inducida con factor estrictamente positivo. -/
theorem sufficient_factorization_pos {E : FiniteModel Theta X} {T : X → A}
    (hall : ∀ x, x ∈ effectiveSupport E) (hS : FiniteSufficient E T) :
    ∃ q : X → ℝ, (∀ x, 0 < q x) ∧
      ∀ θ x, E.pmf θ x = inducedPMF E T θ (T x) * q x := by
  obtain ⟨q, hq⟩ := hS
  refine ⟨q, ?_, hq⟩
  intro x
  obtain ⟨θ, hθ⟩ := hall x
  rw [hq θ x] at hθ
  have hnn := inducedPMF_nonneg E T θ (T x)
  nlinarith

/-- Componer estadísticas: la masa inducida por `f ∘ U` en `f a` es la suma de las
masas inducidas por `U` sobre la clase de `a`. -/
theorem inducedPMF_comp {E : FiniteModel Theta X} (U : X → A) (f : A → B) [Fintype A]
    (θ : Theta) (a : A) :
    inducedPMF E (fun x => f (U x)) θ (f a) =
      ∑ b ∈ Finset.univ.filter (fun b => f b = f a), inducedPMF E U θ b := by
  classical
  rw [inducedPMF]
  rw [← Finset.sum_fiberwise
    (s := Finset.univ.filter (fun x => f (U x) = f a)) (g := U)
    (f := fun x => E.pmf θ x)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : f b = f a
  · rw [if_pos hb]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h2⟩; exact h2
    · intro h2; exact ⟨by rw [h2]; exact hb, h2⟩
  · rw [if_neg hb]
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact absurd (hx.2 ▸ hx.1) hb

/-- La masa inducida por la estadística canónica de clases es la masa de la clase. -/
theorem inducedPMF_quotient_mk {E : FiniteModel Theta X} (s : Setoid X) (θ : Theta) (x : X) :
    inducedPMF E (fun y => Quotient.mk s y) θ (Quotient.mk s x) =
      ∑ y ∈ Finset.univ.filter (fun y => s y x), E.pmf θ y := by
  classical
  rw [inducedPMF]
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Quotient.eq

end CanonicalMass

/-! ## Reducción de la masa inducida por la clase del producto -/

section ProductClassReduction

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]
variable {X : Type v} [Fintype X] [Nonempty X]
variable {Y : Type w} [Fintype Y] [Nonempty Y]
variable {A : Type z} {B : Type z} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

/-- **La masa inducida por la clase del producto es la del producto reducido.**
Para cualquier modelo `E`, `F` y estadísticas `T`, `U` con factores positivos, la
masa inducida por la estadística `(x,y) ↦ [T x, U y]` en el producto coincide con
la masa inducida por la estadística canónica `[·]` del producto de los modelos
inducidos. -/
theorem inducedPMF_productClass_eq {E : FiniteModel Theta X} {F : FiniteModel Theta Y}
    (T : X → A) (U : Y → B) (q : X → ℝ) (r : Y → ℝ)
    (hq : ∀ x, 0 < q x) (hr : ∀ y, 0 < r y)
    (hE : ∀ θ x, E.pmf θ x = inducedPMF E T θ (T x) * q x)
    (hF : ∀ θ y, F.pmf θ y = inducedPMF F U θ (U y) * r y)
    (θ : Theta) (D : Quotient (reducedProductSetoid E F T U)) :
    inducedPMF (productModel E F)
        (fun p : X × Y => Quotient.mk (reducedProductSetoid E F T U) (T p.1, U p.2)) θ D =
      inducedPMF (productModel (inducedModel E T) (inducedModel F U))
        (fun p : A × B => Quotient.mk (reducedProductSetoid E F T U) p) θ D := by
  classical
  refine Quotient.inductionOn D ?_
  intro c
  rw [inducedPMF_comp (U := fun z : X × Y => (T z.1, U z.2))
    (f := Quotient.mk (reducedProductSetoid E F T U)) θ c]
  rw [inducedPMF_quotient_mk (E := productModel (inducedModel E T) (inducedModel F U))
    (s := reducedProductSetoid E F T U) θ c]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [inducedPMF_product_statistic, Quotient.eq]
  rfl

end ProductClassReduction

/-! ## Transporte de la masa inducida por una equivalencia de modelos reducidos -/

section QuotientTransport

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]
variable {A : Type z} {B : Type z} {A' : Type z} {B' : Type z}
variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable [Fintype A'] [Nonempty A'] [Fintype B'] [Nonempty B']

/-- Si dos productos reducidos tienen la misma masa celda a celda bajo una
biyección de sus codominios, la masa inducida por la clase del par se transporta
exactamente. -/
theorem inducedPMF_quotient_transport
    (M : FiniteModel Theta (A × B)) (M' : FiniteModel Theta (A' × B'))
    (s : Setoid (A × B)) (s' : Setoid (A' × B'))
    (ee : (A' × B') ≃ (A × B))
    (hs : ∀ p p' : A' × B', s' p p' ↔ s (ee p) (ee p'))
    (hmass : ∀ (θ : Theta) (p : A' × B'), M.pmf θ (ee p) = M'.pmf θ p)
    (θ : Theta) (D : Quotient s') :
    inducedPMF M (fun p => Quotient.mk s p) θ (Quotient.congr ee hs D) =
      inducedPMF M' (fun p => Quotient.mk s' p) θ D := by
  classical
  refine Quotient.inductionOn D ?_
  intro c
  rw [Quotient.congr_mk]
  rw [inducedPMF_quotient_mk (E := M) (s := s) θ (ee c)]
  rw [inducedPMF_quotient_mk (E := M') (s := s') θ c]
  simp only [Finset.sum_filter]
  refine (Fintype.sum_equiv ee
    (fun p : A' × B' => if s' p c then M'.pmf θ p else 0)
    (fun b : A × B => if s b (ee c) then M.pmf θ b else 0) ?_).symm
  intro p
  by_cases h : s' p c
  · have h' : s (ee p) (ee c) := (hs p c).mp h
    rw [if_pos h', if_pos h]
    exact (hmass θ p).symm
  · have h' : ¬ s (ee p) (ee c) := fun hh => h ((hs p c).mpr hh)
    rw [if_neg h', if_neg h]

end QuotientTransport


/-! ## El producto empaquetado de bases de inferencia -/

section PackedProduct

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]

/-- Código natural inyectivo del producto de muestras. -/
noncomputable def productCode (I J : PackedFiniteInferenceBase.{u, v} Theta) :
    I.Sample × J.Sample → Nat :=
  fun p => Nat.pair (I.outcomeCode p.1) (J.outcomeCode p.2)

theorem productCode_injective (I J : PackedFiniteInferenceBase.{u, v} Theta) :
    Function.Injective (productCode I J) := by
  intro p q h
  simp only [productCode, Nat.pair_eq_pair] at h
  exact Prod.ext (I.outcomeCode_injective h.1) (J.outcomeCode_injective h.2)

/-- Positividad estricta de todas las masas de una base empaquetada. -/
def PositiveBase (I : PackedFiniteInferenceBase.{u, v} Theta) : Prop :=
  letI : Fintype I.Sample := I.sampleFintype
  letI : Nonempty I.Sample := I.sampleNonempty
  ∀ θ x, 0 < I.model.pmf θ x

/-- **El producto empaquetado** de dos bases de inferencia con masas
estrictamente positivas.  La positividad estricta es lo que garantiza que todo
par de observaciones sea efectivo (la masa producto es positiva en todo punto). -/
noncomputable def productPacked (I J : PackedFiniteInferenceBase.{u, v} Theta)
    (hI : PositiveBase I) (hJ : PositiveBase J) :
    PackedFiniteInferenceBase.{u, v} Theta := by
  letI : Fintype I.Sample := I.sampleFintype
  letI : Nonempty I.Sample := I.sampleNonempty
  letI : Fintype J.Sample := J.sampleFintype
  letI : Nonempty J.Sample := J.sampleNonempty
  have hI' : ∀ θ x, 0 < I.model.pmf θ x := hI
  have hJ' : ∀ θ y, 0 < J.model.pmf θ y := hJ
  refine
    { Sample := I.Sample × J.Sample
      sampleFintype := inferInstance
      sampleNonempty := inferInstance
      outcomeCode := productCode I J
      outcomeCode_injective := productCode_injective I J
      model := productModel I.model J.model
      outcome := (I.outcome, J.outcome)
      outcome_effective := ?_
      all_outcomes_effective := ?_ }
  · exact ⟨Classical.choice inferInstance, productModel_pmf_pos I.model J.model hI' hJ' _ _⟩
  · intro p
    exact ⟨Classical.choice inferInstance, productModel_pmf_pos I.model J.model hI' hJ' _ p⟩

end PackedProduct

/-! ## La congruencia de `S` por productos independientes

El enunciado es incondicional en el sentido de la relación: no se pide que la
estadística producto `(x,y) ↦ (T x, U y)` sea minimal suficiente (lo que es
falso en general, véase `productStatistic_not_minimalSufficient`).  Los testigos
son las clases de verosimilitud del producto reducido. -/

section PackedCongruence

variable {Theta : Type u} [Fintype Theta] [Nonempty Theta]

theorem packedFiniteSufficiencyRelation_product
    (I I' J J' : PackedFiniteInferenceBase.{u, v} Theta)
    (hIpos : PositiveBase I) (hJpos : PositiveBase J)
    (hI'pos : PositiveBase I') (hJ'pos : PositiveBase J')
    (hI : packedFiniteSufficiencyRelation I I')
    (hJ : packedFiniteSufficiencyRelation J J') :
    packedFiniteSufficiencyRelation (productPacked I J hIpos hJpos)
      (productPacked I' J' hI'pos hJ'pos) := by
  letI : Fintype I.Sample := I.sampleFintype
  letI : Nonempty I.Sample := I.sampleNonempty
  letI : Fintype J.Sample := J.sampleFintype
  letI : Nonempty J.Sample := J.sampleNonempty
  letI : Fintype I'.Sample := I'.sampleFintype
  letI : Nonempty I'.Sample := I'.sampleNonempty
  letI : Fintype J'.Sample := J'.sampleFintype
  letI : Nonempty J'.Sample := J'.sampleNonempty
  obtain ⟨T₁, T₂, e, hmin₁, hmin₂, hmass, hobs⟩ := hI
  obtain ⟨U₁, U₂, f, hminU₁, hminU₂, hmassU, hobsU⟩ := hJ
  letI : Fintype T₁.Codomain := T₁.codomainFintype
  letI : Nonempty T₁.Codomain := T₁.codomainNonempty
  letI : Fintype T₂.Codomain := T₂.codomainFintype
  letI : Nonempty T₂.Codomain := T₂.codomainNonempty
  letI : Fintype U₁.Codomain := U₁.codomainFintype
  letI : Nonempty U₁.Codomain := U₁.codomainNonempty
  letI : Fintype U₂.Codomain := U₂.codomainFintype
  letI : Nonempty U₂.Codomain := U₂.codomainNonempty
  -- factorizaciones positivas de las cuatro masas
  have hIpos' : ∀ θ x, 0 < I.model.pmf θ x := hIpos
  have hJpos' : ∀ θ y, 0 < J.model.pmf θ y := hJpos
  have hI'pos' : ∀ θ x, 0 < I'.model.pmf θ x := hI'pos
  have hJ'pos' : ∀ θ y, 0 < J'.model.pmf θ y := hJ'pos
  obtain ⟨q, hqpos, hq⟩ := sufficient_factorization_pos
    (E := I.model) (T := T₁.statistic) I.all_outcomes_effective hmin₁.1
  obtain ⟨r, hrpos, hr⟩ := sufficient_factorization_pos
    (E := J.model) (T := U₁.statistic) J.all_outcomes_effective hminU₁.1
  obtain ⟨q', hq'pos, hq'⟩ := sufficient_factorization_pos
    (E := I'.model) (T := T₂.statistic) I'.all_outcomes_effective hmin₂.1
  obtain ⟨r', hr'pos, hr'⟩ := sufficient_factorization_pos
    (E := J'.model) (T := U₂.statistic) J'.all_outcomes_effective hminU₂.1
  -- los dos cocientes de clases del producto reducido
  let s₁ : Setoid (T₁.Codomain × U₁.Codomain) :=
    reducedProductSetoid I.model J.model T₁.statistic U₁.statistic
  let s₂ : Setoid (T₂.Codomain × U₂.Codomain) :=
    reducedProductSetoid I'.model J'.model T₂.statistic U₂.statistic
  let ee : (T₂.Codomain × U₂.Codomain) ≃ (T₁.Codomain × U₁.Codomain) :=
    e.prodCongr f
  have hfun : ∀ (p p' : T₂.Codomain × U₂.Codomain),
      ((fun θ => inducedPMF I.model T₁.statistic θ (ee p).1 *
          inducedPMF J.model U₁.statistic θ (ee p).2) =
        fun θ => inducedPMF I'.model T₂.statistic θ p.1 *
          inducedPMF J'.model U₂.statistic θ p.2) ∧
      ((fun θ => inducedPMF I.model T₁.statistic θ (ee p').1 *
          inducedPMF J.model U₁.statistic θ (ee p').2) =
        fun θ => inducedPMF I'.model T₂.statistic θ p'.1 *
          inducedPMF J'.model U₂.statistic θ p'.2) := by
    intro p p'
    constructor <;> funext θ
    · show T₁.inducedModel.pmf θ (e p.1) * U₁.inducedModel.pmf θ (f p.2) =
        T₂.inducedModel.pmf θ p.1 * U₂.inducedModel.pmf θ p.2
      rw [hmass θ p.1, hmassU θ p.2]
    · show T₁.inducedModel.pmf θ (e p'.1) * U₁.inducedModel.pmf θ (f p'.2) =
        T₂.inducedModel.pmf θ p'.1 * U₂.inducedModel.pmf θ p'.2
      rw [hmass θ p'.1, hmassU θ p'.2]
  have hs : ∀ p p' : T₂.Codomain × U₂.Codomain, s₂ p p' ↔ s₁ (ee p) (ee p') := by
    intro p p'
    obtain ⟨h1, h2⟩ := hfun p p'
    show Proportional
        (fun θ => inducedPMF I'.model T₂.statistic θ p.1 *
          inducedPMF J'.model U₂.statistic θ p.2)
        (fun θ => inducedPMF I'.model T₂.statistic θ p'.1 *
          inducedPMF J'.model U₂.statistic θ p'.2) ↔
      Proportional
        (fun θ => inducedPMF I.model T₁.statistic θ (ee p).1 *
          inducedPMF J.model U₁.statistic θ (ee p).2)
        (fun θ => inducedPMF I.model T₁.statistic θ (ee p').1 *
          inducedPMF J.model U₁.statistic θ (ee p').2)
    rw [h1, h2]
  let QE : Quotient s₂ ≃ Quotient s₁ := Quotient.congr ee hs
  -- las estadísticas producto (clases de verosimilitud del producto reducido)
  let Φ₁ : PackedFiniteStatistic (productPacked I J hIpos hJpos) :=
    { Codomain := Quotient s₁
      codomainFintype := by
        classical
        exact Fintype.ofSurjective
          (fun p : I.Sample × J.Sample =>
            Quotient.mk s₁ (T₁.statistic p.1, U₁.statistic p.2))
          (by
            intro Q
            refine Quotient.inductionOn Q ?_
            rintro ⟨a, b⟩
            obtain ⟨x, rfl⟩ := T₁.statistic_surjective a
            obtain ⟨y, rfl⟩ := U₁.statistic_surjective b
            exact ⟨(x, y), rfl⟩)
      codomainNonempty := ⟨Quotient.mk s₁ (T₁.statistic I.outcome, U₁.statistic J.outcome)⟩
      statistic := fun p => Quotient.mk s₁ (T₁.statistic p.1, U₁.statistic p.2)
      statistic_surjective := by
        intro Q
        refine Quotient.inductionOn Q ?_
        rintro ⟨a, b⟩
        obtain ⟨x, rfl⟩ := T₁.statistic_surjective a
        obtain ⟨y, rfl⟩ := U₁.statistic_surjective b
        exact ⟨(x, y), rfl⟩ }
  let Φ₂ : PackedFiniteStatistic (productPacked I' J' hI'pos hJ'pos) :=
    { Codomain := Quotient s₂
      codomainFintype := by
        classical
        exact Fintype.ofSurjective
          (fun p : I'.Sample × J'.Sample =>
            Quotient.mk s₂ (T₂.statistic p.1, U₂.statistic p.2))
          (by
            intro Q
            refine Quotient.inductionOn Q ?_
            rintro ⟨a, b⟩
            obtain ⟨x, rfl⟩ := T₂.statistic_surjective a
            obtain ⟨y, rfl⟩ := U₂.statistic_surjective b
            exact ⟨(x, y), rfl⟩)
      codomainNonempty := ⟨Quotient.mk s₂ (T₂.statistic I'.outcome, U₂.statistic J'.outcome)⟩
      statistic := fun p => Quotient.mk s₂ (T₂.statistic p.1, U₂.statistic p.2)
      statistic_surjective := by
        intro Q
        refine Quotient.inductionOn Q ?_
        rintro ⟨a, b⟩
        obtain ⟨x, rfl⟩ := T₂.statistic_surjective a
        obtain ⟨y, rfl⟩ := U₂.statistic_surjective b
        exact ⟨(x, y), rfl⟩ }
  refine ⟨Φ₁, Φ₂, QE, ?_, ?_, ?_, ?_⟩
  · -- minimalidad de la clase del producto, lado izquierdo
    have hall := effective_of_pos (productModel I.model J.model)
      (productModel_pmf_pos I.model J.model hIpos' hJpos')
    exact quotientProductStatistic_finiteMinimalSufficient T₁.statistic U₁.statistic
      q r hqpos hrpos hq hr hall
  · have hall := effective_of_pos (productModel I'.model J'.model)
      (productModel_pmf_pos I'.model J'.model hI'pos' hJ'pos')
    exact quotientProductStatistic_finiteMinimalSufficient T₂.statistic U₂.statistic
      q' r' hq'pos hr'pos hq' hr' hall
  · -- igualdad de los modelos inducidos
    intro θ y
    have hcrux : ∀ (θ : Theta) (p : T₂.Codomain × U₂.Codomain),
        (productModel (inducedModel I.model T₁.statistic)
          (inducedModel J.model U₁.statistic)).pmf θ (ee p) =
          (productModel (inducedModel I'.model T₂.statistic)
            (inducedModel J'.model U₂.statistic)).pmf θ p := by
      intro θ p
      exact congrFun (hfun p p).1 θ
    calc inducedPMF (productModel I.model J.model) Φ₁.statistic θ (QE y)
        = inducedPMF (productModel (inducedModel I.model T₁.statistic)
            (inducedModel J.model U₁.statistic))
            (fun p => Quotient.mk s₁ p) θ (QE y) :=
          inducedPMF_productClass_eq T₁.statistic U₁.statistic q r hqpos hrpos hq hr θ (QE y)
      _ = inducedPMF (productModel (inducedModel I'.model T₂.statistic)
            (inducedModel J'.model U₂.statistic))
            (fun p => Quotient.mk s₂ p) θ y :=
          inducedPMF_quotient_transport _ _ s₁ s₂ ee hs hcrux θ y
      _ = inducedPMF (productModel I'.model J'.model) Φ₂.statistic θ y :=
          (inducedPMF_productClass_eq T₂.statistic U₂.statistic q' r' hq'pos hr'pos hq' hr'
            θ y).symm
  · -- correspondencia del valor observado
    show Quotient.mk s₁ (T₁.statistic I.outcome, U₁.statistic J.outcome) =
      QE (Quotient.mk s₂ (T₂.statistic I'.outcome, U₂.statistic J'.outcome))
    rw [Quotient.congr_mk]
    show Quotient.mk s₁ (T₁.statistic I.outcome, U₁.statistic J.outcome) =
      Quotient.mk s₁ (e (T₂.statistic I'.outcome), f (U₂.statistic J'.outcome))
    rw [hobs, hobsU]


/-! ## Los datos del contraejemplo como bases empaquetadas

`PositiveBase` no es una hipótesis vacía: estas dos bases la satisfacen, y su
producto es exactamente el contraejemplo de `productStatistic_not_minimalSufficient`. -/

section PackedExample

/-- `Eex` como base de inferencia empaquetada, con observación `0`. -/
noncomputable def packedEex : PackedFiniteInferenceBase (Fin 2) where
  Sample := Fin 2
  sampleFintype := inferInstance
  sampleNonempty := inferInstance
  outcomeCode := Fin.val
  outcomeCode_injective := Fin.val_injective
  model := Eex
  outcome := 0
  outcome_effective := ⟨0, by norm_num [Eex]⟩
  all_outcomes_effective := fun x => ⟨0, Eex_pos 0 x⟩

/-- `Fex` como base de inferencia empaquetada, con observación `0`. -/
noncomputable def packedFex : PackedFiniteInferenceBase (Fin 2) where
  Sample := Fin 2
  sampleFintype := inferInstance
  sampleNonempty := inferInstance
  outcomeCode := Fin.val
  outcomeCode_injective := Fin.val_injective
  model := Fex
  outcome := 0
  outcome_effective := ⟨0, by norm_num [Fex]⟩
  all_outcomes_effective := fun x => ⟨0, Fex_pos 0 x⟩

theorem packedEex_positive : PositiveBase packedEex := fun θ x => Eex_pos θ x

theorem packedFex_positive : PositiveBase packedFex := fun θ x => Fex_pos θ x

/-- La congruencia se aplica a estos datos: el producto de las dos bases es
`suficiencia`-equivalente a sí mismo con los testigos de clase (no con las
estadísticas producto). -/
theorem packedEexFex_product_self :
    packedFiniteSufficiencyRelation
      (productPacked packedEex packedFex packedEex_positive packedFex_positive)
      (productPacked packedEex packedFex packedEex_positive packedFex_positive) :=
  packedFiniteSufficiencyRelation_product packedEex packedEex packedFex packedFex
    packedEex_positive packedFex_positive packedEex_positive packedFex_positive
    (packedFiniteSufficiencyRelation_reflexive packedEex)
    (packedFiniteSufficiencyRelation_reflexive packedFex)

/-- El modelo del producto empaquetado del contraejemplo es el producto de `Eex` y
`Fex`, donde la estadística producto de las identidades no es minimal suficiente. -/
theorem packedEexFex_model :
    (productPacked packedEex packedFex packedEex_positive packedFex_positive).model
      = productModel Eex Fex := rfl


/-! ## Un par `S`-equivalente genuino, con masas de clase iguales

`EexFat` engorda la clase `{1}` de `Eex` en dos puntos con la misma razón de
verosimilitud; la tabla de masas de clases es la de `Eex`, de modo que ambas bases
son `S`-equivalentes con tipos de muestra distintos. -/

/-- Tres puntos con las mismas masas de clase que `Eex`. -/
noncomputable def EexFat : FiniteModel (Fin 2) (Fin 3) where
  pmf θ x := if θ = 0 then (![1/2, 1/4, 1/4] : Fin 3 → ℝ) x
    else (![1/3, 1/3, 1/3] : Fin 3 → ℝ) x
  pmf_nonneg := by
    intro θ x
    fin_cases θ <;> fin_cases x <;> norm_num
  pmf_sum_one := by
    intro θ
    rw [Fin.sum_univ_three]
    fin_cases θ <;> simp <;> norm_num

/-- La estadística de clase de `EexFat`: `0` contra `{1,2}`. -/
def EexFatClass : Fin 3 → Fin 2 := fun x => if x = 0 then 0 else 1

theorem EexFat_pos : ∀ θ x, 0 < EexFat.pmf θ x := by
  intro θ x
  fin_cases θ <;> fin_cases x <;> norm_num [EexFat]

theorem EexFat_class_iff (x y : Fin 3) :
    Proportional (fun θ => EexFat.pmf θ x) (fun θ => EexFat.pmf θ y) ↔
      EexFatClass x = EexFatClass y := by
  constructor
  · rintro ⟨k, hk, hkf⟩
    by_cases h : EexFatClass x = EexFatClass y
    · exact h
    · exfalso
      have h0 := hkf 0
      have h1 := hkf 1
      fin_cases x <;> fin_cases y <;>
        simp [EexFat, EexFatClass] at h0 h1 h ⊢ <;> norm_num at h0 h1 <;> linarith
  · intro hxy
    fin_cases x <;> fin_cases y <;>
      simp [EexFat, EexFatClass] at hxy ⊢ <;>
      first
        | exact ⟨1, by norm_num, by intro θ; fin_cases θ <;> norm_num [EexFat]⟩
        | exact ⟨2, by norm_num, by intro θ; fin_cases θ <;> norm_num [EexFat]⟩

theorem EexFat_class_minimal : FiniteMinimalSufficient EexFat EexFatClass := by
  apply (finite_minimal_sufficiency_iff_likelihoodFiberCriterion EexFat _
    (effective_of_pos EexFat EexFat_pos)).mpr
  intro x y
  exact (EexFat_class_iff x y).symm

/-- La masa inducida por la identidad es la masa original. -/
theorem inducedPMF_id_eq {Theta : Type u} [Fintype Theta] [Nonempty Theta]
    {X : Type v} [Fintype X] [Nonempty X]
    {E : FiniteModel Theta X} (θ : Theta) (x : X) :
    inducedPMF E (id : X → X) θ x = E.pmf θ x := by
  simp only [inducedPMF, id]
  rw [Finset.sum_filter]
  simp

theorem EexFat_classMass_zero (θ : Fin 2) :
    inducedPMF EexFat EexFatClass θ 0 = Eex.pmf θ 0 := by
  rw [inducedPMF, Finset.sum_filter, Fin.sum_univ_three]
  fin_cases θ <;> simp [EexFat, EexFatClass, Eex] <;> norm_num

theorem EexFat_classMass_one (θ : Fin 2) :
    inducedPMF EexFat EexFatClass θ 1 = Eex.pmf θ 1 := by
  rw [inducedPMF, Finset.sum_filter, Fin.sum_univ_three]
  fin_cases θ <;> simp [EexFat, EexFatClass, Eex] <;> norm_num

/-- `EexFat` como base empaquetada. -/
noncomputable def packedEexFat : PackedFiniteInferenceBase (Fin 2) where
  Sample := Fin 3
  sampleFintype := inferInstance
  sampleNonempty := inferInstance
  outcomeCode := Fin.val
  outcomeCode_injective := Fin.val_injective
  model := EexFat
  outcome := 0
  outcome_effective := ⟨0, by norm_num [EexFat]⟩
  all_outcomes_effective := fun x => ⟨0, EexFat_pos 0 x⟩

theorem packedEexFat_positive : PositiveBase packedEexFat := fun θ x => EexFat_pos θ x

/-- La base `Eex` con la estadística identidad. -/
noncomputable def statEexId : PackedFiniteStatistic packedEex :=
  { Codomain := Fin 2
    codomainFintype := inferInstance
    codomainNonempty := inferInstance
    statistic := id
    statistic_surjective := fun y => ⟨y, rfl⟩ }

/-- La base `EexFat` con su estadística de clase. -/
noncomputable def statEexFatClass : PackedFiniteStatistic packedEexFat :=
  { Codomain := Fin 2
    codomainFintype := inferInstance
    codomainNonempty := inferInstance
    statistic := EexFatClass
    statistic_surjective := by
      intro y
      fin_cases y
      · exact ⟨(0 : Fin 3), rfl⟩
      · exact ⟨(1 : Fin 3), by norm_num [EexFatClass]⟩ }

/-- **`packedEex` y `packedEexFat` son `S`-equivalentes**: muestras distintas, misma
tabla de masas de clases. -/
theorem packedEex_S_packedEexFat :
    packedFiniteSufficiencyRelation packedEex packedEexFat := by
  refine ⟨statEexId, statEexFatClass, Equiv.refl _, Eex_id_minimal,
    EexFat_class_minimal, ?_, ?_⟩
  · intro θ y
    letI : Fintype statEexId.Codomain := statEexId.codomainFintype
    letI : Nonempty statEexId.Codomain := statEexId.codomainNonempty
    letI : Fintype statEexFatClass.Codomain := statEexFatClass.codomainFintype
    letI : Nonempty statEexFatClass.Codomain := statEexFatClass.codomainNonempty
    fin_cases y
    · show inducedPMF Eex (id : Fin 2 → Fin 2) θ 0 =
        inducedPMF EexFat EexFatClass θ 0
      rw [inducedPMF_id_eq, EexFat_classMass_zero]
    · show inducedPMF Eex (id : Fin 2 → Fin 2) θ 1 =
        inducedPMF EexFat EexFatClass θ 1
      rw [inducedPMF_id_eq, EexFat_classMass_one]
  · rfl

/-- El producto con `packedFex` de dos bases `S`-equivalentes es `S`-equivalente:
instancia genuina (tipos de muestra `Fin 2 × Fin 2` y `Fin 3 × Fin 2`). -/
theorem packedEexFat_product :
    packedFiniteSufficiencyRelation
      (productPacked packedEex packedFex packedEex_positive packedFex_positive)
      (productPacked packedEexFat packedFex packedEexFat_positive packedFex_positive) :=
  packedFiniteSufficiencyRelation_product packedEex packedEexFat packedFex packedFex
    packedEex_positive packedFex_positive packedEexFat_positive packedFex_positive
    packedEex_S_packedEexFat (packedFiniteSufficiencyRelation_reflexive packedFex)

end PackedExample

end PackedCongruence

end ProductM1
end VennDiagrams

/-! ## Auditoría de axiomas -/

#print axioms VennDiagrams.ProductM1.likelihoodRelation_product
#print axioms VennDiagrams.ProductM1.proportional_product_iff_of_factorizations
#print axioms VennDiagrams.ProductM1.inducedPMF_product_statistic
#print axioms VennDiagrams.ProductM1.productStatistic_finiteSufficient
#print axioms VennDiagrams.ProductM1.productStatistic_fiberCriterion_iff
#print axioms VennDiagrams.ProductM1.quotientProductStatistic_finiteMinimalSufficient
#print axioms VennDiagrams.ProductM1.Eex_id_minimal
#print axioms VennDiagrams.ProductM1.Fex_id_minimal
#print axioms VennDiagrams.ProductM1.productStatistic_not_minimalSufficient
#print axioms VennDiagrams.ProductM1.sufficient_factorization_pos
#print axioms VennDiagrams.ProductM1.inducedPMF_comp
#print axioms VennDiagrams.ProductM1.inducedPMF_quotient_mk
#print axioms VennDiagrams.ProductM1.inducedPMF_productClass_eq
#print axioms VennDiagrams.ProductM1.inducedPMF_quotient_transport
#print axioms VennDiagrams.ProductM1.packedFiniteSufficiencyRelation_product
#check @VennDiagrams.ProductM1.packedFiniteSufficiencyRelation_product
#check @VennDiagrams.ProductM1.PositiveBase
#check @VennDiagrams.ProductM1.productPacked

#print axioms VennDiagrams.ProductM1.packedEex_positive
#print axioms VennDiagrams.ProductM1.packedEexFex_product_self

#print axioms VennDiagrams.ProductM1.EexFat_class_minimal
#print axioms VennDiagrams.ProductM1.packedEex_S_packedEexFat
#print axioms VennDiagrams.ProductM1.packedEexFat_product
#check @VennDiagrams.ProductM1.packedEex_S_packedEexFat
