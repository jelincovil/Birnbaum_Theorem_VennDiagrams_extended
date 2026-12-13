# Atlas unificado de suficiencia y condicionalidad

## Estado y alcance

Este documento registra la integración formal de tres frentes: las relaciones débiles de la tesis de Jaime Enrique Lincovil Curivil (2019), la condicionalidad estable de Michael Evans y Constantine Frangakis (2023), y los resultados de Birnbaum ya presentes en el repositorio. La implementación forma parte del mismo proyecto Lean. El atlas original está en `Lean/VennDiagrams/S19_EvidenceAtlas.lean`; la extensión de esta campaña está en S21–S28 y la auditoría terminal actual es `Lean/VennDiagrams/S29_FinalAxiomAudit.lean`.

La verificación actual distingue entre resultados demostrados, formulaciones modificadas por el marco formal y problemas que siguen abiertos. **No se usa la falsedad general del Lema A.3(a) como hipótesis, ni se atribuye a `SC_red` una inclusión en `C` que el repositorio refuta.** El significado de una igualdad funcional de evidencia es siempre «salvo reetiquetado».

No es una reproducción exhaustiva de todos los resultados de los tres documentos. La cobertura detallada abajo se limita a los enunciados del plan de integración; los resultados originales del artículo de Birnbaum se mantienen en `PAPER_COVERAGE.md` y en los índices originales.

## Fuentes, versiones y entorno

- J. E. Lincovil Curivil, *Representações de princípios estatísticos usando teoria de conjuntos*, tesis doctoral, IME–USP, versión corregida de junio de 2019, §3.2–3.3 y Apéndice A. Archivo consultado: `attachments/entiende-el-repositorio-contiene-t7d3/PhD-Thesis-Jaime-Lincovil-2.pdf`. La defensa indicada en esa versión es del 23 de mayo de 2019.
- D. Landers, *Minimal sufficient statistics for families of product measures*, Annals of Statistics 2(6) (1974), 1335–1339, DOI `10.1214/aos/1176342887`. El registro **Zbl 0295.62005** (zbMATH id 3462962, MSC 62B05, autor D. Landers `landers.dieter`) se consultó por la REST API de zbMATH Open el **2026-12-10**. Es antecedente bibliográfico para productos, no declaración de novedad matemática de S24. No se obtuvo revisión en zbMATH ni se contrastó la página primaria completa; buscar Project Euclid permitió localizar el resumen editorial, que exige las medidas perfectas y σ-álgebras numerablemente generadas. En consecuencia, no se identifica literalmente su hipótesis general con la finita positiva del módulo.
- M. Evans y C. Frangakis, *On resolving problems with conditionality and its implications for characterizing statistical evidence*, Sankhya A 85-A(2) (2023), 1103–1126. Archivo consultado: `attachments/entiende-el-repositorio-contiene-t7d3/s13171-022-00295-2.pdf`. Para las Proposiciones 3–6 se consultaron las pp. 1117–1118 y la prueba del apéndice, pp. 1125–1126. El artículo fue recibido en 2022 y aceptado en 2022; la publicación es de 2023.
- El manuscrito original del repositorio se identifica en `formalization.yaml` como `https://arxiv.org/abs/2609.26776v1`, presentado el 22 de septiembre de 2026 después de la primera certificación de Palomar. Su mapa de enunciados original no se ha reemplazado por el atlas.

Toolchain fijada: Lean 4.32.2, Elan 4.5.0 y Mathlib `905b95818eb32af7874a58b427f50c1711a5e96c`, conforme a `lake-manifest.json`. No se cambiaron los pins ni se mezcló `/opt/mathlib` con el build del proyecto. Los comandos de Lean usan `export PATH="$HOME/.elan/bin:$PATH"`.

## Resultado matemático unificado

Sea $\overline R$ la clausura por equivalencia y $\mathcal G_D^{(A)}$ la clase de procedimientos con codominio $A$ que preserva $D$. El módulo S19 recopila, para el universo empaquetado finito:

$$\overline C=L,\qquad \overline{C\cup S}=L,$$

$$S\subseteq SC_{\mathrm{red}}\subseteq L,\qquad
SC_{\mathrm{red}}\ \text{es una equivalencia},$$

$$\overline{C\cup SC_{\mathrm{red}}}=L,\qquad
\mathcal G_L^{(A)}=\mathcal G_C^{(A)}\cap\mathcal G_{SC_{\mathrm{red}}}^{(A)}.$$

Para las relaciones débiles de la tesis obtiene:

$$\overline{S_W\cup C_W}=L,\qquad \overline{H_W}=\overline{C_W},$$

$$\mathcal G_L^{(A)}=\mathcal G_{S_W}^{(A)}\cap\mathcal G_{C_W}^{(A)}.$$

La raíz contiene las versiones relacionales de $\overline{H_W}=\overline{C_W}$ tanto en el esqueleto general de cadenas como para la instancia `CWmix` en el universo `WBase`. No se usó A.3(a).

Las **igualdades de clases son válidas para todo tipo $A$, incluso vacío**. Las inclusiones estrictas de clases débiles, por el contrario, usan `[Nonempty A]`:

$$\overline{C_W}\subsetneq L,\qquad S_W\cup\overline{C_W}\subsetneq L,$$

$$\mathcal G_L^{(A)}\subsetneq\mathcal G_{S_W}^{(A)},\qquad
\mathcal G_L^{(A)}\subsetneq\mathcal G_{C_W}^{(A)}\quad [A\ \text{no vacío}].$$

Constantes principales: `VennDiagrams.packed_evidence_atlas`, `VennDiagrams.WeakRelations.weak_evidence_atlas` y `VennDiagrams.WeakRelations.weak_preservingClass_strict_atlas`.

## Tesis 2019: cobertura por resultado

| Fuente | Estado formal | Nombre o módulo principal |
|---|---|---|
| §3.2, proporcionalidad de verosimilitudes | Exacta en el universo `WBase`; no se exige igualdad de observaciones | `WeakRelations.Lrel`, `SWrel` |
| Lema 3.2(a), $S_W$ equivalencia | Probado | `SWrel_isEquivalence` |
| Lema 3.2(b), $C_W$ no reflexiva ni transitiva | Probado con testigos explícitos | `CWrel_irrefl`, `CWrel_not_transitive` |
| Lema 3.2(c), $\overline{C_W}\subsetneq L$ | Reparado mediante el invariante de potencias de 2 | `closure_CW_ssubset_L`, `CWrel_strict` |
| Lema 3.2(d), $S_W\cup\overline{C_W}\subsetneq L$ | Probado sin A.3(a) | `SW_union_closureCW_ssubset_L` |
| Lema 3.3, inclusiones estrictas de $\mathcal G$ | Probado con `[Nonempty A]` | `preservingClass_L_ssubset_SW`, `preservingClass_L_ssubset_CW` |
| Teorema 3.2, $\mathcal G_L=\mathcal G_{S_W}\cap\mathcal G_{C_W}$ | Probado para todo $A$ | `closure_SW_CW_eq_L`, `preservingClass_L_eq_SW_inter_CW` |
| Lema 3.4, $\overline{H_W}=\overline{C_W}$ | Probado por inclusión de cadenas, sin A.3(a) | `WeakChain.eqvGen_sameChain_eq_eqvGen_weakCond`, `WeakChain.eqvGen_HW_eq_eqvGen_sameChain` |
| A.3(b), determinación del componente | Contexto distinto, sin confundirlo con álgebra de $\mathcal G$ | `WeakChain.treeUp_functional`, `A3Repair` |
| A.3(a) | **Refutado** en general; se aísla la hipótesis que lo repara | `WeakChain.not_a3a_treeUp`, `A3Repair.a3a_iff_transitive` |
| Pesos bajo mezclas justas | Extensión aritmética; no prueba por sí sola las estrictudes del universo completo | S14, `FairMixture` |

`SameExperiment` compara experimentos mediante una biyección compatible con las PMFs. `SWrel` añade proporcionalidad positiva de las verosimilitudes observadas. Esto corrige la formulación descartada que exigía observaciones iguales.

En la mezcla, si las verosimilitudes de los componentes satisfacen $\ell_I=k\ell_J$, los dos valores resultantes son $\tfrac12k\ell_J$ y $\tfrac12\ell_J$: son proporcionales, pero no necesariamente iguales.

S14 obtiene además que el casco por puntos medios de $\{0,1\}$ es exactamente el conjunto de racionales diádicos de $[0,1]$, que una jerarquía de profundidad $n$ alcanza exactamente $k/2^n$, que $1/3$ no se alcanza con selector justo y que sí con selector $1/3$. Son teoremas aritméticos sobre la familia de monedas, no una caracterización general de las componentes de $\overline{C_W}$.

## Evans–Frangakis 2023: cobertura por proposición

| Proposición | Estado | Fidelidad y prueba |
|---|---|---|
| 1: fuerte $\leftrightarrow$ estable | Demostrada | `EF.strongAncillary_iff_stableAncillary`. Formalización sobre pesos reales arbitrarios, por tanto más fuerte que la lectura probabilística; `mixtureModel` recupera el modelo mezcla probabilístico |
| 2(i): estable/fuerte $\leftrightarrow$ minimal | Demostrada | `EF.stableAncillary_iff_minimalAncillary`. La comparación con la formulación de Basu se trata en S10–S11 |
| 2(ii): existe maximal minimal ancillary | Demostrada, con el laminal explícito | `EF.laminalCell_minimalAncillary`, `EF.exists_maximal_minimalAncillary` |
| 3: $SC$ equivalencia | Demostrada para $SC_{\mathrm{red}}$ finito efectivo | `packedFiniteReducedStableConditionalityRelation_isEquivalence` |
| 4: $S\subset SC$ | Demostrada para $SC_{\mathrm{red}}$, con la separación estricta en $\Theta=\mathrm{Fin}\,2$ | `packedFiniteSufficiencyRelation_le_reducedStableConditionality`, `StrictnessSCLift.packedFiniteSufficiencyRelation_lt_reducedStable`; no se extiende a parámetros subsingleton |
| 5: bases condicionales relacionadas por $S$ | **Demostrada** | `EF.evans_frangakis_proposition5`, con el ensamblaje exacto `EF.cellBase_sufficiency_of_reducedStable_witness` |
| 6: $Ev_{SC}=Ev_{MS}\circ Ev_{SC}=Ev_{SC}\circ Ev_{MS}$ | **Demostrada como funciones del cociente por $S$** | `EF.EvMS`, `EF.EvSC`, `EF.evSC_eq_evMS_comp_evSC`, `EF.evSC_eq_evSC_comp_evMS` |

### Cómo se cerró la Proposición 5

El reetiquetado $h$ de un testigo de $SC_{\mathrm{red}}$ se restringe a una equivalencia entre subtipos de celdas. La pertenencia se caracteriza por la existencia de un parámetro con masa condicional positiva (`mem_laminalCell_iff_exists_pos_conditional`), de modo que la igualdad condicional transporta celdas en ambas direcciones. Las identidades de las celdas son minimales suficientes por `cellModel_identity_minimalSufficient` e `inducedModel_identity_minimalSufficient`. Con ello se comprueban todas las cláusulas de `packedFiniteSufficiencyRelation`: estadísticas minimales suficientes, reetiquetado, igualdad de modelos inducidos y correspondencia del valor observado.

No se omitió `hobs`. La revisión independiente produjo un modelo con PMF $(1/2,1/2)$ bajo un parámetro y $(1/4,3/4)$ bajo otro, con celda laminal completa: la cláusula laminal se mantiene, pero los valores observados distintos impiden $S$. Ese contraejemplo auxiliar está en `.ultramath/smxguet7l/m4/ObservedClauseNecessary.lean` y fue compilado y auditado; no es una importación de la raíz.

### Qué significa la Proposición 6 funcional

`EvidenceClass` es `Quotient sufficiencySetoid`. `EvMS` y `EvSC` descienden a ese cociente mediante representantes canónicos. La Proposición 5, junto con la identificación de dos estadísticas minimales suficientes, prueba que `EvSC` no depende del representante. Las dos ecuaciones son igualdades literales de funciones endomorfas del cociente, no meras caracterizaciones de `SC_red`.

El artículo deja el codomain de sus evidencias indeterminado y admite versiones equivalentes del mss. El cociente es la implementación formal de esa lectura. No se afirma igualdad literal entre empaquetados que contienen portadores, modelos y pruebas distintos. Un revisor independiente comprobó además, en `.ultramath/smxguet7l/m5/E1_vacuity.lean`, que existen dos bases no relacionadas por $S$; el cociente no se colapsa a un punto.

## Divergencias de fuente y reparaciones

### 1. A.3(a) no es válido en general

La tesis afirma que, si $I_1\neq I_2$ no están en una misma cadena, dos cadenas que los contienen no pueden compartir su otro extremo. En la prueba usa «$H_W$ es simétrica y transitiva», aunque §3.3 observa correctamente que $H_W$ no es transitiva. La configuración de ramas de la propia Figura 3.3 refuta A.3(a): dos supermezclas distintas de una componente común no forman una misma cadena.

La reparación no consiste en postular esa transitividad. Se demostraron en su lugar:

- $\overline{H_W}=\overline{C_W}$ directamente por inclusión de cadenas;
- $\overline{C_W}\subsetneq L$ por el invariante de potencias de 2;
- las hipótesis de no bifurcación/no-split que sí dan A.3(a).

Nombres: `WeakChain.not_a3a_treeUp`, `WeakChain.not_a3aHW_treeUp`, `A3Repair.a3a_of_functional_injective`.

### 2. La ecuación (3.3) no es una identidad general

La tesis introduce (3.3) bajo la hipótesis explícita de que el modelo base no es una mezcla. Un ancestro común no implica pertenecer a una misma cadena. Por eso no se usa (3.3) como igualdad estructural general. `WeakChain.eq33_false` refuta la versión general; S13 registra las condiciones bajo las cuales se recupera la fórmula. No se cambia el enunciado fuente para eliminar esta distinción.

### 3. No se reconcilia $SC_{\mathrm{red}}\subset C$

EF enuncia en la p. 1117 que $SC\subset C$. Para la definición empaquetada del repositorio se demuestra lo contrario:

$$SC_{\mathrm{red}}\nsubseteq C.$$

El teorema es `packed_reduced_stable_not_le_conditionality_all_parameters`; el ejemplo promovido del artículo es `packed_sufficiency_extension_not_le_conditionality`. Esto no se presenta como una reconciliación con EF, ni se usa la presunción «obvia» del artículo como hipótesis. La discrepancia puede depender de la condicionalidad concreta elegida por cada marco; fuera del universo finito empaquetado no se hace una afirmación universal sobre la $C$ de Evans.

### 4. Pesos probabilísticos frente a pesos reales

EF cuantifica sobre distribuciones de probabilidad en las mezclas. S10 permite pesos reales arbitrarios y prueba las equivalencias también en ese marco más general. Por tanto, «más fuerte» significa que implica la lectura probabilística, no que ambas definiciones sean literalmente idénticas. El archivo construye un `FiniteModel` de mezcla real, con aditividad, no negatividad solo para pesos probabilísticos y normalización bajo las hipótesis correspondientes.

### 5. La mss intermedia en la Proposición 3

Dos testigos de $SC_{\mathrm{red}}$ pueden usar estadísticas minimales suficientes distintas para la misma base central. La cuenta publicada no fija suficientemente esa identificación. S07 la construye mediante `exists_relabel_of_two_minimal_sufficient`, comparando fibras de verosimilitud y transportando la estructura laminal. La prueba del artículo contiene además una errata tipográfica $M_1$/$M_2$ en la cadena transitiva; no se incorpora esa errata al código.

`preservingClass_union` y `preserves_union_iff` son lemas generales de álgebra de procedimientos de S01. No son A.3(b) y no constituyen una dependencia sobre la determinación jerárquica de componentes. El atlas no usa A.3(a).

## Estrictudes resueltas

Las dos afirmaciones que estaban abiertas están ahora formalizadas, con su alcance explícito:

$$S\subsetneq SC_{\mathrm{red}}\quad(\Theta=\mathrm{Fin}\,2),\qquad
SC_{\mathrm{red}}\subsetneq L\quad(\Theta\ \text{finito no trivial}).$$

Ambas son polimorfas en el universo muestral `Type v`.

### Testigo de $S\subsetneq SC_{\mathrm{red}}$

S18 utiliza dos modelos con $\Theta=\mathrm{Fin}\,2$ y muestra de cuatro puntos. Sus tablas son:

| base | $\theta=0$ | $\theta=1$ |
|---|---|---|
| $I$ | $(1/8,3/8,1/4,1/4)$ | $(1/4,1/4,1/16,7/16)$ |
| $J$ | $(1/12,1/4,1/3,1/3)$ | $(1/6,1/6,1/12,7/12)$ |

Los eventos $\{0,1\}$ y $\{2,3\}$ son ancillaries en ambos modelos, con masas respectivas $1/2,1/2$ en $I$ y $1/3,2/3$ en $J$. Los cálculos de diferencias escaladas muestran que ningún ancilario separa una celda. Por ello $\{0,1\}$ es central y es la celda laminal observada; las PMFs condicionales coinciden exactamente. La identidad es minimal suficiente en ambos, y $SC_{\mathrm{red}}$ se satisface con reetiquetado identidad.

En cambio, $S$ exige igualdad de los modelos inducidos bajo una biyección. $J$ asigna $1/3$ bajo $\theta=0$ a los puntos $2$ y $3$, mientras que $I$ lo hace solo en el punto $1$; la biyección requerida no puede ser inyectiva. Teoremas: `StrictnessSC.SCred_IJ`, `StrictnessSC.not_S_IJ`, `StrictnessSCLift.packedFiniteSufficiencyRelation_lt_reducedStable`. El levantamiento `StrictnessSCLift` conserva la identidad minimal y transporta las celdas y PMFs a `ULift`. La reproducción racional auxiliar `verify_numbers.py` reproduce las mismas particiones ancilares y la ausencia de tal biyección.

Con $\Theta$ subsingleton, las dos relaciones coinciden, de modo que la separación requiere al menos dos parámetros. Esto también está en S18.

### Testigo de $SC_{\mathrm{red}}\subsetneq L$

S17 obtiene primero el invariante general: toda estadística minimal suficiente y sobreyectiva induce una equivalencia entre su codominio y el cociente de clases de verosimilitud. El reetiquetado exigido por $SC_{\mathrm{red}}$ implica, por tanto,

$$\operatorname{Nonempty}(Q_I\simeq Q_J),$$

donde $Q_I$ es dicho cociente. Se construyen luego dos bases con dos y tres clases, respectivamente, pero cuyas verosimilitudes observadas son proporcionales con factor $3/2$. Están en $L$ y no pueden cumplir $SC_{\mathrm{red}}$. El uso de `ULift` en muestras y rangos demuestra la estrictud en todo universo muestral y para todo $\Theta$ finito no trivial. Nombres: `gNonempty_equiv_classQuotient_of_reducedStable`, `gbaseX_gbaseY_likelihood`, `gbaseX_gbaseY_not_reducedStable`, `reducedStable_lt_likelihood`.

El agente también verificó un segundo ejemplo con el mismo número de clases donde falla directamente la cláusula laminal. Esa comprobación auxiliar no fue necesaria para la estrictud general integrada.

`packed_strict_atlas_two_parameters` reúne las dos estrictudes en $\Theta=\mathrm{Fin}\,2$; `packed_strict_atlas_nontrivial_parameters` expone la segunda para todo parámetro finito no trivial.

## Extensión de la campaña: S21–S29

La fase de ejecución integral añade nueve módulos a los veinte anteriores. **La implementación y la verificación del alcance descrito aquí están completas; no se afirma que todas las preguntas exploratorias R1–R5 estén matemáticamente cerradas.** La tabla distingue pruebas de observaciones computacionales y de cuestiones abiertas.

| Módulo | Resultado incorporado | Alcance exacto |
|---|---|---|
| S21 `ConditionalityIndependence` | $|X|\le3\Rightarrow$ ancilaridad = centralidad; puente de masas compuestas; control de código; positividad estricta | $|X|\le3$ no exige positividad; las demás partes usan sus dominios empaquetados explícitos |
| S22 `AncillaryStructure` | Fibras de ancilares minimales, uniones y clasificación por particiones de celdas laminales | Las operaciones se expresan sobre relaciones de fibra, no con una instancia única de `Lattice` |
| S23 `LaminalReduction` | Dos condiciones suficientes para naturalidad; dos contraejemplos; caso límite de factorización | Ninguna de las dos inclusiones vale en general; la definición reduced-first no se sustituye |
| S24 `ProductCongruence` | Congruencia de $S$ para productos independientes positivos; suficiencia del producto; criterio exacto para minimalidad | Las cuatro bases de entrada satisfacen `PositiveBase` |
| S25 `ProductSCRedFailure` | Contraejemplo finito a la preservación de $SC_{red}$ por productos | Es un producto explícito en $\mathrm{Fin}\,3\times\mathrm{Fin}\,2$, con cinco clases por lado |
| S26 `SpectralNormalForms` | Normalización canónica marcada de $S$ y $SC_{red}$ | Relaciones hasta biyección de tablas, no complejidad de cómputo ni fibras de `EvSC` |
| S27 `DecisionRisk` | Transporte de riesgo condicionado y descomposición exacta del riesgo total | Problemas finitos con reglas deterministas y pérdidas reales finitas |
| S28 `ExplorationAtlas` | Índice formal de resultados y límites de la exploración | No añade cierres falsos de las conjeturas restantes |
| S29 `FinalAxiomAudit` | Auditoría de dependencias de todos los resultados promovidos | Controla axiomas, no fidelidad semántica por sí sola |

En todas las afirmaciones empaquetadas, $\Theta$ es finito y no vacío, y cada resultado muestral tiene masa positiva para algún parámetro (`all_outcomes_effective`). Cuando se anuncia positividad estricta (`PositiveBase`) se exige masa positiva para **todos** los parámetros y puntos. No se debe confundir esta condición más fuerte con el soporte efectivo total del paquete.

### Casos límite y estructura de ancilares minimales

S21 demuestra, sin hipótesis de positividad, que para $|X|\le3$ dos eventos ancilares tienen intersección ancilaria, de donde
$$
\operatorname{CentralEvent}(E,s)\Longleftrightarrow\operatorname{AncillaryEvent}(E,s).
$$
Por tanto las celdas laminales son los átomos determinados por los eventos ancilares. Con el testigo previo de cuatro puntos de S12 se tiene además la cota exacta **cuatro** para el fallo de ancillaridad conjunta de dos estadísticas Bool-ancilares.

S22 caracteriza los ancilares minimales mediante sus fibras centrales y mediante factorización por el laminal. El par de estadísticas realiza el ínfimo de las relaciones de fibras; el cociente por el supremo realiza el supremo. La clasificación exacta es
$$
\{s:\operatorname{Setoid}(X)\mid \operatorname{laminalSetoid}(E)\le s\}
 \simeq \operatorname{Setoid}(\operatorname{LaminalCells}(E)),
$$
construcción `EF.coarseningEquivCellSetoid`. Como los codominios varían, el módulo no impone una única estructura de tipo `Lattice`. La implicación que necesita indicadores queda en el universo muestral de la definición, `Y : Type v`; no se reivindica una variante eliminada de universos. Estos resultados son una **presentación/certificación formal** en este repositorio, no el descubrimiento de la taxonomía de Basu ni un nuevo contraejemplo a EF.

### Productos de experimentos: teorema positivo y contraejemplo

Para dos experimentos independientes, la afirmación ingenua «el par de estadísticas minimales suficientes es minimal suficiente» es **falsa**, aun con positividad estricta. S24 proporciona el testigo
$$
E_0=(1/2,1/2),\quad E_1=(1/3,2/3),\qquad
F_0=(1/2,1/2),\quad F_1=(2/3,1/3).
$$
Las identidades son minimales suficientes en cada factor, pero en $E\otimes F$ los puntos $(0,0)$ y $(1,1)$ tienen la misma verosimilitud $(1/4,2/9)$. El teorema `productStatistic_not_minimalSufficient` refuta el atajo; `productStatistic_finiteSufficient` conserva solamente la suficiencia y `productStatistic_fiberCriterion_iff` da el criterio correcto.

La congruencia de suficiencia **sí** se prueba por otra ruta. Si $I\sim_S I'$, $J\sim_S J'$ y las cuatro bases son estrictamente positivas, entonces
$$
I\otimes J \sim_S I'\otimes J'.
$$
El nombre exacto es `ProductM1.packedFiniteSufficiencyRelation_product`. Las estadísticas testigo son clases de verosimilitud del producto reducido, con las equivalencias canónicas de cocientes; no el par crudo de minimales. La positividad se utiliza para hacer efectivos todos los pares del producto. El resultado no se anuncia con ceros fuera de soporte ni para parámetros infinitos. Landers (1974) es el antecedente indicado arriba, sin afirmar que sus hipótesis generales coinciden con las del enunciado Lean.

En contraste, S25 prueba que $SC_{red}$ no es congruente para esos productos. Con
$$
I=\begin{pmatrix}1/5&1/5&3/5\\1/5&2/5&2/5\end{pmatrix},\qquad
I'=\begin{pmatrix}1/5&2/5&2/5\\1/5&1/5&3/5\end{pmatrix},\qquad
J=\begin{pmatrix}1/3&2/3\\1/2&1/2\end{pmatrix},
$$
los productos $P=I\otimes J$ y $Q=I'\otimes J$ tienen cinco clases cada uno. En $P$ la clase observada agrupa $(0,0)$ con $(1,1)$. Después de reducir, las colecciones centrales y las celdas observadas son
$$
\begin{array}{c|c|c}
 &\text{eventos centrales}&\text{celda observada}\\\hline
P:&\emptyset,\{3\},\{0,1,2,4\},X&\{0,1,2,4\}\\
Q:&\emptyset,\{2,3\},\{0,1,4\},X&\{0,1,4\}.
\end{array}
$$
Las celdas se calcularon propiamente con `ReducedStable.laminalCell`. Si hubiera un testigo de $SC_{red}$, las dos estadísticas minimales serían inyectivas y las biyecciones transportarían las PMF condicionales; los puntos 2 y 3 de $Q$ quedarían enviados fuera de la celda de $P$, forzados ambos al punto 3. Esto contradiría la inyectividad. El teorema `ProductSC.not_reducedStable_prodP_prodQ` cierra el argumento: el obstáculo de contar clases de S17 no basta, porque hay cinco en ambos lados. `results/verify_product_cells.py` reproduce la agrupación, las masas inducidas, las celdas y las 120 biyecciones que fijan la observación, todas incompatibles. **Ese cálculo auxiliar es evidencia reproducible, no sustituto de la prueba Lean.**

### Qué ocurre al reducir una celda laminal

S23 descarta las dos inclusiones incondicionales entre
$$T(\Lambda_E(x))\quad\text{y}\quad
\Lambda_{\mathrm{ind}(E,T)}(T(x)),$$
incluso si $T$ es minimal suficiente.

1. En el testigo de cuatro puntos, $T=(0,0,1,2)$ es minimal suficiente, $\Lambda_E(0)=\{0,2\}$, su imagen es $\{0,1\}$ y la celda inducida es toda la muestra inducida; así, la reducción elimina distinciones laminales.
2. En cinco puntos, las masas son $(1,1,2,2,4)/10$ frente a $(2,3,1,1,3)/10$. El modelo original tiene sólo eventos centrales triviales, la proyección a clases de verosimilitud es minimal suficiente, pero la reducción crea la celda $\{0,3\}$ frente a imagen toda. `LaminalAuditM5.no_monotonicity_in_either_direction` resume ambos resultados.

S23 contiene además una reparación **condicional**, no necesaria y suficiente:

- si la celda laminal factoriza por $T$, vale $\Lambda_{\mathrm{ind}}\subseteq T(\Lambda_E)$;
- si todo evento ancilario del original es unión de celdas laminales, vale $T(\Lambda_E)\subseteq\Lambda_{\mathrm{ind}}$;
- las dos hipótesis dan igualdad.

Con $|X|\le3$, la segunda hipótesis es automática; por ello la segunda inclusión no necesita supuestos sobre $T$. **La factorización no es automática**, ni siquiera para $T$ minimal suficiente: con parámetro `PUnit` y tres puntos uniformes, las celdas son singleton y la constante es mss, pero no factoriza las celdas (`NoFactorCardThree.card_le_three_minimal_not_factor`). La igualdad de naturalidad vale en ese ejemplo por degeneración del inducido, no por la hipótesis ausente.

El módulo S21 sí certifica
$$\operatorname{inducedPMF}_E(A\circ T)=
 \operatorname{inducedPMF}_{\mathrm{ind}(E,T)}(A),$$
y que una estadística ancilaria $A$ del inducido da $A\circ T$ ancilaria en el original. En particular, $\Lambda_{\mathrm{ind}(E,T)}\circ T$ es ancilaria en el modelo original. Esto permite interpretar la condicionalidad tras reducción como condicionalidad por un ancilario original, pero **no demuestra la ecuación semántica global** $SC\subseteq S\circ C\circ S$. No es correcto emplear la no naturalidad de la construcción laminal completa como refutación de EF: su formulación restringe los ancilares mediante $A_M$.

### Espectros marcados, riesgo y dependencia del código

S26 fija la mss canónica y define `EvidentialSpectrum`: portador finito no vacío, tabla real indexada por parámetro y portador, y una columna marcada para la observación. Una equivalencia es una biyección que preserva toda la tabla y la marca. Se prueban, en ambas direcciones,
$$
\operatorname{Spec}_S(I)\simeq\operatorname{Spec}_S(J)
 \Longleftrightarrow S(I,J),$$
$$
\operatorname{Spec}_{SC}(I)\simeq\operatorname{Spec}_{SC}(J)
 \Longleftrightarrow SC_{red}(I,J).
$$
También están las versiones literales `profile`: multiconjunto de columnas más columna observada. El contenido estadístico es que cualquier mss se normaliza a la canónica, reutilizando S07 y equivariancia laminal en el inducido. No se usa naturalidad de las celdas originales. La nomenclatura «espectral» es propia del repositorio; no se presenta como de Basu o EF. Tampoco se ofrece decidibilidad con coste acotado ni clasificación de complejidad.

S27 define, para acción determinista $d:X\to A$ y pérdida finita,
$$
r_{\mathrm{cond}}(\theta)=\sum_y\ell(d(y),y)\,
 \operatorname{laminalConditionalPMF}(E,x_0,\theta,y),\qquad
r_{\mathrm{tot}}(\theta)=\sum_x\ell(d(x),x)E_\theta(x).
$$
La igualdad de PMF condicionales transporta el primer riesgo; bajo biyección se transportan también acción y pérdida. Las pérdidas puntuales recuperan cada probabilidad condicional, por lo que la igualdad para toda esa familia es recíprocamente equivalencia de PMFs (`condRisk_pointLoss_family_eq_iff`). Si $m$ es la masa ancilaria de la celda, independiente de $\theta$, la identidad exacta es
$$r_{\mathrm{tot}}(\theta)=m\,r_{\mathrm{cond}}(\theta)+
 \operatorname{cellRisk}_{\Lambda^\complement}(\theta).$$
No se postula que el residuo desaparezca; sólo se anula bajo una restricción de soporte explícita.

En el testigo de S18, los riesgos condicionales para predicción son iguales ($1/4$ en $\theta=0$ y $1/2$ en $\theta=1$), mientras los riesgos totales en $\theta=0$ son $5/8$ y $3/4$. Para la pérdida concentrada en la celda se obtiene $1/8=(1/2)(1/4)$ frente a $1/12=(1/3)(1/4)$. Como los valores $1/4$ y $1/2$ difieren, la igualdad entre experimentos no es una degeneración a riesgo constante. Hay transporte y descomposición, **no** optimalidad de Bayes o minimax, reglas aleatorizadas o dominancia. Los pesos de las mezclas paramétricas son reales y su normalización, si se requiere lectura de Bayes, debe imponerse aparte.

El control `CodeSensitivity.not_conditionality_of_code_change` añade una advertencia semántica: dos bases con igual modelo, tipo muestral y valor observado pueden no ser $C$-relacionadas si el `outcomeCode` cambia de $x\mapsto x$ a $x\mapsto x+5$. El resto de las cláusulas se cumple con el ancilario constante y la identidad; falla solamente la cláusula de códigos. Por tanto, cuando el atlas habla de $C$ lo hace sobre **representaciones codificadas**. Las pruebas existentes $\overline C=L$ permanecen válidas en ese universo; este informe no introduce una $C$ sin códigos ni transfiere automáticamente a ella la no transitividad o las separaciones del atlas. La comparación literal $SC_{red}\nsubseteq C$ frente a $SC\subset C$ de EF se mantiene como diferencia de representaciones/semánticas, no como errata universal.

## Límites restantes y plan abierto

La ejecución e integración están terminadas, pero no todos los programas matemáticos propuestos. Quedan explícitamente abiertos:

1. La caracterización exacta de las fibras
   $$\operatorname{EvSC}([I]_S)=\operatorname{EvSC}([J]_S)
   \Longleftrightarrow SC_{red}(I,J),$$
   no se deduce de las formas espectrales de S26. Tampoco se ha probado una equivalencia global `C=SC` en cocientes, ni debe hacerlo el teorema de no reducción de la Proposición 6.
2. La interpretación completa $SC\subseteq S\circ C\circ S$ necesita construcciones de bases condicionales, cierres de suficiencia y ecuaciones entre objetos todavía no formalizadas. El puente ancilario de S21 es sólo un componente.
3. Las hipótesis de naturalidad laminal de S23 son suficientes; no se probó que sean necesarias. Tampoco se ofrece un push-forward general de celdas: ambas direcciones están refutadas. La clasificación exacta de cuándo vale la igualdad en $|X|\le3$ sigue abierta.
4. La forma espectral es una equivalencia relacional finita. Faltan límites inferiores de complejidad, una clasificación computacional de `CentralEvent` y un algoritmo eficiente para `SC` sin enumerar ancilares. **No está probada dureza coNP para `laminalCell`.** Los problemas `AncillaryEvent` de evento fijo y `CentralEvent` tienen cuantificadores distintos y no se confunden.
5. No se demuestra optimalidad decisoria ni se incorporan reglas aleatorizadas o pérdidas generales. Las mezclas reales más generales de S10 implican la lectura probabilística cuando sus hipótesis se instancian; no son literalmente la misma formalización.
6. Los resultados de producto se limitan a las hipótesis expuestas; el producto de mss crudos no es un teorema disponible. No se transportan a soportes no empaquetables ni se sustituye la fuente de Landers por una lectura sin hipótesis.

Las rutas descartadas quedan fuera de la biblioteca: la identidad entre reducciones $
ho(E\otimes F)\simeq
ho(
ho E\otimes
ho F)$ usada en un borrador, la naturalidad laminal incondicional y el borrador `.scratch/ProductCongruence.lean`. Los nuevos módulos no importan de `.ultramath` ni `.scratch`.

## Verificación mecánica

La arquitectura numerada final es S01–S29. El auditor terminal descubre el último módulo de `NUMBERED_MODULE_ORDER.csv`, por lo que una renumeración futura no deja una referencia a S20 silenciosamente obsoleta. El extractor del catálogo omite comentarios Lean conservando líneas y encabezados, usa namespaces anidados y acepta identificadores con apóstrofos. Estas son mejoras de trazabilidad, no relajaciones de la política de pruebas.

Resultados de la ejecución final:

- `python3 scripts/check_numbered_order.py`: **29 módulos**, orden contiguo, inventario e imports acíclicos.
- `lake build VennDiagrams`: **8.685 trabajos exitosos**.
- `python3 scripts/check_lean_declaration_catalogue.py`: **1.767 declaraciones** (todas las detectadas por el extractor validado), con coincidencia exacta con fuentes, nombres únicos, elaboración completa y sólo axiomas estándar.
- `lake env lean Lean/VennDiagrams/S29_FinalAxiomAudit.lean`: **197 informes promovidos**, sólo `propext`, `Classical.choice` y `Quot.sound`.
- `bash verify.sh --code-only`: **9/9 etapas**, sin descargar una nueva caché (`VENN_SKIP_CACHE_DOWNLOAD=1`), manteniendo los pins.
- Firmas del manuscrito original: **11**, con **100 declaraciones** relacionadas; aserciones del manuscrito: **156**, con **339 declaraciones** resueltas y compiladas.
- Reproducción racional: `results/verify_product_cells.py` y `results/verify_decision_risk.py` terminan, respectivamente, con `all exact product checks passed` y `all exact checks passed`.
- `sha256sum -c REPLICATION_MANIFEST.sha256`: **62 archivos distribuidos** verificados.
- `git diff --check`: sin incidencias de espacios en blanco.

El catálogo, la lista de promociones y el manifiesto se regeneraron sobre los archivos finales; no se reutilizan los totales antiguos como si siguieran vigentes. Las fuentes S01–S29 no contienen `sorry`, `admit`, `native_decide`, axiomas propios ni aumento de `maxHeartbeats`. El bloque original `Challenge.lean` conserva deliberadamente sus 21 `sorry` de la interfaz desafío, fuera de la biblioteca probada.

Comandos reproducibles desde la raíz:

```bash
export PATH="$HOME/.elan/bin:$PATH"
python3 scripts/check_numbered_order.py
lake build VennDiagrams
python3 scripts/check_lean_declaration_catalogue.py
VENN_SKIP_CACHE_DOWNLOAD=1 bash verify.sh --code-only
python3 results/verify_product_cells.py
python3 results/verify_decision_risk.py
sha256sum -c REPLICATION_MANIFEST.sha256
git diff --check
```

El detalle de ejecución y los marcadores completos se registran en `results/VERIFICACION_FINAL.md`. El manifiesto conserva los archivos ya distribuidos y añade S21–S29, los dos comprobantes racionales y la auditoría/colección de fuentes. No incluye `.ultramath`, `.skill`, `.scratch`, `.lake`, oleans, logs ni borradores de trabajo. Los resultados publicados de la raíz no importan esos directorios.

La auditoría bibliográfica auxiliar está en `results/AUDITORIA_FUENTES.md` y su tabla en `results/fuentes.csv`. Marca primarias, referencias de segunda mano y ausencia de texto completo. No se presenta como revisión independiente de todas las fuentes ni como prueba de novedad mundial. La revisión del enjambre activo usó ocho agentes `deepseek/deepseek-v4.1-flash`; siete direcciones se aceptaron en la primera revisión y la octava tras corregir la conclusión de naturalidad para $|X|\le3$ y añadir `NoFactorCardThree`. El coordinador compiló los candidatos, revisó enunciados y pruebas relevantes e integró la raíz. Problemas exploratorios no probados quedan en la sección anterior, no ocultos tras los marcadores de compilación.

## Revisión y responsabilidad

La interpretación de fuentes no se sustituye por el build. S21–S29 certifican teoremas Lean con hipótesis públicas; S28 documenta los límites, pero una mención en comentarios no es una prueba de las conjeturas abiertas. La discrepancia literal `SC_red ⊄ C` frente a EF es una cuestión de semántica/codificación aún no reconciliada en general, no una errata universal ni una justificación para usar `SC_red ⊆ C` como hipótesis.

Los archivos `.ultramath` son artefactos de la campaña; el proyecto distribuible es autónomo. Las modificaciones previas de `formalization.yaml` y del manifiesto se han conservado en contenido y alcance, añadiendo los nuevos artefactos sin commits, push, limpieza de dependencias ni cambios de pins.
