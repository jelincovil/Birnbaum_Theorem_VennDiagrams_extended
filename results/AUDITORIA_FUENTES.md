# M7 — Auditoría de fuentes, calibración de definiciones y el diagnóstico «SC_red ⊄ C»


> **Nota de edición del coordinador.** Este es el registro documental de la
> campaña, no una prueba adicional ni una bibliografía exhaustiva. El cuadro de
> verificación de cada entrada diferencia PDF primario, fuente de segunda mano
> e índice. Después se obtuvo directamente en zbMATH Open, mediante su REST API
> y sin texto del artículo, el registro **Zbl 0295.62005** para Landers (1974),
> con MSC 62B05, DOI 10.1214/aos/1176342887; no hay revisión ni resumen en esa
> respuesta y no se verificó la página primaria. La atribución correcta es
> «antecedente bibliográfico identificado», no identidad literal de hipótesis.
>
> La parte temprana de este registro propuso una lectura literal del producto
> de estadísticas minimales que el trabajo posterior refutó en Lean. El teorema
> final de S24 está corregido: usa clases de verosimilitud del producto reducido
> y explicita cuatro hipótesis `PositiveBase`; véase
> [Informe de integración](INFORME_INTEGRACION.md). Las propuestas de normalidad
> laminal incondicional y composición `SC ⊆ S∘C∘S` no se han promovido. También
> debe corregirse la observación temprana `|X|≤3`: para naturalidad de la imagen
> sólo una inclusión es automática, la otra exige la factorización laminal.

> **Errata 2026-12-10, segunda edición del coordinador (posterior a la primera
> nota).** Tres puntualizaciones tras cerrar la integración:
>
> 1. **Landers (1974) delimita familias producto, no este testigo.** El enunciado
>    publicado concierne a familias obtenidas tomando productos de medidas
>    perfectas sobre σ-álgebras numerablemente generadas (resumen localizado en
>    Project Euclid; registro zbMATH Open `Zbl 0295.62005`). El producto de S24/S25
>    comparte el mismo parámetro $\theta$ entre factores, así que Landers **no**
>    es ni una prueba ni una refutación de la congruencia de `S` que prueba S24.
>    La antigua recomendación de esta misma auditoría («M1 debe citar a Landers
>    como prior art de su teorema») es, por tanto, imprecisa: S24 formaliza la
>    congruencia de suficiencia empaquetada bajo positividad estricta, usando el
>    cociente de clases de verosimilitud del producto, no la mínima estadística
>    minimal del producto en el sentido de Landers. El valor añadido es la
>    formalización con hipótesis explícitas, no un teorema nuevo de teoría de la
>    medida.
> 2. **La conjetura «producto de mss = minimal suficiente» es falsa aquí** y
>    está implementada como contraejemplo en Lean
>    (`ProductM1.productStatistic_not_minimalSufficient`, parámetro compartido
>    con positividad estricta). Ningún artefacto que la presuponga es fiable; la
>    ruta alternativa fue la de clases de cocientes.
> 3. **§5·M2 de este informe decía «tanto S24 como S22...»** — todas esas
>    instrucciones tempranas quedan reemplazadas por los enunciados de alcance en
>    `results/INFORME_INTEGRACION.md` (S21–S29), en particular por la ausencia
>    deliberada de `SC ⊆ S∘C∘S` global, el límite `|X|≤3` de una sola inclusión
>    y la falta de dureza coNP demostrada.


**Miembro:** m7 · **Swarm:** `smxgy63cu` · **Dirección:** d7
**Toolchain:** Lean 4.32.2 (`$HOME/.elan/bin`), build del proyecto, `lake env lean`. Sin tocar la raíz.

---

## 0. Alcance, método y qué NO hice

Esta entrega es una **auditoría documental y de objetos**, no matemática nueva. Hace tres cosas:

1. **Fuentes primarias y secundarias** sobre productos de experimentos, suficiencia minimal y
   ancillaridad/minimal/laminal ancillary, con cita exacta y grado de verificación de cada una (§1).
2. **Calibración definición ↔ fuente**: cada objeto Lean de la raíz que el resto de las direcciones
   usa (`Ancillary`, `MinimalAncillary`, `StableAncillary`, `laminalCell`, `FiniteMinimalSufficient`,
   `S`, `C`, `SC_red`) contrastado con la definición publicada, con veredicto de fidelidad (§2), y
   **veredicto de novedad** para los auxiliares que m1–m8 están produciendo (§3).
3. El **diagnóstico del §3 del `results/INFORME_INTEGRACION.md`** («EF enuncia `SC ⊂ C`; para la
   definición empaquetada se demuestra lo contrario»): fijo la cadena lógica, identifico la
   **definición heterogénea** exacta que hace compatibles ambos enunciados y propongo el texto de
   reemplazo (§4). **No declaro errata global de Evans–Frangakis.**

**Qué no hice ni afirmo:**

- No consulté el PDF original de **Basu (1959)**: está en JSTOR (pago). Sus definiciones las cito a
  través de Evans–Frangakis (2023) y del manuscrito del proyecto, que dan página y número de teorema.
  Marco cada uso como «cita de segunda mano».
- **Project Euclid** (Annals of Statistics, EJS) respondió con protección anti-bot (Incapsula). No la
  evadí: para **Landers (1974)** sólo dispuse del resumen del índice de búsqueda para el cuadro original;
  posteriormente se obtuvo por la REST API pública de zbMATH Open el registro **`Zbl 0295.62005`**
  (MSC 62B05, sin revisión, acceso directo 2026-12-10). La página primaria y sus hipótesis exactas
  no se cotejaron; el resumen localizado exige familias con parámetros independientes.
- No traté de evadir suscripciones ni textos privados. Las búsquedas fueron con términos públicos y
  **nunca** con texto inédito de las pruebas nuevas del proyecto.
- No modifiqué la raíz, ni otros directorios de miembro, ni pins, ni el build.
- No verifiqué numéricamente las tablas de S17/S18 contra los ejemplos de EF; sólo comparé estructura
  y número de puntos (ver §3, fila correspondiente).

Verificación mecánica de las declaraciones que cito: `AUDIT_CHECKS.lean` (14 `#print axioms`, todas
con `[propext, Classical.choice, Quot.sound]`, salida en `audit_checks_output.txt`).

---

## 1. Fuentes

Convención de la columna **Verificación**: `PDF` = leído en el archivo local del proyecto;
`WWW` = consultado en línea (URL en la cita); `2ªmano` = cita transmitida por una fuente que sí leí;
`índice` = sólo resumen de buscador, página no accesible.

| # | Fuente | Cita exacta | Verificación | Uso en esta auditoría |
|---|--------|-------------|--------------|----------------------|
| F1 | Fisher, R. A. (1922) | *On the mathematical foundations of theoretical statistics*, Phil. Trans. R. Soc. Lond. A **222**, 309–368 | 2ªmano | Suficiencia; verosimilitud como resumen |
| F2 | Fisher, R. A. (1925) | *Theory of statistical estimation*, Proc. Cambridge Philos. Soc. **22**, 700–725 | 2ªmano (vía Stigler 2001, citado en Hallin, IMS Medallion Lecture 2024) | Origen del concepto y del término «ancillary» |
| F3 | Basu, D. (1955) | *On statistics independent of a complete sufficient statistic*, Sankhyā **15**, 377–380 | 2ªmano (bibliografía de *Selected Works of D. Basu*, DasGupta ed.) | Teorema de Basu (independencia) |
| F4 | Basu, D. (1958) | *On statistics independent of a sufficient statistic*, Sankhyā **20**, 223–226 | 2ªmano (ídem) | Independencia sin completitud |
| F5 | Basu, D. (1959) | *The family of ancillary statistics*, Sankhyā A **21**, 247–256 | 2ªmano: EF 2023 lo cita con **Definition 4 y Theorem 1, p. 250; Definition 7, p. 251; Theorem 5, p. 252**; el manuscrito del proyecto repite esas páginas | **Fuente de `laminalCell`/`Γ0`** y de «minimal ancillary» |
| F6 | Basu, D. (1975) | *Statistical information and likelihood* (con discusión), Sankhyā A **37**(1), 1–71 | 2ªmano (bibliografía del manuscrito) | Contexto histórico |
| F7 | Birnbaum, A. (1962) | *On the foundations of statistical inference*, JASA **57**(298), 269–306, doi:10.1080/01621459.1962.10480660 | 2ªmano (formalization.yaml) | LP, SP, CP |
| F8 | Cox, D. R. (1958) | *Some problems connected with statistical inference*, Ann. Math. Statist. **29**(2), 357–372 | 2ªmano | Experimento mezcla / dos instrumentos |
| F9 | Durbin, J. (1970) | *On Birnbaum's theorem on the relation between sufficiency, conditionality and likelihood*, JASA **65**(329), 395–398 | 2ªmano | Restricción a ancillarios función de una mss |
| F10 | Evans, M. (2013) | *What does the proof of Birnbaum's theorem prove?*, Electron. J. Stat. **7**, 2645–2655, doi:10.1214/13-EJS857 | 2ªmano (página bloqueada por Incapsula) | `S`, `C`, `L` como relaciones; `C` no transitiva; cierre de `C` es `L` |
| F11 | Evans, M. (2015) | *Measuring Statistical Evidence Using Relative Belief*, Monographs on Statistics and Applied Probability **144**, CRC Press | 2ªmano | Ejemplo 2 de EF está «adaptado de Evans (2015)» |
| F12 | Evans, M.; Frangakis, C. (2023) | *On resolving problems with conditionality and its implications for characterizing statistical evidence*, Sankhyā A **85**(2), 1103–1126, doi:10.1007/s13171-022-00295-2; prepub. arXiv:2202.09911 | **PDF** (`attachments/entiende-el-repositorio-contiene-t7d3/s13171-022-00295-2.pdf`) + WWW | **Fuente principal**: estabilidad, minimal, laminal, `A_M`, `S`, `SC` |
| F13 | Landers, D. (1974) | *Minimal sufficient statistics for families of product measures*, Ann. Statist. **2**(6), 1335–1339, doi:10.1214/aos/1176342887 | **zbMATH Open `Zbl 0295.62005` (2026-12-10) + resumen Euclid** | Familias **producto con parámetros independientes**; **no** es prueba de S24 ni cubre su testigo con parámetro compartido |
| F14 | Lehmann, E. L.; Scheffé, H. (1950) | *Completeness, similar regions, and unbiased estimation I*, Sankhyā **10**, 305–340 | 2ªmano | Origen del criterio de fibras de verosimilitud |
| F15 | Casella, G.; Berger, R. L. (2002) | *Statistical Inference*, 2nd ed., Duxbury: §6.2.2, **Def. 6.2.11, Thm. 6.2.13** (criterio de razón de verosimilitud para minimalidad) | 2ªmano (referencia de manual localizada por buscador) | Forma de libro del criterio |
| F16 | Stigler, S. M. (2001) | *Ancillary history*, en *State of the Art in Statistics and Probability* (IMS) | 2ªmano | Atribución del término a Fisher (1925) |
| F17 | Lincovil Curivil, J. E. (2019) | *Representações de princípios estatísticos usando teoria de conjuntos*, tesis doctoral, IME–USP, versión corregida junio 2019, §3.2–3.3 y Ap. A | PDF local (citado por el informe) | Relaciones débiles `S_W`, `C_W` |
| F18 | Lincovil Curivil, J. E.; Patriota, A. G. (2026) | *Birnbaum's principles in Venn diagrams: Extended version with Lean verification*, arXiv:2609.26776v1 [math.ST], 22-sep-2026 | **WWW** (HTML de arXiv) | Manuscrito que la raíz formaliza: definiciones de `S`, `C`, `SC_red` y Apéndice A |
| F19 | Evans, M. (2024) | *The concept of statistical evidence, historical roots and current developments*, Encyclopedia **4**, 1201–1216; arXiv:2406.05843 | WWW | Resumen de que `S ∪ C` no es equivalencia y de `C` no transitiva |

Dos observaciones bibliográficas sobre el manuscrito (F18) y el informe:

- **F13 (Landers 1974) no estaba citado** en la bibliografía del manuscrito; tras esta auditoría se registra
  **acotado**: familias producto independientes, no el producto con parámetro compartido de S24/S25,
  y no como prueba del teorema final de M1. El informe final lo cita con alcance exacto.
- **F14 (Lehmann–Scheffé 1950) tampoco**; el manuscrito sí cita **F15 (Casella–Berger)**, pero sin
  número de teorema, de modo que el criterio de fibras de verosimilitud que S05 usa y **prueba**
  (`finite_minimal_sufficiency_iff_likelihoodFiberCriterion`) aparece sin referencia precisa.

---

## 2. Calibración definición ↔ fuente

Leyenda de fidelidad: **literal** (misma definición), **fiel con decisiones** (equivalente salvo
convenciones declaradas de formalización), **más fuerte** (implica la lectura publicada),
**distinta** (no comparable sin un lema-puente que hay que declarar).

| Objeto Lean (módulo) | Definición publicada | Fidelidad | Nota de auditoría |
|---|---|---|---|
| `FiniteModel` (S04) | EF §4, pp. 1114–1115: Θ = {θ₁,…,θ_m}, X = {x₁,…,x_n} finitos, B = 2^X, cada xᵢ con masa positiva para algún θ | **fiel con decisiones** | Añade `pmf : Θ → X → ℝ` exacta (sin flotantes) y `effectiveSupport` como subtipo; códigos inyectivos `outcomeCode` para identificar observaciones entre espacios muestrales distintos. Nada de esto altera el contenido. |
| `Ancillary` (S04) | Fisher 1925 / Basu 1959; EF p. 1110: la distribución inducida no depende de θ | **literal** | Es `∀ θ ψ a, inducedPMF E A θ a = inducedPMF E A ψ a`, equivalentemente masas de fibras libres de parámetro (`ancillary_iff_eventMass_fib`). |
| `EF.StableAncillary`, `EF.StrongAncillary` (S10) | EF p. 1110: `U` sigue ancillario en toda mezcla `∑ᵢ pᵢ M|_{V=i}` (resp. al revés) | **más fuerte** (declarado) | Pesos reales arbitrarios; `mixtureMass_eq_reweightedEventMass` y `mixtureMass_univ_eq_one` recuperan la lectura probabilística. El informe ya lo declara; lo confirmo. |
| `EF.MinimalAncillary` (S10) | Basu 1959: «ancillario que es función de todo ancillario maximal»; EF p. 1111, Prop. 2(i): *stable = minimal* | **distinta en la forma; equivalente por cadena** | Nuestra definición es la forma de par: `Ancillary U ∧ ∀ V ancillario, Ancillary (U,V)`. La equivalencia con la prosa de Basu/EF tiene **dos** eslabones y **ambos están ya en la raíz**: (a) `EF.stableAncillary_iff_minimalAncillary` (EF Prop. 2(i), S10, compilado); (b) Basu 1959 vía EF Prop. 2(ii): `EF.exists_maximal_minimalAncillary` + `EF.minimalAncillary_factor_laminalCell` + `EF.minimalAncillary_factor_of_maximal` (S11) prueban que el laminal es minimal y que todo minimal factoriza por él, que es exactamente «minimal = función de todo maximal». **Corrección a mi lectura inicial: (b) sí está formalizado**; lo único que falta es la recíproca «todo engrosamiento del laminal es minimal» (Teorema B de m7 en `smxgwtz5z`, folklore de Basu, §3). |
| `ReducedStable.laminalCell` / `CentralEvent` (S05) | Basu 1959, Γ₀ = eventos ancillarios que conforman con todo ancillario (Def. 4 y Thm. 1, p. 250; Def. 7, Thm. 5, pp. 251–252, según F5/F18); EF p. 1109 | **fiel con decisiones** | `CentralEvent E s` = `AncillaryEvent E s ∧ ∀ t ancillario, AncillaryEvent E (s ∩ t)`: es exactamente Γ₀. La celda es el átomo; EF p. 1111, Prop. 2(ii) da existencia del maximal minimal. La finitud permite definirla por `Finset.filter` sobre eventos centrales, sin σ-álgebras: decisión declarada, correcta en el universo finito. |
| `FiniteMinimalSufficient` + `LikelihoodFiberCriterion` (S05) | Lehmann–Scheffé 1950; Casella–Berger Thm. 6.2.13 | **fiel con decisiones** | La raíz **prueba** la equivalencia (`finite_minimal_sufficiency_iff_likelihoodFiberCriterion`) **bajo `∀ x, x ∈ effectiveSupport E`**. Esa hipótesis de soporte completo es necesaria para la dirección «criterio ⇒ minimal»; cualquier dirección que use minimalidad sin ella debe comprobarla. |
| `packedFiniteSufficiencyRelation` = `S` (S05) | EF p. 1115, principio S: existen mss `T₁,T₂`, biyección `h : T₂ → T₁`, `T₁ = h∘T₂` y `(M_{1,T₁}, T₁x₁) = (M_{2,hT₂}, hT₂x₂)` | **literal** | Misma forma: modelos inducidos iguales a través de `h` + correspondencia de valores observados. |
| `packedFiniteConditionalityRelation` = `C` (S05) | EF, resumen p. 1103: «a model and a derived conditional model, formed by conditioning on an ancillary statistic for the model, together with the data, to be equivalent»; manuscrito §2 (F18) lo formaliza y lo atribuye a Evans 2013 | **fiel con decisiones** | Condiciona el **modelo original** en una fibra ancillaria, exige igualdad **exacta** de la pmf condicional y una inclusión inyectiva con imagen exactamente esa fibra; la rama «selector» cubre el caso en que el ancillario es sobreyectivo no trivial. EF no fijan estos detalles porque razonan «salvo reetiquetado». Es una formalización más estricta que la prosa, no una definición distinta en contenido. |
| `packedFiniteReducedStableConditionalityRelation` = `SC_red` (S05) | EF p. 1116, **(4.2)**: `(M_{1,T₁|L₁(T₁x₁)}, T₁x₁) = (M_{2,hT₂|L₂(T₂x₂)}, hT₂x₂)`, con `Lᵢ ∈ A_{Mᵢ}` y `A_M` = ancillarios **estables que son función de una mss** (EF p. 1114, (4.1)) | **fiel con decisiones; tres discrepancias declaradas** | (i) EF condicionan sobre `Lᵢ ∈ A_{Mᵢ}`; la raíz calcula la **laminar del modelo inducido** `M_{i,Tᵢ}`. (ii) EF comparan el modelo condicional completo; la raíz compara `laminalConditionalPMF` en la celda observada (equivalente, porque la condicional es 0 fuera de la celda). (iii) EF escriben `T₁ = h∘T₂` como identidad de estadísticos; la raíz usa biyección de rangos + correspondencia de observados (equivalente porque las `Tᵢ` son sobreyectivas). Lo importante está en §4: **(i) es una discrepancia real y no resuelta por ningún lema de la raíz**. |
| `packedFiniteLikelihoodRelation` = `L` (S05) | Birnbaum 1962; EF | **literal** | Proporcionalidad positiva de verosimilitudes observadas. |

---

## 3. Veredictos de novedad: qué es folklore de Basu/EF y qué es del proyecto

Regla: un resultado es **folklore/citado** si su enunciado (no su prueba Lean) está en F5, F12 o F15;
es **propio** si no lo encontré y su prueba no es un ejercicio inmediato.

| Resultado auxiliar | Veredicto | Evidencia |
|---|---|---|
| `stableAncillary_iff_minimalAncillary` (S10) | **EF Prop. 2(i)**, p. 1111 | Reproducción formal; no nuevo. |
| `EF.laminalCell_minimalAncillary` y existencia del maximal minimal (S11) | **EF Prop. 2(ii) + Basu 1959** | No nuevo. |
| «minimal ancillary ⇔ engrosamiento de la partición laminal» (Teoremas A/B de m7 en `smxgwtz5z/AncillaryLattice.lean`) | **folklore de Basu 1959**; la dirección `⇒` ya estaba en S11 | EF **Example 1, Tabla 2, p. 1107** dice literalmente: los minimales son `{T, B₁, B₂, B₃, L}` «as these are all coarsenings of both A₁ and A₂»; `L` es el maximal. La dirección «minimal ⇒ factoriza por el laminal» está en la raíz (`EF.minimalAncillary_factor_laminalCell`, S11); **la recíproca es la única parte nueva** y es folklore. Verifiqué que `AncillaryLattice.lean` compila (0 errores, axiomas estándar en `AuditLattice.lean`: 12 informes). **Novedad = certificación formal, no matemática.** |
| Cota `|X| ≤ 3 ⇒ par ancillario` y testigo `|X| = 4` (Teorema D de m7 `smxgwtz5z/AncillarySharpness.lean`, testigo de S12) | **no nuevo como matemática** | El fenómeno está en **EF Example 2, Tabla 3, p. 1108** (adaptado de Evans 2015, F11): `Θ = {θ₁,θ₂}`, `X = {1,2,3,4}`, masas `(2,2,4,4)/12` y `(1,3,5,3)/12`, con dos maximales `A₁ = {{1,2},{3,4}}` (masa 1/3 en ambos θ) y `A₂ = {{1,3},{2,4}}` (masa 1/2 en ambos θ) cuyos cuatro átomos cruzados `{1},{2},{3},{4}` tienen masas `(2,2,4,4)/12` vs `(1,3,5,3)/12`: verifiqué la aritmética, luego `(A₁,A₂)` **no** es ancillario. La cota `|X| ≤ 3` es el conteo «2×2 = 4 átomos»: argumento trivial. **El valor es la certificación y la optimalidad exacta, no el hallazgo.** |
| «El minimal suficiente del experimento producto es el producto de los minimales suficientes» | **publicado para familias producto independientes (Landers 1974); falso para el producto con θ compartido** | Resumen de F13: «the minimal sufficient statistic of the product family is the "product" of the minimal sufficient statistics», con hipótesis sobre las familias componentes que no pueden omitirse. En el testigo Lean de S24/S25 (mismo parámetro en ambos factores, masas estrictamente positivas), el producto de las identidades minimales **no** es minimal: `ProductM1.productStatistic_not_minimalSufficient`. El resultado final M1 (S24) no formaliza ese teorema de Landers: prueba la **congruencia de `S` empaquetada** por productos mediante clases de verosimilitud del producto reducido. **No se declara novedad mundial**; el valor defendible es la formalización con `PositiveBase` explícita. |
| `S ⊊ SC_red` con Θ = Fin 2 (S18) | **propio** | Las tablas de S18 (4 puntos, 2 parámetros, masas ancillarias 1/2–1/2 vs 1/3–2/3) no aparecen en F12 (cuyos Examples 1 y 2 tienen 7 y 4 puntos con otras masas). Contribución del proyecto, con el alcance declarado. |
| `SC_red ⊊ L` (S17) | **propio** | Invariante de cardinalidad del cociente de verosimilitud; no está en F12. |
| `SC_red ⊄ C` (manuscrito Ap. A; S05) | **propio, ya público en F18** | El argumento de la moneda justa está en el Apéndice A de F18. La *interpretación* frente a EF es lo que corrijo en §4. |
| «La laminar **completa** no factoriza por la mss» (derivado aquí del testigo de m4) | **observación no localizada en la literatura consultada** | Ver §4.5. No es errata de nadie: EF evitan el problema restringiendo a `A_M` (4.1). Debe presentarse como observación con testigo, no como refutación. |
| «Formas espectrales canónicas» de `S` y `SC_red` (dirección M3) | **sin precedente en las fuentes consultadas** | No hay noción espectral en Basu/EF/Evans; la analogía correcta es «equivalencia de experimentos» (Le Cam), no espectro. Si M3 entrega el resultado, **debe declarar la nomenclatura como propia**. |

---

## 4. El diagnóstico «SC_red ⊄ C» (el fallo interpretativo del §3 del informe)

### 4.1 Las tres definiciones, con su página

- **S** (EF p. 1115): bases con mss `T₁,T₂`; existe biyección `h : T₂ → T₁` con `(M_{1,T₁}, T₁x₁) = (M_{2,hT₂}, hT₂x₂)`.
- **C** (EF resumen p. 1103; formalizada en F18 §2): la base y su modelo condicional dado un
  ancillario, con el dato, son equivalentes. **Se aplica al modelo original.**
- **SC** (EF p. 1116, (4.2)): existen mss `Tᵢ` y laminares `Lᵢ ∈ A_{Mᵢ}` con
  `(M_{1,T₁|L₁(T₁x₁)}, T₁x₁) = (M_{2,hT₂|L₂(T₂x₂)}, hT₂x₂)`.
- **`A_M`** (EF p. 1114, (4.1)): ancillarios estables **que son función de una mss**.

### 4.2 La cadena que el informe no explicita

EF afirman, en la misma página 1117:

1. **Prop. 4**: `S ⊂ SC`.
2. «It is obvious that, as relations on the set of all inference bases, **SC ⊂ C**.»

Si ambas se leen literalmente sobre las mismas relaciones, entonces `S ⊆ C`. Pero:

- la raíz prueba `¬ (S ⊆ C)` para **todo** Θ finito no vacío:
  `packed_sufficiency_not_le_conditionality_all_parameters` (axiomas estándar, verificado);
- y también `¬ (SC_red ⊆ C)`: `packed_reduced_stable_not_le_conditionality_all_parameters`;
- y `¬ Transitive C`: `packed_conditionality_not_transitive_all_parameters`.

El testigo de `S ⊄ C` es mínimo y está en el propio marco de EF: **la moneda justa**
(`packedParameterFreeCoin`), es decir, el modelo libre de parámetro con dos resultados equiprobables.
Sus dos observaciones, `(M,0)` y `(M,1)`, son `S`-equivalentes (la mss es constante, el modelo inducido
es el mismo punto con masa 1 y los valores observados de la mss coinciden) y **no** son `C`-relacionadas:
un paso de condicionalidad sobre `M` sólo puede devolver `M` (ancillario trivial) o una masa puntual en
la fibra de un ancillario no trivial; con el mismo código inyectivo, eso fuerza observaciones iguales
(`finiteDirectionalConditionalityPair_same_code_observation_eq`).

Además, pasar de `C ∘ C⁻¹` a `C` exigiría **transitividad de C**, que EF mismos niegan (p. 1109:
«more than one maximal ancillary can exist results in C not forming an equivalence relation») y que la
raíz refuta.

### 4.3 La definición heterogénea exacta

`SC` compara `M_{i,Tᵢ|Lᵢ(Tᵢxᵢ)}`: modelos **del estadístico minimal suficiente** condicionado. El paso
que produce ese objeto desde `Mᵢ` es: primero **S** (reducir a la mss), después **C** (condicionar el
modelo reducido en el ancillario laminar). Es decir, lo que EF escriben como `SC ⊆ C` es, leído
literalmente, `SC ⊆ S ∘ C ∘ S` — o, con más precisión, `SC ⊆ S ∘ C ∘ S ∘ C ∘ S`, que se colapsa a
`S ∘ C ∘ S` porque los dos modelos condicionales intermedios tienen a la **identidad** como mss y, por
tanto, `S` entre ellos es igualdad de experimentos (que es exactamente lo que afirma (4.2)).

`S ∘ C ∘ S` es la **clausura por suficiencia** de `C` (componer `C` con la relación `S` a izquierda y
derecha). Con esa lectura la frase de EF es correcta y **no hay ninguna errata**: el error posible es
leerla sobre las relaciones literales, que es lo que hace el §3 del informe al contrastarla con
`packed_reduced_stable_not_le_conditionality_all_parameters`.

La cadena, paso a paso, para `(I,x) SC (J,y)`: sea `T = T_I`, `U = T_J` y `N`, `N′` los dos modelos
condicionales de (4.2), que coinciden salvo reetiquetado. Entonces

`(I,x) S (M_{I,T}, Tx) C (N, ·) S (N′, ·) C (M_{J,U}, Uy) S (J,y)`.

Los pasos `C` son legítimos porque la laminar de `M_{I,T}` (resp. `M_{J,U}`) es un ancillario de ese
modelo reducido (`ReducedStable.laminalCell_ancillary`, vía `Ancillary` de estadísticos). El paso
`C` intermedio se lee en la dirección `N′ → M_{J,U}` (es simétrico). Y `N S N′` es la igualdad de las
pmf condicionales de (4.2): no es una igualdad de modelos completos sino de experimentos, que es
precisamente «salvo reetiquetado».

### 4.4 Veredicto y texto de reemplazo

**No es errata global de Evans–Frangakis.** Es una **definición heterogénea**: su `C` en esa frase está
leído sobre el cociente por `S` (bases identificadas por suficiencia), no sobre las bases literales. La
evidencia interna de EF lo confirma: (i) su propio `C` no es transitiva y lo dicen; (ii) su Ejemplo 2
(p. 1108) ya exhibe dos maximales cuyo par no es ancillario, de modo que `C` no puede absorber `S` en el
sentido literal.

Texto propuesto para reemplazar el §3 del `INFORME_INTEGRACION.md` (apartado «No se reconcilia
`SC_red ⊂ C`»):

> **3. `SC_red` y `C`: relaciones distintas, no contradicción.** EF (2023, p. 1117) escriben
> «as relations on the set of all inference bases, `SC ⊂ C`». Leída literalmente sobre las relaciones
> de la raíz, esa contención es falsa: `S ⊆ SC_red` está demostrado
> (`packedFiniteSufficiencyRelation_le_reducedStableConditionality`) y `S ⊄ C` también, para todo Θ
> finito no vacío (`packed_sufficiency_not_le_conditionality_all_parameters`, testigo de la moneda
> justa); luego `SC_red ⊄ C` (`packed_reduced_stable_not_le_conditionality_all_parameters`). La
> lectura consistente es que `SC` compara modelos **reducidos por una mss**, de modo que el paso de
> condicionalidad se aplica después de la reducción: la contención correcta es
> `SC ⊆ S ∘ C ∘ S` (clausura por suficiencia de `C`), no `SC ⊆ C`. No se declara errata en EF: su frase
> presupone identificar bases `S`-equivalentes. El manuscrito ya lo advierte en el Apéndice A
> («these assertions use our direct relation `C` and do not concern stability assessed in the original
> experiment»); el informe debe recoger esa advertencia en lugar de presentar la discrepancia como
> oposición.

### 4.5 Consecuencia lateral: la laminar completa no factoriza por la mss

EF necesitan `L ∈ A_M`, es decir, un ancillario **función de una mss**. La laminar de Basu (Γ₀) **no
tiene por qué serlo**. Testigo ya compilado en `.ultramath/smxgwtz5z/m4/lean/LaminalNonNatural.lean`
(lo compilé yo: 0 errores, 12 s, axiomas estándar):

- `K.pmf 0 = (2,4,1,1)/8`, `K.pmf 1 = (1,2,2,3)/8` sobre `Fin 4`;
- `T = ![0,0,1,2]` es minimal suficiente (`LaminalNonNatural.T_minimal`);
- `laminalCell K 0 = {0,2}` (`laminalCell_K_zero`);
- `laminalCell ET q = univ` para todo `q` (`laminalCell_ET`), con `ET = inducedModel K T`.

Como `T 0 = T 1 = 0`, `1 ∉ laminalCell K 0`, y `1 ∈ laminalCell K 1` (`ReducedStable.mem_laminalCell_self`),
se sigue `laminalCell K 0 ≠ laminalCell K 1`: **la partición laminar completa no es más gruesa que la
partición de la mss**. Por tanto «laminar de `M` = imagen inversa de la laminar de `M_T`» es **falso**
en general, y ese es el puente que el informe declara no demostrado y que aquí se ve que *no puede*
demostrarse sin restringir la clase (la de `A_M`). Consecuencias para el resto del swarm:

- **M5** (`laminal_naturality_fails`): el enunciado de m4 es correcto y compila, pero **no** refuta a
  EF, que usan `A_M`, no la laminar completa. Debe presentarse como «la laminar completa no conmuta con
  la reducción», no como «la naturalidad de EF falla».
- **M3** (formas canónicas): la firma de `SC_red` debe declararse sobre la laminar **del modelo
  inducido** (decisión operativa), no sobre la del original.
- **M4** (integración de auxiliares): el Teorema B de m7 (`minimal ⇔ factoriza por la laminar`) usa la
  laminar del modelo **de la base**, lo cual es correcto; no se ve afectado.

### 4.6 El puente, ya certificado, y lo que falta para cerrar `SC_red ⊆ S∘C∘S`

**Hecho y compilado** (`AncillaryInducedComp.lean`, 4 teoremas con axiomas estándar; salida en
`audit_comp_output.txt`): el puente de composición que hace legítimo el paso `C` sobre el modelo
reducido.

- `M7Comp.inducedPMF_comp_eq`: inducir por `A ∘ T` en `E` es inducir por `A` en
  `inducedModel E T` (sin hipótesis sobre `T` ni sobre `A`).
- `M7Comp.ancillary_comp_induced`: si `A` es ancillario para `inducedModel E T`, entonces
  `A ∘ T` lo es para `E`.
- `M7Comp.ancillary_laminalCell_induced`: **la laminar del modelo inducido, compuesta con la
  estadística, es ancillaria en el modelo original** — la legitimidad del condicionamiento de
  `SC_red` leído sobre `E`.
- `M7Comp.eventMass_induced_laminalCell`: la masa de la celda observada es libre de parámetro.

**Falta** (no formalizado; lo reporto como abierto). Esquema, verificado sobre los enunciados de
S05/S11/S15:

1. Construir la base empaquetada `A := (T₁.Codomain, T₁.inducedModel, T₁(obs))`.
2. `S I A`: usar la propia `T₁` y la identidad; la identidad es minimal suficiente en el modelo
   inducido por `EF.inducedModel_identity_minimalSufficient` (requiere `T₁` sobreyectiva y
   `∀x ∈ effectiveSupport`).
3. `C A B`: `B` = modelo condicional de `A` en la celda laminar observada, con `Sample` = el subtipo de
   la celda. El ancillario es `fun y => laminalCell T₁.inducedModel y`; su fibra en la celda observada
   es la celda (`ReducedStable.mem_laminalCell_iff` + propiedad de partición); la ancillaridad es
   `EF.laminalCell_minimalAncillary` (o `laminalCell_ancillary` transportada a estadísticos). El paso
   de que el pmf condicional es exactamente `E₁.pmf θ y / masa` es la definición de
   `laminalConditionalPMF`.
4. `S B J`: usar la igualdad de `laminalConditionalPMF` de la hipótesis `SC_red` y que la identidad es
   minimal suficiente en ambos modelos condicionales (los modelos inducidos tienen mss = identidad).
   Aquí el paso intermedio `B S B'` necesita que `S` sobre modelos con mss = identidad sea igualdad de
   experimentos; de ahí que la cadena completa sea `S∘C∘S∘C∘S` y se colapse a `S∘C∘S` sólo usando esa
   observación.
5. Los detalles de efectividad de la celda (`∀y, y ∈ effectiveSupport`) salen de que la celda es
   ancillaria y no vacía.

**Reporto lo que falta como lema abierto, no como probado.** Si el coordinador lo quiere en S21, el
trabajo restante está en la aritmética de las bases empaquetadas (S05 no tiene constructor de «base
inducida» ni de «base condicional»), no en la matemática.

---

## 5. Riesgos concretos para las otras direcciones

- **M1 (productos).** **Corregido tras el veredicto**: el brief inicial del F13 no describía el
  teorema final. El paso «producto de minimales = minimal suficiente» es **falso con θ compartido**
  (S24 lo refuta como `productStatistic_not_minimalSufficient`); la congruencia de `S` se prueba con
  la estadística cociente del producto reducido. Landers delimita familias producto con parámetros
  independientes; no presupone positividad estricta y sus hipótesis no pueden omitirse. El artefacto
  Lean usado debe declarar `PositiveBase` y el universo finito empaquetado, y citar a Landers sólo
  como antecedente acotado — nunca como «teorema ya demostrado» de la conjetura refutada.
- **M2 (producto vs `SC_red`).** `SC_red` es una relación entre bases con **el mismo Θ**; el experimento
  producto `I ⊗ J` tiene que realizarse como un `FiniteModel` con ese Θ y sus celdas laminales
  calculadas con `ReducedStable.laminalCell`. Nada que objetar por fuentes; el riesgo es de enunciado
  (que el producto no sea el mismo objeto que la relación compara) y eso lo vigila d5/M8. Sobre
  **prior art**: encontré literatura sobre minimales suficientes de productos (F13, y la teoría de
  experimentos de Le Cam) pero **ninguna** sobre el comportamiento de la ancillaridad laminar/estable
  bajo productos; si el enunciado de M2 se cierra, sería **propio**, y debe declararse así.
- **M3 (formas canónicas).** Sin precedente bibliográfico: el nombre «espectral» es propio y la analogía
  con Le Cam (equivalencia de experimentos) debe declararse como analogía. No citar a Basu/EF como
  origen de `Spec_S`/`Spec_SC`.
- **M4 (auxiliares de ancillaridad).** Ver §3: A/B son folklore de Basu 1959 (EF Ejemplo 1, Tabla 2);
  D = EF Ejemplo 2 + conteo. El testigo de S12 **no es nuevo** (ya lo advirtió el informe de m7 del
  swarm anterior) y la restricción `Y : Type v` del paso «minimal ⇒ factoriza» debe declararse.
- **M5 (`laminal_naturality_fails`).** El teorema es correcto y compila (lo verifiqué: 0 errores, 12 s,
  axiomas estándar); la **interpretación** debe corregirse como en §4.5: no es una falla de la
  naturalidad de EF, es la no conmutación de la laminar completa con la reducción por mss.
  El contraejemplo `AuditCNotLeSCred.conditionality_not_le_reducedStable` (m1 del swarm anterior,
  `.ultramath/smxgwtz5z/m1/CNotLeSCred.lean`; no lo recompilé en esta sesión) debe citarse como la otra
  dirección de la incomparabilidad `C ⊄ SC_red`, no como refutación de EF.
- **M6 (riesgos).** No hay teoría de riesgos en Basu/EF; el marco es propio y debe declararse. El
  precedente interno de «misma condicional, distinta masa ancilaria» es **S18** (dos modelos con las
  mismas PMF condicionales en la celda y masas 1/2–1/2 vs 1/3–2/3): sirve como ejemplo de que el
  riesgo condicional coincide y el riesgo mezcla difiere. Citar S18 en lugar de inventar un ejemplo
  nuevo.
- **M8 (arquitectura).** Recomiendo separar un módulo de **procedencia** (comentarios con la columna
  «fuente» de §2, sin teoremas) del bloque matemático S21+, y añadir al `LEAN_DECLARATION_CATALOGUE.csv`
  una columna `fuente ∈ {Basu1959, EF2023, Evans2013, LR-criterion, propio}`. Sin eso, el catálogo no
  distingue folklore de contribución.

---

## 6. Límites de esta auditoría

- **No leí Basu (1959)** en el original. Todo lo que digo de Γ₀, «minimal ancillary» y «laminal» está
  tomado de EF (2023) —que citan página y teorema— y del Apéndice A de F18. Si el original restringe
  `Γ₀` a una clase de ancillarios distinta, el §4.5 podría necesitar matiz. Lo señalo en vez de
  callarlo.
- **No leí la página de Landers (1974)**: sólo el resumen del índice. La atribución «prior art de M1»
  se basa en esa frase del resumen; es suficiente para exigir cita, no para afirmar identidad literal
  de hipótesis.
- **No verifiqué el texto de zbMATH** ni revisiones Matemáticas; sin acceso.
- **No verifiqué numéricamente** las tablas de S17/S18 más allá de leerlas; la afirmación «no están en
  EF» se basa en comparar los Ejemplos 1 y 2 de EF (7 y 4 puntos, un parámetro ε y dos parámetros
  respectivamente) con las tablas de S18 (4 puntos, 2 parámetros, masas 1/2–1/2 vs 1/3–2/3).
- **No formalicé** `SC_red ⊆ S∘C∘S`: formalicé su primer eslabón (el puente de ancillaridad,
  `AncillaryInducedComp.lean`) y di el esquema del resto (§4.6); lo que falta está declarado como
  abierto, no como probado.
- **No verifiqué numéricamente** los demás ejemplos del corpus (S17, S18) más allá de leerlos.

---

## 7. Recomendaciones, en orden de impacto

1. **Reescribir el §3 del `INFORME_INTEGRACION.md`** con el texto de §4.4: `SC_red ⊄ C` es un teorema
   sobre relaciones literales; la contención de EF vive en `S∘C∘S`. Sin esto, el informe afirma una
   oposición a EF que sus propias definiciones no sostienen.
2. **Añadir la columna `fuente`** al catálogo y al manifiesto (§5, M8).
3. **Acotar la cita de Landers (1974)**: es antecedente de familias producto con parámetros
   independientes; ni la hipótesis de Landers coincide con el testigo con parámetro compartido de
   S24/S25 ni S24 hereda la conclusión. Proclamarla como «teorema del producto publicado y
   formalizado» sería inexacto.
4. **Degradar el Teorema D de m7 (`smxgwtz5z`) a certificación** de EF Ejemplo 2 + cota trivial.
5. **Declarar `SC_red` como definición operativa propia** («reduced-first»), con la nota de que el
   puente con `A_M` es un lema abierto (§4.5–§4.6), y **no** usar `laminal_naturality_fails` como
   refutación de EF.
6. **Si se integra M3**, declarar «espectral» como nomenclatura propia sin fuente.

---

## 8. Archivos de esta entrega

- `AUDITORIA_FUENTES.md` — este informe.
- `fuentes.csv` — tabla de fuentes en formato legible por máquina.
- `AUDIT_CHECKS.lean` — 28 `#check` + 14 `#print axioms` de las declaraciones de la raíz que el
  informe cita (compila, sólo los tres axiomas estándar).
- `audit_checks_output.txt` — salida literal de `lake env lean AUDIT_CHECKS.lean`.
- `AncillaryInducedComp.lean` — **contribución nueva y compilada**: el puente de composición
  (`inducedPMF_comp_eq`, `ancillary_comp_induced`, `ancillary_laminalCell_induced`,
  `eventMass_induced_laminalCell`), que certifica que la laminar del modelo reducido, compuesta con
  la mss, es ancillaria en el modelo original (§4.6).
- `AuditComp.lean` + `audit_comp_output.txt` — los 4 `#check` y `#print axioms` del archivo anterior.
- `.scratch/manuscrito.txt` — extracción de texto del HTML público de arXiv:2609.26776v1 usada para
  las citas del manuscrito (caché; se regenera desde la URL).

Comandos reproducibles (desde la raíz del repo, con `export PATH="$HOME/.elan/bin:$PATH"`):

```bash
lake env lean .ultramath/smxgy63cu/m7/AUDIT_CHECKS.lean
lake env lean .ultramath/smxgy63cu/m7/AncillaryInducedComp.lean
lake env lean -o .ultramath/smxgy63cu/m7/.scratch/AncillaryInducedComp.olean \
  .ultramath/smxgy63cu/m7/AncillaryInducedComp.lean
LEAN_PATH=".ultramath/smxgy63cu/m7/.scratch:$LEAN_PATH" \
  lake env lean .ultramath/smxgy63cu/m7/AuditComp.lean
```
