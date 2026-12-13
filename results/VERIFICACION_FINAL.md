# Verificación final de la integración S01–S29

Comprobación ejecutada el **2026-12-10T03:28:40Z**, en la raíz del proyecto y con
la toolchain fijada: Lean **4.32.2** mediante `$HOME/.elan/bin` y las dependencias
de `lake-manifest.json` (Mathlib `905b95818eb32af7874a58b427f50c1711a5e96c`).
No se cambiaron pins ni se ejecutó `lake clean` o `lake update`.

## Resultado

**Todas las etapas de la verificación de código y los controles de manifiestos pasan.**
La comprobación integral terminó en aproximadamente **79 segundos** con las cachés ya
instaladas. El build unificado terminó con **8.685 trabajos exitosos**.

| Control | Resultado final |
|---|---|
| `python3 scripts/check_numbered_order.py` | S01–S29 contiguos; **29 módulos**; inventario e imports acíclicos correctos |
| `lake build VennDiagrams` | **8.685 trabajos exitosos** |
| `python3 scripts/check_lean_declaration_catalogue.py` | **1.767 entradas**; fuentes exactas, nombres únicos, elaboración y axiomas permitidos |
| `bash verify.sh --code-only` | **9/9 etapas correctas** |
| Auditoría terminal `S29_FinalAxiomAudit.lean` | **197 promociones**; sólo `propext`, `Classical.choice`, `Quot.sound` |
| Firmas exactas del manuscrito original | **11 firmas**, con **100 declaraciones** afines compiladas |
| Aserciones originales del manuscrito | **156 indexadas**, **339 declaraciones** resueltas y compiladas |
| Evans (2013) | **10 resultados**, incluida la cadena de cuatro pasos |
| Cálculo exacto de productos | Las dos celdas, cinco clases por lado y **0/120** biyecciones observadas compatibles |
| Cálculo exacto de riesgos | Masas $1/2$ vs $1/3$, riesgo condicional variable y descomposición confirmadas |
| `sha256sum -c REPLICATION_MANIFEST.sha256` | **62 archivos distribuidos** verificados |
| `git diff --check` | Sin errores de espacios en blanco |

## Comando integral

```bash
export PATH="$HOME/.elan/bin:$PATH"
VENN_SKIP_CACHE_DOWNLOAD=1 \
VERIFICATION_LOG=.scratch/final-verification.log \
AXIOM_AUDIT_LOG=.scratch/final-axiom-audit.log \
  bash verify.sh --code-only
```

La variable `VENN_SKIP_CACHE_DOWNLOAD` evita una descarga redundante, no desactiva
ningún control. Las otras variables sólo redirigen los registros al área de trabajo.
La salida muestra:

```text
PROMOTED_THEOREM_AXIOM_REPORTS=197
FORBIDDEN_EXTRA_AXIOM_DEPENDENCIES=0
EXACT_AXIOM_WHITELIST_OK
LEAN_DECLARATION_CATALOGUE_ENTRIES=1767
ALL_CATALOGUED_DECLARATION_AXIOMS_STANDARD_ONLY_OK
FULL_FOUNDATIONAL_VERIFICATION_OK
CODE_ONLY_REPLICATION_PROFILE_OK
EXACT_PAPER_SIGNATURES_COMPILE_OK
LEAN_VERIFICATION_WITH_STANDARD_MATHLIB_AXIOMS_ONLY_OK
```

El catálogo se generó nuevamente importando `authored_declarations` de
`scripts/check_lean_declaration_catalogue.py`, no añadiendo filas manualmente a un
inventario antiguo. Los comentarios se omiten al extraer, conservando las líneas de
las declaraciones. Las auditorías de axiomas y de signaturas se comprobaron contra
los objetos elaborados reales.

## Reproducción numérica independiente

```bash
python3 results/verify_product_cells.py
# compatible relabellings fixing the observation: 0 of 120
# all exact product checks passed

python3 results/verify_decision_risk.py
# all exact checks passed
```

Estos cálculos usan racionales exactos de la biblioteca estándar de Python. Reproducen
el agrupamiento observado de productos, las PMF inducidas, los eventos ancilares y
centrales y las celdas $\{0,1,2,4\}$ y $\{0,1,4\}$. También comprueban los cuatro
subconjuntos ancilares del ejemplo de riesgo, su celda $\{0,1\}$, las PMF
condicionales, la variación dependiente de $\theta$ y la identidad de riesgo total.
Son controles de cómputo, no sustitutos de los teoremas demostrados por el kernel.

## Manifiesto distribuido

`REPLICATION_MANIFEST.sha256` conserva los 49 archivos previos y añade los nueve
módulos S21–S29, los dos scripts numéricos, la auditoría de fuentes y su tabla:
**62 archivos en total**. El manifiesto se calculó tras cerrar los editables de esta
entrega y se volvió a ejecutar `sha256sum -c` con todos los archivos en estado `OK`.
La selección reproducible se guarda en `.scratch/distributed-files.txt`, que no
forma parte de la entrega.

No se incluyen `.ultramath`, `.skill`, `.scratch`, `.lake`, oleans, logs, PDFs
ignorados, pycache ni borradores de prueba. Los módulos de la raíz no importan desde
esas áreas. No se hicieron commits ni push.

## Alcance matemático certificado

- S24: congruencia de suficiencia para productos finitos estrictamente positivos, con
el contraejemplo formal a la minimalidad de la estadística producto cruda.
- S25: un producto explícito donde $SC_{red}$ no se conserva, con cinco clases a cada
lado y prueba formal de imposibilidad del reetiquetado.
- S26: caracterización de $S$ y $SC_{red}$ mediante espectros marcados y perfiles de
columnas, sin una afirmación de complejidad o clasificación de fibras `EvSC`.
- S22–S23: estructura de ancilares minimales, condiciones suficientes para
naturalidad laminal y refutación de ambas inclusiones incondicionales.
- S27: transporte de riesgo condicional, criterio completo por pérdidas puntuales y
descomposición exacta del riesgo incondicional.
- S21: límite $|X|\le3$, puente ancilario, positividad y dependencia del código del
universo de condicionalidad.

**No se afirma que R1–R5 esté matemáticamente completo.** Permanecen abiertas las
fibras exactas de `EvSC`, la composición semántica completa $SC\subseteq S\circ C\circ S$,
la clasificación necesaria y suficiente de naturalidad y las cotas de complejidad.
La pretendida dureza coNP de `laminalCell` no se ha probado. La no naturalidad no es
una refutación de EF: éste restringe mediante $A_M$ los ancilares relevantes.

La prueba de elaboración y los informes de axiomas demuestran existencia y cierre
fundacional de las declaraciones, no fidelidad automática a las fuentes. El desglose
de hipótesis, divergencias, contraejemplos y problemas abiertos está en
[Informe de integración](INFORME_INTEGRACION.md). Los 21 `sorry` de la interfaz
`Challenge.lean` no pertenecen a S01–S29.

## Ampliación 2026-12-13: verificación desde árbol limpio

A petición explícita, la zona de registros de la campaña (`.ultramath/`, 60 MB) fue eliminada del árbol.
Después se ejecutó la verificación completa desde una **copia limpia del árbol distribuido** (67 archivos,
sin `.git`, sin `.lake`, sin cachés de Lean ni artefactos previos): clonación de Mathlib4 desde GitHub,
descarga de la caché binaria precompilada (`lake exe cache get`, con `MATHLIB_CACHE_DIR` propio) y
reconstrucción de los 29 módulos desde cero, con las mismas nueve etapas de `verify.sh --code-only`.

Resultado: todas las etapas pasaron dentro de esa copia limpia; los contadores reprodujeron exactamente
los del informe principal (**29 módulos, 1.767 declaraciones catalogadas, 197 promociones
limpias**, el ejemplo de compilación vacío sustituido por `#print axioms` bajo `S29`). La lista
`REPLICATION_MANIFEST.sha256` verificó **62/62** archivos dentro de la copia. El árbol temporal se eliminó
después de copiar sus registros a `verification.log` y `axiom-audit.log`, que son los mismos archivos
(gitignorados) de la raíz; el árbol de trabajo no conserva `.ultramath` ni ninguna copia temporal.
