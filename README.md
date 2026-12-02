# Compilador Semántico Montague para Español

> Compilador de lenguaje natural → Lógica de Primer Orden (FOL) basado en la **Gramática de Montague**, con **Cálculo Lambda tipado**, **Cooper Storage** para desambiguar alcance y **demostración automática por tableaux analíticos**. Incluye una API HTTP en SWI-Prolog y una interfaz de chat en React.

El proyecto es un compilador formal. Toma una oración en español, la valida contra una gramática y un léxico cerrados, construye su semántica composicional, la traduce a FOL y decide si es consistente con la Base de Conocimiento (KB) antes de aceptarla.

---

## Tabla de contenidos

1. [¿Qué es?](#qué-es)
2. [Cómo funciona](#cómo-funciona)
3. [Requisitos](#requisitos)
4. [Cómo iniciarlo](#cómo-iniciarlo)
5. [API HTTP](#api-http)
6. [Sintaxis aceptada](#sintaxis-aceptada)
7. [Ejemplos verificados](#ejemplos-verificados)
8. [Preguntas en lenguaje natural](#preguntas-en-lenguaje-natural)
9. [Limitaciones conocidas](#limitaciones-conocidas)
10. [Cómo extenderlo](#cómo-extenderlo)

---

## ¿Qué es?

Un pipeline de lingüística computacional que implementa, de punta a punta, el enfoque de **Richard Montague**: la idea de que el lenguaje natural puede tratarse con la misma precisión que un lenguaje formal.

Hace tres cosas:

1. **Analiza** una oración en español (sintaxis + semántica simultáneas).
2. **Traduce** esa oración a una fórmula de Lógica de Primer Orden.
3. **Razona**: verifica consistencia contra una base de conocimiento, evalúa modelos de Herbrand y responde preguntas por refutación (tableaux).

### Piezas principales

| Componente | Qué hace |
| --- | --- |
| **Tokenizer** | Normaliza texto: minúsculas, quita tildes y signos de puntuación. |
| **Gramática DCG** | Parsea español y construye árbol sintáctico + expresión Lambda al mismo tiempo. |
| **Motor Lambda** | Beta-reducción de orden superior, sustitución libre de captura, alfa-equivalencia. |
| **Cooper Storage** | Genera todas las lecturas de alcance cuantificacional (∀∃ vs. ∃∀) y las deduplica. |
| **Motor de inferencia** | Tableaux analíticos (reglas α, β, δ, γ), Skolemización, modelo de Herbrand y evaluador `sat/2`. |
| **API HTTP** | Expone el compilador por `POST /api/sendPremise` y `POST /api/reset`. |
| **Frontend React** | Chat que envía premisas y muestra el reporte como tarjetas (árbol, fórmula, término, modelo, evaluador). |

---

## Cómo funciona

```
Oración en español
        │
        ▼
┌─────────────────┐
│   tokenizer.pl  │  minúsculas + sin tildes + sin puntuación
└────────┬────────┘
         │  [tokens]
         ▼
┌─────────────────┐     árbol sintáctico + semántica Lambda
│  grammar_es.pl  │     (los NP cuantificados van a Cooper Store
└────────┬────────┘      con un placeholder)
         │
         ▼
┌─────────────────┐
│ lambda_engine   │  beta-reducción → forma normal
└────────┬────────┘
         │
         ▼
┌─────────────────┐
│ cooper_storage  │  todas las lecturas de alcance + dedup alfa
└────────┬────────┘
         │  [fórmulas FOL posibles]
         ▼
┌─────────────────┐     ¿es consistente con la KB?
│ inference_engine│ ── tableaux analíticos ──► ACEPTADA / RECHAZADA
└────────┬────────┘
         │  si es consistente
         ▼
   KB en memoria  ──►  modelo de Herbrand  ──►  sat/2 (VERDADERO / FALSO)
```

### Etapas en detalle

1. **Tokenización** (`tokenizer.pl`): pasa todo a minúsculas, normaliza vocales acentuadas (`á→a`, `ü→u`, etc.) y reemplaza signos de puntuación por espacios. La entrada queda como lista de átomos.
2. **Parseo** (`grammar_es.pl`): una DCG con semántica integrada. Cada regla produce a la vez el árbol sintáctico y una expresión Lambda. Los sintagmas nominales con determinante cuantificado se guardan en el **Cooper Store** y en su lugar sintáctico queda `λP.P@X`.
3. **Normalización beta** (`lambda_engine.pl`): reduce aplicaciones `@` hasta la forma normal, con sustitución que evita captura de variables.
4. **Descarga del Cooper Store** (`cooper_storage.pl`): prueba todas las permutaciones de cuantificadores, genera todas las lecturas de alcance y elimina duplicados alfa-equivalentes. La primera lectura se usa para asertar en la KB.
5. **Consistencia** (`inference_engine.pl`): agrega la fórmula candidata a la KB y corre un **tableau analítico**. Si se cierra (contradicción), la premisa se **rechaza** y se devuelve la traza de refutación. Si queda una rama abierta, se **acepta** y se extrae un modelo de Herbrand.
6. **Evaluación**: `sat/2` evalúa la fórmula en el modelo activo (dominio + hechos verdaderos).
7. **Preguntas**: se parsean a `query(X, Condición)`. El motor toma las constantes nombradas de la KB, intenta demostrar la consulta para cada una por refutación y devuelve las entidades deducidas junto con su traza.

> **Detalle importante:** la KB vive en memoria del proceso Prolog. Se pierde al reiniciar el servidor; `POST /api/reset` la limpia sin reiniciar.


---

## Requisitos

| Herramienta | Versión | Notas |
| --- | --- | --- |
| **SWI-Prolog** | 8.x / 9.x / 10.x (probado con **10.0.2**) | Las librerías `library(http/...)` vienen incluidas en la distribución estándar. |
| **Node.js + npm** | Node 18+ (probado con Node 26) | Solo para el frontend. |

No hace falta instalar paquetes de Prolog adicionales.

---

## Cómo iniciarlo

Hay que levantar **dos procesos**: la API (Prolog) y el frontend (Vite).

### 1. Backend (API en Prolog)

```powershell
cd api
swipl main.pl
```

En el prompt de SWI-Prolog:

```prolog
?- start_api(8080).
API disponible en http://localhost:8080
```

El servidor queda atendiendo mientras la consola de Prolog siga abierta. Para detenerlo:

```prolog
?- halt.
```

> **Nota:** el puerto se pasa como argumento (`start_api(8080)`). Si cambiás el puerto, actualizá también el proxy en `front/vite.config.js`.

### 2. Frontend (chat en React)

En **otra** terminal:

```powershell
cd front
npm install
npm run dev
```

Vite levanta la app en **http://localhost:5173** y reenvía `/api/*` a `http://localhost:8080` (ver `vite.config.js`). Abrí esa URL en el navegador.

### Orden recomendado

1. Levantá primero la API (8080).
2. Después el frontend (5173).
3. Si el chat dice que no puede conectar, revisá que la API esté arriba y en el puerto correcto.

---

## API HTTP

Base: `http://localhost:8080`

### `POST /api/sendPremise`

Envía una oración (premisa o pregunta) al compilador.

**Request**

```json
{ "premise": "Turing demuestra un teorema" }
```

**Response 200**

```json
{
  "ok": true,
  "premise": "Turing demuestra un teorema",
  "output": "   [ACEPTADA EN KB]\n   - Árbol Sintáctico : ...\n   - Fórmula FOL      : ...\n   - Término Prolog   : ...\n   - Modelo Tarskiano : ...\n   - Evaluador sat/2  : VERDADERO en el modelo activo\n"
}
```

- `output` es **texto plano** con etiquetas fijas (`- Etiqueta : valor`). El frontend lo parsea para dibujar las tarjetas.
- Si falta el campo `premise`, responde **400**:

```json
{ "ok": false, "error": "Falta el campo premise" }
```






### `POST /api/reset`

Limpia la Base de Conocimiento y reinicia el contador de constantes de Skolem.

```bash
curl -X POST http://localhost:8080/api/reset
```

```json
{ "ok": true, "message": "KB reiniciada" }
```

El frontend llama a este endpoint al iniciar y desde el botón de reinicio.

---

## Sintaxis aceptada

Esta es la parte más importante: **el compilador NO acepta español libre**. Trabaja con una **gramática y un léxico cerrados**. Si una palabra no está en el léxico, o la estructura no coincide con la gramática, devuelve:

```
[ERROR SINTÁCTICO] No se pudo analizar: "..."
```

### Léxico cerrado

| Categoría | Formas aceptadas |
| --- | --- |
| **Nombres propios** | `turing`, `godel`, `church`, `lovelace`, `aristoteles` |
| **Sustantivos** | `investigador`, `investigadora`, `investigadores`, `teorema`, `teoremas`, `algoritmo`, `computadora`, `logico`, `humano`, `mortal` |
| **Adjetivos** | `brillante`, `formal`, `complejo`, `mortal` |
| **Verbos intransitivos** | `programa`, `razona`, `investiga`, `existe` |
| **Verbos transitivos** | `demuestra`, `escribe`, `resuelve`, `verifica`, `admira` |
| **Determinantes universales** | `todo`, `toda`, `cada` → `∀` |
| **Determinantes existenciales** | `un`, `una`, `algun`, `alguna` → `∃` |
| **Determinantes negativos** | `ningun`, `ninguna` → `¬∃` |
| **Interrogativos** | `quien`, `que` |

> `mortal` figura como adjetivo **y** sustantivo. `humano` es solo sustantivo.

### Patrones gramaticales

**Oración declarativa**

```
NP VP
```

**Sintagma nominal (NP)**

```
<nombre propio>
<determinante> <sustantivo> [<adjetivo>]* [que <VP>]*
```

Ejemplos: `Turing`, `un teorema`, `investigador brillante`, `investigador que programa`.

Los adjetivos van **después** del sustantivo (`investigador brillante`). No se admite el orden inverso.

**Sintagma verbal (VP)**

```
<verbo intransitivo>
<verbo transitivo> [a] <NP>
no <VP_core>
es un|una <N'>
es <adjetivo>
```

Ejemplos: `programa`, `demuestra un teorema`, `admira a Turing`, `no razona`, `es un investigador`, `es mortal`.


**Condicional**

```
si S entonces S
```

**Pregunta**

```
quien <VP>
que <VP>
```

Con o sin `¿ ... ?`. También se detecta pregunta si la oración **empieza** con `quien`/`que`, aunque no lleve signo.

### Normalización de entrada

- **Mayúsculas/minúsculas:** no importan (`Turing`, `TURING`, `turing` son equivalentes).
- **Tildes:** se eliminan (`lógico → logico`, `investigación → investigacion`).
- **Puntuación:** se ignora (`¿ ? ¡ ! . , ; : " ' ( )` se reemplazan por espacio).
- **Umlauts no españoles:** `ö` **no** se normaliza. Escribí `Godel`, no `Gödel`.

### Reglas de oro (lo que NO acepta)

- ❌ **Vocabulario abierto.** Cualquier palabra fuera del léxico falla: `corre`, `gato`, `duerme`, `cientifico`, `rápido`, etc.
- ❌ **Conjugación.** Solo existen las formas listadas (3.ª persona singular del presente). `demuestran`, `programan`, `programaba` no existen en el léxico.
- ❌ **Artículos.** No hay `el`, `la`, `los`, `las`. Solo determinantes cuantificados (`un`, `todo`, `ningún`, …).
- ❌ **Concordancia de plural.** El léxico incluye algunos plurales como entradas propias (`investigadores`, `teoremas`), pero la gramática y la semántica trabajan con las formas dadas, sin reglas de concordancia.
- ❌ **Cópula nominal sin artículo.** `Turing es humano` **falla**; hay que decir `Turing es un humano`.
- ❌ **Adjetivo antepuesto.** `brillante investigador` **falla**; va pospuesto: `investigador brillante`.
- ❌ **Orden libre.** El orden es rígido SVO. `demuestra Turing un teorema` **falla**.
- ❌ **Más de dos oraciones coordinadas.** `A y B y C` no está soportado (la coordinación es binaria).
- ❌ **Adverbios, pronombres, posesivos, demostrativos.** `él`, `su`, `este`, `muy`, `siempre`, etc. no existen.
- ❌ **Preposiciones libres.** Solo se admite la `a` personal opcional antes del objeto directo (`admira a Turing`). No hay `de`, `en`, `con`, etc.
- ❌ **Numerales.** `un`/`una` son cuantificadores existenciales, no números.
- ❌ **Subordinadas más allá de la relativa.** Solo se admite `que VP` como modificador nominal. No hay oraciones completas incrustadas.

---

## Ejemplos verificados

Todos los ejemplos de esta sección fueron ejecutados contra la API real.

### Declarativas aceptadas

| Entrada | Fórmula FOL |
| --- | --- |
| `Turing demuestra un teorema` | `∃x.((teorema(x) ∧ demuestra(turing,x)))` |
| `Todo investigador programa` | `∀x.((investigador(x) → programa(x)))` |
| `Turing es un investigador` | `investigador(turing)` |
| `Turing es un lógico` | `logico(turing)` (la tilde se normaliza) |
| `Turing programa y Turing razona` | `(programa(turing) ∧ razona(turing))` |
| `si Turing programa entonces Turing razona` | `(programa(turing) → razona(turing))` |
| `Todo investigador que programa demuestra un teorema` | `∀x.(((investigador(x) ∧ programa(x)) → ∃y.((teorema(y) ∧ demuestra(x,y)))))` |
| `Turing no admira a Godel` | `¬(admira(turing,godel))` |
| `Godel admira a Turing` | `admira(godel,turing)` |

Salida típica de una aceptación:

```
=== Turing demuestra un teorema
   [ACEPTADA EN KB]
   - Árbol Sintáctico : s(np(n_prop(turing)),vp(vt(demuestra),np(det(un),n(teorema))))
   - Fórmula FOL      : ∃x.((teorema(x) ∧ demuestra(turing,x)))
   - Término Prolog   : exists(_740,and(teorema(_740),demuestra(turing,_740)))
   - Modelo Tarskiano : model([c_sk2,turing],[teorema(c_sk2),demuestra(turing,c_sk2)])
   - Evaluador sat/2  : VERDADERO en el modelo activo
```

### Rechazo por contradicción

```
=== Todo humano es mortal
   [ACEPTADA EN KB]
   - Fórmula FOL      : ∀x.((humano(x) → mortal(x)))

=== Turing es un humano
   [ACEPTADA EN KB]
   - Fórmula FOL      : humano(turing)

=== Turing no es mortal
   [RECHAZADA POR CONTRADICCIÓN LÓGICA]
   - Árbol Sintáctico : s(np(n_prop(turing)),vp_neg(no,vp_cop_adj(cop(es),adj(mortal))))
   - Fórmula en conflicto: ¬(mortal(turing)) (neg(mortal(turing)))
   - Traza de Refutación Matemática (Tableau Cerrado):
     step(alpha_neg_t,step(gamma(turing,t(imp(humano(turing),mortal(turing)))),branch(beta_imp_t,close(humano(turing)),close(mortal(turing)))))
```

El tableau cierra la rama: `humano(turing)` y `humano(turing) → mortal(turing)` obligan a `mortal(turing)`, que contradice `¬mortal(turing)`.

### Errores sintácticos (esperados)

| Entrada | Motivo |
| --- | --- |
| `Turing corre rápido` | `corre` y `rápido` no están en el léxico. |
| `el gato duerme` | `el` no es un determinante soportado; `gato`/`duerme` no existen en el léxico. |
| `Turing es humano` | cópula nominal sin `un`/`una`. |
| `demuestra Turing un teorema` | orden rígido SVO. |
| `Turing es científico` | `cientifico` no está en el léxico. |

```
=== Turing corre rápido
   [ERROR SINTÁCTICO] No se pudo analizar: "Turing corre rápido"
```

---

## Preguntas en lenguaje natural

Se soportan preguntas con `quién` / `que` + sintagma verbal:

```
¿Quién programa?
¿Quién es mortal?
¿Quién es un investigador?
¿Quién demuestra un teorema?
```

La respuesta se obtiene por **refutación**: se toma cada constante nombrada de la KB, se instancia `query(X, Condición)` con esa entidad y se intenta cerrar el tableau. Si se demuestra, se devuelve la entidad y la traza.

Ejemplos verificados:

```
=== Turing es mortal
   [ACEPTADA EN KB]

=== ¿Quién es mortal?
  Respuesta: turing (Traza: close(mortal(turing)))
```

```
=== Todo investigador programa
   [ACEPTADA EN KB]
=== Turing es un investigador
   [ACEPTADA EN KB]

=== ¿Quién programa?
  Respuesta: turing (Traza: step(gamma(turing,t(imp(investigador(turing),programa(turing)))),branch(beta_imp_t,close(investigador(turing)),close(programa(turing)))))
```

### Condiciones para que una pregunta responda

1. La pregunta debe **parsear** (misma gramática; p. ej. `¿Quién es investigador?` falla porque la cópula nominal necesita `un`/`una`).
2. Debe haber **al menos una constante nombrada** en la KB (un nombre propio usado en alguna premisa). Una KB con solo universales (`Todo investigador programa`) no tiene candidatos.
3. La condición debe ser **demostrable** desde la KB. Si no, devuelve:

```
No se deduce ninguna entidad con la KB actual.
```

---


## Limitaciones conocidas

- **Léxico cerrado:** no es español general; es un fragmento controlado para el proyecto.
- **Sin morfología:** no hay conjugación, concordancia ni derivación. Las formas deben coincidir exactamente con el léxico (salvo mayúsculas y tildes).
- **Coordinación binaria:** solo `S y S` / `S o S`, sin anidamiento múltiple.
- **Alcance en relativas:** los cuantificadores dentro de una cláusula relativa tienen alcance local (*isla*); no escapan.
- **Preguntas acotadas:** solo `quién`/`que` + VP y requieren constantes nombradas en la KB.
- **Profundidad del tableau:** el cierre tiene un límite de profundidad (15 pasos) para evitar divergencia.
- **KB en memoria:** se pierde al reiniciar SWI; `/api/reset` la limpia.
- **Sin CORS:** el frontend evita el problema usando el proxy de Vite. Si consumís la API desde otro origen directamente, vas a necesitar configurar CORS.
- **Una lectura para asertar:** Cooper genera todas las lecturas, pero la KB guarda la primera.


---

## Cómo extenderlo

### Agregar palabras al léxico

Editá `api/Engine/lexicon_es.pl` y agregá hechos en la categoría correcta:

```prolog
% Nombre propio
proper_noun(kant, lam(P, P @ kant)).

% Sustantivo común
common_noun(filosofo, lam(X, filosofo(X))).

% Adjetivo intersectivo
adjective(analitico, lam(X, analitico(X))).

% Verbo intransitivo
intransitive_verb(piensa, lam(X, piensa(X))).

% Verbo transitivo
transitive_verb(refuta, lam(Q, lam(X, Q @ lam(Y, refuta(X,Y))))).
```

Después de tocar el léxico, reiniciá la API.

### Agregar una estructura gramatical

Edita `api/Engine/grammar_es.pl`. Cada regla DCG debe construir **árbol + semántica** a la vez y respetar el Cooper Store cuando corresponda. Mantené el patrón existente:

```prolog
% Ejemplo conceptual
vp_core(vp(vi(W)), IVSem, S, S) -->
    [W],
    { intransitive_verb(W, IVSem) }.
```


---

## Autoría y contexto

Proyecto académico de **Lingüística Computacional y Lógica Formal**. Implementa Gramática de Montague, Cálculo Lambda tipado, Cooper Storage y Tableaux Semánticos Analíticos sobre SWI-Prolog, con una interfaz de chat en React + Vite.El presente proyecto se construyo mediante un estudio exhaustivo de https://www.coli.uni-saarland.de/projects/milca/courses/comsem/html/index.html .
