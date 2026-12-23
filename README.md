# Teorema #1570 de MILO — Salto $y \ge 13$, Cota $H \ge 2197$ y Filtro Exacto Módulo $104$ en $d = 13$

**Proyecto:** MILO — Cuadrados Mágicos de Cuadrados $3 \times 3$ (Nivel Triprimo $N_3$, Sección `8.165`)  
**Autor:** Guillermo Antonio Rojas Avilés — Honda, Tolima, Colombia ([https://cuadradosmagicos3x3.com/](https://cuadradosmagicos3x3.com/))  
**Identificador Lean 4:** `CuadradosMagicos3x3.Nivel3.Seccion8_165.salto_y13_para_d13_y_obstruccion_mod13_hipotenusa_no_cuadrada_c2_8_165`  
**Fuente en el proyecto:** `FORMAL_N3/HipotenusaNoCuadrada_Mod32_221_425_d13_8_165.lean` (líneas 287–393)  
**Verificación formal:** Lean `4.36.0` + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, solo axiomas estándar) + SymPy `1.14.0` (`ALL_OK`).

---

## Español

### Enunciado del Teorema #1570

1. **Salto arquimediano para $d = 13$ bajo $3 \mid \delta$:** Si $u, v, \delta, H, y \in \mathbb{N}$ cumplen $u > 0$, $\delta > 0$, $u$ impar, $2 \mid \delta$, $3 \mid \delta$, $v = u + 2\delta < 2u$, $H = (u + \delta)^2 + \delta^2 = 13y^2$, y todo primo $\ell \mid y$ satisface $\ell \equiv 1 \pmod 4$, entonces **$y \ge 13$ y $H \ge 2197$**.
2. **Filtro por reciprocidad cuadrática:** Para todo primo $q \equiv 1 \pmod 4$, $q \neq 13$ con $\left(\frac{26}{q}\right) = 1$, se cumple $q \equiv 1 \pmod 8 \implies q \bmod 13 \in \{1, 3, 4, 9, 10, 12\}$ y $q \equiv 5 \pmod 8 \implies q \bmod 13 \in \{2, 5, 6, 7, 8, 11\}$.

### Motores estructurales certificados en este paquete

1. **Motor 1 (`filtro_exacto_12_clases_mod104`):** Clasificación explícita en exactamente $12$ de las $24$ clases $\equiv 1 \pmod 4$ coprimas con $104 = 8 \cdot 13$: $q \bmod 104 \in \{1, 5, 9, 17, 21, 25, 37, 45, 49, 81, 85, 93\}$.
2. **Motor 2 (`exclusiones_primos_pequenos_mod104`):** Exclusión incondicional de ocho primos menores que $120$: $q \in \{29, 41, 53, 61, 73, 89, 97, 101\}$ ($\left(\frac{26}{q}\right) \neq 1$).
3. **Motor 3 (`cota_reforzada_u_v_y_cuadratica_1570`):** Refuerzo simultáneo $6 \le \delta$, $13 \le u$, $25 \le v$ y $10\delta^2 + 6\delta + 1 \le 13y^2$.
4. **Motor 4 (`salto_siguiente_y17_si_13_ndvd_y_1570`):** Bajo la hipótesis adicional $13 \nmid y$, fuerza el salto al siguiente valor admisible **$17 \le y$ y $3757 \le H$**.
5. **Motor 5 (`necesidad_hipotesis_y_testigos_1570`):** Testigos exactos en $y = 5, H = 325$ que muestran la necesidad de $v < 2u$ ($(u,v,\delta)=(11,23,6)$) y de $2 \mid \delta \wedge 3 \mid \delta$ ($(u,v,\delta)=(17,19,1)$).

### Delimitación honesta del alcance

El Teorema `#1570` cierra incondicionalmente $y \in \{1, 5\}$ en la rama $d = 13$ bajo $3 \mid \delta$ y descarta la mitad exacta de las clases primas módulo $104$ para $q \mid D$ ($q \neq 13$). No cierra por sí solo la totalidad de $N_3$ ni resuelve el problema global $9/9$ para centros con $\omega(E) \ge 4$.

---

## English

### Statement of Theorem #1570

1. **Archimedean jump for $d = 13$ under $3 \mid \delta$:** Given $u, v, \delta, H, y \in \mathbb{N}$ with $u > 0$, $\delta > 0$, $u$ odd, $2 \mid \delta$, $3 \mid \delta$, $v = u + 2\delta < 2u$, $H = (u + \delta)^2 + \delta^2 = 13y^2$, and every prime factor of $y$ congruent to $1 \pmod 4$, we must have $13 \le y$ and $2197 \le H$.
2. **Quadratic reciprocity filter mod $104$:** For every prime $q \equiv 1 \pmod 4$, $q \neq 13$ with $\left(\frac{26}{q}\right) = 1$, $q \bmod 104$ lies in exactly 12 of the 24 coprime classes $\equiv 1 \pmod 4$ modulo $104$.

### Highlights and Certified Structural Engines

- **Exact 12-class mod 104 filter & 8 prime exclusions:** Excludes $\{29, 41, 53, 61, 73, 89, 97, 101\}$ among primes $< 120$.
- **Strengthened bounds & next jump:** Certifies $6 \le \delta$, $13 \le u$, $25 \le v$, $10\delta^2 + 6\delta + 1 \le 13y^2$, and $13 \nmid y \implies 17 \le y \wedge 3757 \le H$.
- **Sharpness witnesses & honest scope:** Exhibits $(11, 23, 6)$ and $(17, 19, 1)$ at $H = 325 = 13 \cdot 5^2$. Does not by itself close all of $N_3$ or $9/9$ for $\omega(E) \ge 4$.

---

## Contenido del paquete (12 archivos canónicos)

1. `Articulo_Cientifico_Teorema_1570.pdf` / `Articulo_Cientifico_Teorema_1570.tex`
2. `Demostracion_Completa_Teorema_1570.pdf` / `Demostracion_Completa_Teorema_1570.tex`
3. `README.md`
4. `Teorema1570SaltoY13Mod104.lean` (extracto fiel y autocontenido del Teorema `#1570`)
5. `Teorema1570SaltoY13Mod104Verificado.lean` (Motores 1–5 + `teorema_1570_maestro` + `#print axioms`)
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`
