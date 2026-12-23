import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Teorema1570SaltoY13Mod104

namespace MILO.Teorema1570

open CuadradosMagicos3x3.Nivel3.Seccion8_165

/-!
# Teorema #1570 de MILO (`salto_y13_para_d13_y_obstruccion_mod13_hipotenusa_no_cuadrada_c2_8_165`)
## Verificación ampliada

Contiene cinco motores estructurales y el Teorema Maestro alrededor del Teorema `#1570`
(`FORMAL_N3/HipotenusaNoCuadrada_Mod32_221_425_d13_8_165.lean`, líneas 287–393, Sección `8.165`):

1. `filtro_exacto_12_clases_mod104`: traduce la parte (2) del Teorema `#1570` a la clasificación
   explícita en exactamente 12 clases módulo `104 = 8 * 13`:
   `q % 104 ∈ {1, 5, 9, 17, 21, 25, 37, 45, 49, 81, 85, 93}`.
2. `exclusiones_primos_pequenos_mod104`: excluye incondicionalmente los ocho primos
   `q ∈ {29, 41, 53, 61, 73, 89, 97, 101}` (`legendreSym q 26 ≠ 1`), mientras certifica
   los primos admitidos `q = 5` y `q = 17` (`legendreSym q 26 = 1`).
3. `cota_reforzada_u_v_y_cuadratica_1570`: refuerza la parte (1) con las cotas simultáneas
   `6 ≤ δ ∧ 13 ≤ u ∧ 25 ≤ v ∧ 10 * δ^2 + 6 * δ + 1 ≤ 13 * y^2 ∧ 13 ≤ y ∧ 2197 ≤ H`.
4. `salto_siguiente_y17_si_13_ndvd_y_1570`: si además `¬ 13 ∣ y`, cierra `y = 13` y fuerza
   el salto al siguiente valor admisible `17 ≤ y ∧ 3757 ≤ H` (`13 * 17^2 = 3757`).
5. `necesidad_hipotesis_y_testigos_1570`: testigos exactos en `y = 5, H = 325` que prueban
   la necesidad de `v < 2 * u` (`(u, v, δ) = (11, 23, 6)`) y de `2 ∣ δ ∧ 3 ∣ δ`
   (`(u, v, δ) = (17, 19, 1)`).
-/

/-! ### Motor 1: Clasificación explícita en 12 clases módulo `104 = 8 * 13` -/

theorem filtro_exacto_12_clases_mod104
    (q : ℕ) [Fact q.Prime] (hq4 : q % 4 = 1) (hq13 : q ≠ 13) (hleg26 : legendreSym q 26 = 1) :
    q % 104 = 1 ∨ q % 104 = 5 ∨ q % 104 = 9 ∨ q % 104 = 17 ∨
    q % 104 = 21 ∨ q % 104 = 25 ∨ q % 104 = 37 ∨ q % 104 = 45 ∨
    q % 104 = 49 ∨ q % 104 = 81 ∨ q % 104 = 85 ∨ q % 104 = 93 := by
  have h1570 :=
    salto_y13_para_d13_y_obstruccion_mod13_hipotenusa_no_cuadrada_c2_8_165.2 q hq4 hq13 hleg26
  have h8 : q % 8 = 1 ∨ q % 8 = 5 := by omega
  rcases h8 with hq1 | hq5
  · have h13 := h1570.1 hq1
    omega
  · have h13 := h1570.2 hq5
    omega

/-! ### Motor 2: Exclusión explícita de ocho primos `< 120` y admisión de `5, 17` -/

theorem exclusiones_primos_pequenos_mod104 :
    (∀ [Fact (Nat.Prime 29)], legendreSym 29 26 ≠ 1) ∧
    (∀ [Fact (Nat.Prime 41)], legendreSym 41 26 ≠ 1) ∧
    (∀ [Fact (Nat.Prime 53)], legendreSym 53 26 ≠ 1) ∧
    (∀ [Fact (Nat.Prime 61)], legendreSym 61 26 ≠ 1) ∧
    (∀ [Fact (Nat.Prime 73)], legendreSym 73 26 ≠ 1) ∧
    (∀ [Fact (Nat.Prime 89)], legendreSym 89 26 ≠ 1) ∧
    (∀ [Fact (Nat.Prime 97)], legendreSym 97 26 ≠ 1) ∧
    (∀ [Fact (Nat.Prime 101)], legendreSym 101 26 ≠ 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ h; have := filtro_exacto_12_clases_mod104 29 (by norm_num) (by norm_num) h; omega
  · intro _ h; have := filtro_exacto_12_clases_mod104 41 (by norm_num) (by norm_num) h; omega
  · intro _ h; have := filtro_exacto_12_clases_mod104 53 (by norm_num) (by norm_num) h; omega
  · intro _ h; have := filtro_exacto_12_clases_mod104 61 (by norm_num) (by norm_num) h; omega
  · intro _ h; have := filtro_exacto_12_clases_mod104 73 (by norm_num) (by norm_num) h; omega
  · intro _ h; have := filtro_exacto_12_clases_mod104 89 (by norm_num) (by norm_num) h; omega
  · intro _ h; have := filtro_exacto_12_clases_mod104 97 (by norm_num) (by norm_num) h; omega
  · intro _ h; have := filtro_exacto_12_clases_mod104 101 (by norm_num) (by norm_num) h; omega

/-! ### Motor 3: Refuerzo simultáneo de cotas `δ, u, v, y, H` y cota cuadrática -/

theorem cota_reforzada_u_v_y_cuadratica_1570
    (u v δ H y : ℕ) (hu : 0 < u) (hδ : 0 < δ) (hu_odd : u % 2 = 1)
    (h2δ : 2 ∣ δ) (h3δ : 3 ∣ δ) (hv : v = u + 2 * δ) (hv2u : v < 2 * u)
    (hH : H = (u + δ) ^ 2 + δ ^ 2) (hH13 : H = 13 * y ^ 2)
    (hall_y : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ y → ℓ % 4 = 1) :
    6 ≤ δ ∧ 13 ≤ u ∧ 25 ≤ v ∧ 10 * δ ^ 2 + 6 * δ + 1 ≤ 13 * y ^ 2 ∧ 13 ≤ y ∧ 2197 ≤ H := by
  have ⟨hy13, hH2197⟩ :=
    salto_y13_para_d13_y_obstruccion_mod13_hipotenusa_no_cuadrada_c2_8_165.1
      u v δ H y hu hδ hu_odd h2δ h3δ hv hv2u hH hH13 hall_y
  have hδ6 : 6 ≤ δ := by rcases h2δ with ⟨a, ha⟩; rcases h3δ with ⟨b, hb⟩; omega
  have hu13 : 13 ≤ u := by omega
  have hv25 : 25 ≤ v := by omega
  have hud_ge : 3 * δ + 1 ≤ u + δ := by omega
  have hsq_ge : (3 * δ + 1) ^ 2 ≤ (u + δ) ^ 2 := Nat.pow_le_pow_left hud_ge 2
  have hexp : (3 * δ + 1) ^ 2 + δ ^ 2 = 10 * δ ^ 2 + 6 * δ + 1 := by ring
  have hquad : 10 * δ ^ 2 + 6 * δ + 1 ≤ 13 * y ^ 2 := by omega
  exact ⟨hδ6, hu13, hv25, hquad, hy13, hH2197⟩

/-! ### Motor 4: Salto al siguiente admisible `17 ≤ y ∧ 3757 ≤ H` cuando `13 ∤ y` -/

theorem salto_siguiente_y17_si_13_ndvd_y_1570
    (u v δ H y : ℕ) (hu : 0 < u) (hδ : 0 < δ) (hu_odd : u % 2 = 1)
    (h2δ : 2 ∣ δ) (h3δ : 3 ∣ δ) (hv : v = u + 2 * δ) (hv2u : v < 2 * u)
    (hH : H = (u + δ) ^ 2 + δ ^ 2) (hH13 : H = 13 * y ^ 2)
    (hall_y : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ y → ℓ % 4 = 1)
    (h13y : ¬ 13 ∣ y) :
    17 ≤ y ∧ 3757 ≤ H := by
  have ⟨hy13, _⟩ :=
    salto_y13_para_d13_y_obstruccion_mod13_hipotenusa_no_cuadrada_c2_8_165.1
      u v δ H y hu hδ hu_odd h2δ h3δ hv hv2u hH hH13 hall_y
  have hy17 : 17 ≤ y := by
    by_contra hlt
    have hcases : y = 13 ∨ y = 14 ∨ y = 15 ∨ y = 16 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact h13y (dvd_refl 13)
    · have := hall_y 2 (by decide) (by decide); omega
    · have := hall_y 3 (by decide) (by decide); omega
    · have := hall_y 2 (by decide) (by decide); omega
  have hH3757 : 3757 ≤ H := by
    have hy2 : 289 ≤ y ^ 2 := by
      have := Nat.pow_le_pow_left hy17 2; norm_num at this; exact this
    omega
  exact ⟨hy17, hH3757⟩

/-! ### Motor 5: Necesidad de hipótesis y testigos exactos en `y = 5, H = 325` -/

theorem necesidad_hipotesis_y_testigos_1570 :
    -- Sin `v < 2 * u`: `(u, v, δ, H, y) = (11, 23, 6, 325, 5)` viola `13 ≤ y`
    (0 < (11 : ℕ) ∧ 0 < (6 : ℕ) ∧ 11 % 2 = 1 ∧ 2 ∣ 6 ∧ 3 ∣ 6 ∧
      23 = 11 + 2 * 6 ∧ ¬ (23 < 2 * 11) ∧ 325 = (11 + 6) ^ 2 + 6 ^ 2 ∧
      325 = 13 * 5 ^ 2 ∧ 5 < 13) ∧
    -- Sin `2 ∣ δ ∧ 3 ∣ δ`: `(u, v, δ, H, y) = (17, 19, 1, 325, 5)` viola `13 ≤ y`
    (0 < (17 : ℕ) ∧ 0 < (1 : ℕ) ∧ 17 % 2 = 1 ∧ ¬ (2 ∣ 1) ∧ ¬ (3 ∣ 1) ∧
      19 = 17 + 2 * 1 ∧ 19 < 2 * 17 ∧ 325 = (17 + 1) ^ 2 + 1 ^ 2 ∧
      325 = 13 * 5 ^ 2 ∧ 5 < 13) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
           by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
           by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-! ### Teorema Maestro del paquete #1570 -/

theorem teorema_1570_maestro :
    (∀ (u v δ H y : ℕ), 0 < u → 0 < δ → u % 2 = 1 → 2 ∣ δ → 3 ∣ δ →
      v = u + 2 * δ → v < 2 * u → H = (u + δ) ^ 2 + δ ^ 2 → H = 13 * y ^ 2 →
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ y → ℓ % 4 = 1) →
      13 ≤ y ∧ 2197 ≤ H) ∧
    (∀ (q : ℕ) [Fact q.Prime], q % 4 = 1 → q ≠ 13 → legendreSym q 26 = 1 →
      q % 104 = 1 ∨ q % 104 = 5 ∨ q % 104 = 9 ∨ q % 104 = 17 ∨
      q % 104 = 21 ∨ q % 104 = 25 ∨ q % 104 = 37 ∨ q % 104 = 45 ∨
      q % 104 = 49 ∨ q % 104 = 81 ∨ q % 104 = 85 ∨ q % 104 = 93) ∧
    (∀ (u v δ H y : ℕ), 0 < u → 0 < δ → u % 2 = 1 → 2 ∣ δ → 3 ∣ δ →
      v = u + 2 * δ → v < 2 * u → H = (u + δ) ^ 2 + δ ^ 2 → H = 13 * y ^ 2 →
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ y → ℓ % 4 = 1) → ¬ 13 ∣ y →
      17 ≤ y ∧ 3757 ≤ H) :=
  ⟨salto_y13_para_d13_y_obstruccion_mod13_hipotenusa_no_cuadrada_c2_8_165.1,
   fun q _ hq4 hq13 hleg => filtro_exacto_12_clases_mod104 q hq4 hq13 hleg,
   salto_siguiente_y17_si_13_ndvd_y_1570⟩

#print axioms salto_y13_para_d13_y_obstruccion_mod13_hipotenusa_no_cuadrada_c2_8_165
#print axioms filtro_exacto_12_clases_mod104
#print axioms exclusiones_primos_pequenos_mod104
#print axioms cota_reforzada_u_v_y_cuadratica_1570
#print axioms salto_siguiente_y17_si_13_ndvd_y_1570
#print axioms necesidad_hipotesis_y_testigos_1570
#print axioms teorema_1570_maestro

end MILO.Teorema1570
