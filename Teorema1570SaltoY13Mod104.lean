import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Sección 8.165 — Ataque a la hipotenusa no cuadrada en soporte compuesto impar `D = u v` (`c = 2`): eliminación total de `C` y `δ` mod `D²` en ambas ramas, congruencias mod 32 / mod 128 y cierre modular de `y = 1`, cotas óptimas de `N3` (`D ≥ 221, H ≥ 229` y bajo `4 ∣ δ`: `D ≥ 425, H ≥ 457`), salto `y ≥ 13` para `d = 13` y filtro mod 104

Módulo formal autocontenido en Lean 4.36.0 + Mathlib (`0` huecos, sin evaluación nativa,
únicamente axiomas estándar `[propext, Classical.choice, Quot.sound]`), dominio estrictamente positivo `+z² > 0`:

1. **Teorema 1 (`#1568`) — `eliminacion_C_modD2_ambas_ramas_y_congruencia_mod32_H_no_cuadrada_c2_8_165`:**
   - Eliminación total de `C` y `δ` módulo `D²` en **ambas ramas** (`−` y `+`) de `c = 2`, sustituyendo `C² = d² y⁴ - D²`;
   - Congruencias exactas `d y² ≡ D (mod 32)` bajo `4 ∣ δ` (`mod 128` bajo `8 ∣ δ`) y `d y² ≡ D + 8 (mod 32)` bajo `δ ≡ 2 (mod 4)`,
     con cierre modular directo de `y = 1` (`y ≥ 5`) sin cotas de tamaño.

2. **Teorema 2 (`#1569`) — `cotas_optimas_221_y_425_soporte_compuesto_N3_H_no_cuadrada_c2_8_165`:**
   En soporte compuesto impar de `N3` (`1 < u < v < 2 u`, `gcd(u, v) = 1`, todo factor primo de `D = u v` es `≡ 1 mod 4`):
   - Cierre de `u = 5` y mínimo óptimo global **`13 ≤ u ∧ 17 ≤ v ∧ 221 ≤ D ∧ 229 ≤ H`** (alcanzado en `(13, 17)`);
   - Cierre de `u = 13` bajo `4 ∣ δ` y mínimo óptimo **`17 ≤ u ∧ 25 ≤ v ∧ 4 ≤ δ ∧ 425 ≤ D ∧ 457 ≤ H`** (alcanzado en `(17, 25)`).

3. **Teorema 3 (`#1570`) — `salto_y13_para_d13_y_obstruccion_mod13_hipotenusa_no_cuadrada_c2_8_165`:**
   - Para `d = 13` bajo `3 ∣ δ` en `u < v < 2 u` (y todo primo de `y` `≡ 1 mod 4`): cierra `y = 1` y `y = 5`, forzando **`13 ≤ y ∧ 2197 ≤ H`**;
   - Filtro explícito mod 104 para todo primo `q ∣ D` (`q ≠ 13`, `q ≡ 1 mod 4`) con `Legendre(26 / q) = 1`:
     `q % 8 = 1 → q % 13 ∈ {1, 3, 4, 9, 10, 12}` y `q % 8 = 5 → q % 13 ∈ {2, 5, 6, 7, 8, 11}`.
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_165

private lemma odd_sq_mod16_cases {y : ℕ} (hy : y % 2 = 1) :
    ((y % 8 = 1 ∨ y % 8 = 7) ∧ (y ^ 2) % 16 = 1) ∨
    ((y % 8 = 3 ∨ y % 8 = 5) ∧ (y ^ 2) % 16 = 9) := by
  have hm : (y ^ 2) % 16 = ((y % 16) * (y % 16)) % 16 := by rw [sq, Nat.mul_mod]
  have h16 : y % 16 = 1 ∨ y % 16 = 3 ∨ y % 16 = 5 ∨ y % 16 = 7 ∨
      y % 16 = 9 ∨ y % 16 = 11 ∨ y % 16 = 13 ∨ y % 16 = 15 := by omega
  rcases h16 with h | h | h | h | h | h | h | h <;> rw [h] at hm <;> norm_num at hm
  · left; exact ⟨by omega, hm⟩
  · right; exact ⟨by omega, hm⟩
  · right; exact ⟨by omega, hm⟩
  · left; exact ⟨by omega, hm⟩
  · left; exact ⟨by omega, hm⟩
  · right; exact ⟨by omega, hm⟩
  · right; exact ⟨by omega, hm⟩
  · left; exact ⟨by omega, hm⟩

private lemma mod16_mul_eq {d y2 H : ℕ} (hH : H = d * y2) (hy2 : y2 % 16 = 1) :
    H % 16 = d % 16 := by
  rw [hH, Nat.mul_mod, hy2, mul_one, Nat.mod_mod]

private lemma mod16_mul_nine {d y2 H : ℕ} (hd_odd : d % 2 = 1) (hH : H = d * y2) (hy2 : y2 % 16 = 9) :
    H % 16 = (d + 8) % 16 := by
  have hm : H % 16 = ((d % 16) * 9) % 16 := by rw [hH, Nat.mul_mod, hy2]
  rw [hm]
  have h16 : d % 16 = 1 ∨ d % 16 = 3 ∨ d % 16 = 5 ∨ d % 16 = 7 ∨
      d % 16 = 9 ∨ d % 16 = 11 ∨ d % 16 = 13 ∨ d % 16 = 15 := by omega
  rcases h16 with h | h | h | h | h | h | h | h <;> rw [h] <;> omega

/-- **Teorema 1 (Sección 8.165 — #1568) — Eliminación total de `C` y `δ` módulo `D²` en ambas ramas
    (`−` y `+`) de `c = 2`, congruencias exactas `mod 32` / `mod 128` entre `d y²` y `D`, y cierre
    modular de `y = 1` (`y ≥ 5`) sin cotas de tamaño:** -/
theorem eliminacion_C_modD2_ambas_ramas_y_congruencia_mod32_H_no_cuadrada_c2_8_165 :
    -- (1) Eliminación total de C y δ módulo D² en ambas ramas de c = 2
    (∀ (D C d y Q9 Nst nD S9p Gp F z : ℤ),
      C ^ 2 + D ^ 2 = (d * y ^ 2) ^ 2 →
      (D ^ 2 ∣ (D * Q9 - C ^ 2 * Nst + 128 * F ^ 6 * z ^ 6 - 192 * D * Gp * F ^ 4 * z ^ 4) ↔
       D ^ 2 ∣ (D * Q9 - d ^ 2 * y ^ 4 * Nst + 128 * F ^ 6 * z ^ 6 - 192 * D * Gp * F ^ 4 * z ^ 4)) ∧
      (D ^ 2 ∣ (S9p - D * C ^ 2 * nD + 128 * F ^ 6 * z ^ 6 - 192 * D * Gp * F ^ 4 * z ^ 4) ↔
       D ^ 2 ∣ (S9p - D * d ^ 2 * y ^ 4 * nD + 128 * F ^ 6 * z ^ 6 - 192 * D * Gp * F ^ 4 * z ^ 4))) ∧
    -- (2) Congruencias exactas mod 32 / mod 128 y cierre modular de y = 1
    (∀ (u v δ D H d y : ℕ),
      u % 2 = 1 → 2 ∣ δ → v = u + 2 * δ → D = u * v →
      H = (u + δ) ^ 2 + δ ^ 2 → H = d * y ^ 2 → ¬ (3 ∣ y) →
      (4 ∣ δ → (d * y ^ 2) % 32 = D % 32 ∧
        (8 ∣ δ → (d * y ^ 2) % 128 = D % 128) ∧
        (d % 16 = (D + 8) % 16 → (y % 8 = 3 ∨ y % 8 = 5) ∧ y ≠ 1 ∧ 5 ≤ y)) ∧
      (δ % 4 = 2 → (d * y ^ 2) % 32 = (D + 8) % 32 ∧
        (d % 16 = D % 16 → (y % 8 = 3 ∨ y % 8 = 5) ∧ y ≠ 1 ∧ 5 ≤ y))) := by
  constructor
  · intro D C d y Q9 Nst nD S9p Gp F z hpyth
    have hC2 : C ^ 2 = d ^ 2 * y ^ 4 - D ^ 2 := by
      have : (d * y ^ 2) ^ 2 = d ^ 2 * y ^ 4 := by ring
      linarith
    constructor
    · have hid : (D * Q9 - C ^ 2 * Nst + 128 * F ^ 6 * z ^ 6 - 192 * D * Gp * F ^ 4 * z ^ 4) =
          (D * Q9 - d ^ 2 * y ^ 4 * Nst + 128 * F ^ 6 * z ^ 6 - 192 * D * Gp * F ^ 4 * z ^ 4) +
          D ^ 2 * Nst := by rw [hC2]; ring
      rw [hid]
      exact ⟨fun h => by
        have := dvd_sub h (dvd_mul_right (D ^ 2) Nst)
        simpa using this,
        fun h => dvd_add h (dvd_mul_right (D ^ 2) Nst)⟩
    · have hid : (S9p - D * C ^ 2 * nD + 128 * F ^ 6 * z ^ 6 - 192 * D * Gp * F ^ 4 * z ^ 4) =
          (S9p - D * d ^ 2 * y ^ 4 * nD + 128 * F ^ 6 * z ^ 6 - 192 * D * Gp * F ^ 4 * z ^ 4) +
          D ^ 2 * (D * nD) := by rw [hC2]; ring
      rw [hid]
      exact ⟨fun h => by
        have := dvd_sub h (dvd_mul_right (D ^ 2) (D * nD))
        simpa using this,
        fun h => dvd_add h (dvd_mul_right (D ^ 2) (D * nD))⟩
  · intro u v δ D H d y hu_odd hδ_even hv hD hH hH_dy hy_not3
    have hHD : H = D + 2 * δ ^ 2 := by rw [hH, hD, hv]; ring
    have hH_odd : H % 2 = 1 := by
      rcases hδ_even with ⟨m, hm⟩
      have h1 : H = (u + 2 * m) ^ 2 + 4 * m ^ 2 := by rw [hH, hm]; ring
      have hu2 : ((u + 2 * m) ^ 2) % 2 = 1 := by
        have : (u + 2 * m) % 2 = 1 := by omega
        rw [sq, Nat.mul_mod, this]
      rw [h1, Nat.add_mod, hu2]; omega
    have hy_odd : y % 2 = 1 := by
      by_contra hev
      have hy0 : y % 2 = 0 := by omega
      have hy2 : (y ^ 2) % 2 = 0 := by rw [sq, Nat.mul_mod, hy0]
      have : H % 2 = 0 := by rw [hH_dy, Nat.mul_mod, hy2]; norm_num
      omega
    have hd_odd : d % 2 = 1 := by
      by_contra hev
      have hd0 : d % 2 = 0 := by omega
      have : H % 2 = 0 := by rw [hH_dy, Nat.mul_mod, hd0]; norm_num
      omega
    have hy_ge5_of_35 : (y % 8 = 3 ∨ y % 8 = 5) → (y % 8 = 3 ∨ y % 8 = 5) ∧ y ≠ 1 ∧ 5 ≤ y := by
      intro h35
      have hy_ne3 : y ≠ 3 := by intro h3; subst h3; exact hy_not3 (by decide)
      exact ⟨h35, by omega, by omega⟩
    constructor
    · intro ⟨k, hk⟩
      have h2δ2 : 2 * δ ^ 2 = 32 * k ^ 2 := by rw [hk]; ring
      have hmod32 : (d * y ^ 2) % 32 = D % 32 := by rw [← hH_dy, hHD, h2δ2]; omega
      refine ⟨hmod32, ?_, ?_⟩
      · intro ⟨t, ht⟩
        have h128 : 2 * δ ^ 2 = 128 * t ^ 2 := by rw [ht]; ring
        rw [← hH_dy, hHD, h128]; omega
      · intro hd16
        have hH16 : H % 16 = D % 16 := by rw [hH_dy]; omega
        rcases odd_sq_mod16_cases hy_odd with ⟨_, hy1⟩ | ⟨h35, _⟩
        · have := mod16_mul_eq hH_dy hy1; omega
        · exact hy_ge5_of_35 h35
    · intro hδ2
      have ⟨k, hk⟩ : ∃ k, δ = 4 * k + 2 := ⟨δ / 4, by omega⟩
      have h2δ2 : 2 * δ ^ 2 = 32 * (k ^ 2 + k) + 8 := by rw [hk]; ring
      have hmod32 : (d * y ^ 2) % 32 = (D + 8) % 32 := by rw [← hH_dy, hHD, h2δ2]; omega
      refine ⟨hmod32, ?_⟩
      intro hd16
      have hH16 : H % 16 = (D + 8) % 16 := by rw [hH_dy]; omega
      rcases odd_sq_mod16_cases hy_odd with ⟨_, hy1⟩ | ⟨h35, _⟩
      · have := mod16_mul_eq hH_dy hy1; omega
      · exact hy_ge5_of_35 h35

private lemma not_all_primes_1mod4_of_dvd {n p : ℕ} (hp : p.Prime) (hp4 : p % 4 ≠ 1) (hpn : p ∣ n)
    (hall : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ % 4 = 1) : False :=
  hp4 (hall p hp hpn)

private lemma mod4_eq_one_of_all_primes_1mod4 :
    ∀ n : ℕ, 0 < n → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ % 4 = 1) → n % 4 = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hall
    by_cases hn1 : n = 1
    · subst hn1; rfl
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      rcases hpn with ⟨m, rfl⟩
      have hp4 : p % 4 = 1 := hall p hp (dvd_mul_right p m)
      have hm_pos : 0 < m := by
        by_contra h0; have : m = 0 := by omega
        subst this; simp at hn
      have hm_lt : m < p * m := by
        have hp2 := hp.two_le
        have : 1 * m < p * m := Nat.mul_lt_mul_of_pos_right (by omega) hm_pos
        simpa using this
      have hall_m : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ℓ % 4 = 1 :=
        fun ℓ hℓ hℓm => hall ℓ hℓ (dvd_mul_of_dvd_right hℓm p)
      have hm4 : m % 4 = 1 := ih m hm_lt hm_pos hall_m
      rw [Nat.mul_mod, hp4, hm4]

private lemma mem_admissible_le16 {n : ℕ} (hn1 : 1 < n) (hn16 : n ≤ 16)
    (hall : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ % 4 = 1) : n = 5 ∨ n = 13 := by
  have h2 : n % 2 ≠ 0 := fun h => not_all_primes_1mod4_of_dvd (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h) hall
  have h3 : n % 3 ≠ 0 := fun h => not_all_primes_1mod4_of_dvd (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h) hall
  have h7 : n % 7 ≠ 0 := fun h => not_all_primes_1mod4_of_dvd (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h) hall
  have h11 : n % 11 ≠ 0 := fun h => not_all_primes_1mod4_of_dvd (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h) hall
  have hc : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
      n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma mem_admissible_le24 {n : ℕ} (hn1 : 1 < n) (hn24 : n ≤ 24)
    (hall : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ % 4 = 1) : n = 5 ∨ n = 13 ∨ n = 17 := by
  have h2 : n % 2 ≠ 0 := fun h => not_all_primes_1mod4_of_dvd (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h) hall
  have h3 : n % 3 ≠ 0 := fun h => not_all_primes_1mod4_of_dvd (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h) hall
  have h7 : n % 7 ≠ 0 := fun h => not_all_primes_1mod4_of_dvd (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h) hall
  have h11 : n % 11 ≠ 0 := fun h => not_all_primes_1mod4_of_dvd (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h) hall
  have h19 : n % 19 ≠ 0 := fun h => not_all_primes_1mod4_of_dvd (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h) hall
  have h23 : n % 23 ≠ 0 := fun h => not_all_primes_1mod4_of_dvd (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h) hall
  have hc : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
      n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨
      n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma zmod13_not_isSquare_2 : ¬ IsSquare ((2 : ℤ) : ZMod 13) := by decide
private lemma zmod13_not_isSquare_5 : ¬ IsSquare ((5 : ℤ) : ZMod 13) := by decide
private lemma zmod13_not_isSquare_6 : ¬ IsSquare ((6 : ℤ) : ZMod 13) := by decide
private lemma zmod13_not_isSquare_7 : ¬ IsSquare ((7 : ℤ) : ZMod 13) := by decide
private lemma zmod13_not_isSquare_8 : ¬ IsSquare ((8 : ℤ) : ZMod 13) := by decide
private lemma zmod13_not_isSquare_11 : ¬ IsSquare ((11 : ℤ) : ZMod 13) := by decide
private lemma zmod13_ne0_1 : ((1 : ℤ) : ZMod 13) ≠ 0 := by decide
private lemma zmod13_ne0_3 : ((3 : ℤ) : ZMod 13) ≠ 0 := by decide
private lemma zmod13_ne0_4 : ((4 : ℤ) : ZMod 13) ≠ 0 := by decide
private lemma zmod13_ne0_9 : ((9 : ℤ) : ZMod 13) ≠ 0 := by decide
private lemma zmod13_ne0_10 : ((10 : ℤ) : ZMod 13) ≠ 0 := by decide
private lemma zmod13_ne0_12 : ((12 : ℤ) : ZMod 13) ≠ 0 := by decide
private lemma zmod13_sq_1 : IsSquare ((1 : ℤ) : ZMod 13) := ⟨1, by decide⟩
private lemma zmod13_sq_3 : IsSquare ((3 : ℤ) : ZMod 13) := ⟨4, by decide⟩
private lemma zmod13_sq_4 : IsSquare ((4 : ℤ) : ZMod 13) := ⟨2, by decide⟩
private lemma zmod13_sq_9 : IsSquare ((9 : ℤ) : ZMod 13) := ⟨3, by decide⟩
private lemma zmod13_sq_10 : IsSquare ((10 : ℤ) : ZMod 13) := ⟨6, by decide⟩
private lemma zmod13_sq_12 : IsSquare ((12 : ℤ) : ZMod 13) := ⟨5, by decide⟩

/-- **Teorema 2 (Sección 8.165 — #1569) — Cotas óptimas en soporte compuesto de `N3` (todo primo de `D`
    es `≡ 1 mod 4`): mínimo global `(13, 17, D = 221, H = 229)` y bajo `4 ∣ δ` mínimo `(17, 25, D = 425, H = 457)`:** -/
theorem cotas_optimas_221_y_425_soporte_compuesto_N3_H_no_cuadrada_c2_8_165
    (u v δ D H : ℕ)
    (hu1 : 1 < u) (huv : u < v) (hv2u : v < 2 * u)
    (hv : v = u + 2 * δ) (hD : D = u * v) (hH : H = (u + δ) ^ 2 + δ ^ 2)
    (hall : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ D → ℓ % 4 = 1) :
    13 ≤ u ∧ 17 ≤ v ∧ 221 ≤ D ∧ 229 ≤ H ∧
    (4 ∣ δ → 17 ≤ u ∧ 25 ≤ v ∧ 4 ≤ δ ∧ 425 ≤ D ∧ 457 ≤ H) := by
  have hall_u : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ u → ℓ % 4 = 1 :=
    fun ℓ hℓ hℓu => hall ℓ hℓ (by rw [hD]; exact dvd_mul_of_dvd_left hℓu v)
  have hall_v : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ v → ℓ % 4 = 1 :=
    fun ℓ hℓ hℓv => hall ℓ hℓ (by rw [hD]; exact dvd_mul_of_dvd_right hℓv u)
  have hu_ne5 : u ≠ 5 := by
    intro h5; subst h5
    have hv16 : v ≤ 16 := by omega
    rcases mem_admissible_le16 (by omega) hv16 hall_v with rfl | rfl <;> omega
  have hu13 : 13 ≤ u := by
    by_contra hlt
    have hu16 : u ≤ 16 := by omega
    rcases mem_admissible_le16 hu1 hu16 hall_u with h5 | h13
    · exact hu_ne5 h5
    · omega
  have hv17 : 17 ≤ v := by
    by_contra hlt
    have hv16 : v ≤ 16 := by omega
    rcases mem_admissible_le16 (by omega) hv16 hall_v with h5 | h13 <;> omega
  have hD221 : 221 ≤ D := by rw [hD]; exact Nat.mul_le_mul hu13 hv17
  have hu_mod4 : u % 4 = 1 := mod4_eq_one_of_all_primes_1mod4 u (by omega) hall_u
  have hv_mod4 : v % 4 = 1 := mod4_eq_one_of_all_primes_1mod4 v (by omega) hall_v
  have hδ2 : 2 ≤ δ := by omega
  have hH_D2δ : H = D + 2 * δ ^ 2 := by rw [hH, hD, hv]; ring
  have hH229 : 229 ≤ H := by
    have hδ2_sq : 4 ≤ δ ^ 2 := by have := Nat.pow_le_pow_left hδ2 2; norm_num at this; exact this
    omega
  refine ⟨hu13, hv17, hD221, hH229, ?_⟩
  intro h4δ
  have hδ4 : 4 ≤ δ := by rcases h4δ with ⟨k, hk⟩; omega
  have hu17 : 17 ≤ u := by
    by_contra hlt
    have hu16 : u ≤ 16 := by omega
    rcases mem_admissible_le16 hu1 hu16 hall_u with h5 | h13
    · exact hu_ne5 h5
    · subst h13
      -- u = 13, v < 26, v ≥ 21 (pues δ ≥ 4 → v ≥ 21)
      have hv25 : v ≤ 25 := by omega
      by_cases hv25_eq : v = 25
      · subst hv25_eq; omega
      · have hv24 : v ≤ 24 := by omega
        rcases mem_admissible_le24 (by omega) hv24 hall_v with rfl | rfl | rfl <;> omega
  have hv25 : 25 ≤ v := by
    by_contra hlt
    have hv24 : v ≤ 24 := by omega
    rcases mem_admissible_le24 (by omega) hv24 hall_v with h5 | h13 | h17 <;> omega
  have hD425 : 425 ≤ D := by rw [hD]; exact Nat.mul_le_mul hu17 hv25
  have hH457 : 457 ≤ H := by
    have hδ4_sq : 16 ≤ δ ^ 2 := by have := Nat.pow_le_pow_left hδ4 2; norm_num at this; exact this
    omega
  exact ⟨hu17, hv25, hδ4, hD425, hH457⟩

/-- **Teorema 3 (Sección 8.165 — #1570) — Salto `y ≥ 13 ∧ H ≥ 2197` para `d = 13` bajo `3 ∣ δ` en
    `u < v < 2 u`, y filtro explícito mod 104 para todo primo `q ∣ D` (`q ≠ 13`, `q ≡ 1 mod 4`) bajo `d = 13`:** -/
theorem salto_y13_para_d13_y_obstruccion_mod13_hipotenusa_no_cuadrada_c2_8_165 :
    -- (1) Para d = 13 bajo 3 | δ en u < v < 2 u: cierra y = 1 y y = 5, forzando y ≥ 13 y H ≥ 2197
    (∀ (u v δ H y : ℕ), 0 < u → 0 < δ → u % 2 = 1 → 2 ∣ δ → 3 ∣ δ →
      v = u + 2 * δ → v < 2 * u → H = (u + δ) ^ 2 + δ ^ 2 → H = 13 * y ^ 2 →
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ y → ℓ % 4 = 1) →
      13 ≤ y ∧ 2197 ≤ H) ∧
    -- (2) Filtro explícito mod 104 para todo primo q ≡ 1 (mod 4), q ≠ 13 con Legendre(26 / q) = 1
    (∀ (q : ℕ) [Fact q.Prime], q % 4 = 1 → q ≠ 13 → legendreSym q 26 = 1 →
      (q % 8 = 1 → q % 13 = 1 ∨ q % 13 = 3 ∨ q % 13 = 4 ∨ q % 13 = 9 ∨ q % 13 = 10 ∨ q % 13 = 12) ∧
      (q % 8 = 5 → q % 13 = 2 ∨ q % 13 = 5 ∨ q % 13 = 6 ∨ q % 13 = 7 ∨ q % 13 = 8 ∨ q % 13 = 11)) := by
  constructor
  · intro u v δ H y hu hδ hu_odd h2δ h3δ hv hv2u hH hH13 hall_y
    have hu_ge : 2 * δ + 1 ≤ u := by omega
    have hud_ge : 3 * δ + 1 ≤ u + δ := by omega
    have hsq_ge : (3 * δ + 1) ^ 2 ≤ (u + δ) ^ 2 := Nat.pow_le_pow_left hud_ge 2
    have hH_lb : 10 * δ ^ 2 + 6 * δ + 1 ≤ H := by
      have hexp : (3 * δ + 1) ^ 2 + δ ^ 2 = 10 * δ ^ 2 + 6 * δ + 1 := by ring
      omega
    have hδ6 : 6 ≤ δ := by rcases h2δ with ⟨a, ha⟩; rcases h3δ with ⟨b, hb⟩; omega
    have hH397 : 397 ≤ H := by
      have h36 : 36 ≤ δ ^ 2 := by have := Nat.pow_le_pow_left hδ6 2; norm_num at this; exact this
      omega
    have hy13 : 13 ≤ y := by
      by_contra hlt
      have hy0 : y ≠ 0 := by intro h0; subst h0; simp at hH13; omega
      have hy1 : y ≠ 1 := by intro h1; subst h1; simp at hH13; omega
      have hy16 : y ≤ 16 := by omega
      rcases mem_admissible_le16 (by omega) hy16 hall_y with h5 | h13
      · subst h5; norm_num at hH13; omega
      · omega
    have hH2197 : 2197 ≤ H := by
      have hy2 : 169 ≤ y ^ 2 := by have := Nat.pow_le_pow_left hy13 2; norm_num at this; exact this
      omega
    exact ⟨hy13, hH2197⟩
  · intro q hq hq4 hq13 hleg26
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    have hq_ne2 : q ≠ 2 := by omega
    have h13_ne2 : (13 : ℕ) ≠ 2 := by decide
    have hleg2_13 : legendreSym q 2 * legendreSym q 13 = 1 := by
      rw [← legendreSym.mul]; simpa using hleg26
    have hrec : legendreSym q 13 = legendreSym 13 (q : ℤ) := by
      have hqr := legendreSym.quadratic_reciprocity hq_ne2 h13_ne2 hq13
      have hprod_even : Even ((q / 2) * (13 / 2)) :=
        (by decide : Even (13 / 2)).mul_left (q / 2)
      rw [hprod_even.neg_one_pow] at hqr
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hqr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1]; exact by simpa using h2
      · rw [h1]; exact by simpa using h2
    have h2sq : legendreSym q 2 * legendreSym q 2 = 1 := by
      rw [← legendreSym.mul]
      have h2ne0 : ((2 : ℤ) : ZMod q) ≠ 0 := by
        intro h20
        have h0 : legendreSym q 2 = 0 := (legendreSym.eq_zero_iff q 2).mpr h20
        rw [h0, zero_mul] at hleg2_13; norm_num at hleg2_13
      have h4ne0 : ((2 * 2 : ℤ) : ZMod q) ≠ 0 := by
        rw [Int.cast_mul]; exact mul_ne_zero h2ne0 h2ne0
      rw [legendreSym.eq_one_iff q h4ne0]
      exact ⟨2, by rw [Int.cast_mul]; norm_num⟩
    have h13_eq : legendreSym 13 (q : ℤ) = legendreSym q 2 := by
      rw [← hrec]
      have h1 : legendreSym q 2 * (legendreSym q 2 * legendreSym q 13) = legendreSym q 2 * 1 := by
        rw [hleg2_13]
      rw [← mul_assoc, h2sq, one_mul, mul_one] at h1
      exact h1
    have hmod13_eq : legendreSym 13 (q : ℤ) = legendreSym 13 ((q % 13 : ℕ) : ℤ) := by
      have hcast : ((q : ℤ) : ZMod 13) = (((q % 13 : ℕ) : ℤ) : ZMod 13) := by
        have hq_div : q = 13 * (q / 13) + q % 13 := (Nat.div_add_mod q 13).symm
        conv_lhs => rw [hq_div]
        push_cast
        have h13z : (13 : ZMod 13) = 0 := by simpa using (ZMod.natCast_self 13)
        rw [h13z, zero_mul, zero_add]
      simp only [legendreSym, hcast]
    have hqr_eval : ∀ r : ℕ, r < 13 →
        (legendreSym 13 (r : ℤ) = 1 → r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 9 ∨ r = 10 ∨ r = 12) ∧
        (legendreSym 13 (r : ℤ) = -1 → r = 2 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 11) := by
      intro r hr
      have hsq_pos : ∀ a : ℤ, ((a : ZMod 13) ≠ 0) → IsSquare (a : ZMod 13) → legendreSym 13 a = 1 :=
        fun a ha hsq => (legendreSym.eq_one_iff 13 ha).mpr hsq
      have hsq_neg : ∀ a : ℤ, ¬ IsSquare (a : ZMod 13) → legendreSym 13 a = -1 :=
        fun a hnsq => (legendreSym.eq_neg_one_iff 13).mpr hnsq
      have h0 : legendreSym 13 (0 : ℤ) = 0 := (legendreSym.eq_zero_iff 13 0).mpr (by simp)
      have h1 : legendreSym 13 (1 : ℤ) = 1 := hsq_pos 1 zmod13_ne0_1 zmod13_sq_1
      have h2 : legendreSym 13 (2 : ℤ) = -1 := hsq_neg 2 zmod13_not_isSquare_2
      have h3 : legendreSym 13 (3 : ℤ) = 1 := hsq_pos 3 zmod13_ne0_3 zmod13_sq_3
      have h4 : legendreSym 13 (4 : ℤ) = 1 := hsq_pos 4 zmod13_ne0_4 zmod13_sq_4
      have h5 : legendreSym 13 (5 : ℤ) = -1 := hsq_neg 5 zmod13_not_isSquare_5
      have h6 : legendreSym 13 (6 : ℤ) = -1 := hsq_neg 6 zmod13_not_isSquare_6
      have h7 : legendreSym 13 (7 : ℤ) = -1 := hsq_neg 7 zmod13_not_isSquare_7
      have h8 : legendreSym 13 (8 : ℤ) = -1 := hsq_neg 8 zmod13_not_isSquare_8
      have h9 : legendreSym 13 (9 : ℤ) = 1 := hsq_pos 9 zmod13_ne0_9 zmod13_sq_9
      have h10 : legendreSym 13 (10 : ℤ) = 1 := hsq_pos 10 zmod13_ne0_10 zmod13_sq_10
      have h11 : legendreSym 13 (11 : ℤ) = -1 := hsq_neg 11 zmod13_not_isSquare_11
      have h12 : legendreSym 13 (12 : ℤ) = 1 := hsq_pos 12 zmod13_ne0_12 zmod13_sq_12
      have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨
          r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 := by omega
      rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun h => by norm_num [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] at h; try omega,
               fun h => by norm_num [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] at h; try omega⟩
    constructor
    · intro hq1
      have hval : legendreSym 13 ((q % 13 : ℕ) : ℤ) = 1 := by
        rw [← hmod13_eq, h13_eq, legendreSym.at_two hq_ne2, ZMod.χ₈_nat_mod_eight, hq1]; rfl
      exact (hqr_eval (q % 13) (Nat.mod_lt q (by decide))).1 hval
    · intro hq5
      have hval : legendreSym 13 ((q % 13 : ℕ) : ℤ) = -1 := by
        rw [← hmod13_eq, h13_eq, legendreSym.at_two hq_ne2, ZMod.χ₈_nat_mod_eight, hq5]; rfl
      exact (hqr_eval (q % 13) (Nat.mod_lt q (by decide))).2 hval

end CuadradosMagicos3x3.Nivel3.Seccion8_165

#print axioms CuadradosMagicos3x3.Nivel3.Seccion8_165.salto_y13_para_d13_y_obstruccion_mod13_hipotenusa_no_cuadrada_c2_8_165
