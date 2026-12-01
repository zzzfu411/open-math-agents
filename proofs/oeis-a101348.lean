import OMAStatements.S_oeis_a101348
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a101348.main := by
  open PowerSeries in
  have hden :
      ((1 - X) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) * (1 - X ^ 2 + X ^ 4) ^ 2 :
        PowerSeries ℤ) =
      1 - X ^ 1 - X ^ 3 + X ^ 4 + 2 * X ^ 6 - 2 * X ^ 7 - 2 * X ^ 9 + 2 * X ^ 10 +
      X ^ 12 - X ^ 13 - X ^ 15 + X ^ 16 := by
    ring
  have hnum :
      (X * (1 + X ^ 2 - X ^ 3 - 2 * X ^ 4 + 2 * X ^ 5 - X ^ 6 + 2 * X ^ 7 - X ^ 8 + X ^ 9) :
        PowerSeries ℤ) =
      PowerSeries.C 1 * X ^ 1 + PowerSeries.C 1 * X ^ 3 + PowerSeries.C (-1) * X ^ 4 +
      PowerSeries.C (-2) * X ^ 5 + PowerSeries.C 2 * X ^ 6 + PowerSeries.C (-1) * X ^ 7 +
      PowerSeries.C 2 * X ^ 8 + PowerSeries.C (-1) * X ^ 9 + PowerSeries.C 1 * X ^ 10 := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [hden, hnum]
  set G : PowerSeries ℤ := PowerSeries.mk OMA.S_oeis_a101348.a
  have hmul :
      G * (1 - X ^ 1 - X ^ 3 + X ^ 4 + 2 * X ^ 6 - 2 * X ^ 7 - 2 * X ^ 9 + 2 * X ^ 10 +
        X ^ 12 - X ^ 13 - X ^ 15 + X ^ 16) =
      G - G * X ^ 1 - G * X ^ 3 + G * X ^ 4 +
      PowerSeries.C 2 * (G * X ^ 6) - PowerSeries.C 2 * (G * X ^ 7) -
      PowerSeries.C 2 * (G * X ^ 9) + PowerSeries.C 2 * (G * X ^ 10) +
      G * X ^ 12 - G * X ^ 13 - G * X ^ 15 + G * X ^ 16 := by
    simp only [map_ofNat]
    ring
  rw [hmul]
  ext n
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  simp only [PowerSeries.coeff_mul_X_pow', G, PowerSeries.coeff_mk]
  match n with
  | 0 => simp [OMA.S_oeis_a101348.a]
  | 1 => simp [OMA.S_oeis_a101348.a]
  | 2 => simp [OMA.S_oeis_a101348.a]
  | 3 => simp [OMA.S_oeis_a101348.a]
  | 4 => simp [OMA.S_oeis_a101348.a]
  | 5 => simp [OMA.S_oeis_a101348.a]
  | 6 => simp [OMA.S_oeis_a101348.a]
  | 7 => simp [OMA.S_oeis_a101348.a]
  | 8 => simp [OMA.S_oeis_a101348.a]
  | 9 => simp [OMA.S_oeis_a101348.a]
  | 10 => simp [OMA.S_oeis_a101348.a]
  | 11 => simp [OMA.S_oeis_a101348.a]
  | 12 => simp [OMA.S_oeis_a101348.a]
  | 13 => simp [OMA.S_oeis_a101348.a]
  | 14 => simp [OMA.S_oeis_a101348.a]
  | 15 => simp [OMA.S_oeis_a101348.a]
  | m + 16 =>
    repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [Nat.add_sub_cancel_right,
      show m + 16 - 1 = m + 15 by omega,
      show m + 16 - 3 = m + 13 by omega,
      show m + 16 - 4 = m + 12 by omega,
      show m + 16 - 6 = m + 10 by omega,
      show m + 16 - 7 = m + 9 by omega,
      show m + 16 - 9 = m + 7 by omega,
      show m + 16 - 10 = m + 6 by omega,
      show m + 16 - 12 = m + 4 by omega,
      show m + 16 - 13 = m + 3 by omega,
      show m + 16 - 15 = m + 1 by omega]
    rw [OMA.S_oeis_a101348.a]
    ring
