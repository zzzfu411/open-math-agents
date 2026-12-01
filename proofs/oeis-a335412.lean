import OMAStatements.S_oeis_a335412
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a335412.main := by
  open PowerSeries in
  have hden :
      ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) *
        (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : PowerSeries ℤ) =
      1 - X ^ 1 - X ^ 2 + X ^ 3 - X ^ 10 + X ^ 11 + X ^ 12 - X ^ 13 := by
    ring
  have hnum :
      (3 * X * (1 + 3 * X + 8 * X ^ 2 + 2 * X ^ 3 + 14 * X ^ 4 + 2 * X ^ 5 + 14 * X ^ 6 +
        2 * X ^ 7 + 14 * X ^ 8 - 10 * X ^ 9 + 25 * X ^ 10 + 11 * X ^ 11 - 6 * X ^ 12) :
        PowerSeries ℤ) =
      PowerSeries.C 3 * X ^ 1 + PowerSeries.C 9 * X ^ 2 + PowerSeries.C 24 * X ^ 3 +
      PowerSeries.C 6 * X ^ 4 + PowerSeries.C 42 * X ^ 5 + PowerSeries.C 6 * X ^ 6 +
      PowerSeries.C 42 * X ^ 7 + PowerSeries.C 6 * X ^ 8 + PowerSeries.C 42 * X ^ 9 +
      PowerSeries.C (-30) * X ^ 10 + PowerSeries.C 75 * X ^ 11 + PowerSeries.C 33 * X ^ 12 +
      PowerSeries.C (-18) * X ^ 13 := by
    simp only [map_neg, map_ofNat]
    ring
  rw [hden, hnum]
  ext n
  have hmul :
      PowerSeries.mk OMA.S_oeis_a335412.a *
        (1 - X ^ 1 - X ^ 2 + X ^ 3 - X ^ 10 + X ^ 11 + X ^ 12 - X ^ 13) =
      PowerSeries.mk OMA.S_oeis_a335412.a -
      PowerSeries.mk OMA.S_oeis_a335412.a * X ^ 1 -
      PowerSeries.mk OMA.S_oeis_a335412.a * X ^ 2 +
      PowerSeries.mk OMA.S_oeis_a335412.a * X ^ 3 -
      PowerSeries.mk OMA.S_oeis_a335412.a * X ^ 10 +
      PowerSeries.mk OMA.S_oeis_a335412.a * X ^ 11 +
      PowerSeries.mk OMA.S_oeis_a335412.a * X ^ 12 -
      PowerSeries.mk OMA.S_oeis_a335412.a * X ^ 13 := by
    ring
  rw [hmul]
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul_X_pow]
  simp only [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  match n with
  | 0 => simp [OMA.S_oeis_a335412.a]
  | 1 => simp [OMA.S_oeis_a335412.a]
  | 2 => simp [OMA.S_oeis_a335412.a]
  | 3 => simp [OMA.S_oeis_a335412.a]
  | 4 => simp [OMA.S_oeis_a335412.a]
  | 5 => simp [OMA.S_oeis_a335412.a]
  | 6 => simp [OMA.S_oeis_a335412.a]
  | 7 => simp [OMA.S_oeis_a335412.a]
  | 8 => simp [OMA.S_oeis_a335412.a]
  | 9 => simp [OMA.S_oeis_a335412.a]
  | 10 => simp [OMA.S_oeis_a335412.a]
  | 11 => simp [OMA.S_oeis_a335412.a]
  | 12 => simp [OMA.S_oeis_a335412.a]
  | 13 => simp [OMA.S_oeis_a335412.a]
  | m + 14 =>
    repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    simp only [Nat.add_sub_cancel_right, show m + 14 - 1 = m + 13 by omega,
      show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega,
      show m + 14 - 10 = m + 4 by omega, show m + 14 - 11 = m + 3 by omega,
      show m + 14 - 12 = m + 2 by omega, show m + 14 - 13 = m + 1 by omega]
    rw [OMA.S_oeis_a335412.a]
    ring
