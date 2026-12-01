import OMAStatements.S_oeis_a181123
import Mathlib

namespace OMA.A181123Proof

open OMA.S_oeis_a181123

theorem main_proof :
    (∃ s : ℕ, 0 < s ∧ contains (s ^ 2)) ∧
    (∀ z : ℕ, 0 < z → ¬ contains (z ^ 3)) := by
  constructor
  · exact ⟨13, by norm_num, ⟨8, 7, by norm_num, by norm_num, by norm_num⟩⟩
  · intro z hz ⟨x, y, hy, hyx, heq⟩
    have hsum : y ^ 3 + z ^ 3 = x ^ 3 := by
      have hle : y ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hyx 3
      omega
    exact fermatLastTheoremThree y z x (by omega) (by omega) (by omega) hsum

end OMA.A181123Proof

open OMA.A181123Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a181123.main :=
  main_proof
