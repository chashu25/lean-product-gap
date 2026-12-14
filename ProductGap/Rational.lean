import ProductGap.Factors

namespace ProductGap

abbrev PositiveNat := {value : Nat // 0 < value}

def fractionProduct : List PositiveNat → Rat
  | [] => 1
  | divisor :: rest =>
    ((↑(divisor.val + 1) : Rat) / ↑divisor.val) * fractionProduct rest

def offsets (divisors : List PositiveNat) : List Nat :=
  divisors.map fun divisor => divisor.val - 1

def asDivisors (word : List Nat) : List PositiveNat :=
  word.map fun offset => ⟨offset + 1, Nat.succ_pos _⟩

theorem offsets_asDivisors (word : List Nat) : offsets (asDivisors word) = word := by
  simp [asDivisors, offsets, Function.comp_def]

private theorem regroup (first second third fourth : Rat) :
    first * second * (third * fourth) = first * third * (second * fourth) := by
  rw [Rat.mul_assoc, ← Rat.mul_assoc second, Rat.mul_comm second third,
    Rat.mul_assoc third, Rat.mul_assoc]

theorem clear_denominators (divisors : List PositiveNat) :
    fractionProduct divisors * (denominator (offsets divisors) : Rat) =
      (numerator (offsets divisors) : Rat) := by
  induction divisors with
  | nil => simp [fractionProduct, offsets, denominator, numerator]
  | cons divisor rest prior =>
    obtain ⟨value, pos⟩ := divisor
    cases value with
    | zero => omega
    | succ offset =>
      change ((↑(offset + 2) : Rat) / ↑(offset + 1) * fractionProduct rest) *
          ↑((offset + 1) * denominator (offsets rest)) = ↑((offset + 2) * numerator (offsets rest))
      have nonzero : (↑(offset + 1) : Rat) ≠ 0 := by
        rw [Ne, Rat.natCast_eq_zero_iff]; omega
      rw [Rat.natCast_mul, Rat.natCast_mul, regroup, Rat.div_mul_cancel nonzero, prior]

theorem represents_iff (value : Nat) (divisors : List PositiveNat) :
    Represents value (offsets divisors) ↔ fractionProduct divisors = (value : Rat) := by
  have nonzero : (denominator (offsets divisors) : Rat) ≠ 0 := by
    rw [Ne, Rat.natCast_eq_zero_iff]
    exact Nat.ne_of_gt (denominator_pos _)
  unfold Represents
  rw [← Rat.natCast_inj, Rat.natCast_mul, ← clear_denominators]
  constructor
  · intro eq
    rw [← Rat.mul_div_cancel (a := fractionProduct divisors) nonzero, eq,
      Rat.mul_div_cancel nonzero]
  · intro eq
    rw [eq]

theorem minLength_spec {value : Nat} (positive : 0 < value) :
    (∃ divisors, fractionProduct divisors = (value : Rat) ∧ divisors.length = minLength value) ∧
      ∀ divisors, fractionProduct divisors = (value : Rat) → minLength value ≤ divisors.length := by
  obtain ⟨valid, minimal⟩ := shortest_spec positive
  constructor
  · refine ⟨asDivisors (shortest value), ?_, by simp [asDivisors, minLength]⟩
    rw [← represents_iff, offsets_asDivisors]
    exact valid
  · intro divisors eq
    have bound := minimal _ ((represents_iff value divisors).mpr eq)
    simpa only [offsets, List.length_map] using bound

end ProductGap
