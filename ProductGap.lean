import ProductGap.Compression
import ProductGap.Rational

namespace ProductGap

def firstFactor (power : Nat) : Nat := 2 ^ power + 1

def secondFactor (power : Nat) : Nat := 2 ^ power * (2 ^ power - 1) + 1

theorem factorization (power : Nat) :
    firstFactor power * secondFactor power = 2 ^ (power * 3) + 1 := by
  unfold firstFactor secondFactor
  rw [Nat.pow_mul]
  have pos := Nat.two_pow_pos power
  generalize 2 ^ power = base at *
  cases base with
  | zero => omega
  | succ base =>
    rw [Nat.succ_sub_one]
    grind

theorem second_near (power : Nat) : 2 ^ (power * 2) ≤ 2 * secondFactor power := by
  unfold secondFactor
  rw [Nat.pow_mul]
  have pos := Nat.two_pow_pos power
  generalize 2 ^ power = base at *
  cases base with
  | zero => omega
  | succ base =>
    rw [Nat.succ_sub_one]
    simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul,
      Nat.one_mul, Nat.mul_one]
    omega

theorem ratio_aux {first second : Nat} (positive : 0 < first) (lt : first < second) :
    ((first + 1) * first + 1) * (second + 1) ^ 2 <
      ((second + 1) * second + 1) * (first + 1) ^ 2 := by
  obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have gain : 1 < first * (first + gap) :=
    Nat.lt_of_lt_of_le (show 1 < first + gap by omega) (Nat.le_mul_of_pos_left _ positive)
  have strict := Nat.mul_lt_mul_of_pos_left gain (show 0 < gap by omega)
  have identity : ((first + 1) * first + 1) * (first + gap + 1) ^ 2 +
      gap * (first * (first + gap)) =
      ((first + gap + 1) * (first + gap) + 1) * (first + 1) ^ 2 + gap := by grind
  rw [Nat.mul_one] at strict
  omega

theorem second_rising (left right : Nat) (lt : left < right) :
    secondFactor (left + 1) * 2 ^ ((right + 1) * 2) <
      secondFactor (right + 1) * 2 ^ ((left + 1) * 2) := by
  have lower : 1 < 2 ^ (left + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show 0 < left + 1 by omega)
  have higher : 2 ^ (left + 1) < 2 ^ (right + 1) :=
    Nat.pow_lt_pow_right (by decide) (Nat.succ_lt_succ lt)
  unfold secondFactor
  rw [Nat.pow_mul, Nat.pow_mul]
  have cmp := ratio_aux (first := 2 ^ (left + 1) - 1) (second := 2 ^ (right + 1) - 1)
    (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ (left + 1)),
    Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ (right + 1))] at cmp
  exact cmp

theorem second_excess_diverges (budget : Nat) :
    ∃ cutoff : Nat, ∀ power, cutoff ≤ power →
      power * 2 + budget < minLength (secondFactor power) := by
  obtain ⟨cutoff, expensive⟩ := rising_cost (fun index => secondFactor (index + 1))
    (fun index => (index + 1) * 2) (fun _ => Nat.succ_pos _)
    (fun index => second_near (index + 1)) second_rising budget
  refine ⟨cutoff + 1, fun power ge => ?_⟩
  cases power with
  | zero => omega
  | succ power => exact expensive power (by omega)

theorem savings_diverges (budget : Nat) :
    ∃ cutoff : Nat, ∀ power, cutoff ≤ power →
      minLength (firstFactor power * secondFactor power) + budget <
        minLength (firstFactor power) + minLength (secondFactor power) := by
  obtain ⟨cutoff, expensive⟩ := second_excess_diverges budget
  refine ⟨cutoff, fun power ge => ?_⟩
  rw [factorization, firstFactor, minLength_pow_add_one, minLength_pow_add_one]
  have lower := expensive power ge
  omega

theorem unbounded_savings (bound : Nat) :
    ∃ left right : Nat, 2 ≤ left ∧ 2 ≤ right ∧
      minLength (left * right) + bound < minLength left + minLength right := by
  obtain ⟨cutoff, large⟩ := savings_diverges bound
  refine ⟨firstFactor (cutoff + 1), secondFactor (cutoff + 1), ?_, ?_,
    large (cutoff + 1) (by omega)⟩
  · exact Nat.succ_le_succ (Nat.two_pow_pos _)
  · have lower : 1 < 2 ^ (cutoff + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show 0 < cutoff + 1 by omega)
    exact Nat.succ_le_succ (Nat.mul_pos (Nat.two_pow_pos _) (by omega))

theorem unbounded_savings_rat (bound : Nat) :
    ∃ left right : Nat, 2 ≤ left ∧ 2 ≤ right ∧
      ∃ together : List PositiveNat, fractionProduct together = (↑(left * right) : Rat) ∧
        ∀ separateLeft separateRight : List PositiveNat,
          fractionProduct separateLeft = (left : Rat) → fractionProduct separateRight = (right : Rat) →
          together.length + bound < separateLeft.length + separateRight.length := by
  obtain ⟨left, right, geLeft, geRight, gap⟩ := unbounded_savings bound
  have posLeft : 0 < left := by omega
  have posRight : 0 < right := by omega
  obtain ⟨together, valid, size⟩ := (minLength_spec (Nat.mul_pos posLeft posRight)).1
  refine ⟨left, right, geLeft, geRight, together, valid, ?_⟩
  intro separateLeft separateRight repLeft repRight
  rw [size]
  exact Nat.lt_of_lt_of_le gap (Nat.add_le_add ((minLength_spec posLeft).2 _ repLeft)
    ((minLength_spec posRight).2 _ repRight))

end ProductGap
