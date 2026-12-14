import ProductGap.Factors

namespace ProductGap

def residual : List Nat → List Nat
  | [] => []
  | 0 :: rest => residual rest
  | (offset + 1) :: rest => (offset + 1) :: residual rest

def twos : List Nat → Nat
  | [] => 0
  | 0 :: rest => twos rest + 1
  | (_ + 1) :: rest => twos rest

theorem twos_le (word : List Nat) : twos word ≤ word.length := by
  induction word with
  | nil => exact Nat.le_refl 0
  | cons offset rest prior =>
    cases offset <;> simp only [twos, List.length_cons] <;> omega

theorem split_numerator (word : List Nat) :
    numerator word = 2 ^ twos word * numerator (residual word) := by
  induction word with
  | nil => rfl
  | cons offset rest prior =>
    cases offset <;> simp only [twos, residual, numerator, prior, Nat.pow_succ] <;> ac_rfl

theorem residual_denominator (word : List Nat) :
    denominator (residual word) = denominator word := by
  induction word with
  | nil => rfl
  | cons offset rest prior => cases offset <;> simp [residual, denominator, prior]

theorem cube_discount (offset : Nat) :
    (offset + 3) ^ 3 * 2 ≤ (2 * (offset + 2)) ^ 3 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2 ^ 3)
  calc
    _ = (2 * (offset + 3)) ^ 3 * 2 := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ (3 * (offset + 2)) ^ 3 * 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ _ := by rw [Nat.mul_pow, Nat.mul_pow]; omega

theorem cubic_budget (word : List Nat) :
    numerator word ^ 3 * 2 ^ (residual word).length ≤
      (2 ^ word.length * denominator word) ^ 3 := by
  induction word with
  | nil => decide
  | cons offset rest prior =>
    cases offset with
    | zero =>
      change (2 * numerator rest) ^ 3 * 2 ^ (residual rest).length ≤
        (2 ^ (rest.length + 1) * (1 * denominator rest)) ^ 3
      rw [Nat.pow_succ 2 rest.length, Nat.one_mul]
      calc
        _ = 2 ^ 3 * (numerator rest ^ 3 * 2 ^ (residual rest).length) := by
          rw [Nat.mul_pow]; ac_rfl
        _ ≤ 2 ^ 3 * (2 ^ rest.length * denominator rest) ^ 3 := Nat.mul_le_mul_left _ prior
        _ = _ := by rw [← Nat.mul_pow]; congr 1; ac_rfl
    | succ offset =>
      change ((offset + 3) * numerator rest) ^ 3 * 2 ^ ((residual rest).length + 1) ≤
        (2 ^ (rest.length + 1) * ((offset + 2) * denominator rest)) ^ 3
      rw [Nat.pow_succ 2 rest.length, Nat.pow_succ 2 (residual rest).length]
      calc
        _ = ((offset + 3) ^ 3 * 2) *
            (numerator rest ^ 3 * 2 ^ (residual rest).length) := by
          rw [Nat.mul_pow]; ac_rfl
        _ ≤ (2 * (offset + 2)) ^ 3 * (2 ^ rest.length * denominator rest) ^ 3 :=
          Nat.mul_le_mul (cube_discount offset) prior
        _ = _ := by rw [← Nat.mul_pow]; congr 1; ac_rfl

theorem residual_bound {value exponent budget : Nat} {word : List Nat}
    (rep : Represents value word) (positive : 0 < value)
    (near : 2 ^ exponent ≤ 2 * value) (short : word.length ≤ exponent + budget) :
    (residual word).length ≤ (budget + 1) * 3 := by
  have discounted : value ^ 3 * 2 ^ (residual word).length ≤ (2 ^ word.length) ^ 3 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (denominator_pos word) (n := 3))
    calc
      _ = (value * denominator word) ^ 3 * 2 ^ (residual word).length := by
        rw [Nat.mul_pow]; ac_rfl
      _ = numerator word ^ 3 * 2 ^ (residual word).length := by rw [rep]
      _ ≤ (2 ^ word.length * denominator word) ^ 3 := cubic_budget word
      _ = _ := Nat.mul_pow _ _ _
  have upper : (2 ^ word.length) ^ 3 ≤ value ^ 3 * 2 ^ ((budget + 1) * 3) := by
    rw [Nat.pow_mul, ← Nat.mul_pow]
    apply Nat.pow_le_pow_left
    calc
      _ ≤ 2 ^ (exponent + budget) := Nat.pow_le_pow_right (by decide) short
      _ = 2 ^ exponent * 2 ^ budget := Nat.pow_add _ _ _
      _ ≤ (2 * value) * 2 ^ budget := Nat.mul_le_mul_right _ near
      _ = value * 2 ^ (budget + 1) := by rw [Nat.pow_succ]; ac_rfl
  have powers := Nat.le_of_mul_le_mul_left (Nat.le_trans discounted upper) (Nat.pow_pos positive)
  exact Nat.le_of_not_lt fun lt => Nat.not_lt_of_ge powers (Nat.pow_lt_pow_right (by decide) lt)

theorem scaled_identity {value exponent budget : Nat} {word : List Nat}
    (rep : Represents value word) (short : word.length ≤ exponent + budget) :
    value * denominator (residual word) * 2 ^ (exponent + budget - twos word) =
      2 ^ exponent * 2 ^ budget * numerator (residual word) := by
  rw [residual_denominator, ← rep, split_numerator]
  calc
    _ = (2 ^ twos word * 2 ^ (exponent + budget - twos word)) * numerator (residual word) :=
      by ac_rfl
    _ = _ := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_trans (twos_le word) short), Nat.pow_add]

theorem scaled_comparison {early late earlyExp lateExp earlyShift lateShift budget : Nat}
    {first second : List Nat}
    (early_eq : early * denominator first * 2 ^ earlyShift =
      2 ^ earlyExp * 2 ^ budget * numerator first)
    (late_eq : late * denominator second * 2 ^ lateShift =
      2 ^ lateExp * 2 ^ budget * numerator second)
    (shifts : earlyShift ≤ lateShift)
    (products : numerator second * denominator first ≤ numerator first * denominator second) :
    late * 2 ^ earlyExp ≤ early * 2 ^ lateExp := by
  apply Nat.le_of_mul_le_mul_right _
    (Nat.mul_pos (Nat.mul_pos (denominator_pos first) (denominator_pos second))
      (Nat.two_pow_pos earlyShift))
  calc
    _ = (late * denominator second * 2 ^ earlyShift) * (2 ^ earlyExp * denominator first) :=
      by ac_rfl
    _ ≤ (late * denominator second * 2 ^ lateShift) * (2 ^ earlyExp * denominator first) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) shifts))
    _ = (numerator second * denominator first) * (2 ^ earlyExp * 2 ^ lateExp * 2 ^ budget) :=
      by rw [late_eq]; ac_rfl
    _ ≤ (numerator first * denominator second) * (2 ^ earlyExp * 2 ^ lateExp * 2 ^ budget) :=
      Nat.mul_le_mul_right _ products
    _ = (early * denominator first * 2 ^ earlyShift) * (2 ^ lateExp * denominator second) :=
      by rw [early_eq]; ac_rfl
    _ = _ := by ac_rfl

theorem no_cheap_increase (values exponents : Nat → Nat) (budget : Nat)
    (positive : ∀ index, 0 < values index)
    (near : ∀ index, 2 ^ exponents index ≤ 2 * values index)
    (short : ∀ index, minLength (values index) ≤ exponents index + budget) :
    ∃ left right, left < right ∧ values right * 2 ^ exponents left ≤
      values left * 2 ^ exponents right := by
  let word := fun index => shortest (values index)
  let shift := fun index => exponents index + budget - twos (word index)
  have rep : ∀ index, Represents (values index) (word index) :=
    fun index => (shortest_spec (positive index)).1
  obtain ⟨select, monotone⟩ := monotone_subsequence shift
  have bound : ∀ index, (residual (word (select index))).length ≤ (budget + 1) * 3 :=
    fun index => residual_bound (rep _) (positive _) (near _) (short _)
  obtain ⟨left, right, lt, products⟩ := descending_pair _ _ bound
  obtain ⟨strict, shifts⟩ := monotone left right lt
  exact ⟨select left, select right, strict,
    scaled_comparison (scaled_identity (rep (select left)) (short _))
      (scaled_identity (rep (select right)) (short _)) shifts products⟩

theorem rising_cost (values exponents : Nat → Nat)
    (positive : ∀ index, 0 < values index)
    (near : ∀ index, 2 ^ exponents index ≤ 2 * values index)
    (rising : ∀ left right, left < right → values left * 2 ^ exponents right <
      values right * 2 ^ exponents left) (budget : Nat) :
    ∃ cutoff, ∀ index, cutoff ≤ index → exponents index + budget < minLength (values index) := by
  apply Classical.byContradiction
  intro failure
  have often : ∀ start, ∃ index, start ≤ index ∧
      minLength (values index) ≤ exponents index + budget := by
    intro start
    apply Classical.byContradiction
    intro absent
    exact failure ⟨start, fun index ge => Nat.lt_of_not_ge fun le => absent ⟨index, ge, le⟩⟩
  obtain ⟨select, cheap, strict⟩ := select_increasing often
  obtain ⟨left, right, lt, cmp⟩ := no_cheap_increase (fun index => values (select index))
    (fun index => exponents (select index)) budget (fun _ => positive _) (fun _ => near _) cheap
  exact Nat.not_lt_of_ge cmp (rising _ _ (strict left right lt))

end ProductGap
