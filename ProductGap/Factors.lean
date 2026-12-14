import ProductGap.Order

namespace ProductGap

def numerator : List Nat → Nat
  | [] => 1
  | offset :: rest => (offset + 2) * numerator rest

def denominator : List Nat → Nat
  | [] => 1
  | offset :: rest => (offset + 1) * denominator rest

def Represents (value : Nat) (word : List Nat) : Prop :=
  numerator word = value * denominator word

theorem denominator_pos (word : List Nat) : 0 < denominator word := by
  induction word with
  | nil => exact Nat.zero_lt_one
  | cons offset rest prior => exact Nat.mul_pos (Nat.succ_pos _) prior

theorem denominator_le_numerator (word : List Nat) : denominator word ≤ numerator word := by
  induction word with
  | nil => exact Nat.le_refl 1
  | cons offset rest prior => exact Nat.mul_le_mul (Nat.le_succ _) prior

theorem numerator_bound (word : List Nat) :
    numerator word ≤ 2 ^ word.length * denominator word := by
  induction word with
  | nil => decide
  | cons offset rest prior =>
    simp only [numerator, denominator, List.length_cons, Nat.pow_succ]
    calc
      _ ≤ (2 * (offset + 1)) * (2 ^ rest.length * denominator rest) :=
        Nat.mul_le_mul (by omega) prior
      _ = _ := by ac_rfl

theorem Represents.increment {value : Nat} {word : List Nat}
    (rep : Represents (value + 1) word) : Represents (value + 2) (value :: word) := by
  unfold Represents at *
  rw [numerator, denominator, rep]

theorem representable (value : Nat) : ∃ word, Represents (value + 1) word := by
  induction value with
  | zero => exact ⟨[], rfl⟩
  | succ value prior =>
    obtain ⟨word, rep⟩ := prior
    exact ⟨value :: word, rep.increment⟩

theorem optimal_exists (value : Nat) :
    ∃ word, Represents (value + 1) word ∧
      ∀ other, Represents (value + 1) other → word.length ≤ other.length := by
  obtain ⟨word, rep⟩ := representable value
  obtain ⟨size, ⟨best, valid, eq⟩, minimal⟩ := least_nat
    (property := fun size => ∃ word, Represents (value + 1) word ∧ word.length = size)
    ⟨word.length, word, rep, rfl⟩
  exact ⟨best, valid, fun other valid' => eq ▸ minimal other.length ⟨other, valid', rfl⟩⟩

noncomputable def shortest : Nat → List Nat
  | 0 => []
  | value + 1 => (optimal_exists value).choose

noncomputable def minLength (value : Nat) : Nat := (shortest value).length

theorem shortest_spec {value : Nat} (positive : 0 < value) :
    Represents value (shortest value) ∧
      ∀ word, Represents value word → minLength value ≤ word.length := by
  cases value with
  | zero => omega
  | succ value => exact (optimal_exists value).choose_spec

theorem value_bound {value : Nat} (positive : 0 < value) : value ≤ 2 ^ minLength value := by
  apply Nat.le_of_mul_le_mul_right _ (denominator_pos (shortest value))
  rw [← (shortest_spec positive).1]
  exact numerator_bound _

theorem power_representation (power : Nat) :
    ∃ word, Represents (2 ^ power) word ∧ word.length = power := by
  induction power with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ power prior =>
    obtain ⟨word, rep, size⟩ := prior
    refine ⟨0 :: word, ?_, by simp [size]⟩
    unfold Represents at *
    simp only [numerator, denominator, rep, Nat.pow_succ]
    ac_rfl

theorem minLength_pow_add_one (power : Nat) : minLength (2 ^ power + 1) = power + 1 := by
  have positive : 0 < 2 ^ power := Nat.two_pow_pos _
  apply Nat.le_antisymm
  · obtain ⟨word, rep, size⟩ := power_representation power
    have eq : 2 ^ power - 1 + 1 = 2 ^ power := by omega
    have valid : Represents (2 ^ power - 1 + 1) word := eq.symm ▸ rep
    have next : Represents (2 ^ power + 1) ((2 ^ power - 1) :: word) := by
      have result := valid.increment
      rw [show 2 ^ power - 1 + 2 = 2 ^ power + 1 by omega] at result
      exact result
    exact Nat.le_trans ((shortest_spec (Nat.succ_pos _)).2 _ next) (by simp [size])
  · apply Nat.lt_of_not_ge
    intro small
    have upper := Nat.pow_le_pow_right (by decide : 0 < 2) small
    exact Nat.not_succ_le_self _ (Nat.le_trans (value_bound (Nat.succ_pos _)) upper)

theorem prepend_comparison {left right : List Nat} {first second : Nat}
    (heads : first ≤ second)
    (tails : numerator right * denominator left ≤ numerator left * denominator right) :
    numerator (second :: right) * denominator (first :: left) ≤
      numerator (first :: left) * denominator (second :: right) := by
  have head_ratio : (second + 2) * (first + 1) ≤ (first + 2) * (second + 1) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_comm second first]
    omega
  simp only [numerator, denominator]
  calc
    _ = ((second + 2) * (first + 1)) * (numerator right * denominator left) := by ac_rfl
    _ ≤ ((first + 2) * (second + 1)) * (numerator left * denominator right) :=
      Nat.mul_le_mul head_ratio tails
    _ = _ := by ac_rfl

theorem descending_pair (limit : Nat) (words : Nat → List Nat)
    (bound : ∀ index, (words index).length ≤ limit) :
    ∃ left right, left < right ∧
      numerator (words right) * denominator (words left) ≤
        numerator (words left) * denominator (words right) := by
  induction limit generalizing words with
  | zero =>
    have empty : ∀ index, words index = [] := fun index =>
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (bound index))
    exact ⟨0, 1, by decide, by simp [empty]⟩
  | succ limit prior =>
    by_cases empty : ∃ index, 0 < index ∧ words index = []
    · obtain ⟨index, pos, eq⟩ := empty
      exact ⟨0, index, pos, by simpa [eq, numerator, denominator] using
        denominator_le_numerator (words 0)⟩
    let head := fun index => (words (index + 1)).headD 0
    let tail := fun index => (words (index + 1)).tail
    have split : ∀ index, words (index + 1) = head index :: tail index := by
      intro index
      unfold head tail
      cases eq : words (index + 1) with
      | nil => exact False.elim (empty ⟨index + 1, Nat.succ_pos _, eq⟩)
      | cons => rfl
    obtain ⟨select, monotone⟩ := monotone_subsequence head
    have smaller : ∀ index, (tail (select index)).length ≤ limit := by
      intro index
      have size := bound (select index + 1)
      rw [split, List.length_cons] at size
      exact Nat.le_of_succ_le_succ size
    obtain ⟨left, right, lt, cmp⟩ := prior (fun index => tail (select index)) smaller
    obtain ⟨strict, heads⟩ := monotone left right lt
    refine ⟨select left + 1, select right + 1, Nat.succ_lt_succ strict, ?_⟩
    rw [split (select left), split (select right)]
    exact prepend_comparison heads cmp

end ProductGap
