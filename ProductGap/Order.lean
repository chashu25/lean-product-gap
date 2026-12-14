import Std

namespace ProductGap

theorem least_nat {property : Nat → Prop} (exists_value : ∃ value, property value) :
    ∃ value, property value ∧ ∀ other, property other → value ≤ other := by
  obtain ⟨value, valid⟩ := exists_value
  induction value using Nat.strongRecOn with
  | ind value previous =>
    by_cases smaller : ∃ other, other < value ∧ property other
    · obtain ⟨other, lt, valid'⟩ := smaller
      exact previous other lt valid'
    · refine ⟨value, valid, fun other valid' => ?_⟩
      exact Nat.le_of_not_lt fun lt => smaller ⟨other, lt, valid'⟩

theorem select_increasing {property : Nat → Prop}
    (often : ∀ start, ∃ index, start ≤ index ∧ property index) :
    ∃ select : Nat → Nat, (∀ index, property (select index)) ∧
      ∀ left right, left < right → select left < select right := by
  let pick := fun start => (often start).choose
  have spec : ∀ start, start ≤ pick start ∧ property (pick start) :=
    fun start => (often start).choose_spec
  let select : Nat → Nat := Nat.rec (pick 0) (fun _ prior => pick (prior + 1))
  have step : ∀ index, select index < select (index + 1) :=
    fun index => (spec (select index + 1)).1
  refine ⟨select, ?_, ?_⟩
  · intro index
    cases index with
    | zero => exact (spec 0).2
    | succ index => exact (spec (select index + 1)).2
  · intro left right lt
    induction right with
    | zero => omega
    | succ right previous =>
      by_cases equal : left = right
      · subst left
        exact step right
      · exact Nat.lt_trans (previous (by omega)) (step right)

theorem monotone_subsequence (values : Nat → Nat) :
    ∃ select : Nat → Nat, ∀ left right, left < right →
      select left < select right ∧ values (select left) ≤ values (select right) := by
  have often : ∀ start : Nat, ∃ index, start ≤ index ∧
      ∀ later, index < later → values index ≤ values later := by
    intro start
    obtain ⟨value, ⟨index, ge, eq⟩, minimal⟩ := least_nat
      (property := fun value => ∃ index, start ≤ index ∧ values index = value)
      ⟨values start, start, Nat.le_refl _, rfl⟩
    refine ⟨index, ge, fun later lt => ?_⟩
    rw [eq]
    exact minimal _ ⟨later, by omega, rfl⟩
  obtain ⟨select, minima, strict⟩ := select_increasing often
  exact ⟨select, fun left right lt =>
    ⟨strict left right lt, minima left _ (strict left right lt)⟩⟩

end ProductGap
