module

public import Reinforcement.Lift
public import Reinforcement.FourVoters

@[expose] public section

namespace Reinforcement

/-- A set-valued rule for up to five voters does not exist. -/
theorem no_set_rule {m : Nat} (hm : 4 ≤ m) : ¬ Nonempty (SetRule m 5) := by
  rintro ⟨R⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  exact core_false R.toCore

/-- With four or more candidates, reinforcement is possible for at most four voters
and impossible for at most five, for set-valued and for single-winner rules. -/
theorem five_voters {m : Nat} (hm : 4 ≤ m) :
    (Nonempty (SetRule m 4) ∧ ¬ Nonempty (SetRule m 5)) ∧
    (Nonempty (SingleRule m 4) ∧ ¬ Nonempty (SingleRule m 5)) := by
  exact ⟨⟨⟨fourSet (by omega)⟩, no_set_rule hm⟩,
    ⟨⟨fourSingle (by omega)⟩, fun ⟨R⟩ => no_set_rule hm ⟨R.toSet⟩⟩⟩

end Reinforcement
