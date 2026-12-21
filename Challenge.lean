module

@[expose] public section

namespace Reinforcement

/-- A ranking, best candidate first. -/
abbrev Ballot (m : Nat) := List (Fin m)
/-- The ballots of an electorate. -/
abbrev Profile (m : Nat) := List (Ballot m)

def ValidBallot (m : Nat) (b : Ballot m) : Prop := b.length = m ∧ b.Nodup

def ValidProfile (m : Nat) (P : Profile m) : Prop := ∀ b ∈ P, ValidBallot m b

def prefers {m : Nat} (b : Ballot m) (x y : Fin m) : Bool := b.idxOf x < b.idxOf y

/-- Number of voters who rank `x` above `y`. -/
def pairwiseCount {m : Nat} (P : Profile m) (x y : Fin m) : Nat := P.countP (fun b => prefers b x y)

def winsPairwise {m : Nat} (P : Profile m) (x y : Fin m) : Prop :=
  2 * pairwiseCount P x y > P.length

def IsCondorcetWinner {m : Nat} (P : Profile m) (x : Fin m) : Prop :=
  ∀ y : Fin m, y ≠ x → winsPairwise P x y

/-- An anonymous Condorcet extension that satisfies reinforcement on electorates of at most `N` voters. -/
structure SetRule (m N : Nat) where
  f : Profile m → Fin m → Prop
  nonempty : ∀ P, ValidProfile m P → 1 ≤ P.length → P.length ≤ N → ∃ x, f P x
  anon : ∀ P₁ P₂, ValidProfile m P₁ → P₁.Perm P₂ → ∀ x, f P₁ x ↔ f P₂ x
  condorcet : ∀ P x, ValidProfile m P → 1 ≤ P.length → P.length ≤ N →
    IsCondorcetWinner P x → ∀ y, f P y ↔ y = x
  reinf : ∀ P₁ P₂, ValidProfile m P₁ → ValidProfile m P₂ →
    1 ≤ P₁.length → 1 ≤ P₂.length → P₁.length + P₂.length ≤ N →
    (∃ x, f P₁ x ∧ f P₂ x) → ∀ y, f (P₁ ++ P₂) y ↔ (f P₁ y ∧ f P₂ y)

/-- The single-winner version. -/
structure SingleRule (m N : Nat) where
  g : Profile m → Fin m
  anon : ∀ P₁ P₂, ValidProfile m P₁ → P₁.Perm P₂ → g P₁ = g P₂
  condorcet : ∀ P x, ValidProfile m P → 1 ≤ P.length → P.length ≤ N →
    IsCondorcetWinner P x → g P = x
  reinf : ∀ P₁ P₂ x, ValidProfile m P₁ → ValidProfile m P₂ →
    1 ≤ P₁.length → 1 ≤ P₂.length → P₁.length + P₂.length ≤ N →
    g P₁ = x → g P₂ = x → g (P₁ ++ P₂) = x

/-- With four or more candidates, reinforcement is possible for at most four voters
and impossible for at most five, for set-valued and for single-winner rules. -/
theorem five_voters {m : Nat} (hm : 4 ≤ m) :
    (Nonempty (SetRule m 4) ∧ ¬ Nonempty (SetRule m 5)) ∧
    (Nonempty (SingleRule m 4) ∧ ¬ Nonempty (SingleRule m 5)) := by
  sorry

end Reinforcement
