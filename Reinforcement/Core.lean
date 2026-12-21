module

public import Reinforcement.Defs

@[expose] public section

/-! Four candidates, five voters. Generated from `data/core.json`.
`Q…` are elections, `T…` say that two of them add up to a third,
`hM_q_a` / `hN_q_a` say that candidate `a` wins / does not win election `q`. -/

namespace Reinforcement

def SingleRule.toSet {m N : Nat} (R : SingleRule m N) : SetRule m N where
  f P y := R.g P = y
  nonempty P _ _ _ := ⟨R.g P, rfl⟩
  anon P₁ P₂ hV hP y := by rw [R.anon P₁ P₂ hV hP]
  condorcet P x hV h1 hN hCW y := by
    rw [R.condorcet P x hV h1 hN hCW]; exact eq_comm
  reinf P₁ P₂ hV1 hV2 h1 h2 h12 hEx y := by
    rcases hEx with ⟨x, hx1, hx2⟩
    rw [R.reinf P₁ P₂ x hV1 hV2 h1 h2 h12 hx1 hx2, hx1, hx2]
    exact (and_self_iff).symm

/-- What the four-candidate argument uses: a winner is only required with 2 or 3 voters. -/
structure CoreRule where
  f : Profile 4 → Fin 4 → Prop
  nonempty : ∀ P, ValidProfile 4 P → 2 ≤ P.length → P.length ≤ 3 → ∃ x, f P x
  anon : ∀ P₁ P₂, ValidProfile 4 P₁ → P₁.Perm P₂ → ∀ x, f P₁ x ↔ f P₂ x
  condorcet : ∀ P x, ValidProfile 4 P → 1 ≤ P.length → P.length ≤ 5 →
    IsCondorcetWinner P x → ∀ y, f P y ↔ y = x
  reinf : ∀ P₁ P₂, ValidProfile 4 P₁ → ValidProfile 4 P₂ →
    1 ≤ P₁.length → 1 ≤ P₂.length → P₁.length + P₂.length ≤ 5 →
    (∃ x, f P₁ x ∧ f P₂ x) → ∀ y, f (P₁ ++ P₂) y ↔ (f P₁ y ∧ f P₂ y)

def blt (b₁ b₂ : Ballot 4) : Bool :=
  match b₁, b₂ with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x.val < y.val then true else if y.val < x.val then false else blt xs ys

def bInsert (x : Ballot 4) : Profile 4 → Profile 4
  | [] => [x]
  | y :: ys => if blt x y then x :: y :: ys else y :: bInsert x ys

def bSort : Profile 4 → Profile 4
  | [] => []
  | x :: xs => bInsert x (bSort xs)

theorem bInsert_perm (x : Ballot 4) (l : Profile 4) : (bInsert x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [bInsert]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem bSort_perm (l : Profile 4) : (bSort l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (bInsert_perm x (bSort xs)).trans (List.Perm.cons x ih)

theorem perm_of_bSort_eq {P₁ P₂ : Profile 4} (h : bSort P₁ = bSort P₂) : P₁.Perm P₂ :=
  (bSort_perm P₁).symm.trans (h ▸ bSort_perm P₂)

abbrev c0 : Fin 4 := ⟨0, by decide⟩
abbrev c1 : Fin 4 := ⟨1, by decide⟩
abbrev c2 : Fin 4 := ⟨2, by decide⟩
abbrev c3 : Fin 4 := ⟨3, by decide⟩

theorem fin4_cases (x : Fin 4) : x = c0 ∨ x = c1 ∨ x = c2 ∨ x = c3 := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))

section ProofRules
variable (R : CoreRule)

theorem step_contra_empty {P : Profile 4} (hV : ValidProfile 4 P) (h1 : 2 ≤ P.length) (h5 : P.length ≤ 3)
    (h0 : ¬ R.f P c0) (h1' : ¬ R.f P c1) (h2 : ¬ R.f P c2) (h3 : ¬ R.f P c3) : False := by
  rcases R.nonempty P hV h1 h5 with ⟨x, hx⟩
  rcases fin4_cases x with rfl | rfl | rfl | rfl
  · exact h0 hx
  · exact h1' hx
  · exact h2 hx
  · exact h3 hx

theorem step_single0 {P : Profile 4} (hV : ValidProfile 4 P) (h1 : 2 ≤ P.length) (h5 : P.length ≤ 3)
    (h1' : ¬ R.f P c1) (h2 : ¬ R.f P c2) (h3 : ¬ R.f P c3) : R.f P c0 := by
  rcases R.nonempty P hV h1 h5 with ⟨x, hx⟩
  rcases fin4_cases x with rfl | rfl | rfl | rfl
  · exact hx
  · exact False.elim (h1' hx)
  · exact False.elim (h2 hx)
  · exact False.elim (h3 hx)

theorem step_single1 {P : Profile 4} (hV : ValidProfile 4 P) (h1 : 2 ≤ P.length) (h5 : P.length ≤ 3)
    (h0 : ¬ R.f P c0) (h2 : ¬ R.f P c2) (h3 : ¬ R.f P c3) : R.f P c1 := by
  rcases R.nonempty P hV h1 h5 with ⟨x, hx⟩
  rcases fin4_cases x with rfl | rfl | rfl | rfl
  · exact False.elim (h0 hx)
  · exact hx
  · exact False.elim (h2 hx)
  · exact False.elim (h3 hx)

theorem step_single2 {P : Profile 4} (hV : ValidProfile 4 P) (h1 : 2 ≤ P.length) (h5 : P.length ≤ 3)
    (h0 : ¬ R.f P c0) (h1' : ¬ R.f P c1) (h3 : ¬ R.f P c3) : R.f P c2 := by
  rcases R.nonempty P hV h1 h5 with ⟨x, hx⟩
  rcases fin4_cases x with rfl | rfl | rfl | rfl
  · exact False.elim (h0 hx)
  · exact False.elim (h1' hx)
  · exact hx
  · exact False.elim (h3 hx)

theorem step_single3 {P : Profile 4} (hV : ValidProfile 4 P) (h1 : 2 ≤ P.length) (h5 : P.length ≤ 3)
    (h0 : ¬ R.f P c0) (h1' : ¬ R.f P c1) (h2 : ¬ R.f P c2) : R.f P c3 := by
  rcases R.nonempty P hV h1 h5 with ⟨x, hx⟩
  rcases fin4_cases x with rfl | rfl | rfl | rfl
  · exact False.elim (h0 hx)
  · exact False.elim (h1' hx)
  · exact False.elim (h2 hx)
  · exact hx

structure Triple (P₁ P₂ P₃ : Profile 4) : Prop where
  v1 : ValidProfile 4 P₁
  v2 : ValidProfile 4 P₂
  l1 : 1 ≤ P₁.length
  l2 : 1 ≤ P₂.length
  l12 : P₁.length + P₂.length ≤ 5
  perm : (P₁ ++ P₂).Perm P₃

theorem valid_append {P₁ P₂ : Profile 4} (h1 : ValidProfile 4 P₁) (h2 : ValidProfile 4 P₂) :
    ValidProfile 4 (P₁ ++ P₂) := by
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · exact h1 b h
  · exact h2 b h

theorem tr_reinf_iff {P₁ P₂ P₃ : Profile 4} (T : Triple P₁ P₂ P₃) {a : Fin 4}
    (h1 : R.f P₁ a) (h2 : R.f P₂ a) (y : Fin 4) : R.f P₃ y ↔ (R.f P₁ y ∧ R.f P₂ y) := by
  have hA := R.anon (P₁ ++ P₂) P₃ (valid_append T.v1 T.v2) T.perm y
  have hR := R.reinf P₁ P₂ T.v1 T.v2 T.l1 T.l2 T.l12 ⟨a, h1, h2⟩ y
  exact hA.symm.trans hR

theorem tr_m {P₁ P₂ P₃ : Profile 4} (T : Triple P₁ P₂ P₃) {a : Fin 4}
    (h1 : R.f P₁ a) (h2 : R.f P₂ a) : R.f P₃ a :=
  (tr_reinf_iff R T h1 h2 a).mpr ⟨h1, h2⟩

theorem tr_nk_i {P₁ P₂ P₃ : Profile 4} (T : Triple P₁ P₂ P₃) {a b : Fin 4}
    (h1 : R.f P₁ a) (h2 : R.f P₂ a) (hnb : ¬ R.f P₁ b) : ¬ R.f P₃ b :=
  fun hk => hnb ((tr_reinf_iff R T h1 h2 b).mp hk).1

theorem tr_nk_j {P₁ P₂ P₃ : Profile 4} (T : Triple P₁ P₂ P₃) {a b : Fin 4}
    (h1 : R.f P₁ a) (h2 : R.f P₂ a) (hnb : ¬ R.f P₂ b) : ¬ R.f P₃ b :=
  fun hk => hnb ((tr_reinf_iff R T h1 h2 b).mp hk).2

theorem tr_back_i {P₁ P₂ P₃ : Profile 4} (T : Triple P₁ P₂ P₃) {a b : Fin 4}
    (h1 : R.f P₁ a) (h2 : R.f P₂ a) (hkb : R.f P₃ b) : R.f P₁ b :=
  ((tr_reinf_iff R T h1 h2 b).mp hkb).1

theorem tr_back_j {P₁ P₂ P₃ : Profile 4} (T : Triple P₁ P₂ P₃) {a b : Fin 4}
    (h1 : R.f P₁ a) (h2 : R.f P₂ a) (hkb : R.f P₃ b) : R.f P₂ b :=
  ((tr_reinf_iff R T h1 h2 b).mp hkb).2

theorem tr_elim_j {P₁ P₂ P₃ : Profile 4} (T : Triple P₁ P₂ P₃) {a : Fin 4}
    (h1 : R.f P₁ a) (hnk : ¬ R.f P₃ a) : ¬ R.f P₂ a :=
  fun h2 => hnk (tr_m R T h1 h2)

theorem tr_elim_i {P₁ P₂ P₃ : Profile 4} (T : Triple P₁ P₂ P₃) {a : Fin 4}
    (h2 : R.f P₂ a) (hnk : ¬ R.f P₃ a) : ¬ R.f P₁ a :=
  fun h1 => hnk (tr_m R T h1 h2)

theorem tr_sing_j {P₁ P₂ P₃ : Profile 4} (T : Triple P₁ P₂ P₃) {a b : Fin 4}
    (h1a : R.f P₁ a) (h1nb : ¬ R.f P₁ b) (hkb : R.f P₃ b) : ¬ R.f P₂ a :=
  fun h2a => h1nb (tr_back_i R T h1a h2a hkb)

theorem tr_sing_i {P₁ P₂ P₃ : Profile 4} (T : Triple P₁ P₂ P₃) {a b : Fin 4}
    (h2a : R.f P₂ a) (h2nb : ¬ R.f P₂ b) (hkb : R.f P₃ b) : ¬ R.f P₁ a :=
  fun h1a => h2nb (tr_back_j R T h1a h2a hkb)

end ProofRules

def Q0 : Profile 4 := [[c0, c1, c2, c3]]
def Q1 : Profile 4 := [[c0, c2, c1, c3]]
def Q2 : Profile 4 := [[c0, c3, c2, c1]]
def Q3 : Profile 4 := [[c1, c2, c0, c3]]
def Q4 : Profile 4 := [[c1, c3, c0, c2]]
def Q5 : Profile 4 := [[c2, c1, c0, c3]]
def Q6 : Profile 4 := [[c2, c3, c0, c1]]
def Q7 : Profile 4 := [[c3, c1, c0, c2]]
def Q8 : Profile 4 := [[c3, c1, c2, c0]]
def Q9 : Profile 4 := [[c0, c1, c2, c3], [c0, c1, c2, c3]]
def Q10 : Profile 4 := [[c0, c1, c2, c3], [c1, c0, c2, c3]]
def Q11 : Profile 4 := [[c0, c1, c2, c3], [c2, c0, c1, c3]]
def Q12 : Profile 4 := [[c0, c1, c2, c3], [c2, c1, c0, c3]]
def Q13 : Profile 4 := [[c0, c1, c2, c3], [c3, c1, c0, c2]]
def Q14 : Profile 4 := [[c0, c1, c3, c2], [c3, c0, c1, c2]]
def Q15 : Profile 4 := [[c0, c2, c1, c3], [c0, c2, c3, c1]]
def Q16 : Profile 4 := [[c0, c2, c1, c3], [c1, c0, c2, c3]]
def Q17 : Profile 4 := [[c0, c2, c1, c3], [c1, c2, c0, c3]]
def Q18 : Profile 4 := [[c0, c2, c3, c1], [c0, c3, c2, c1]]
def Q19 : Profile 4 := [[c0, c2, c3, c1], [c3, c0, c2, c1]]
def Q20 : Profile 4 := [[c0, c3, c2, c1], [c1, c3, c0, c2]]
def Q21 : Profile 4 := [[c0, c3, c2, c1], [c2, c0, c3, c1]]
def Q22 : Profile 4 := [[c0, c3, c2, c1], [c2, c3, c0, c1]]
def Q23 : Profile 4 := [[c0, c3, c2, c1], [c3, c2, c0, c1]]
def Q24 : Profile 4 := [[c1, c0, c2, c3], [c1, c0, c3, c2]]
def Q25 : Profile 4 := [[c1, c0, c2, c3], [c2, c1, c0, c3]]
def Q26 : Profile 4 := [[c1, c0, c3, c2], [c3, c1, c0, c2]]
def Q27 : Profile 4 := [[c1, c2, c0, c3], [c2, c0, c1, c3]]
def Q28 : Profile 4 := [[c1, c2, c0, c3], [c3, c2, c1, c0]]
def Q29 : Profile 4 := [[c1, c3, c0, c2], [c2, c3, c0, c1]]
def Q30 : Profile 4 := [[c1, c3, c0, c2], [c3, c0, c1, c2]]
def Q31 : Profile 4 := [[c1, c3, c2, c0], [c1, c3, c2, c0]]
def Q32 : Profile 4 := [[c1, c3, c2, c0], [c2, c1, c3, c0]]
def Q33 : Profile 4 := [[c1, c3, c2, c0], [c3, c2, c1, c0]]
def Q34 : Profile 4 := [[c2, c0, c1, c3], [c2, c0, c3, c1]]
def Q35 : Profile 4 := [[c2, c0, c3, c1], [c3, c2, c0, c1]]
def Q36 : Profile 4 := [[c2, c1, c3, c0], [c2, c3, c0, c1]]
def Q37 : Profile 4 := [[c2, c1, c3, c0], [c3, c1, c2, c0]]
def Q38 : Profile 4 := [[c2, c1, c3, c0], [c3, c2, c0, c1]]
def Q39 : Profile 4 := [[c2, c3, c0, c1], [c2, c3, c0, c1]]
def Q40 : Profile 4 := [[c2, c3, c0, c1], [c3, c0, c2, c1]]
def Q41 : Profile 4 := [[c3, c0, c1, c2], [c3, c0, c1, c2]]
def Q42 : Profile 4 := [[c3, c1, c0, c2], [c3, c1, c0, c2]]
def Q43 : Profile 4 := [[c0, c1, c2, c3], [c0, c2, c3, c1], [c3, c1, c2, c0]]
def Q44 : Profile 4 := [[c0, c1, c2, c3], [c0, c3, c2, c1], [c2, c1, c0, c3]]
def Q45 : Profile 4 := [[c0, c1, c2, c3], [c1, c0, c2, c3], [c1, c2, c0, c3]]
def Q46 : Profile 4 := [[c0, c1, c2, c3], [c1, c0, c2, c3], [c2, c1, c0, c3]]
def Q47 : Profile 4 := [[c0, c1, c2, c3], [c1, c2, c0, c3], [c2, c0, c1, c3]]
def Q48 : Profile 4 := [[c0, c1, c2, c3], [c1, c3, c0, c2], [c3, c0, c1, c2]]
def Q49 : Profile 4 := [[c0, c1, c2, c3], [c2, c0, c3, c1], [c2, c3, c0, c1]]
def Q50 : Profile 4 := [[c0, c1, c2, c3], [c2, c3, c0, c1], [c3, c0, c2, c1]]
def Q51 : Profile 4 := [[c0, c1, c3, c2], [c0, c2, c3, c1], [c1, c0, c2, c3]]
def Q52 : Profile 4 := [[c0, c1, c3, c2], [c0, c3, c2, c1], [c1, c2, c0, c3]]
def Q53 : Profile 4 := [[c0, c1, c3, c2], [c1, c0, c2, c3], [c3, c0, c2, c1]]
def Q54 : Profile 4 := [[c0, c1, c3, c2], [c1, c3, c0, c2], [c3, c0, c1, c2]]
def Q55 : Profile 4 := [[c0, c1, c3, c2], [c1, c3, c2, c0], [c3, c1, c0, c2]]
def Q56 : Profile 4 := [[c0, c1, c3, c2], [c2, c3, c0, c1], [c3, c1, c0, c2]]
def Q57 : Profile 4 := [[c0, c1, c3, c2], [c3, c0, c1, c2], [c3, c0, c2, c1]]
def Q58 : Profile 4 := [[c0, c2, c1, c3], [c0, c2, c1, c3], [c3, c2, c1, c0]]
def Q59 : Profile 4 := [[c0, c2, c1, c3], [c0, c2, c3, c1], [c2, c0, c1, c3]]
def Q60 : Profile 4 := [[c0, c2, c1, c3], [c1, c0, c2, c3], [c1, c2, c0, c3]]
def Q61 : Profile 4 := [[c0, c2, c1, c3], [c1, c0, c2, c3], [c2, c1, c0, c3]]
def Q62 : Profile 4 := [[c0, c2, c1, c3], [c1, c3, c0, c2], [c3, c1, c2, c0]]
def Q63 : Profile 4 := [[c0, c2, c1, c3], [c2, c0, c3, c1], [c2, c3, c0, c1]]
def Q64 : Profile 4 := [[c0, c2, c1, c3], [c3, c0, c1, c2], [c3, c0, c1, c2]]
def Q65 : Profile 4 := [[c0, c2, c1, c3], [c3, c0, c1, c2], [c3, c2, c0, c1]]
def Q66 : Profile 4 := [[c0, c2, c3, c1], [c3, c1, c2, c0], [c3, c2, c0, c1]]
def Q67 : Profile 4 := [[c0, c3, c2, c1], [c0, c3, c2, c1], [c3, c1, c0, c2]]
def Q68 : Profile 4 := [[c0, c3, c2, c1], [c0, c3, c2, c1], [c3, c1, c2, c0]]
def Q69 : Profile 4 := [[c0, c3, c2, c1], [c0, c3, c2, c1], [c3, c2, c0, c1]]
def Q70 : Profile 4 := [[c0, c3, c2, c1], [c1, c0, c3, c2], [c3, c1, c0, c2]]
def Q71 : Profile 4 := [[c0, c3, c2, c1], [c1, c2, c0, c3], [c2, c0, c3, c1]]
def Q72 : Profile 4 := [[c0, c3, c2, c1], [c2, c0, c3, c1], [c3, c2, c0, c1]]
def Q73 : Profile 4 := [[c1, c0, c2, c3], [c2, c0, c1, c3], [c3, c0, c1, c2]]
def Q74 : Profile 4 := [[c1, c0, c2, c3], [c2, c0, c1, c3], [c3, c1, c2, c0]]
def Q75 : Profile 4 := [[c1, c0, c3, c2], [c1, c0, c3, c2], [c2, c0, c1, c3]]
def Q76 : Profile 4 := [[c1, c0, c3, c2], [c1, c3, c2, c0], [c3, c0, c1, c2]]
def Q77 : Profile 4 := [[c1, c0, c3, c2], [c2, c0, c3, c1], [c2, c3, c0, c1]]
def Q78 : Profile 4 := [[c1, c0, c3, c2], [c2, c1, c0, c3], [c3, c0, c1, c2]]
def Q79 : Profile 4 := [[c1, c0, c3, c2], [c3, c1, c0, c2], [c3, c2, c1, c0]]
def Q80 : Profile 4 := [[c1, c2, c0, c3], [c2, c0, c3, c1], [c3, c0, c2, c1]]
def Q81 : Profile 4 := [[c1, c2, c0, c3], [c2, c1, c0, c3], [c3, c0, c2, c1]]
def Q82 : Profile 4 := [[c1, c2, c0, c3], [c2, c3, c0, c1], [c3, c1, c2, c0]]
def Q83 : Profile 4 := [[c1, c3, c0, c2], [c2, c0, c1, c3], [c2, c3, c0, c1]]
def Q84 : Profile 4 := [[c1, c3, c0, c2], [c2, c0, c3, c1], [c2, c3, c0, c1]]
def Q85 : Profile 4 := [[c1, c3, c0, c2], [c2, c1, c3, c0], [c3, c2, c0, c1]]
def Q86 : Profile 4 := [[c1, c3, c0, c2], [c2, c3, c0, c1], [c3, c1, c2, c0]]
def Q87 : Profile 4 := [[c1, c3, c2, c0], [c2, c1, c3, c0], [c3, c2, c1, c0]]
def Q88 : Profile 4 := [[c2, c0, c1, c3], [c2, c3, c0, c1], [c3, c0, c1, c2]]
def Q89 : Profile 4 := [[c2, c0, c3, c1], [c2, c1, c3, c0], [c3, c0, c2, c1]]
def Q90 : Profile 4 := [[c2, c3, c0, c1], [c3, c0, c2, c1], [c3, c2, c0, c1]]
def Q91 : Profile 4 := [[c2, c3, c0, c1], [c3, c2, c0, c1], [c3, c2, c1, c0]]
def Q92 : Profile 4 := [[c0, c1, c2, c3], [c0, c2, c1, c3], [c1, c0, c2, c3], [c2, c1, c0, c3]]
def Q93 : Profile 4 := [[c0, c1, c2, c3], [c0, c2, c1, c3], [c1, c2, c0, c3], [c2, c0, c1, c3]]
def Q94 : Profile 4 := [[c0, c1, c2, c3], [c1, c2, c0, c3], [c2, c0, c1, c3], [c2, c1, c0, c3]]
def Q95 : Profile 4 := [[c0, c1, c2, c3], [c1, c3, c0, c2], [c3, c0, c1, c2], [c3, c1, c0, c2]]
def Q96 : Profile 4 := [[c0, c1, c3, c2], [c0, c3, c2, c1], [c1, c3, c0, c2], [c3, c0, c1, c2]]
def Q97 : Profile 4 := [[c0, c2, c1, c3], [c1, c0, c2, c3], [c1, c2, c0, c3], [c2, c1, c0, c3]]
def Q98 : Profile 4 := [[c0, c3, c2, c1], [c1, c0, c3, c2], [c1, c3, c0, c2], [c3, c1, c0, c2]]
def Q99 : Profile 4 := [[c0, c3, c2, c1], [c2, c0, c3, c1], [c2, c3, c0, c1], [c3, c2, c0, c1]]
def Q100 : Profile 4 := [[c1, c2, c0, c3], [c1, c3, c2, c0], [c2, c1, c3, c0], [c3, c2, c1, c0]]
def Q101 : Profile 4 := [[c1, c3, c0, c2], [c2, c1, c3, c0], [c2, c3, c0, c1], [c3, c2, c0, c1]]
def Q102 : Profile 4 := [[c1, c3, c2, c0], [c2, c1, c3, c0], [c3, c1, c2, c0], [c3, c2, c1, c0]]
def Q103 : Profile 4 := [[c0, c1, c2, c3], [c0, c1, c2, c3], [c1, c0, c2, c3], [c1, c2, c0, c3], [c2, c0, c1, c3]]
def Q104 : Profile 4 := [[c0, c1, c2, c3], [c0, c1, c2, c3], [c1, c0, c2, c3], [c1, c3, c0, c2], [c3, c0, c1, c2]]
def Q105 : Profile 4 := [[c0, c1, c2, c3], [c0, c1, c2, c3], [c1, c0, c2, c3], [c2, c0, c1, c3], [c2, c1, c0, c3]]
def Q106 : Profile 4 := [[c0, c1, c2, c3], [c0, c1, c2, c3], [c1, c3, c2, c0], [c2, c1, c3, c0], [c3, c2, c1, c0]]
def Q107 : Profile 4 := [[c0, c1, c2, c3], [c0, c1, c2, c3], [c2, c0, c1, c3], [c2, c3, c0, c1], [c3, c0, c2, c1]]
def Q108 : Profile 4 := [[c0, c1, c2, c3], [c0, c1, c3, c2], [c1, c0, c2, c3], [c1, c2, c0, c3], [c3, c0, c1, c2]]
def Q109 : Profile 4 := [[c0, c1, c2, c3], [c0, c1, c3, c2], [c1, c0, c2, c3], [c1, c3, c0, c2], [c3, c0, c1, c2]]
def Q110 : Profile 4 := [[c0, c1, c2, c3], [c0, c1, c3, c2], [c2, c0, c3, c1], [c2, c3, c0, c1], [c3, c0, c1, c2]]
def Q111 : Profile 4 := [[c0, c1, c2, c3], [c0, c1, c3, c2], [c2, c3, c0, c1], [c3, c0, c1, c2], [c3, c0, c2, c1]]
def Q112 : Profile 4 := [[c0, c1, c2, c3], [c0, c2, c1, c3], [c1, c0, c2, c3], [c1, c0, c2, c3], [c2, c1, c0, c3]]
def Q113 : Profile 4 := [[c0, c1, c2, c3], [c0, c2, c1, c3], [c1, c0, c2, c3], [c2, c0, c1, c3], [c2, c1, c0, c3]]
def Q114 : Profile 4 := [[c0, c1, c2, c3], [c0, c2, c1, c3], [c1, c0, c2, c3], [c2, c0, c3, c1], [c2, c3, c0, c1]]
def Q115 : Profile 4 := [[c0, c1, c2, c3], [c0, c2, c1, c3], [c1, c0, c2, c3], [c2, c1, c0, c3], [c3, c1, c0, c2]]
def Q116 : Profile 4 := [[c0, c1, c2, c3], [c0, c2, c3, c1], [c1, c0, c2, c3], [c2, c1, c0, c3], [c3, c1, c2, c0]]
def Q117 : Profile 4 := [[c0, c1, c2, c3], [c0, c2, c3, c1], [c1, c3, c0, c2], [c3, c0, c1, c2], [c3, c0, c2, c1]]
def Q118 : Profile 4 := [[c0, c1, c2, c3], [c0, c2, c3, c1], [c2, c1, c0, c3], [c3, c1, c2, c0], [c3, c2, c0, c1]]
def Q119 : Profile 4 := [[c0, c1, c2, c3], [c0, c3, c2, c1], [c1, c0, c2, c3], [c1, c0, c3, c2], [c3, c1, c0, c2]]
def Q120 : Profile 4 := [[c0, c1, c2, c3], [c0, c3, c2, c1], [c1, c0, c3, c2], [c2, c1, c0, c3], [c3, c1, c0, c2]]
def Q121 : Profile 4 := [[c0, c1, c2, c3], [c0, c3, c2, c1], [c1, c2, c0, c3], [c2, c0, c1, c3], [c2, c0, c3, c1]]
def Q122 : Profile 4 := [[c0, c1, c2, c3], [c0, c3, c2, c1], [c1, c2, c0, c3], [c2, c0, c1, c3], [c3, c2, c0, c1]]
def Q123 : Profile 4 := [[c0, c1, c2, c3], [c0, c3, c2, c1], [c1, c3, c0, c2], [c2, c3, c0, c1], [c3, c0, c1, c2]]
def Q124 : Profile 4 := [[c0, c1, c2, c3], [c0, c3, c2, c1], [c1, c3, c0, c2], [c2, c3, c0, c1], [c3, c0, c2, c1]]
def Q125 : Profile 4 := [[c0, c1, c2, c3], [c0, c3, c2, c1], [c2, c0, c1, c3], [c2, c0, c3, c1], [c3, c2, c0, c1]]
def Q126 : Profile 4 := [[c0, c1, c2, c3], [c0, c3, c2, c1], [c2, c0, c3, c1], [c2, c1, c0, c3], [c3, c2, c0, c1]]
def Q127 : Profile 4 := [[c0, c1, c2, c3], [c1, c0, c2, c3], [c1, c0, c3, c2], [c2, c3, c0, c1], [c3, c0, c2, c1]]
def Q128 : Profile 4 := [[c0, c1, c2, c3], [c1, c0, c2, c3], [c1, c2, c0, c3], [c2, c0, c1, c3], [c2, c1, c0, c3]]
def Q129 : Profile 4 := [[c0, c1, c2, c3], [c1, c0, c2, c3], [c2, c1, c0, c3], [c2, c3, c0, c1], [c3, c0, c2, c1]]
def Q130 : Profile 4 := [[c0, c1, c2, c3], [c1, c0, c2, c3], [c2, c3, c0, c1], [c3, c2, c0, c1], [c3, c2, c1, c0]]
def Q131 : Profile 4 := [[c0, c1, c2, c3], [c1, c0, c3, c2], [c1, c3, c0, c2], [c3, c0, c1, c2], [c3, c1, c0, c2]]
def Q132 : Profile 4 := [[c0, c1, c2, c3], [c1, c2, c0, c3], [c1, c3, c0, c2], [c2, c0, c1, c3], [c3, c0, c1, c2]]
def Q133 : Profile 4 := [[c0, c1, c2, c3], [c1, c2, c0, c3], [c1, c3, c2, c0], [c2, c0, c1, c3], [c2, c1, c3, c0]]
def Q134 : Profile 4 := [[c0, c1, c2, c3], [c1, c2, c0, c3], [c2, c0, c1, c3], [c2, c1, c3, c0], [c3, c1, c2, c0]]
def Q135 : Profile 4 := [[c0, c1, c2, c3], [c1, c2, c0, c3], [c2, c0, c1, c3], [c3, c0, c1, c2], [c3, c0, c1, c2]]
def Q136 : Profile 4 := [[c0, c1, c2, c3], [c1, c2, c0, c3], [c2, c1, c0, c3], [c2, c3, c0, c1], [c3, c1, c2, c0]]
def Q137 : Profile 4 := [[c0, c1, c2, c3], [c1, c2, c0, c3], [c2, c1, c0, c3], [c3, c0, c2, c1], [c3, c1, c0, c2]]
def Q138 : Profile 4 := [[c0, c1, c2, c3], [c1, c2, c0, c3], [c2, c3, c0, c1], [c3, c0, c2, c1], [c3, c2, c1, c0]]
def Q139 : Profile 4 := [[c0, c1, c2, c3], [c1, c3, c0, c2], [c1, c3, c2, c0], [c3, c0, c1, c2], [c3, c2, c1, c0]]
def Q140 : Profile 4 := [[c0, c1, c2, c3], [c1, c3, c0, c2], [c2, c0, c1, c3], [c2, c0, c3, c1], [c3, c0, c1, c2]]
def Q141 : Profile 4 := [[c0, c1, c2, c3], [c1, c3, c0, c2], [c2, c1, c3, c0], [c3, c0, c1, c2], [c3, c1, c2, c0]]
def Q142 : Profile 4 := [[c0, c1, c2, c3], [c1, c3, c2, c0], [c2, c1, c3, c0], [c3, c1, c0, c2], [c3, c2, c1, c0]]
def Q143 : Profile 4 := [[c0, c1, c2, c3], [c2, c0, c1, c3], [c2, c3, c0, c1], [c3, c0, c2, c1], [c3, c2, c0, c1]]
def Q144 : Profile 4 := [[c0, c1, c2, c3], [c2, c0, c3, c1], [c2, c3, c0, c1], [c3, c0, c2, c1], [c3, c2, c0, c1]]
def Q145 : Profile 4 := [[c0, c1, c2, c3], [c2, c1, c3, c0], [c2, c3, c0, c1], [c3, c0, c2, c1], [c3, c2, c0, c1]]
def Q146 : Profile 4 := [[c0, c1, c3, c2], [c0, c2, c1, c3], [c1, c2, c0, c3], [c3, c0, c1, c2], [c3, c0, c2, c1]]
def Q147 : Profile 4 := [[c0, c1, c3, c2], [c0, c2, c3, c1], [c1, c0, c2, c3], [c1, c3, c2, c0], [c2, c1, c3, c0]]
def Q148 : Profile 4 := [[c0, c1, c3, c2], [c0, c3, c2, c1], [c1, c0, c3, c2], [c3, c0, c1, c2], [c3, c1, c0, c2]]
def Q149 : Profile 4 := [[c0, c1, c3, c2], [c0, c3, c2, c1], [c1, c2, c0, c3], [c1, c3, c2, c0], [c3, c2, c1, c0]]
def Q150 : Profile 4 := [[c0, c1, c3, c2], [c0, c3, c2, c1], [c2, c0, c3, c1], [c3, c0, c1, c2], [c3, c2, c0, c1]]
def Q151 : Profile 4 := [[c0, c1, c3, c2], [c1, c0, c2, c3], [c1, c2, c0, c3], [c3, c0, c2, c1], [c3, c2, c1, c0]]
def Q152 : Profile 4 := [[c0, c1, c3, c2], [c1, c0, c3, c2], [c1, c3, c0, c2], [c3, c0, c1, c2], [c3, c1, c0, c2]]
def Q153 : Profile 4 := [[c0, c1, c3, c2], [c1, c3, c0, c2], [c2, c3, c0, c1], [c2, c3, c0, c1], [c3, c0, c1, c2]]
def Q154 : Profile 4 := [[c0, c1, c3, c2], [c1, c3, c2, c0], [c2, c0, c3, c1], [c3, c1, c0, c2], [c3, c2, c0, c1]]
def Q155 : Profile 4 := [[c0, c1, c3, c2], [c1, c3, c2, c0], [c2, c1, c3, c0], [c2, c3, c0, c1], [c3, c1, c0, c2]]
def Q156 : Profile 4 := [[c0, c2, c1, c3], [c0, c2, c1, c3], [c1, c2, c0, c3], [c2, c0, c1, c3], [c3, c2, c1, c0]]
def Q157 : Profile 4 := [[c0, c2, c1, c3], [c0, c2, c3, c1], [c1, c2, c0, c3], [c2, c3, c0, c1], [c3, c1, c2, c0]]
def Q158 : Profile 4 := [[c0, c2, c1, c3], [c0, c2, c3, c1], [c2, c0, c1, c3], [c2, c1, c3, c0], [c3, c2, c0, c1]]
def Q159 : Profile 4 := [[c0, c2, c1, c3], [c0, c3, c2, c1], [c1, c0, c2, c3], [c1, c0, c3, c2], [c3, c1, c0, c2]]
def Q160 : Profile 4 := [[c0, c2, c1, c3], [c0, c3, c2, c1], [c1, c0, c2, c3], [c2, c0, c3, c1], [c2, c1, c0, c3]]
def Q161 : Profile 4 := [[c0, c2, c1, c3], [c0, c3, c2, c1], [c1, c2, c0, c3], [c2, c0, c3, c1], [c3, c2, c0, c1]]
def Q162 : Profile 4 := [[c0, c2, c1, c3], [c0, c3, c2, c1], [c2, c0, c3, c1], [c3, c0, c1, c2], [c3, c0, c1, c2]]
def Q163 : Profile 4 := [[c0, c2, c1, c3], [c1, c0, c2, c3], [c1, c0, c3, c2], [c3, c1, c0, c2], [c3, c2, c1, c0]]
def Q164 : Profile 4 := [[c0, c2, c1, c3], [c1, c0, c2, c3], [c1, c2, c0, c3], [c2, c0, c1, c3], [c2, c1, c0, c3]]
def Q165 : Profile 4 := [[c0, c2, c1, c3], [c1, c0, c2, c3], [c1, c2, c0, c3], [c2, c1, c0, c3], [c3, c2, c1, c0]]
def Q166 : Profile 4 := [[c0, c2, c1, c3], [c1, c0, c2, c3], [c1, c2, c0, c3], [c2, c1, c3, c0], [c3, c2, c0, c1]]
def Q167 : Profile 4 := [[c0, c2, c1, c3], [c1, c0, c2, c3], [c1, c3, c0, c2], [c2, c0, c3, c1], [c2, c3, c0, c1]]
def Q168 : Profile 4 := [[c0, c2, c1, c3], [c1, c0, c2, c3], [c1, c3, c2, c0], [c2, c1, c0, c3], [c2, c1, c3, c0]]
def Q169 : Profile 4 := [[c0, c2, c1, c3], [c1, c0, c2, c3], [c1, c3, c2, c0], [c2, c1, c0, c3], [c3, c2, c1, c0]]
def Q170 : Profile 4 := [[c0, c2, c1, c3], [c1, c0, c2, c3], [c1, c3, c2, c0], [c2, c1, c3, c0], [c3, c2, c1, c0]]
def Q171 : Profile 4 := [[c0, c2, c1, c3], [c1, c0, c2, c3], [c2, c1, c0, c3], [c2, c3, c0, c1], [c3, c0, c2, c1]]
def Q172 : Profile 4 := [[c0, c2, c1, c3], [c1, c0, c2, c3], [c2, c1, c0, c3], [c3, c0, c1, c2], [c3, c2, c0, c1]]
def Q173 : Profile 4 := [[c0, c2, c1, c3], [c1, c0, c2, c3], [c2, c1, c0, c3], [c3, c1, c0, c2], [c3, c1, c0, c2]]
def Q174 : Profile 4 := [[c0, c2, c1, c3], [c1, c2, c0, c3], [c1, c3, c2, c0], [c2, c1, c3, c0], [c3, c2, c1, c0]]
def Q175 : Profile 4 := [[c0, c2, c1, c3], [c1, c3, c0, c2], [c2, c3, c0, c1], [c3, c0, c2, c1], [c3, c1, c2, c0]]
def Q176 : Profile 4 := [[c0, c2, c3, c1], [c0, c3, c2, c1], [c1, c0, c3, c2], [c3, c0, c2, c1], [c3, c1, c0, c2]]
def Q177 : Profile 4 := [[c0, c2, c3, c1], [c0, c3, c2, c1], [c1, c2, c0, c3], [c2, c0, c3, c1], [c3, c0, c2, c1]]
def Q178 : Profile 4 := [[c0, c2, c3, c1], [c0, c3, c2, c1], [c1, c3, c0, c2], [c2, c1, c3, c0], [c3, c2, c0, c1]]
def Q179 : Profile 4 := [[c0, c2, c3, c1], [c0, c3, c2, c1], [c2, c0, c3, c1], [c3, c0, c2, c1], [c3, c2, c0, c1]]
def Q180 : Profile 4 := [[c0, c2, c3, c1], [c1, c0, c3, c2], [c2, c1, c0, c3], [c3, c0, c1, c2], [c3, c0, c2, c1]]
def Q181 : Profile 4 := [[c0, c2, c3, c1], [c1, c2, c0, c3], [c2, c3, c0, c1], [c3, c0, c2, c1], [c3, c1, c2, c0]]
def Q182 : Profile 4 := [[c0, c3, c2, c1], [c0, c3, c2, c1], [c1, c0, c3, c2], [c3, c1, c0, c2], [c3, c2, c0, c1]]
def Q183 : Profile 4 := [[c0, c3, c2, c1], [c0, c3, c2, c1], [c1, c3, c0, c2], [c2, c3, c0, c1], [c3, c2, c0, c1]]
def Q184 : Profile 4 := [[c0, c3, c2, c1], [c0, c3, c2, c1], [c1, c3, c0, c2], [c3, c0, c1, c2], [c3, c1, c0, c2]]
def Q185 : Profile 4 := [[c0, c3, c2, c1], [c0, c3, c2, c1], [c2, c3, c0, c1], [c3, c0, c2, c1], [c3, c1, c2, c0]]
def Q186 : Profile 4 := [[c0, c3, c2, c1], [c1, c0, c2, c3], [c2, c0, c1, c3], [c2, c3, c0, c1], [c3, c1, c2, c0]]
def Q187 : Profile 4 := [[c0, c3, c2, c1], [c1, c0, c3, c2], [c1, c0, c3, c2], [c2, c0, c1, c3], [c2, c0, c3, c1]]
def Q188 : Profile 4 := [[c0, c3, c2, c1], [c1, c0, c3, c2], [c1, c3, c0, c2], [c2, c3, c0, c1], [c3, c1, c0, c2]]
def Q189 : Profile 4 := [[c0, c3, c2, c1], [c1, c0, c3, c2], [c1, c3, c0, c2], [c3, c0, c1, c2], [c3, c1, c0, c2]]
def Q190 : Profile 4 := [[c0, c3, c2, c1], [c1, c0, c3, c2], [c1, c3, c2, c0], [c3, c0, c1, c2], [c3, c2, c0, c1]]
def Q191 : Profile 4 := [[c0, c3, c2, c1], [c1, c0, c3, c2], [c1, c3, c2, c0], [c3, c1, c0, c2], [c3, c2, c1, c0]]
def Q192 : Profile 4 := [[c0, c3, c2, c1], [c1, c0, c3, c2], [c2, c0, c3, c1], [c3, c1, c0, c2], [c3, c2, c0, c1]]
def Q193 : Profile 4 := [[c0, c3, c2, c1], [c1, c0, c3, c2], [c2, c1, c3, c0], [c2, c3, c0, c1], [c3, c1, c0, c2]]
def Q194 : Profile 4 := [[c0, c3, c2, c1], [c1, c2, c0, c3], [c1, c3, c0, c2], [c2, c3, c0, c1], [c3, c1, c2, c0]]
def Q195 : Profile 4 := [[c0, c3, c2, c1], [c1, c3, c0, c2], [c2, c0, c3, c1], [c2, c1, c3, c0], [c3, c0, c2, c1]]
def Q196 : Profile 4 := [[c0, c3, c2, c1], [c1, c3, c0, c2], [c2, c0, c3, c1], [c2, c1, c3, c0], [c3, c2, c0, c1]]
def Q197 : Profile 4 := [[c0, c3, c2, c1], [c1, c3, c0, c2], [c2, c0, c3, c1], [c2, c3, c0, c1], [c3, c2, c0, c1]]
def Q198 : Profile 4 := [[c0, c3, c2, c1], [c1, c3, c2, c0], [c1, c3, c2, c0], [c2, c0, c3, c1], [c3, c2, c0, c1]]
def Q199 : Profile 4 := [[c0, c3, c2, c1], [c1, c3, c2, c0], [c2, c1, c3, c0], [c2, c3, c0, c1], [c3, c2, c1, c0]]
def Q200 : Profile 4 := [[c0, c3, c2, c1], [c2, c0, c1, c3], [c2, c3, c0, c1], [c3, c0, c1, c2], [c3, c2, c0, c1]]
def Q201 : Profile 4 := [[c0, c3, c2, c1], [c2, c0, c3, c1], [c2, c1, c3, c0], [c3, c2, c0, c1], [c3, c2, c0, c1]]
def Q202 : Profile 4 := [[c1, c0, c2, c3], [c1, c2, c0, c3], [c2, c1, c0, c3], [c2, c3, c0, c1], [c3, c1, c2, c0]]
def Q203 : Profile 4 := [[c1, c0, c2, c3], [c1, c3, c0, c2], [c2, c1, c0, c3], [c2, c1, c3, c0], [c3, c2, c0, c1]]
def Q204 : Profile 4 := [[c1, c0, c2, c3], [c1, c3, c2, c0], [c2, c1, c0, c3], [c2, c1, c3, c0], [c3, c2, c1, c0]]
def Q205 : Profile 4 := [[c1, c0, c2, c3], [c2, c0, c1, c3], [c2, c0, c3, c1], [c3, c0, c1, c2], [c3, c2, c0, c1]]
def Q206 : Profile 4 := [[c1, c0, c2, c3], [c2, c0, c1, c3], [c2, c1, c3, c0], [c3, c0, c1, c2], [c3, c1, c2, c0]]
def Q207 : Profile 4 := [[c1, c0, c3, c2], [c1, c2, c0, c3], [c2, c3, c0, c1], [c3, c1, c0, c2], [c3, c1, c2, c0]]
def Q208 : Profile 4 := [[c1, c0, c3, c2], [c1, c3, c0, c2], [c2, c0, c1, c3], [c2, c3, c0, c1], [c3, c1, c0, c2]]
def Q209 : Profile 4 := [[c1, c0, c3, c2], [c1, c3, c2, c0], [c2, c0, c3, c1], [c2, c3, c0, c1], [c3, c2, c1, c0]]
def Q210 : Profile 4 := [[c1, c0, c3, c2], [c1, c3, c2, c0], [c2, c1, c3, c0], [c3, c1, c0, c2], [c3, c2, c1, c0]]
def Q211 : Profile 4 := [[c1, c2, c0, c3], [c1, c2, c0, c3], [c2, c0, c1, c3], [c2, c3, c0, c1], [c3, c1, c2, c0]]
def Q212 : Profile 4 := [[c1, c2, c0, c3], [c1, c3, c0, c2], [c2, c0, c1, c3], [c2, c3, c0, c1], [c3, c1, c2, c0]]
def Q213 : Profile 4 := [[c1, c2, c0, c3], [c1, c3, c0, c2], [c2, c0, c3, c1], [c3, c0, c1, c2], [c3, c0, c2, c1]]
def Q214 : Profile 4 := [[c1, c2, c0, c3], [c2, c0, c3, c1], [c2, c3, c0, c1], [c3, c1, c2, c0], [c3, c2, c0, c1]]
def Q215 : Profile 4 := [[c1, c2, c0, c3], [c2, c1, c3, c0], [c2, c3, c0, c1], [c3, c1, c2, c0], [c3, c2, c0, c1]]
def Q216 : Profile 4 := [[c1, c2, c0, c3], [c2, c3, c0, c1], [c2, c3, c0, c1], [c3, c0, c2, c1], [c3, c1, c2, c0]]
def Q217 : Profile 4 := [[c1, c3, c0, c2], [c1, c3, c0, c2], [c2, c1, c3, c0], [c3, c0, c1, c2], [c3, c2, c0, c1]]
def Q218 : Profile 4 := [[c1, c3, c0, c2], [c1, c3, c2, c0], [c2, c1, c3, c0], [c3, c0, c1, c2], [c3, c2, c1, c0]]
def Q219 : Profile 4 := [[c1, c3, c2, c0], [c2, c0, c3, c1], [c2, c1, c3, c0], [c3, c2, c0, c1], [c3, c2, c1, c0]]

theorem validBallot_dec (b : Ballot 4) (h : (b.length == 4 && b.Nodup) = true) : ValidBallot 4 b := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact h

theorem validProfile_dec (P : Profile 4) (h : P.all (fun b => b.length == 4 && b.Nodup) = true) :
    ValidProfile 4 P := by
  intro b hb
  have h1 := List.all_eq_true.mp h b hb
  exact validBallot_dec b h1

theorem cw_dec (P : Profile 4) (x : Fin 4)
    (h : ([c0, c1, c2, c3].all (fun y => y == x || decide (2 * P.countP (fun b => prefers b x y) > P.length))) = true) :
    IsCondorcetWinner P x := by
  intro y hy
  have hmem : y ∈ [c0, c1, c2, c3] := by
    rcases fin4_cases y with rfl | rfl | rfl | rfl <;> simp
  have h1 := List.all_eq_true.mp h y hmem
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  rcases h1 with heq | hwin
  · exact False.elim (hy heq)
  · exact hwin

theorem vQ0 : ValidProfile 4 Q0 := validProfile_dec Q0 rfl
theorem vQ1 : ValidProfile 4 Q1 := validProfile_dec Q1 rfl
theorem vQ2 : ValidProfile 4 Q2 := validProfile_dec Q2 rfl
theorem vQ3 : ValidProfile 4 Q3 := validProfile_dec Q3 rfl
theorem vQ4 : ValidProfile 4 Q4 := validProfile_dec Q4 rfl
theorem vQ5 : ValidProfile 4 Q5 := validProfile_dec Q5 rfl
theorem vQ6 : ValidProfile 4 Q6 := validProfile_dec Q6 rfl
theorem vQ7 : ValidProfile 4 Q7 := validProfile_dec Q7 rfl
theorem vQ8 : ValidProfile 4 Q8 := validProfile_dec Q8 rfl
theorem vQ9 : ValidProfile 4 Q9 := validProfile_dec Q9 rfl
theorem vQ10 : ValidProfile 4 Q10 := validProfile_dec Q10 rfl
theorem vQ11 : ValidProfile 4 Q11 := validProfile_dec Q11 rfl
theorem vQ12 : ValidProfile 4 Q12 := validProfile_dec Q12 rfl
theorem vQ13 : ValidProfile 4 Q13 := validProfile_dec Q13 rfl
theorem vQ14 : ValidProfile 4 Q14 := validProfile_dec Q14 rfl
theorem vQ15 : ValidProfile 4 Q15 := validProfile_dec Q15 rfl
theorem vQ16 : ValidProfile 4 Q16 := validProfile_dec Q16 rfl
theorem vQ17 : ValidProfile 4 Q17 := validProfile_dec Q17 rfl
theorem vQ18 : ValidProfile 4 Q18 := validProfile_dec Q18 rfl
theorem vQ19 : ValidProfile 4 Q19 := validProfile_dec Q19 rfl
theorem vQ20 : ValidProfile 4 Q20 := validProfile_dec Q20 rfl
theorem vQ21 : ValidProfile 4 Q21 := validProfile_dec Q21 rfl
theorem vQ22 : ValidProfile 4 Q22 := validProfile_dec Q22 rfl
theorem vQ23 : ValidProfile 4 Q23 := validProfile_dec Q23 rfl
theorem vQ24 : ValidProfile 4 Q24 := validProfile_dec Q24 rfl
theorem vQ25 : ValidProfile 4 Q25 := validProfile_dec Q25 rfl
theorem vQ26 : ValidProfile 4 Q26 := validProfile_dec Q26 rfl
theorem vQ27 : ValidProfile 4 Q27 := validProfile_dec Q27 rfl
theorem vQ28 : ValidProfile 4 Q28 := validProfile_dec Q28 rfl
theorem vQ29 : ValidProfile 4 Q29 := validProfile_dec Q29 rfl
theorem vQ30 : ValidProfile 4 Q30 := validProfile_dec Q30 rfl
theorem vQ31 : ValidProfile 4 Q31 := validProfile_dec Q31 rfl
theorem vQ32 : ValidProfile 4 Q32 := validProfile_dec Q32 rfl
theorem vQ33 : ValidProfile 4 Q33 := validProfile_dec Q33 rfl
theorem vQ34 : ValidProfile 4 Q34 := validProfile_dec Q34 rfl
theorem vQ35 : ValidProfile 4 Q35 := validProfile_dec Q35 rfl
theorem vQ36 : ValidProfile 4 Q36 := validProfile_dec Q36 rfl
theorem vQ37 : ValidProfile 4 Q37 := validProfile_dec Q37 rfl
theorem vQ38 : ValidProfile 4 Q38 := validProfile_dec Q38 rfl
theorem vQ39 : ValidProfile 4 Q39 := validProfile_dec Q39 rfl
theorem vQ40 : ValidProfile 4 Q40 := validProfile_dec Q40 rfl
theorem vQ41 : ValidProfile 4 Q41 := validProfile_dec Q41 rfl
theorem vQ42 : ValidProfile 4 Q42 := validProfile_dec Q42 rfl
theorem vQ43 : ValidProfile 4 Q43 := validProfile_dec Q43 rfl
theorem vQ44 : ValidProfile 4 Q44 := validProfile_dec Q44 rfl
theorem vQ45 : ValidProfile 4 Q45 := validProfile_dec Q45 rfl
theorem vQ46 : ValidProfile 4 Q46 := validProfile_dec Q46 rfl
theorem vQ47 : ValidProfile 4 Q47 := validProfile_dec Q47 rfl
theorem vQ48 : ValidProfile 4 Q48 := validProfile_dec Q48 rfl
theorem vQ49 : ValidProfile 4 Q49 := validProfile_dec Q49 rfl
theorem vQ50 : ValidProfile 4 Q50 := validProfile_dec Q50 rfl
theorem vQ51 : ValidProfile 4 Q51 := validProfile_dec Q51 rfl
theorem vQ52 : ValidProfile 4 Q52 := validProfile_dec Q52 rfl
theorem vQ53 : ValidProfile 4 Q53 := validProfile_dec Q53 rfl
theorem vQ54 : ValidProfile 4 Q54 := validProfile_dec Q54 rfl
theorem vQ55 : ValidProfile 4 Q55 := validProfile_dec Q55 rfl
theorem vQ56 : ValidProfile 4 Q56 := validProfile_dec Q56 rfl
theorem vQ57 : ValidProfile 4 Q57 := validProfile_dec Q57 rfl
theorem vQ58 : ValidProfile 4 Q58 := validProfile_dec Q58 rfl
theorem vQ59 : ValidProfile 4 Q59 := validProfile_dec Q59 rfl
theorem vQ60 : ValidProfile 4 Q60 := validProfile_dec Q60 rfl
theorem vQ61 : ValidProfile 4 Q61 := validProfile_dec Q61 rfl
theorem vQ62 : ValidProfile 4 Q62 := validProfile_dec Q62 rfl
theorem vQ63 : ValidProfile 4 Q63 := validProfile_dec Q63 rfl
theorem vQ64 : ValidProfile 4 Q64 := validProfile_dec Q64 rfl
theorem vQ65 : ValidProfile 4 Q65 := validProfile_dec Q65 rfl
theorem vQ66 : ValidProfile 4 Q66 := validProfile_dec Q66 rfl
theorem vQ67 : ValidProfile 4 Q67 := validProfile_dec Q67 rfl
theorem vQ68 : ValidProfile 4 Q68 := validProfile_dec Q68 rfl
theorem vQ69 : ValidProfile 4 Q69 := validProfile_dec Q69 rfl
theorem vQ70 : ValidProfile 4 Q70 := validProfile_dec Q70 rfl
theorem vQ71 : ValidProfile 4 Q71 := validProfile_dec Q71 rfl
theorem vQ72 : ValidProfile 4 Q72 := validProfile_dec Q72 rfl
theorem vQ73 : ValidProfile 4 Q73 := validProfile_dec Q73 rfl
theorem vQ74 : ValidProfile 4 Q74 := validProfile_dec Q74 rfl
theorem vQ75 : ValidProfile 4 Q75 := validProfile_dec Q75 rfl
theorem vQ76 : ValidProfile 4 Q76 := validProfile_dec Q76 rfl
theorem vQ77 : ValidProfile 4 Q77 := validProfile_dec Q77 rfl
theorem vQ78 : ValidProfile 4 Q78 := validProfile_dec Q78 rfl
theorem vQ79 : ValidProfile 4 Q79 := validProfile_dec Q79 rfl
theorem vQ80 : ValidProfile 4 Q80 := validProfile_dec Q80 rfl
theorem vQ81 : ValidProfile 4 Q81 := validProfile_dec Q81 rfl
theorem vQ82 : ValidProfile 4 Q82 := validProfile_dec Q82 rfl
theorem vQ83 : ValidProfile 4 Q83 := validProfile_dec Q83 rfl
theorem vQ84 : ValidProfile 4 Q84 := validProfile_dec Q84 rfl
theorem vQ85 : ValidProfile 4 Q85 := validProfile_dec Q85 rfl
theorem vQ86 : ValidProfile 4 Q86 := validProfile_dec Q86 rfl
theorem vQ87 : ValidProfile 4 Q87 := validProfile_dec Q87 rfl
theorem vQ88 : ValidProfile 4 Q88 := validProfile_dec Q88 rfl
theorem vQ89 : ValidProfile 4 Q89 := validProfile_dec Q89 rfl
theorem vQ90 : ValidProfile 4 Q90 := validProfile_dec Q90 rfl
theorem vQ91 : ValidProfile 4 Q91 := validProfile_dec Q91 rfl
theorem vQ92 : ValidProfile 4 Q92 := validProfile_dec Q92 rfl
theorem vQ93 : ValidProfile 4 Q93 := validProfile_dec Q93 rfl
theorem vQ94 : ValidProfile 4 Q94 := validProfile_dec Q94 rfl
theorem vQ95 : ValidProfile 4 Q95 := validProfile_dec Q95 rfl
theorem vQ96 : ValidProfile 4 Q96 := validProfile_dec Q96 rfl
theorem vQ97 : ValidProfile 4 Q97 := validProfile_dec Q97 rfl
theorem vQ98 : ValidProfile 4 Q98 := validProfile_dec Q98 rfl
theorem vQ99 : ValidProfile 4 Q99 := validProfile_dec Q99 rfl
theorem vQ100 : ValidProfile 4 Q100 := validProfile_dec Q100 rfl
theorem vQ101 : ValidProfile 4 Q101 := validProfile_dec Q101 rfl
theorem vQ102 : ValidProfile 4 Q102 := validProfile_dec Q102 rfl
theorem vQ103 : ValidProfile 4 Q103 := validProfile_dec Q103 rfl
theorem vQ104 : ValidProfile 4 Q104 := validProfile_dec Q104 rfl
theorem vQ105 : ValidProfile 4 Q105 := validProfile_dec Q105 rfl
theorem vQ106 : ValidProfile 4 Q106 := validProfile_dec Q106 rfl
theorem vQ107 : ValidProfile 4 Q107 := validProfile_dec Q107 rfl
theorem vQ108 : ValidProfile 4 Q108 := validProfile_dec Q108 rfl
theorem vQ109 : ValidProfile 4 Q109 := validProfile_dec Q109 rfl
theorem vQ110 : ValidProfile 4 Q110 := validProfile_dec Q110 rfl
theorem vQ111 : ValidProfile 4 Q111 := validProfile_dec Q111 rfl
theorem vQ112 : ValidProfile 4 Q112 := validProfile_dec Q112 rfl
theorem vQ113 : ValidProfile 4 Q113 := validProfile_dec Q113 rfl
theorem vQ114 : ValidProfile 4 Q114 := validProfile_dec Q114 rfl
theorem vQ115 : ValidProfile 4 Q115 := validProfile_dec Q115 rfl
theorem vQ116 : ValidProfile 4 Q116 := validProfile_dec Q116 rfl
theorem vQ117 : ValidProfile 4 Q117 := validProfile_dec Q117 rfl
theorem vQ118 : ValidProfile 4 Q118 := validProfile_dec Q118 rfl
theorem vQ119 : ValidProfile 4 Q119 := validProfile_dec Q119 rfl
theorem vQ120 : ValidProfile 4 Q120 := validProfile_dec Q120 rfl
theorem vQ121 : ValidProfile 4 Q121 := validProfile_dec Q121 rfl
theorem vQ122 : ValidProfile 4 Q122 := validProfile_dec Q122 rfl
theorem vQ123 : ValidProfile 4 Q123 := validProfile_dec Q123 rfl
theorem vQ124 : ValidProfile 4 Q124 := validProfile_dec Q124 rfl
theorem vQ125 : ValidProfile 4 Q125 := validProfile_dec Q125 rfl
theorem vQ126 : ValidProfile 4 Q126 := validProfile_dec Q126 rfl
theorem vQ127 : ValidProfile 4 Q127 := validProfile_dec Q127 rfl
theorem vQ128 : ValidProfile 4 Q128 := validProfile_dec Q128 rfl
theorem vQ129 : ValidProfile 4 Q129 := validProfile_dec Q129 rfl
theorem vQ130 : ValidProfile 4 Q130 := validProfile_dec Q130 rfl
theorem vQ131 : ValidProfile 4 Q131 := validProfile_dec Q131 rfl
theorem vQ132 : ValidProfile 4 Q132 := validProfile_dec Q132 rfl
theorem vQ133 : ValidProfile 4 Q133 := validProfile_dec Q133 rfl
theorem vQ134 : ValidProfile 4 Q134 := validProfile_dec Q134 rfl
theorem vQ135 : ValidProfile 4 Q135 := validProfile_dec Q135 rfl
theorem vQ136 : ValidProfile 4 Q136 := validProfile_dec Q136 rfl
theorem vQ137 : ValidProfile 4 Q137 := validProfile_dec Q137 rfl
theorem vQ138 : ValidProfile 4 Q138 := validProfile_dec Q138 rfl
theorem vQ139 : ValidProfile 4 Q139 := validProfile_dec Q139 rfl
theorem vQ140 : ValidProfile 4 Q140 := validProfile_dec Q140 rfl
theorem vQ141 : ValidProfile 4 Q141 := validProfile_dec Q141 rfl
theorem vQ142 : ValidProfile 4 Q142 := validProfile_dec Q142 rfl
theorem vQ143 : ValidProfile 4 Q143 := validProfile_dec Q143 rfl
theorem vQ144 : ValidProfile 4 Q144 := validProfile_dec Q144 rfl
theorem vQ145 : ValidProfile 4 Q145 := validProfile_dec Q145 rfl
theorem vQ146 : ValidProfile 4 Q146 := validProfile_dec Q146 rfl
theorem vQ147 : ValidProfile 4 Q147 := validProfile_dec Q147 rfl
theorem vQ148 : ValidProfile 4 Q148 := validProfile_dec Q148 rfl
theorem vQ149 : ValidProfile 4 Q149 := validProfile_dec Q149 rfl
theorem vQ150 : ValidProfile 4 Q150 := validProfile_dec Q150 rfl
theorem vQ151 : ValidProfile 4 Q151 := validProfile_dec Q151 rfl
theorem vQ152 : ValidProfile 4 Q152 := validProfile_dec Q152 rfl
theorem vQ153 : ValidProfile 4 Q153 := validProfile_dec Q153 rfl
theorem vQ154 : ValidProfile 4 Q154 := validProfile_dec Q154 rfl
theorem vQ155 : ValidProfile 4 Q155 := validProfile_dec Q155 rfl
theorem vQ156 : ValidProfile 4 Q156 := validProfile_dec Q156 rfl
theorem vQ157 : ValidProfile 4 Q157 := validProfile_dec Q157 rfl
theorem vQ158 : ValidProfile 4 Q158 := validProfile_dec Q158 rfl
theorem vQ159 : ValidProfile 4 Q159 := validProfile_dec Q159 rfl
theorem vQ160 : ValidProfile 4 Q160 := validProfile_dec Q160 rfl
theorem vQ161 : ValidProfile 4 Q161 := validProfile_dec Q161 rfl
theorem vQ162 : ValidProfile 4 Q162 := validProfile_dec Q162 rfl
theorem vQ163 : ValidProfile 4 Q163 := validProfile_dec Q163 rfl
theorem vQ164 : ValidProfile 4 Q164 := validProfile_dec Q164 rfl
theorem vQ165 : ValidProfile 4 Q165 := validProfile_dec Q165 rfl
theorem vQ166 : ValidProfile 4 Q166 := validProfile_dec Q166 rfl
theorem vQ167 : ValidProfile 4 Q167 := validProfile_dec Q167 rfl
theorem vQ168 : ValidProfile 4 Q168 := validProfile_dec Q168 rfl
theorem vQ169 : ValidProfile 4 Q169 := validProfile_dec Q169 rfl
theorem vQ170 : ValidProfile 4 Q170 := validProfile_dec Q170 rfl
theorem vQ171 : ValidProfile 4 Q171 := validProfile_dec Q171 rfl
theorem vQ172 : ValidProfile 4 Q172 := validProfile_dec Q172 rfl
theorem vQ173 : ValidProfile 4 Q173 := validProfile_dec Q173 rfl
theorem vQ174 : ValidProfile 4 Q174 := validProfile_dec Q174 rfl
theorem vQ175 : ValidProfile 4 Q175 := validProfile_dec Q175 rfl
theorem vQ176 : ValidProfile 4 Q176 := validProfile_dec Q176 rfl
theorem vQ177 : ValidProfile 4 Q177 := validProfile_dec Q177 rfl
theorem vQ178 : ValidProfile 4 Q178 := validProfile_dec Q178 rfl
theorem vQ179 : ValidProfile 4 Q179 := validProfile_dec Q179 rfl
theorem vQ180 : ValidProfile 4 Q180 := validProfile_dec Q180 rfl
theorem vQ181 : ValidProfile 4 Q181 := validProfile_dec Q181 rfl
theorem vQ182 : ValidProfile 4 Q182 := validProfile_dec Q182 rfl
theorem vQ183 : ValidProfile 4 Q183 := validProfile_dec Q183 rfl
theorem vQ184 : ValidProfile 4 Q184 := validProfile_dec Q184 rfl
theorem vQ185 : ValidProfile 4 Q185 := validProfile_dec Q185 rfl
theorem vQ186 : ValidProfile 4 Q186 := validProfile_dec Q186 rfl
theorem vQ187 : ValidProfile 4 Q187 := validProfile_dec Q187 rfl
theorem vQ188 : ValidProfile 4 Q188 := validProfile_dec Q188 rfl
theorem vQ189 : ValidProfile 4 Q189 := validProfile_dec Q189 rfl
theorem vQ190 : ValidProfile 4 Q190 := validProfile_dec Q190 rfl
theorem vQ191 : ValidProfile 4 Q191 := validProfile_dec Q191 rfl
theorem vQ192 : ValidProfile 4 Q192 := validProfile_dec Q192 rfl
theorem vQ193 : ValidProfile 4 Q193 := validProfile_dec Q193 rfl
theorem vQ194 : ValidProfile 4 Q194 := validProfile_dec Q194 rfl
theorem vQ195 : ValidProfile 4 Q195 := validProfile_dec Q195 rfl
theorem vQ196 : ValidProfile 4 Q196 := validProfile_dec Q196 rfl
theorem vQ197 : ValidProfile 4 Q197 := validProfile_dec Q197 rfl
theorem vQ198 : ValidProfile 4 Q198 := validProfile_dec Q198 rfl
theorem vQ199 : ValidProfile 4 Q199 := validProfile_dec Q199 rfl
theorem vQ200 : ValidProfile 4 Q200 := validProfile_dec Q200 rfl
theorem vQ201 : ValidProfile 4 Q201 := validProfile_dec Q201 rfl
theorem vQ202 : ValidProfile 4 Q202 := validProfile_dec Q202 rfl
theorem vQ203 : ValidProfile 4 Q203 := validProfile_dec Q203 rfl
theorem vQ204 : ValidProfile 4 Q204 := validProfile_dec Q204 rfl
theorem vQ205 : ValidProfile 4 Q205 := validProfile_dec Q205 rfl
theorem vQ206 : ValidProfile 4 Q206 := validProfile_dec Q206 rfl
theorem vQ207 : ValidProfile 4 Q207 := validProfile_dec Q207 rfl
theorem vQ208 : ValidProfile 4 Q208 := validProfile_dec Q208 rfl
theorem vQ209 : ValidProfile 4 Q209 := validProfile_dec Q209 rfl
theorem vQ210 : ValidProfile 4 Q210 := validProfile_dec Q210 rfl
theorem vQ211 : ValidProfile 4 Q211 := validProfile_dec Q211 rfl
theorem vQ212 : ValidProfile 4 Q212 := validProfile_dec Q212 rfl
theorem vQ213 : ValidProfile 4 Q213 := validProfile_dec Q213 rfl
theorem vQ214 : ValidProfile 4 Q214 := validProfile_dec Q214 rfl
theorem vQ215 : ValidProfile 4 Q215 := validProfile_dec Q215 rfl
theorem vQ216 : ValidProfile 4 Q216 := validProfile_dec Q216 rfl
theorem vQ217 : ValidProfile 4 Q217 := validProfile_dec Q217 rfl
theorem vQ218 : ValidProfile 4 Q218 := validProfile_dec Q218 rfl
theorem vQ219 : ValidProfile 4 Q219 := validProfile_dec Q219 rfl

theorem cwQ0 : IsCondorcetWinner Q0 c0 := cw_dec Q0 c0 rfl
theorem cwQ1 : IsCondorcetWinner Q1 c0 := cw_dec Q1 c0 rfl
theorem cwQ2 : IsCondorcetWinner Q2 c0 := cw_dec Q2 c0 rfl
theorem cwQ3 : IsCondorcetWinner Q3 c1 := cw_dec Q3 c1 rfl
theorem cwQ4 : IsCondorcetWinner Q4 c1 := cw_dec Q4 c1 rfl
theorem cwQ5 : IsCondorcetWinner Q5 c2 := cw_dec Q5 c2 rfl
theorem cwQ6 : IsCondorcetWinner Q6 c2 := cw_dec Q6 c2 rfl
theorem cwQ7 : IsCondorcetWinner Q7 c3 := cw_dec Q7 c3 rfl
theorem cwQ8 : IsCondorcetWinner Q8 c3 := cw_dec Q8 c3 rfl
theorem cwQ9 : IsCondorcetWinner Q9 c0 := cw_dec Q9 c0 rfl
theorem cwQ15 : IsCondorcetWinner Q15 c0 := cw_dec Q15 c0 rfl
theorem cwQ18 : IsCondorcetWinner Q18 c0 := cw_dec Q18 c0 rfl
theorem cwQ24 : IsCondorcetWinner Q24 c1 := cw_dec Q24 c1 rfl
theorem cwQ31 : IsCondorcetWinner Q31 c1 := cw_dec Q31 c1 rfl
theorem cwQ34 : IsCondorcetWinner Q34 c2 := cw_dec Q34 c2 rfl
theorem cwQ36 : IsCondorcetWinner Q36 c2 := cw_dec Q36 c2 rfl
theorem cwQ39 : IsCondorcetWinner Q39 c2 := cw_dec Q39 c2 rfl
theorem cwQ41 : IsCondorcetWinner Q41 c3 := cw_dec Q41 c3 rfl
theorem cwQ42 : IsCondorcetWinner Q42 c3 := cw_dec Q42 c3 rfl
theorem cwQ43 : IsCondorcetWinner Q43 c0 := cw_dec Q43 c0 rfl
theorem cwQ44 : IsCondorcetWinner Q44 c0 := cw_dec Q44 c0 rfl
theorem cwQ45 : IsCondorcetWinner Q45 c1 := cw_dec Q45 c1 rfl
theorem cwQ46 : IsCondorcetWinner Q46 c1 := cw_dec Q46 c1 rfl
theorem cwQ49 : IsCondorcetWinner Q49 c2 := cw_dec Q49 c2 rfl
theorem cwQ51 : IsCondorcetWinner Q51 c0 := cw_dec Q51 c0 rfl
theorem cwQ52 : IsCondorcetWinner Q52 c0 := cw_dec Q52 c0 rfl
theorem cwQ53 : IsCondorcetWinner Q53 c0 := cw_dec Q53 c0 rfl
theorem cwQ55 : IsCondorcetWinner Q55 c1 := cw_dec Q55 c1 rfl
theorem cwQ56 : IsCondorcetWinner Q56 c3 := cw_dec Q56 c3 rfl
theorem cwQ57 : IsCondorcetWinner Q57 c3 := cw_dec Q57 c3 rfl
theorem cwQ58 : IsCondorcetWinner Q58 c0 := cw_dec Q58 c0 rfl
theorem cwQ59 : IsCondorcetWinner Q59 c0 := cw_dec Q59 c0 rfl
theorem cwQ60 : IsCondorcetWinner Q60 c1 := cw_dec Q60 c1 rfl
theorem cwQ62 : IsCondorcetWinner Q62 c1 := cw_dec Q62 c1 rfl
theorem cwQ63 : IsCondorcetWinner Q63 c2 := cw_dec Q63 c2 rfl
theorem cwQ64 : IsCondorcetWinner Q64 c3 := cw_dec Q64 c3 rfl
theorem cwQ65 : IsCondorcetWinner Q65 c3 := cw_dec Q65 c3 rfl
theorem cwQ66 : IsCondorcetWinner Q66 c3 := cw_dec Q66 c3 rfl
theorem cwQ67 : IsCondorcetWinner Q67 c0 := cw_dec Q67 c0 rfl
theorem cwQ68 : IsCondorcetWinner Q68 c0 := cw_dec Q68 c0 rfl
theorem cwQ69 : IsCondorcetWinner Q69 c0 := cw_dec Q69 c0 rfl
theorem cwQ71 : IsCondorcetWinner Q71 c2 := cw_dec Q71 c2 rfl
theorem cwQ73 : IsCondorcetWinner Q73 c0 := cw_dec Q73 c0 rfl
theorem cwQ74 : IsCondorcetWinner Q74 c1 := cw_dec Q74 c1 rfl
theorem cwQ75 : IsCondorcetWinner Q75 c1 := cw_dec Q75 c1 rfl
theorem cwQ76 : IsCondorcetWinner Q76 c1 := cw_dec Q76 c1 rfl
theorem cwQ77 : IsCondorcetWinner Q77 c2 := cw_dec Q77 c2 rfl
theorem cwQ78 : IsCondorcetWinner Q78 c1 := cw_dec Q78 c1 rfl
theorem cwQ79 : IsCondorcetWinner Q79 c3 := cw_dec Q79 c3 rfl
theorem cwQ80 : IsCondorcetWinner Q80 c2 := cw_dec Q80 c2 rfl
theorem cwQ81 : IsCondorcetWinner Q81 c2 := cw_dec Q81 c2 rfl
theorem cwQ83 : IsCondorcetWinner Q83 c2 := cw_dec Q83 c2 rfl
theorem cwQ84 : IsCondorcetWinner Q84 c2 := cw_dec Q84 c2 rfl
theorem cwQ86 : IsCondorcetWinner Q86 c3 := cw_dec Q86 c3 rfl
theorem cwQ88 : IsCondorcetWinner Q88 c2 := cw_dec Q88 c2 rfl
theorem cwQ89 : IsCondorcetWinner Q89 c2 := cw_dec Q89 c2 rfl
theorem cwQ90 : IsCondorcetWinner Q90 c3 := cw_dec Q90 c3 rfl
theorem cwQ91 : IsCondorcetWinner Q91 c3 := cw_dec Q91 c3 rfl
theorem cwQ103 : IsCondorcetWinner Q103 c0 := cw_dec Q103 c0 rfl
theorem cwQ104 : IsCondorcetWinner Q104 c0 := cw_dec Q104 c0 rfl
theorem cwQ105 : IsCondorcetWinner Q105 c0 := cw_dec Q105 c0 rfl
theorem cwQ106 : IsCondorcetWinner Q106 c1 := cw_dec Q106 c1 rfl
theorem cwQ107 : IsCondorcetWinner Q107 c0 := cw_dec Q107 c0 rfl
theorem cwQ108 : IsCondorcetWinner Q108 c0 := cw_dec Q108 c0 rfl
theorem cwQ109 : IsCondorcetWinner Q109 c0 := cw_dec Q109 c0 rfl
theorem cwQ110 : IsCondorcetWinner Q110 c0 := cw_dec Q110 c0 rfl
theorem cwQ111 : IsCondorcetWinner Q111 c3 := cw_dec Q111 c3 rfl
theorem cwQ112 : IsCondorcetWinner Q112 c1 := cw_dec Q112 c1 rfl
theorem cwQ113 : IsCondorcetWinner Q113 c0 := cw_dec Q113 c0 rfl
theorem cwQ114 : IsCondorcetWinner Q114 c0 := cw_dec Q114 c0 rfl
theorem cwQ115 : IsCondorcetWinner Q115 c1 := cw_dec Q115 c1 rfl
theorem cwQ116 : IsCondorcetWinner Q116 c1 := cw_dec Q116 c1 rfl
theorem cwQ117 : IsCondorcetWinner Q117 c3 := cw_dec Q117 c3 rfl
theorem cwQ118 : IsCondorcetWinner Q118 c2 := cw_dec Q118 c2 rfl
theorem cwQ119 : IsCondorcetWinner Q119 c1 := cw_dec Q119 c1 rfl
theorem cwQ120 : IsCondorcetWinner Q120 c1 := cw_dec Q120 c1 rfl
theorem cwQ121 : IsCondorcetWinner Q121 c2 := cw_dec Q121 c2 rfl
theorem cwQ122 : IsCondorcetWinner Q122 c2 := cw_dec Q122 c2 rfl
theorem cwQ123 : IsCondorcetWinner Q123 c3 := cw_dec Q123 c3 rfl
theorem cwQ124 : IsCondorcetWinner Q124 c3 := cw_dec Q124 c3 rfl
theorem cwQ125 : IsCondorcetWinner Q125 c2 := cw_dec Q125 c2 rfl
theorem cwQ126 : IsCondorcetWinner Q126 c2 := cw_dec Q126 c2 rfl
theorem cwQ127 : IsCondorcetWinner Q127 c0 := cw_dec Q127 c0 rfl
theorem cwQ128 : IsCondorcetWinner Q128 c1 := cw_dec Q128 c1 rfl
theorem cwQ129 : IsCondorcetWinner Q129 c0 := cw_dec Q129 c0 rfl
theorem cwQ130 : IsCondorcetWinner Q130 c2 := cw_dec Q130 c2 rfl
theorem cwQ131 : IsCondorcetWinner Q131 c1 := cw_dec Q131 c1 rfl
theorem cwQ132 : IsCondorcetWinner Q132 c0 := cw_dec Q132 c0 rfl
theorem cwQ133 : IsCondorcetWinner Q133 c1 := cw_dec Q133 c1 rfl
theorem cwQ134 : IsCondorcetWinner Q134 c1 := cw_dec Q134 c1 rfl
theorem cwQ135 : IsCondorcetWinner Q135 c0 := cw_dec Q135 c0 rfl
theorem cwQ136 : IsCondorcetWinner Q136 c1 := cw_dec Q136 c1 rfl
theorem cwQ137 : IsCondorcetWinner Q137 c1 := cw_dec Q137 c1 rfl
theorem cwQ138 : IsCondorcetWinner Q138 c2 := cw_dec Q138 c2 rfl
theorem cwQ139 : IsCondorcetWinner Q139 c1 := cw_dec Q139 c1 rfl
theorem cwQ140 : IsCondorcetWinner Q140 c0 := cw_dec Q140 c0 rfl
theorem cwQ141 : IsCondorcetWinner Q141 c1 := cw_dec Q141 c1 rfl
theorem cwQ142 : IsCondorcetWinner Q142 c1 := cw_dec Q142 c1 rfl
theorem cwQ143 : IsCondorcetWinner Q143 c2 := cw_dec Q143 c2 rfl
theorem cwQ144 : IsCondorcetWinner Q144 c2 := cw_dec Q144 c2 rfl
theorem cwQ145 : IsCondorcetWinner Q145 c2 := cw_dec Q145 c2 rfl
theorem cwQ146 : IsCondorcetWinner Q146 c0 := cw_dec Q146 c0 rfl
theorem cwQ147 : IsCondorcetWinner Q147 c1 := cw_dec Q147 c1 rfl
theorem cwQ148 : IsCondorcetWinner Q148 c0 := cw_dec Q148 c0 rfl
theorem cwQ149 : IsCondorcetWinner Q149 c1 := cw_dec Q149 c1 rfl
theorem cwQ150 : IsCondorcetWinner Q150 c0 := cw_dec Q150 c0 rfl
theorem cwQ151 : IsCondorcetWinner Q151 c1 := cw_dec Q151 c1 rfl
theorem cwQ152 : IsCondorcetWinner Q152 c1 := cw_dec Q152 c1 rfl
theorem cwQ153 : IsCondorcetWinner Q153 c3 := cw_dec Q153 c3 rfl
theorem cwQ154 : IsCondorcetWinner Q154 c3 := cw_dec Q154 c3 rfl
theorem cwQ155 : IsCondorcetWinner Q155 c1 := cw_dec Q155 c1 rfl
theorem cwQ156 : IsCondorcetWinner Q156 c2 := cw_dec Q156 c2 rfl
theorem cwQ157 : IsCondorcetWinner Q157 c2 := cw_dec Q157 c2 rfl
theorem cwQ158 : IsCondorcetWinner Q158 c2 := cw_dec Q158 c2 rfl
theorem cwQ159 : IsCondorcetWinner Q159 c1 := cw_dec Q159 c1 rfl
theorem cwQ160 : IsCondorcetWinner Q160 c0 := cw_dec Q160 c0 rfl
theorem cwQ161 : IsCondorcetWinner Q161 c2 := cw_dec Q161 c2 rfl
theorem cwQ162 : IsCondorcetWinner Q162 c0 := cw_dec Q162 c0 rfl
theorem cwQ163 : IsCondorcetWinner Q163 c1 := cw_dec Q163 c1 rfl
theorem cwQ164 : IsCondorcetWinner Q164 c2 := cw_dec Q164 c2 rfl
theorem cwQ165 : IsCondorcetWinner Q165 c2 := cw_dec Q165 c2 rfl
theorem cwQ166 : IsCondorcetWinner Q166 c2 := cw_dec Q166 c2 rfl
theorem cwQ167 : IsCondorcetWinner Q167 c0 := cw_dec Q167 c0 rfl
theorem cwQ168 : IsCondorcetWinner Q168 c2 := cw_dec Q168 c2 rfl
theorem cwQ169 : IsCondorcetWinner Q169 c2 := cw_dec Q169 c2 rfl
theorem cwQ170 : IsCondorcetWinner Q170 c2 := cw_dec Q170 c2 rfl
theorem cwQ171 : IsCondorcetWinner Q171 c0 := cw_dec Q171 c0 rfl
theorem cwQ172 : IsCondorcetWinner Q172 c0 := cw_dec Q172 c0 rfl
theorem cwQ173 : IsCondorcetWinner Q173 c1 := cw_dec Q173 c1 rfl
theorem cwQ174 : IsCondorcetWinner Q174 c2 := cw_dec Q174 c2 rfl
theorem cwQ175 : IsCondorcetWinner Q175 c3 := cw_dec Q175 c3 rfl
theorem cwQ176 : IsCondorcetWinner Q176 c0 := cw_dec Q176 c0 rfl
theorem cwQ177 : IsCondorcetWinner Q177 c0 := cw_dec Q177 c0 rfl
theorem cwQ178 : IsCondorcetWinner Q178 c3 := cw_dec Q178 c3 rfl
theorem cwQ179 : IsCondorcetWinner Q179 c0 := cw_dec Q179 c0 rfl
theorem cwQ180 : IsCondorcetWinner Q180 c0 := cw_dec Q180 c0 rfl
theorem cwQ181 : IsCondorcetWinner Q181 c2 := cw_dec Q181 c2 rfl
theorem cwQ182 : IsCondorcetWinner Q182 c0 := cw_dec Q182 c0 rfl
theorem cwQ183 : IsCondorcetWinner Q183 c3 := cw_dec Q183 c3 rfl
theorem cwQ184 : IsCondorcetWinner Q184 c3 := cw_dec Q184 c3 rfl
theorem cwQ185 : IsCondorcetWinner Q185 c3 := cw_dec Q185 c3 rfl
theorem cwQ186 : IsCondorcetWinner Q186 c2 := cw_dec Q186 c2 rfl
theorem cwQ187 : IsCondorcetWinner Q187 c0 := cw_dec Q187 c0 rfl
theorem cwQ188 : IsCondorcetWinner Q188 c3 := cw_dec Q188 c3 rfl
theorem cwQ189 : IsCondorcetWinner Q189 c3 := cw_dec Q189 c3 rfl
theorem cwQ190 : IsCondorcetWinner Q190 c3 := cw_dec Q190 c3 rfl
theorem cwQ191 : IsCondorcetWinner Q191 c3 := cw_dec Q191 c3 rfl
theorem cwQ192 : IsCondorcetWinner Q192 c0 := cw_dec Q192 c0 rfl
theorem cwQ193 : IsCondorcetWinner Q193 c3 := cw_dec Q193 c3 rfl
theorem cwQ194 : IsCondorcetWinner Q194 c3 := cw_dec Q194 c3 rfl
theorem cwQ195 : IsCondorcetWinner Q195 c3 := cw_dec Q195 c3 rfl
theorem cwQ196 : IsCondorcetWinner Q196 c3 := cw_dec Q196 c3 rfl
theorem cwQ197 : IsCondorcetWinner Q197 c3 := cw_dec Q197 c3 rfl
theorem cwQ198 : IsCondorcetWinner Q198 c3 := cw_dec Q198 c3 rfl
theorem cwQ199 : IsCondorcetWinner Q199 c3 := cw_dec Q199 c3 rfl
theorem cwQ200 : IsCondorcetWinner Q200 c3 := cw_dec Q200 c3 rfl
theorem cwQ201 : IsCondorcetWinner Q201 c3 := cw_dec Q201 c3 rfl
theorem cwQ202 : IsCondorcetWinner Q202 c1 := cw_dec Q202 c1 rfl
theorem cwQ203 : IsCondorcetWinner Q203 c2 := cw_dec Q203 c2 rfl
theorem cwQ204 : IsCondorcetWinner Q204 c2 := cw_dec Q204 c2 rfl
theorem cwQ205 : IsCondorcetWinner Q205 c2 := cw_dec Q205 c2 rfl
theorem cwQ206 : IsCondorcetWinner Q206 c1 := cw_dec Q206 c1 rfl
theorem cwQ207 : IsCondorcetWinner Q207 c3 := cw_dec Q207 c3 rfl
theorem cwQ208 : IsCondorcetWinner Q208 c1 := cw_dec Q208 c1 rfl
theorem cwQ209 : IsCondorcetWinner Q209 c3 := cw_dec Q209 c3 rfl
theorem cwQ210 : IsCondorcetWinner Q210 c1 := cw_dec Q210 c1 rfl
theorem cwQ211 : IsCondorcetWinner Q211 c1 := cw_dec Q211 c1 rfl
theorem cwQ212 : IsCondorcetWinner Q212 c1 := cw_dec Q212 c1 rfl
theorem cwQ213 : IsCondorcetWinner Q213 c3 := cw_dec Q213 c3 rfl
theorem cwQ214 : IsCondorcetWinner Q214 c2 := cw_dec Q214 c2 rfl
theorem cwQ215 : IsCondorcetWinner Q215 c2 := cw_dec Q215 c2 rfl
theorem cwQ216 : IsCondorcetWinner Q216 c2 := cw_dec Q216 c2 rfl
theorem cwQ217 : IsCondorcetWinner Q217 c1 := cw_dec Q217 c1 rfl
theorem cwQ218 : IsCondorcetWinner Q218 c1 := cw_dec Q218 c1 rfl
theorem cwQ219 : IsCondorcetWinner Q219 c3 := cw_dec Q219 c3 rfl

theorem T0 : Triple Q6 Q72 Q99 :=
  ⟨vQ6, vQ72, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T1 : Triple Q38 Q82 Q215 :=
  ⟨vQ38, vQ82, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T2 : Triple Q14 Q20 Q96 :=
  ⟨vQ14, vQ20, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T3 : Triple Q21 Q85 Q196 :=
  ⟨vQ21, vQ85, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T4 : Triple Q12 Q82 Q136 :=
  ⟨vQ12, vQ82, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T5 : Triple Q37 Q47 Q134 :=
  ⟨vQ37, vQ47, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T6 : Triple Q12 Q72 Q126 :=
  ⟨vQ12, vQ72, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T7 : Triple Q11 Q50 Q107 :=
  ⟨vQ11, vQ50, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T8 : Triple Q5 Q47 Q94 :=
  ⟨vQ5, vQ47, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T9 : Triple Q1 Q47 Q93 :=
  ⟨vQ1, vQ47, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T10 : Triple Q32 Q61 Q168 :=
  ⟨vQ32, vQ61, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T11 : Triple Q25 Q87 Q204 :=
  ⟨vQ25, vQ87, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T12 : Triple Q21 Q61 Q160 :=
  ⟨vQ21, vQ61, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T13 : Triple Q26 Q82 Q207 :=
  ⟨vQ26, vQ82, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T14 : Triple Q25 Q47 Q128 :=
  ⟨vQ25, vQ47, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T15 : Triple Q38 Q50 Q145 :=
  ⟨vQ38, vQ50, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T16 : Triple Q29 Q70 Q188 :=
  ⟨vQ29, vQ70, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T17 : Triple Q28 Q50 Q138 :=
  ⟨vQ28, vQ50, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T18 : Triple Q11 Q61 Q113 :=
  ⟨vQ11, vQ61, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T19 : Triple Q3 Q61 Q97 :=
  ⟨vQ3, vQ61, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T20 : Triple Q40 Q61 Q171 :=
  ⟨vQ40, vQ61, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T21 : Triple Q30 Q70 Q189 :=
  ⟨vQ30, vQ70, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T22 : Triple Q0 Q61 Q92 :=
  ⟨vQ0, vQ61, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T23 : Triple Q16 Q87 Q170 :=
  ⟨vQ16, vQ87, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T24 : Triple Q17 Q25 Q97 :=
  ⟨vQ17, vQ25, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T25 : Triple Q10 Q70 Q119 :=
  ⟨vQ10, vQ70, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T26 : Triple Q23 Q47 Q122 :=
  ⟨vQ23, vQ47, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T27 : Triple Q10 Q61 Q112 :=
  ⟨vQ10, vQ61, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T28 : Triple Q25 Q85 Q203 :=
  ⟨vQ25, vQ85, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T29 : Triple Q19 Q70 Q176 :=
  ⟨vQ19, vQ70, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T30 : Triple Q30 Q47 Q132 :=
  ⟨vQ30, vQ47, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T31 : Triple Q14 Q70 Q148 :=
  ⟨vQ14, vQ70, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T32 : Triple Q27 Q48 Q132 :=
  ⟨vQ27, vQ48, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T33 : Triple Q33 Q61 Q169 :=
  ⟨vQ33, vQ61, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T34 : Triple Q27 Q82 Q211 :=
  ⟨vQ27, vQ82, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T35 : Triple Q7 Q48 Q95 :=
  ⟨vQ7, vQ48, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T36 : Triple Q13 Q30 Q95 :=
  ⟨vQ13, vQ30, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T37 : Triple Q25 Q50 Q129 :=
  ⟨vQ25, vQ50, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T38 : Triple Q12 Q16 Q92 :=
  ⟨vQ12, vQ16, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T39 : Triple Q17 Q87 Q174 :=
  ⟨vQ17, vQ87, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T40 : Triple Q20 Q50 Q124 :=
  ⟨vQ20, vQ50, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T41 : Triple Q29 Q72 Q197 :=
  ⟨vQ29, vQ72, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T42 : Triple Q22 Q87 Q199 :=
  ⟨vQ22, vQ87, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T43 : Triple Q22 Q48 Q123 :=
  ⟨vQ22, vQ48, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T44 : Triple Q37 Q48 Q141 :=
  ⟨vQ37, vQ48, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T45 : Triple Q26 Q72 Q192 :=
  ⟨vQ26, vQ72, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T46 : Triple Q20 Q82 Q194 :=
  ⟨vQ20, vQ82, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T47 : Triple Q29 Q38 Q101 :=
  ⟨vQ29, vQ38, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T48 : Triple Q32 Q47 Q133 :=
  ⟨vQ32, vQ47, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T49 : Triple Q4 Q70 Q98 :=
  ⟨vQ4, vQ70, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T50 : Triple Q17 Q72 Q161 :=
  ⟨vQ17, vQ72, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T51 : Triple Q26 Q48 Q131 :=
  ⟨vQ26, vQ48, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T52 : Triple Q30 Q85 Q217 :=
  ⟨vQ30, vQ85, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T53 : Triple Q12 Q70 Q120 :=
  ⟨vQ12, vQ70, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T54 : Triple Q13 Q61 Q115 :=
  ⟨vQ13, vQ61, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T55 : Triple Q25 Q82 Q202 :=
  ⟨vQ25, vQ82, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T56 : Triple Q19 Q72 Q179 :=
  ⟨vQ19, vQ72, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T57 : Triple Q33 Q37 Q102 :=
  ⟨vQ33, vQ37, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T58 : Triple Q35 Q50 Q144 :=
  ⟨vQ35, vQ50, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T59 : Triple Q33 Q70 Q191 :=
  ⟨vQ33, vQ70, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T60 : Triple Q36 Q70 Q193 :=
  ⟨vQ36, vQ70, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T61 : Triple Q12 Q27 Q94 :=
  ⟨vQ12, vQ27, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T62 : Triple Q21 Q47 Q121 :=
  ⟨vQ21, vQ47, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T63 : Triple Q28 Q61 Q165 :=
  ⟨vQ28, vQ61, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T64 : Triple Q16 Q70 Q159 :=
  ⟨vQ16, vQ70, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T65 : Triple Q2 Q54 Q96 :=
  ⟨vQ2, vQ54, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T66 : Triple Q6 Q85 Q101 :=
  ⟨vQ6, vQ85, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T67 : Triple Q22 Q35 Q99 :=
  ⟨vQ22, vQ35, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T68 : Triple Q18 Q85 Q178 :=
  ⟨vQ18, vQ85, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T69 : Triple Q13 Q87 Q142 :=
  ⟨vQ13, vQ87, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T70 : Triple Q11 Q17 Q93 :=
  ⟨vQ11, vQ17, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T71 : Triple Q3 Q87 Q100 :=
  ⟨vQ3, vQ87, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T72 : Triple Q35 Q82 Q214 :=
  ⟨vQ35, vQ82, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T73 : Triple Q15 Q82 Q157 :=
  ⟨vQ15, vQ82, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T74 : Triple Q8 Q87 Q102 :=
  ⟨vQ8, vQ87, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T75 : Triple Q26 Q87 Q210 :=
  ⟨vQ26, vQ87, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T76 : Triple Q14 Q72 Q150 :=
  ⟨vQ14, vQ72, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T77 : Triple Q10 Q54 Q109 :=
  ⟨vQ10, vQ54, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T78 : Triple Q33 Q48 Q139 :=
  ⟨vQ33, vQ48, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T79 : Triple Q23 Q70 Q182 :=
  ⟨vQ23, vQ70, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T80 : Triple Q10 Q47 Q103 :=
  ⟨vQ10, vQ47, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T81 : Triple Q14 Q50 Q111 :=
  ⟨vQ14, vQ50, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T82 : Triple Q9 Q87 Q106 :=
  ⟨vQ9, vQ87, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T83 : Triple Q26 Q54 Q152 :=
  ⟨vQ26, vQ54, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T84 : Triple Q27 Q61 Q164 :=
  ⟨vQ27, vQ61, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T85 : Triple Q35 Q87 Q219 :=
  ⟨vQ35, vQ87, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T86 : Triple Q11 Q72 Q125 :=
  ⟨vQ11, vQ72, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T87 : Triple Q10 Q48 Q104 :=
  ⟨vQ10, vQ48, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T88 : Triple Q38 Q72 Q201 :=
  ⟨vQ38, vQ72, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T89 : Triple Q39 Q54 Q153 :=
  ⟨vQ39, vQ54, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T90 : Triple Q34 Q48 Q140 :=
  ⟨vQ34, vQ48, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T91 : Triple Q30 Q87 Q218 :=
  ⟨vQ30, vQ87, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T92 : Triple Q32 Q56 Q155 :=
  ⟨vQ32, vQ56, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T93 : Triple Q35 Q70 Q192 :=
  ⟨vQ35, vQ70, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T94 : Triple Q40 Q82 Q216 :=
  ⟨vQ40, vQ82, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T95 : Triple Q19 Q48 Q117 :=
  ⟨vQ19, vQ48, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T96 : Triple Q31 Q72 Q198 :=
  ⟨vQ31, vQ72, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T97 : Triple Q19 Q82 Q181 :=
  ⟨vQ19, vQ82, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T98 : Triple Q41 Q47 Q135 :=
  ⟨vQ41, vQ47, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T99 : Triple Q24 Q50 Q127 :=
  ⟨vQ24, vQ50, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T100 : Triple Q23 Q88 Q200 :=
  ⟨vQ23, vQ88, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T101 : Triple Q27 Q86 Q212 :=
  ⟨vQ27, vQ86, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T102 : Triple Q14 Q49 Q110 :=
  ⟨vQ14, vQ49, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T103 : Triple Q28 Q32 Q100 :=
  ⟨vQ28, vQ32, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T104 : Triple Q35 Q55 Q154 :=
  ⟨vQ35, vQ55, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T105 : Triple Q14 Q45 Q108 :=
  ⟨vQ14, vQ45, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T106 : Triple Q26 Q83 Q208 :=
  ⟨vQ26, vQ83, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T107 : Triple Q26 Q44 Q120 :=
  ⟨vQ26, vQ44, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T108 : Triple Q30 Q67 Q184 :=
  ⟨vQ30, vQ67, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T109 : Triple Q13 Q81 Q137 :=
  ⟨vQ13, vQ81, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T110 : Triple Q33 Q77 Q209 :=
  ⟨vQ33, vQ77, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T111 : Triple Q20 Q26 Q98 :=
  ⟨vQ20, vQ26, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T112 : Triple Q20 Q89 Q195 :=
  ⟨vQ20, vQ89, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T113 : Triple Q11 Q46 Q105 :=
  ⟨vQ11, vQ46, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T114 : Triple Q22 Q74 Q186 :=
  ⟨vQ22, vQ74, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T115 : Triple Q11 Q90 Q143 :=
  ⟨vQ11, vQ90, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T116 : Triple Q25 Q43 Q116 :=
  ⟨vQ25, vQ43, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T117 : Triple Q21 Q75 Q187 :=
  ⟨vQ21, vQ75, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T118 : Triple Q12 Q66 Q118 :=
  ⟨vQ12, vQ66, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T119 : Triple Q17 Q57 Q146 :=
  ⟨vQ17, vQ57, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T120 : Triple Q35 Q73 Q205 :=
  ⟨vQ35, vQ73, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T121 : Triple Q23 Q76 Q190 :=
  ⟨vQ23, vQ76, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T122 : Triple Q16 Q79 Q163 :=
  ⟨vQ16, vQ79, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T123 : Triple Q33 Q52 Q149 :=
  ⟨vQ33, vQ52, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T124 : Triple Q38 Q59 Q158 :=
  ⟨vQ38, vQ59, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T125 : Triple Q40 Q62 Q175 :=
  ⟨vQ40, vQ62, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T126 : Triple Q16 Q84 Q167 :=
  ⟨vQ16, vQ84, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T127 : Triple Q38 Q60 Q166 :=
  ⟨vQ38, vQ60, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T128 : Triple Q37 Q73 Q206 :=
  ⟨vQ37, vQ73, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T129 : Triple Q29 Q69 Q183 :=
  ⟨vQ29, vQ69, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T130 : Triple Q10 Q91 Q130 :=
  ⟨vQ10, vQ91, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T131 : Triple Q10 Q63 Q114 :=
  ⟨vQ10, vQ63, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T132 : Triple Q32 Q51 Q147 :=
  ⟨vQ32, vQ51, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T133 : Triple Q30 Q80 Q213 :=
  ⟨vQ30, vQ80, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T134 : Triple Q25 Q65 Q172 :=
  ⟨vQ25, vQ65, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T135 : Triple Q28 Q53 Q151 :=
  ⟨vQ28, vQ53, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T136 : Triple Q19 Q78 Q180 :=
  ⟨vQ19, vQ78, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T137 : Triple Q27 Q58 Q156 :=
  ⟨vQ27, vQ58, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T138 : Triple Q40 Q68 Q185 :=
  ⟨vQ40, vQ68, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T139 : Triple Q21 Q64 Q162 :=
  ⟨vQ21, vQ64, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T140 : Triple Q42 Q61 Q173 :=
  ⟨vQ42, vQ61, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩
theorem T141 : Triple Q19 Q71 Q177 :=
  ⟨vQ19, vQ71, by decide, by decide, by decide, perm_of_bSort_eq rfl⟩

theorem hM_0_0 (R : CoreRule) : R.f Q0 c0 := (R.condorcet Q0 c0 vQ0 (by decide) (by decide) cwQ0 c0).mpr rfl
theorem hN_0_1 (R : CoreRule) : ¬ R.f Q0 c1 := fun h => by have h' := (R.condorcet Q0 c0 vQ0 (by decide) (by decide) cwQ0 c1).mp h; exact absurd h' (by decide)
theorem hN_0_2 (R : CoreRule) : ¬ R.f Q0 c2 := fun h => by have h' := (R.condorcet Q0 c0 vQ0 (by decide) (by decide) cwQ0 c2).mp h; exact absurd h' (by decide)
theorem hN_0_3 (R : CoreRule) : ¬ R.f Q0 c3 := fun h => by have h' := (R.condorcet Q0 c0 vQ0 (by decide) (by decide) cwQ0 c3).mp h; exact absurd h' (by decide)
theorem hM_1_0 (R : CoreRule) : R.f Q1 c0 := (R.condorcet Q1 c0 vQ1 (by decide) (by decide) cwQ1 c0).mpr rfl
theorem hN_1_1 (R : CoreRule) : ¬ R.f Q1 c1 := fun h => by have h' := (R.condorcet Q1 c0 vQ1 (by decide) (by decide) cwQ1 c1).mp h; exact absurd h' (by decide)
theorem hN_1_2 (R : CoreRule) : ¬ R.f Q1 c2 := fun h => by have h' := (R.condorcet Q1 c0 vQ1 (by decide) (by decide) cwQ1 c2).mp h; exact absurd h' (by decide)
theorem hN_1_3 (R : CoreRule) : ¬ R.f Q1 c3 := fun h => by have h' := (R.condorcet Q1 c0 vQ1 (by decide) (by decide) cwQ1 c3).mp h; exact absurd h' (by decide)
theorem hM_2_0 (R : CoreRule) : R.f Q2 c0 := (R.condorcet Q2 c0 vQ2 (by decide) (by decide) cwQ2 c0).mpr rfl
theorem hN_2_1 (R : CoreRule) : ¬ R.f Q2 c1 := fun h => by have h' := (R.condorcet Q2 c0 vQ2 (by decide) (by decide) cwQ2 c1).mp h; exact absurd h' (by decide)
theorem hN_2_2 (R : CoreRule) : ¬ R.f Q2 c2 := fun h => by have h' := (R.condorcet Q2 c0 vQ2 (by decide) (by decide) cwQ2 c2).mp h; exact absurd h' (by decide)
theorem hN_2_3 (R : CoreRule) : ¬ R.f Q2 c3 := fun h => by have h' := (R.condorcet Q2 c0 vQ2 (by decide) (by decide) cwQ2 c3).mp h; exact absurd h' (by decide)
theorem hM_3_1 (R : CoreRule) : R.f Q3 c1 := (R.condorcet Q3 c1 vQ3 (by decide) (by decide) cwQ3 c1).mpr rfl
theorem hN_3_0 (R : CoreRule) : ¬ R.f Q3 c0 := fun h => by have h' := (R.condorcet Q3 c1 vQ3 (by decide) (by decide) cwQ3 c0).mp h; exact absurd h' (by decide)
theorem hN_3_2 (R : CoreRule) : ¬ R.f Q3 c2 := fun h => by have h' := (R.condorcet Q3 c1 vQ3 (by decide) (by decide) cwQ3 c2).mp h; exact absurd h' (by decide)
theorem hN_3_3 (R : CoreRule) : ¬ R.f Q3 c3 := fun h => by have h' := (R.condorcet Q3 c1 vQ3 (by decide) (by decide) cwQ3 c3).mp h; exact absurd h' (by decide)
theorem hM_4_1 (R : CoreRule) : R.f Q4 c1 := (R.condorcet Q4 c1 vQ4 (by decide) (by decide) cwQ4 c1).mpr rfl
theorem hN_4_0 (R : CoreRule) : ¬ R.f Q4 c0 := fun h => by have h' := (R.condorcet Q4 c1 vQ4 (by decide) (by decide) cwQ4 c0).mp h; exact absurd h' (by decide)
theorem hN_4_2 (R : CoreRule) : ¬ R.f Q4 c2 := fun h => by have h' := (R.condorcet Q4 c1 vQ4 (by decide) (by decide) cwQ4 c2).mp h; exact absurd h' (by decide)
theorem hN_4_3 (R : CoreRule) : ¬ R.f Q4 c3 := fun h => by have h' := (R.condorcet Q4 c1 vQ4 (by decide) (by decide) cwQ4 c3).mp h; exact absurd h' (by decide)
theorem hM_5_2 (R : CoreRule) : R.f Q5 c2 := (R.condorcet Q5 c2 vQ5 (by decide) (by decide) cwQ5 c2).mpr rfl
theorem hN_5_0 (R : CoreRule) : ¬ R.f Q5 c0 := fun h => by have h' := (R.condorcet Q5 c2 vQ5 (by decide) (by decide) cwQ5 c0).mp h; exact absurd h' (by decide)
theorem hN_5_1 (R : CoreRule) : ¬ R.f Q5 c1 := fun h => by have h' := (R.condorcet Q5 c2 vQ5 (by decide) (by decide) cwQ5 c1).mp h; exact absurd h' (by decide)
theorem hN_5_3 (R : CoreRule) : ¬ R.f Q5 c3 := fun h => by have h' := (R.condorcet Q5 c2 vQ5 (by decide) (by decide) cwQ5 c3).mp h; exact absurd h' (by decide)
theorem hM_6_2 (R : CoreRule) : R.f Q6 c2 := (R.condorcet Q6 c2 vQ6 (by decide) (by decide) cwQ6 c2).mpr rfl
theorem hN_6_0 (R : CoreRule) : ¬ R.f Q6 c0 := fun h => by have h' := (R.condorcet Q6 c2 vQ6 (by decide) (by decide) cwQ6 c0).mp h; exact absurd h' (by decide)
theorem hN_6_1 (R : CoreRule) : ¬ R.f Q6 c1 := fun h => by have h' := (R.condorcet Q6 c2 vQ6 (by decide) (by decide) cwQ6 c1).mp h; exact absurd h' (by decide)
theorem hN_6_3 (R : CoreRule) : ¬ R.f Q6 c3 := fun h => by have h' := (R.condorcet Q6 c2 vQ6 (by decide) (by decide) cwQ6 c3).mp h; exact absurd h' (by decide)
theorem hM_7_3 (R : CoreRule) : R.f Q7 c3 := (R.condorcet Q7 c3 vQ7 (by decide) (by decide) cwQ7 c3).mpr rfl
theorem hN_7_0 (R : CoreRule) : ¬ R.f Q7 c0 := fun h => by have h' := (R.condorcet Q7 c3 vQ7 (by decide) (by decide) cwQ7 c0).mp h; exact absurd h' (by decide)
theorem hN_7_1 (R : CoreRule) : ¬ R.f Q7 c1 := fun h => by have h' := (R.condorcet Q7 c3 vQ7 (by decide) (by decide) cwQ7 c1).mp h; exact absurd h' (by decide)
theorem hN_7_2 (R : CoreRule) : ¬ R.f Q7 c2 := fun h => by have h' := (R.condorcet Q7 c3 vQ7 (by decide) (by decide) cwQ7 c2).mp h; exact absurd h' (by decide)
theorem hM_8_3 (R : CoreRule) : R.f Q8 c3 := (R.condorcet Q8 c3 vQ8 (by decide) (by decide) cwQ8 c3).mpr rfl
theorem hN_8_0 (R : CoreRule) : ¬ R.f Q8 c0 := fun h => by have h' := (R.condorcet Q8 c3 vQ8 (by decide) (by decide) cwQ8 c0).mp h; exact absurd h' (by decide)
theorem hN_8_1 (R : CoreRule) : ¬ R.f Q8 c1 := fun h => by have h' := (R.condorcet Q8 c3 vQ8 (by decide) (by decide) cwQ8 c1).mp h; exact absurd h' (by decide)
theorem hN_8_2 (R : CoreRule) : ¬ R.f Q8 c2 := fun h => by have h' := (R.condorcet Q8 c3 vQ8 (by decide) (by decide) cwQ8 c2).mp h; exact absurd h' (by decide)
theorem hM_9_0 (R : CoreRule) : R.f Q9 c0 := (R.condorcet Q9 c0 vQ9 (by decide) (by decide) cwQ9 c0).mpr rfl
theorem hN_9_1 (R : CoreRule) : ¬ R.f Q9 c1 := fun h => by have h' := (R.condorcet Q9 c0 vQ9 (by decide) (by decide) cwQ9 c1).mp h; exact absurd h' (by decide)
theorem hN_9_2 (R : CoreRule) : ¬ R.f Q9 c2 := fun h => by have h' := (R.condorcet Q9 c0 vQ9 (by decide) (by decide) cwQ9 c2).mp h; exact absurd h' (by decide)
theorem hN_9_3 (R : CoreRule) : ¬ R.f Q9 c3 := fun h => by have h' := (R.condorcet Q9 c0 vQ9 (by decide) (by decide) cwQ9 c3).mp h; exact absurd h' (by decide)
theorem hM_15_0 (R : CoreRule) : R.f Q15 c0 := (R.condorcet Q15 c0 vQ15 (by decide) (by decide) cwQ15 c0).mpr rfl
theorem hN_15_1 (R : CoreRule) : ¬ R.f Q15 c1 := fun h => by have h' := (R.condorcet Q15 c0 vQ15 (by decide) (by decide) cwQ15 c1).mp h; exact absurd h' (by decide)
theorem hN_15_2 (R : CoreRule) : ¬ R.f Q15 c2 := fun h => by have h' := (R.condorcet Q15 c0 vQ15 (by decide) (by decide) cwQ15 c2).mp h; exact absurd h' (by decide)
theorem hN_15_3 (R : CoreRule) : ¬ R.f Q15 c3 := fun h => by have h' := (R.condorcet Q15 c0 vQ15 (by decide) (by decide) cwQ15 c3).mp h; exact absurd h' (by decide)
theorem hM_18_0 (R : CoreRule) : R.f Q18 c0 := (R.condorcet Q18 c0 vQ18 (by decide) (by decide) cwQ18 c0).mpr rfl
theorem hN_18_1 (R : CoreRule) : ¬ R.f Q18 c1 := fun h => by have h' := (R.condorcet Q18 c0 vQ18 (by decide) (by decide) cwQ18 c1).mp h; exact absurd h' (by decide)
theorem hN_18_2 (R : CoreRule) : ¬ R.f Q18 c2 := fun h => by have h' := (R.condorcet Q18 c0 vQ18 (by decide) (by decide) cwQ18 c2).mp h; exact absurd h' (by decide)
theorem hN_18_3 (R : CoreRule) : ¬ R.f Q18 c3 := fun h => by have h' := (R.condorcet Q18 c0 vQ18 (by decide) (by decide) cwQ18 c3).mp h; exact absurd h' (by decide)
theorem hM_24_1 (R : CoreRule) : R.f Q24 c1 := (R.condorcet Q24 c1 vQ24 (by decide) (by decide) cwQ24 c1).mpr rfl
theorem hN_24_0 (R : CoreRule) : ¬ R.f Q24 c0 := fun h => by have h' := (R.condorcet Q24 c1 vQ24 (by decide) (by decide) cwQ24 c0).mp h; exact absurd h' (by decide)
theorem hN_24_2 (R : CoreRule) : ¬ R.f Q24 c2 := fun h => by have h' := (R.condorcet Q24 c1 vQ24 (by decide) (by decide) cwQ24 c2).mp h; exact absurd h' (by decide)
theorem hN_24_3 (R : CoreRule) : ¬ R.f Q24 c3 := fun h => by have h' := (R.condorcet Q24 c1 vQ24 (by decide) (by decide) cwQ24 c3).mp h; exact absurd h' (by decide)
theorem hM_31_1 (R : CoreRule) : R.f Q31 c1 := (R.condorcet Q31 c1 vQ31 (by decide) (by decide) cwQ31 c1).mpr rfl
theorem hN_31_0 (R : CoreRule) : ¬ R.f Q31 c0 := fun h => by have h' := (R.condorcet Q31 c1 vQ31 (by decide) (by decide) cwQ31 c0).mp h; exact absurd h' (by decide)
theorem hN_31_2 (R : CoreRule) : ¬ R.f Q31 c2 := fun h => by have h' := (R.condorcet Q31 c1 vQ31 (by decide) (by decide) cwQ31 c2).mp h; exact absurd h' (by decide)
theorem hN_31_3 (R : CoreRule) : ¬ R.f Q31 c3 := fun h => by have h' := (R.condorcet Q31 c1 vQ31 (by decide) (by decide) cwQ31 c3).mp h; exact absurd h' (by decide)
theorem hM_34_2 (R : CoreRule) : R.f Q34 c2 := (R.condorcet Q34 c2 vQ34 (by decide) (by decide) cwQ34 c2).mpr rfl
theorem hN_34_0 (R : CoreRule) : ¬ R.f Q34 c0 := fun h => by have h' := (R.condorcet Q34 c2 vQ34 (by decide) (by decide) cwQ34 c0).mp h; exact absurd h' (by decide)
theorem hN_34_1 (R : CoreRule) : ¬ R.f Q34 c1 := fun h => by have h' := (R.condorcet Q34 c2 vQ34 (by decide) (by decide) cwQ34 c1).mp h; exact absurd h' (by decide)
theorem hN_34_3 (R : CoreRule) : ¬ R.f Q34 c3 := fun h => by have h' := (R.condorcet Q34 c2 vQ34 (by decide) (by decide) cwQ34 c3).mp h; exact absurd h' (by decide)
theorem hM_36_2 (R : CoreRule) : R.f Q36 c2 := (R.condorcet Q36 c2 vQ36 (by decide) (by decide) cwQ36 c2).mpr rfl
theorem hN_36_0 (R : CoreRule) : ¬ R.f Q36 c0 := fun h => by have h' := (R.condorcet Q36 c2 vQ36 (by decide) (by decide) cwQ36 c0).mp h; exact absurd h' (by decide)
theorem hN_36_1 (R : CoreRule) : ¬ R.f Q36 c1 := fun h => by have h' := (R.condorcet Q36 c2 vQ36 (by decide) (by decide) cwQ36 c1).mp h; exact absurd h' (by decide)
theorem hN_36_3 (R : CoreRule) : ¬ R.f Q36 c3 := fun h => by have h' := (R.condorcet Q36 c2 vQ36 (by decide) (by decide) cwQ36 c3).mp h; exact absurd h' (by decide)
theorem hM_39_2 (R : CoreRule) : R.f Q39 c2 := (R.condorcet Q39 c2 vQ39 (by decide) (by decide) cwQ39 c2).mpr rfl
theorem hN_39_0 (R : CoreRule) : ¬ R.f Q39 c0 := fun h => by have h' := (R.condorcet Q39 c2 vQ39 (by decide) (by decide) cwQ39 c0).mp h; exact absurd h' (by decide)
theorem hN_39_1 (R : CoreRule) : ¬ R.f Q39 c1 := fun h => by have h' := (R.condorcet Q39 c2 vQ39 (by decide) (by decide) cwQ39 c1).mp h; exact absurd h' (by decide)
theorem hN_39_3 (R : CoreRule) : ¬ R.f Q39 c3 := fun h => by have h' := (R.condorcet Q39 c2 vQ39 (by decide) (by decide) cwQ39 c3).mp h; exact absurd h' (by decide)
theorem hM_41_3 (R : CoreRule) : R.f Q41 c3 := (R.condorcet Q41 c3 vQ41 (by decide) (by decide) cwQ41 c3).mpr rfl
theorem hN_41_0 (R : CoreRule) : ¬ R.f Q41 c0 := fun h => by have h' := (R.condorcet Q41 c3 vQ41 (by decide) (by decide) cwQ41 c0).mp h; exact absurd h' (by decide)
theorem hN_41_1 (R : CoreRule) : ¬ R.f Q41 c1 := fun h => by have h' := (R.condorcet Q41 c3 vQ41 (by decide) (by decide) cwQ41 c1).mp h; exact absurd h' (by decide)
theorem hN_41_2 (R : CoreRule) : ¬ R.f Q41 c2 := fun h => by have h' := (R.condorcet Q41 c3 vQ41 (by decide) (by decide) cwQ41 c2).mp h; exact absurd h' (by decide)
theorem hM_42_3 (R : CoreRule) : R.f Q42 c3 := (R.condorcet Q42 c3 vQ42 (by decide) (by decide) cwQ42 c3).mpr rfl
theorem hN_42_0 (R : CoreRule) : ¬ R.f Q42 c0 := fun h => by have h' := (R.condorcet Q42 c3 vQ42 (by decide) (by decide) cwQ42 c0).mp h; exact absurd h' (by decide)
theorem hN_42_1 (R : CoreRule) : ¬ R.f Q42 c1 := fun h => by have h' := (R.condorcet Q42 c3 vQ42 (by decide) (by decide) cwQ42 c1).mp h; exact absurd h' (by decide)
theorem hN_42_2 (R : CoreRule) : ¬ R.f Q42 c2 := fun h => by have h' := (R.condorcet Q42 c3 vQ42 (by decide) (by decide) cwQ42 c2).mp h; exact absurd h' (by decide)
theorem hM_43_0 (R : CoreRule) : R.f Q43 c0 := (R.condorcet Q43 c0 vQ43 (by decide) (by decide) cwQ43 c0).mpr rfl
theorem hN_43_1 (R : CoreRule) : ¬ R.f Q43 c1 := fun h => by have h' := (R.condorcet Q43 c0 vQ43 (by decide) (by decide) cwQ43 c1).mp h; exact absurd h' (by decide)
theorem hN_43_2 (R : CoreRule) : ¬ R.f Q43 c2 := fun h => by have h' := (R.condorcet Q43 c0 vQ43 (by decide) (by decide) cwQ43 c2).mp h; exact absurd h' (by decide)
theorem hN_43_3 (R : CoreRule) : ¬ R.f Q43 c3 := fun h => by have h' := (R.condorcet Q43 c0 vQ43 (by decide) (by decide) cwQ43 c3).mp h; exact absurd h' (by decide)
theorem hM_44_0 (R : CoreRule) : R.f Q44 c0 := (R.condorcet Q44 c0 vQ44 (by decide) (by decide) cwQ44 c0).mpr rfl
theorem hN_44_1 (R : CoreRule) : ¬ R.f Q44 c1 := fun h => by have h' := (R.condorcet Q44 c0 vQ44 (by decide) (by decide) cwQ44 c1).mp h; exact absurd h' (by decide)
theorem hN_44_2 (R : CoreRule) : ¬ R.f Q44 c2 := fun h => by have h' := (R.condorcet Q44 c0 vQ44 (by decide) (by decide) cwQ44 c2).mp h; exact absurd h' (by decide)
theorem hN_44_3 (R : CoreRule) : ¬ R.f Q44 c3 := fun h => by have h' := (R.condorcet Q44 c0 vQ44 (by decide) (by decide) cwQ44 c3).mp h; exact absurd h' (by decide)
theorem hM_45_1 (R : CoreRule) : R.f Q45 c1 := (R.condorcet Q45 c1 vQ45 (by decide) (by decide) cwQ45 c1).mpr rfl
theorem hN_45_0 (R : CoreRule) : ¬ R.f Q45 c0 := fun h => by have h' := (R.condorcet Q45 c1 vQ45 (by decide) (by decide) cwQ45 c0).mp h; exact absurd h' (by decide)
theorem hN_45_2 (R : CoreRule) : ¬ R.f Q45 c2 := fun h => by have h' := (R.condorcet Q45 c1 vQ45 (by decide) (by decide) cwQ45 c2).mp h; exact absurd h' (by decide)
theorem hN_45_3 (R : CoreRule) : ¬ R.f Q45 c3 := fun h => by have h' := (R.condorcet Q45 c1 vQ45 (by decide) (by decide) cwQ45 c3).mp h; exact absurd h' (by decide)
theorem hM_46_1 (R : CoreRule) : R.f Q46 c1 := (R.condorcet Q46 c1 vQ46 (by decide) (by decide) cwQ46 c1).mpr rfl
theorem hN_46_0 (R : CoreRule) : ¬ R.f Q46 c0 := fun h => by have h' := (R.condorcet Q46 c1 vQ46 (by decide) (by decide) cwQ46 c0).mp h; exact absurd h' (by decide)
theorem hN_46_2 (R : CoreRule) : ¬ R.f Q46 c2 := fun h => by have h' := (R.condorcet Q46 c1 vQ46 (by decide) (by decide) cwQ46 c2).mp h; exact absurd h' (by decide)
theorem hN_46_3 (R : CoreRule) : ¬ R.f Q46 c3 := fun h => by have h' := (R.condorcet Q46 c1 vQ46 (by decide) (by decide) cwQ46 c3).mp h; exact absurd h' (by decide)
theorem hM_49_2 (R : CoreRule) : R.f Q49 c2 := (R.condorcet Q49 c2 vQ49 (by decide) (by decide) cwQ49 c2).mpr rfl
theorem hN_49_0 (R : CoreRule) : ¬ R.f Q49 c0 := fun h => by have h' := (R.condorcet Q49 c2 vQ49 (by decide) (by decide) cwQ49 c0).mp h; exact absurd h' (by decide)
theorem hN_49_1 (R : CoreRule) : ¬ R.f Q49 c1 := fun h => by have h' := (R.condorcet Q49 c2 vQ49 (by decide) (by decide) cwQ49 c1).mp h; exact absurd h' (by decide)
theorem hN_49_3 (R : CoreRule) : ¬ R.f Q49 c3 := fun h => by have h' := (R.condorcet Q49 c2 vQ49 (by decide) (by decide) cwQ49 c3).mp h; exact absurd h' (by decide)
theorem hM_51_0 (R : CoreRule) : R.f Q51 c0 := (R.condorcet Q51 c0 vQ51 (by decide) (by decide) cwQ51 c0).mpr rfl
theorem hN_51_1 (R : CoreRule) : ¬ R.f Q51 c1 := fun h => by have h' := (R.condorcet Q51 c0 vQ51 (by decide) (by decide) cwQ51 c1).mp h; exact absurd h' (by decide)
theorem hN_51_2 (R : CoreRule) : ¬ R.f Q51 c2 := fun h => by have h' := (R.condorcet Q51 c0 vQ51 (by decide) (by decide) cwQ51 c2).mp h; exact absurd h' (by decide)
theorem hN_51_3 (R : CoreRule) : ¬ R.f Q51 c3 := fun h => by have h' := (R.condorcet Q51 c0 vQ51 (by decide) (by decide) cwQ51 c3).mp h; exact absurd h' (by decide)
theorem hM_52_0 (R : CoreRule) : R.f Q52 c0 := (R.condorcet Q52 c0 vQ52 (by decide) (by decide) cwQ52 c0).mpr rfl
theorem hN_52_1 (R : CoreRule) : ¬ R.f Q52 c1 := fun h => by have h' := (R.condorcet Q52 c0 vQ52 (by decide) (by decide) cwQ52 c1).mp h; exact absurd h' (by decide)
theorem hN_52_2 (R : CoreRule) : ¬ R.f Q52 c2 := fun h => by have h' := (R.condorcet Q52 c0 vQ52 (by decide) (by decide) cwQ52 c2).mp h; exact absurd h' (by decide)
theorem hN_52_3 (R : CoreRule) : ¬ R.f Q52 c3 := fun h => by have h' := (R.condorcet Q52 c0 vQ52 (by decide) (by decide) cwQ52 c3).mp h; exact absurd h' (by decide)
theorem hM_53_0 (R : CoreRule) : R.f Q53 c0 := (R.condorcet Q53 c0 vQ53 (by decide) (by decide) cwQ53 c0).mpr rfl
theorem hN_53_1 (R : CoreRule) : ¬ R.f Q53 c1 := fun h => by have h' := (R.condorcet Q53 c0 vQ53 (by decide) (by decide) cwQ53 c1).mp h; exact absurd h' (by decide)
theorem hN_53_2 (R : CoreRule) : ¬ R.f Q53 c2 := fun h => by have h' := (R.condorcet Q53 c0 vQ53 (by decide) (by decide) cwQ53 c2).mp h; exact absurd h' (by decide)
theorem hN_53_3 (R : CoreRule) : ¬ R.f Q53 c3 := fun h => by have h' := (R.condorcet Q53 c0 vQ53 (by decide) (by decide) cwQ53 c3).mp h; exact absurd h' (by decide)
theorem hM_55_1 (R : CoreRule) : R.f Q55 c1 := (R.condorcet Q55 c1 vQ55 (by decide) (by decide) cwQ55 c1).mpr rfl
theorem hN_55_0 (R : CoreRule) : ¬ R.f Q55 c0 := fun h => by have h' := (R.condorcet Q55 c1 vQ55 (by decide) (by decide) cwQ55 c0).mp h; exact absurd h' (by decide)
theorem hN_55_2 (R : CoreRule) : ¬ R.f Q55 c2 := fun h => by have h' := (R.condorcet Q55 c1 vQ55 (by decide) (by decide) cwQ55 c2).mp h; exact absurd h' (by decide)
theorem hN_55_3 (R : CoreRule) : ¬ R.f Q55 c3 := fun h => by have h' := (R.condorcet Q55 c1 vQ55 (by decide) (by decide) cwQ55 c3).mp h; exact absurd h' (by decide)
theorem hM_56_3 (R : CoreRule) : R.f Q56 c3 := (R.condorcet Q56 c3 vQ56 (by decide) (by decide) cwQ56 c3).mpr rfl
theorem hN_56_0 (R : CoreRule) : ¬ R.f Q56 c0 := fun h => by have h' := (R.condorcet Q56 c3 vQ56 (by decide) (by decide) cwQ56 c0).mp h; exact absurd h' (by decide)
theorem hN_56_1 (R : CoreRule) : ¬ R.f Q56 c1 := fun h => by have h' := (R.condorcet Q56 c3 vQ56 (by decide) (by decide) cwQ56 c1).mp h; exact absurd h' (by decide)
theorem hN_56_2 (R : CoreRule) : ¬ R.f Q56 c2 := fun h => by have h' := (R.condorcet Q56 c3 vQ56 (by decide) (by decide) cwQ56 c2).mp h; exact absurd h' (by decide)
theorem hM_57_3 (R : CoreRule) : R.f Q57 c3 := (R.condorcet Q57 c3 vQ57 (by decide) (by decide) cwQ57 c3).mpr rfl
theorem hN_57_0 (R : CoreRule) : ¬ R.f Q57 c0 := fun h => by have h' := (R.condorcet Q57 c3 vQ57 (by decide) (by decide) cwQ57 c0).mp h; exact absurd h' (by decide)
theorem hN_57_1 (R : CoreRule) : ¬ R.f Q57 c1 := fun h => by have h' := (R.condorcet Q57 c3 vQ57 (by decide) (by decide) cwQ57 c1).mp h; exact absurd h' (by decide)
theorem hN_57_2 (R : CoreRule) : ¬ R.f Q57 c2 := fun h => by have h' := (R.condorcet Q57 c3 vQ57 (by decide) (by decide) cwQ57 c2).mp h; exact absurd h' (by decide)
theorem hM_58_0 (R : CoreRule) : R.f Q58 c0 := (R.condorcet Q58 c0 vQ58 (by decide) (by decide) cwQ58 c0).mpr rfl
theorem hN_58_1 (R : CoreRule) : ¬ R.f Q58 c1 := fun h => by have h' := (R.condorcet Q58 c0 vQ58 (by decide) (by decide) cwQ58 c1).mp h; exact absurd h' (by decide)
theorem hN_58_2 (R : CoreRule) : ¬ R.f Q58 c2 := fun h => by have h' := (R.condorcet Q58 c0 vQ58 (by decide) (by decide) cwQ58 c2).mp h; exact absurd h' (by decide)
theorem hN_58_3 (R : CoreRule) : ¬ R.f Q58 c3 := fun h => by have h' := (R.condorcet Q58 c0 vQ58 (by decide) (by decide) cwQ58 c3).mp h; exact absurd h' (by decide)
theorem hM_59_0 (R : CoreRule) : R.f Q59 c0 := (R.condorcet Q59 c0 vQ59 (by decide) (by decide) cwQ59 c0).mpr rfl
theorem hN_59_1 (R : CoreRule) : ¬ R.f Q59 c1 := fun h => by have h' := (R.condorcet Q59 c0 vQ59 (by decide) (by decide) cwQ59 c1).mp h; exact absurd h' (by decide)
theorem hN_59_2 (R : CoreRule) : ¬ R.f Q59 c2 := fun h => by have h' := (R.condorcet Q59 c0 vQ59 (by decide) (by decide) cwQ59 c2).mp h; exact absurd h' (by decide)
theorem hN_59_3 (R : CoreRule) : ¬ R.f Q59 c3 := fun h => by have h' := (R.condorcet Q59 c0 vQ59 (by decide) (by decide) cwQ59 c3).mp h; exact absurd h' (by decide)
theorem hM_60_1 (R : CoreRule) : R.f Q60 c1 := (R.condorcet Q60 c1 vQ60 (by decide) (by decide) cwQ60 c1).mpr rfl
theorem hN_60_0 (R : CoreRule) : ¬ R.f Q60 c0 := fun h => by have h' := (R.condorcet Q60 c1 vQ60 (by decide) (by decide) cwQ60 c0).mp h; exact absurd h' (by decide)
theorem hN_60_2 (R : CoreRule) : ¬ R.f Q60 c2 := fun h => by have h' := (R.condorcet Q60 c1 vQ60 (by decide) (by decide) cwQ60 c2).mp h; exact absurd h' (by decide)
theorem hN_60_3 (R : CoreRule) : ¬ R.f Q60 c3 := fun h => by have h' := (R.condorcet Q60 c1 vQ60 (by decide) (by decide) cwQ60 c3).mp h; exact absurd h' (by decide)
theorem hM_62_1 (R : CoreRule) : R.f Q62 c1 := (R.condorcet Q62 c1 vQ62 (by decide) (by decide) cwQ62 c1).mpr rfl
theorem hN_62_0 (R : CoreRule) : ¬ R.f Q62 c0 := fun h => by have h' := (R.condorcet Q62 c1 vQ62 (by decide) (by decide) cwQ62 c0).mp h; exact absurd h' (by decide)
theorem hN_62_2 (R : CoreRule) : ¬ R.f Q62 c2 := fun h => by have h' := (R.condorcet Q62 c1 vQ62 (by decide) (by decide) cwQ62 c2).mp h; exact absurd h' (by decide)
theorem hN_62_3 (R : CoreRule) : ¬ R.f Q62 c3 := fun h => by have h' := (R.condorcet Q62 c1 vQ62 (by decide) (by decide) cwQ62 c3).mp h; exact absurd h' (by decide)
theorem hM_63_2 (R : CoreRule) : R.f Q63 c2 := (R.condorcet Q63 c2 vQ63 (by decide) (by decide) cwQ63 c2).mpr rfl
theorem hN_63_0 (R : CoreRule) : ¬ R.f Q63 c0 := fun h => by have h' := (R.condorcet Q63 c2 vQ63 (by decide) (by decide) cwQ63 c0).mp h; exact absurd h' (by decide)
theorem hN_63_1 (R : CoreRule) : ¬ R.f Q63 c1 := fun h => by have h' := (R.condorcet Q63 c2 vQ63 (by decide) (by decide) cwQ63 c1).mp h; exact absurd h' (by decide)
theorem hN_63_3 (R : CoreRule) : ¬ R.f Q63 c3 := fun h => by have h' := (R.condorcet Q63 c2 vQ63 (by decide) (by decide) cwQ63 c3).mp h; exact absurd h' (by decide)
theorem hM_64_3 (R : CoreRule) : R.f Q64 c3 := (R.condorcet Q64 c3 vQ64 (by decide) (by decide) cwQ64 c3).mpr rfl
theorem hN_64_0 (R : CoreRule) : ¬ R.f Q64 c0 := fun h => by have h' := (R.condorcet Q64 c3 vQ64 (by decide) (by decide) cwQ64 c0).mp h; exact absurd h' (by decide)
theorem hN_64_1 (R : CoreRule) : ¬ R.f Q64 c1 := fun h => by have h' := (R.condorcet Q64 c3 vQ64 (by decide) (by decide) cwQ64 c1).mp h; exact absurd h' (by decide)
theorem hN_64_2 (R : CoreRule) : ¬ R.f Q64 c2 := fun h => by have h' := (R.condorcet Q64 c3 vQ64 (by decide) (by decide) cwQ64 c2).mp h; exact absurd h' (by decide)
theorem hM_65_3 (R : CoreRule) : R.f Q65 c3 := (R.condorcet Q65 c3 vQ65 (by decide) (by decide) cwQ65 c3).mpr rfl
theorem hN_65_0 (R : CoreRule) : ¬ R.f Q65 c0 := fun h => by have h' := (R.condorcet Q65 c3 vQ65 (by decide) (by decide) cwQ65 c0).mp h; exact absurd h' (by decide)
theorem hN_65_1 (R : CoreRule) : ¬ R.f Q65 c1 := fun h => by have h' := (R.condorcet Q65 c3 vQ65 (by decide) (by decide) cwQ65 c1).mp h; exact absurd h' (by decide)
theorem hN_65_2 (R : CoreRule) : ¬ R.f Q65 c2 := fun h => by have h' := (R.condorcet Q65 c3 vQ65 (by decide) (by decide) cwQ65 c2).mp h; exact absurd h' (by decide)
theorem hM_66_3 (R : CoreRule) : R.f Q66 c3 := (R.condorcet Q66 c3 vQ66 (by decide) (by decide) cwQ66 c3).mpr rfl
theorem hN_66_0 (R : CoreRule) : ¬ R.f Q66 c0 := fun h => by have h' := (R.condorcet Q66 c3 vQ66 (by decide) (by decide) cwQ66 c0).mp h; exact absurd h' (by decide)
theorem hN_66_1 (R : CoreRule) : ¬ R.f Q66 c1 := fun h => by have h' := (R.condorcet Q66 c3 vQ66 (by decide) (by decide) cwQ66 c1).mp h; exact absurd h' (by decide)
theorem hN_66_2 (R : CoreRule) : ¬ R.f Q66 c2 := fun h => by have h' := (R.condorcet Q66 c3 vQ66 (by decide) (by decide) cwQ66 c2).mp h; exact absurd h' (by decide)
theorem hM_67_0 (R : CoreRule) : R.f Q67 c0 := (R.condorcet Q67 c0 vQ67 (by decide) (by decide) cwQ67 c0).mpr rfl
theorem hN_67_1 (R : CoreRule) : ¬ R.f Q67 c1 := fun h => by have h' := (R.condorcet Q67 c0 vQ67 (by decide) (by decide) cwQ67 c1).mp h; exact absurd h' (by decide)
theorem hN_67_2 (R : CoreRule) : ¬ R.f Q67 c2 := fun h => by have h' := (R.condorcet Q67 c0 vQ67 (by decide) (by decide) cwQ67 c2).mp h; exact absurd h' (by decide)
theorem hN_67_3 (R : CoreRule) : ¬ R.f Q67 c3 := fun h => by have h' := (R.condorcet Q67 c0 vQ67 (by decide) (by decide) cwQ67 c3).mp h; exact absurd h' (by decide)
theorem hM_68_0 (R : CoreRule) : R.f Q68 c0 := (R.condorcet Q68 c0 vQ68 (by decide) (by decide) cwQ68 c0).mpr rfl
theorem hN_68_1 (R : CoreRule) : ¬ R.f Q68 c1 := fun h => by have h' := (R.condorcet Q68 c0 vQ68 (by decide) (by decide) cwQ68 c1).mp h; exact absurd h' (by decide)
theorem hN_68_2 (R : CoreRule) : ¬ R.f Q68 c2 := fun h => by have h' := (R.condorcet Q68 c0 vQ68 (by decide) (by decide) cwQ68 c2).mp h; exact absurd h' (by decide)
theorem hN_68_3 (R : CoreRule) : ¬ R.f Q68 c3 := fun h => by have h' := (R.condorcet Q68 c0 vQ68 (by decide) (by decide) cwQ68 c3).mp h; exact absurd h' (by decide)
theorem hM_69_0 (R : CoreRule) : R.f Q69 c0 := (R.condorcet Q69 c0 vQ69 (by decide) (by decide) cwQ69 c0).mpr rfl
theorem hN_69_1 (R : CoreRule) : ¬ R.f Q69 c1 := fun h => by have h' := (R.condorcet Q69 c0 vQ69 (by decide) (by decide) cwQ69 c1).mp h; exact absurd h' (by decide)
theorem hN_69_2 (R : CoreRule) : ¬ R.f Q69 c2 := fun h => by have h' := (R.condorcet Q69 c0 vQ69 (by decide) (by decide) cwQ69 c2).mp h; exact absurd h' (by decide)
theorem hN_69_3 (R : CoreRule) : ¬ R.f Q69 c3 := fun h => by have h' := (R.condorcet Q69 c0 vQ69 (by decide) (by decide) cwQ69 c3).mp h; exact absurd h' (by decide)
theorem hM_71_2 (R : CoreRule) : R.f Q71 c2 := (R.condorcet Q71 c2 vQ71 (by decide) (by decide) cwQ71 c2).mpr rfl
theorem hN_71_0 (R : CoreRule) : ¬ R.f Q71 c0 := fun h => by have h' := (R.condorcet Q71 c2 vQ71 (by decide) (by decide) cwQ71 c0).mp h; exact absurd h' (by decide)
theorem hN_71_1 (R : CoreRule) : ¬ R.f Q71 c1 := fun h => by have h' := (R.condorcet Q71 c2 vQ71 (by decide) (by decide) cwQ71 c1).mp h; exact absurd h' (by decide)
theorem hN_71_3 (R : CoreRule) : ¬ R.f Q71 c3 := fun h => by have h' := (R.condorcet Q71 c2 vQ71 (by decide) (by decide) cwQ71 c3).mp h; exact absurd h' (by decide)
theorem hM_73_0 (R : CoreRule) : R.f Q73 c0 := (R.condorcet Q73 c0 vQ73 (by decide) (by decide) cwQ73 c0).mpr rfl
theorem hN_73_1 (R : CoreRule) : ¬ R.f Q73 c1 := fun h => by have h' := (R.condorcet Q73 c0 vQ73 (by decide) (by decide) cwQ73 c1).mp h; exact absurd h' (by decide)
theorem hN_73_2 (R : CoreRule) : ¬ R.f Q73 c2 := fun h => by have h' := (R.condorcet Q73 c0 vQ73 (by decide) (by decide) cwQ73 c2).mp h; exact absurd h' (by decide)
theorem hN_73_3 (R : CoreRule) : ¬ R.f Q73 c3 := fun h => by have h' := (R.condorcet Q73 c0 vQ73 (by decide) (by decide) cwQ73 c3).mp h; exact absurd h' (by decide)
theorem hM_74_1 (R : CoreRule) : R.f Q74 c1 := (R.condorcet Q74 c1 vQ74 (by decide) (by decide) cwQ74 c1).mpr rfl
theorem hN_74_0 (R : CoreRule) : ¬ R.f Q74 c0 := fun h => by have h' := (R.condorcet Q74 c1 vQ74 (by decide) (by decide) cwQ74 c0).mp h; exact absurd h' (by decide)
theorem hN_74_2 (R : CoreRule) : ¬ R.f Q74 c2 := fun h => by have h' := (R.condorcet Q74 c1 vQ74 (by decide) (by decide) cwQ74 c2).mp h; exact absurd h' (by decide)
theorem hN_74_3 (R : CoreRule) : ¬ R.f Q74 c3 := fun h => by have h' := (R.condorcet Q74 c1 vQ74 (by decide) (by decide) cwQ74 c3).mp h; exact absurd h' (by decide)
theorem hM_75_1 (R : CoreRule) : R.f Q75 c1 := (R.condorcet Q75 c1 vQ75 (by decide) (by decide) cwQ75 c1).mpr rfl
theorem hN_75_0 (R : CoreRule) : ¬ R.f Q75 c0 := fun h => by have h' := (R.condorcet Q75 c1 vQ75 (by decide) (by decide) cwQ75 c0).mp h; exact absurd h' (by decide)
theorem hN_75_2 (R : CoreRule) : ¬ R.f Q75 c2 := fun h => by have h' := (R.condorcet Q75 c1 vQ75 (by decide) (by decide) cwQ75 c2).mp h; exact absurd h' (by decide)
theorem hN_75_3 (R : CoreRule) : ¬ R.f Q75 c3 := fun h => by have h' := (R.condorcet Q75 c1 vQ75 (by decide) (by decide) cwQ75 c3).mp h; exact absurd h' (by decide)
theorem hM_76_1 (R : CoreRule) : R.f Q76 c1 := (R.condorcet Q76 c1 vQ76 (by decide) (by decide) cwQ76 c1).mpr rfl
theorem hN_76_0 (R : CoreRule) : ¬ R.f Q76 c0 := fun h => by have h' := (R.condorcet Q76 c1 vQ76 (by decide) (by decide) cwQ76 c0).mp h; exact absurd h' (by decide)
theorem hN_76_2 (R : CoreRule) : ¬ R.f Q76 c2 := fun h => by have h' := (R.condorcet Q76 c1 vQ76 (by decide) (by decide) cwQ76 c2).mp h; exact absurd h' (by decide)
theorem hN_76_3 (R : CoreRule) : ¬ R.f Q76 c3 := fun h => by have h' := (R.condorcet Q76 c1 vQ76 (by decide) (by decide) cwQ76 c3).mp h; exact absurd h' (by decide)
theorem hM_77_2 (R : CoreRule) : R.f Q77 c2 := (R.condorcet Q77 c2 vQ77 (by decide) (by decide) cwQ77 c2).mpr rfl
theorem hN_77_0 (R : CoreRule) : ¬ R.f Q77 c0 := fun h => by have h' := (R.condorcet Q77 c2 vQ77 (by decide) (by decide) cwQ77 c0).mp h; exact absurd h' (by decide)
theorem hN_77_1 (R : CoreRule) : ¬ R.f Q77 c1 := fun h => by have h' := (R.condorcet Q77 c2 vQ77 (by decide) (by decide) cwQ77 c1).mp h; exact absurd h' (by decide)
theorem hN_77_3 (R : CoreRule) : ¬ R.f Q77 c3 := fun h => by have h' := (R.condorcet Q77 c2 vQ77 (by decide) (by decide) cwQ77 c3).mp h; exact absurd h' (by decide)
theorem hM_78_1 (R : CoreRule) : R.f Q78 c1 := (R.condorcet Q78 c1 vQ78 (by decide) (by decide) cwQ78 c1).mpr rfl
theorem hN_78_0 (R : CoreRule) : ¬ R.f Q78 c0 := fun h => by have h' := (R.condorcet Q78 c1 vQ78 (by decide) (by decide) cwQ78 c0).mp h; exact absurd h' (by decide)
theorem hN_78_2 (R : CoreRule) : ¬ R.f Q78 c2 := fun h => by have h' := (R.condorcet Q78 c1 vQ78 (by decide) (by decide) cwQ78 c2).mp h; exact absurd h' (by decide)
theorem hN_78_3 (R : CoreRule) : ¬ R.f Q78 c3 := fun h => by have h' := (R.condorcet Q78 c1 vQ78 (by decide) (by decide) cwQ78 c3).mp h; exact absurd h' (by decide)
theorem hM_79_3 (R : CoreRule) : R.f Q79 c3 := (R.condorcet Q79 c3 vQ79 (by decide) (by decide) cwQ79 c3).mpr rfl
theorem hN_79_0 (R : CoreRule) : ¬ R.f Q79 c0 := fun h => by have h' := (R.condorcet Q79 c3 vQ79 (by decide) (by decide) cwQ79 c0).mp h; exact absurd h' (by decide)
theorem hN_79_1 (R : CoreRule) : ¬ R.f Q79 c1 := fun h => by have h' := (R.condorcet Q79 c3 vQ79 (by decide) (by decide) cwQ79 c1).mp h; exact absurd h' (by decide)
theorem hN_79_2 (R : CoreRule) : ¬ R.f Q79 c2 := fun h => by have h' := (R.condorcet Q79 c3 vQ79 (by decide) (by decide) cwQ79 c2).mp h; exact absurd h' (by decide)
theorem hM_80_2 (R : CoreRule) : R.f Q80 c2 := (R.condorcet Q80 c2 vQ80 (by decide) (by decide) cwQ80 c2).mpr rfl
theorem hN_80_0 (R : CoreRule) : ¬ R.f Q80 c0 := fun h => by have h' := (R.condorcet Q80 c2 vQ80 (by decide) (by decide) cwQ80 c0).mp h; exact absurd h' (by decide)
theorem hN_80_1 (R : CoreRule) : ¬ R.f Q80 c1 := fun h => by have h' := (R.condorcet Q80 c2 vQ80 (by decide) (by decide) cwQ80 c1).mp h; exact absurd h' (by decide)
theorem hN_80_3 (R : CoreRule) : ¬ R.f Q80 c3 := fun h => by have h' := (R.condorcet Q80 c2 vQ80 (by decide) (by decide) cwQ80 c3).mp h; exact absurd h' (by decide)
theorem hM_81_2 (R : CoreRule) : R.f Q81 c2 := (R.condorcet Q81 c2 vQ81 (by decide) (by decide) cwQ81 c2).mpr rfl
theorem hN_81_0 (R : CoreRule) : ¬ R.f Q81 c0 := fun h => by have h' := (R.condorcet Q81 c2 vQ81 (by decide) (by decide) cwQ81 c0).mp h; exact absurd h' (by decide)
theorem hN_81_1 (R : CoreRule) : ¬ R.f Q81 c1 := fun h => by have h' := (R.condorcet Q81 c2 vQ81 (by decide) (by decide) cwQ81 c1).mp h; exact absurd h' (by decide)
theorem hN_81_3 (R : CoreRule) : ¬ R.f Q81 c3 := fun h => by have h' := (R.condorcet Q81 c2 vQ81 (by decide) (by decide) cwQ81 c3).mp h; exact absurd h' (by decide)
theorem hM_83_2 (R : CoreRule) : R.f Q83 c2 := (R.condorcet Q83 c2 vQ83 (by decide) (by decide) cwQ83 c2).mpr rfl
theorem hN_83_0 (R : CoreRule) : ¬ R.f Q83 c0 := fun h => by have h' := (R.condorcet Q83 c2 vQ83 (by decide) (by decide) cwQ83 c0).mp h; exact absurd h' (by decide)
theorem hN_83_1 (R : CoreRule) : ¬ R.f Q83 c1 := fun h => by have h' := (R.condorcet Q83 c2 vQ83 (by decide) (by decide) cwQ83 c1).mp h; exact absurd h' (by decide)
theorem hN_83_3 (R : CoreRule) : ¬ R.f Q83 c3 := fun h => by have h' := (R.condorcet Q83 c2 vQ83 (by decide) (by decide) cwQ83 c3).mp h; exact absurd h' (by decide)
theorem hM_84_2 (R : CoreRule) : R.f Q84 c2 := (R.condorcet Q84 c2 vQ84 (by decide) (by decide) cwQ84 c2).mpr rfl
theorem hN_84_0 (R : CoreRule) : ¬ R.f Q84 c0 := fun h => by have h' := (R.condorcet Q84 c2 vQ84 (by decide) (by decide) cwQ84 c0).mp h; exact absurd h' (by decide)
theorem hN_84_1 (R : CoreRule) : ¬ R.f Q84 c1 := fun h => by have h' := (R.condorcet Q84 c2 vQ84 (by decide) (by decide) cwQ84 c1).mp h; exact absurd h' (by decide)
theorem hN_84_3 (R : CoreRule) : ¬ R.f Q84 c3 := fun h => by have h' := (R.condorcet Q84 c2 vQ84 (by decide) (by decide) cwQ84 c3).mp h; exact absurd h' (by decide)
theorem hM_86_3 (R : CoreRule) : R.f Q86 c3 := (R.condorcet Q86 c3 vQ86 (by decide) (by decide) cwQ86 c3).mpr rfl
theorem hN_86_0 (R : CoreRule) : ¬ R.f Q86 c0 := fun h => by have h' := (R.condorcet Q86 c3 vQ86 (by decide) (by decide) cwQ86 c0).mp h; exact absurd h' (by decide)
theorem hN_86_1 (R : CoreRule) : ¬ R.f Q86 c1 := fun h => by have h' := (R.condorcet Q86 c3 vQ86 (by decide) (by decide) cwQ86 c1).mp h; exact absurd h' (by decide)
theorem hN_86_2 (R : CoreRule) : ¬ R.f Q86 c2 := fun h => by have h' := (R.condorcet Q86 c3 vQ86 (by decide) (by decide) cwQ86 c2).mp h; exact absurd h' (by decide)
theorem hM_88_2 (R : CoreRule) : R.f Q88 c2 := (R.condorcet Q88 c2 vQ88 (by decide) (by decide) cwQ88 c2).mpr rfl
theorem hN_88_0 (R : CoreRule) : ¬ R.f Q88 c0 := fun h => by have h' := (R.condorcet Q88 c2 vQ88 (by decide) (by decide) cwQ88 c0).mp h; exact absurd h' (by decide)
theorem hN_88_1 (R : CoreRule) : ¬ R.f Q88 c1 := fun h => by have h' := (R.condorcet Q88 c2 vQ88 (by decide) (by decide) cwQ88 c1).mp h; exact absurd h' (by decide)
theorem hN_88_3 (R : CoreRule) : ¬ R.f Q88 c3 := fun h => by have h' := (R.condorcet Q88 c2 vQ88 (by decide) (by decide) cwQ88 c3).mp h; exact absurd h' (by decide)
theorem hM_89_2 (R : CoreRule) : R.f Q89 c2 := (R.condorcet Q89 c2 vQ89 (by decide) (by decide) cwQ89 c2).mpr rfl
theorem hN_89_0 (R : CoreRule) : ¬ R.f Q89 c0 := fun h => by have h' := (R.condorcet Q89 c2 vQ89 (by decide) (by decide) cwQ89 c0).mp h; exact absurd h' (by decide)
theorem hN_89_1 (R : CoreRule) : ¬ R.f Q89 c1 := fun h => by have h' := (R.condorcet Q89 c2 vQ89 (by decide) (by decide) cwQ89 c1).mp h; exact absurd h' (by decide)
theorem hN_89_3 (R : CoreRule) : ¬ R.f Q89 c3 := fun h => by have h' := (R.condorcet Q89 c2 vQ89 (by decide) (by decide) cwQ89 c3).mp h; exact absurd h' (by decide)
theorem hM_90_3 (R : CoreRule) : R.f Q90 c3 := (R.condorcet Q90 c3 vQ90 (by decide) (by decide) cwQ90 c3).mpr rfl
theorem hN_90_0 (R : CoreRule) : ¬ R.f Q90 c0 := fun h => by have h' := (R.condorcet Q90 c3 vQ90 (by decide) (by decide) cwQ90 c0).mp h; exact absurd h' (by decide)
theorem hN_90_1 (R : CoreRule) : ¬ R.f Q90 c1 := fun h => by have h' := (R.condorcet Q90 c3 vQ90 (by decide) (by decide) cwQ90 c1).mp h; exact absurd h' (by decide)
theorem hN_90_2 (R : CoreRule) : ¬ R.f Q90 c2 := fun h => by have h' := (R.condorcet Q90 c3 vQ90 (by decide) (by decide) cwQ90 c2).mp h; exact absurd h' (by decide)
theorem hM_91_3 (R : CoreRule) : R.f Q91 c3 := (R.condorcet Q91 c3 vQ91 (by decide) (by decide) cwQ91 c3).mpr rfl
theorem hN_91_0 (R : CoreRule) : ¬ R.f Q91 c0 := fun h => by have h' := (R.condorcet Q91 c3 vQ91 (by decide) (by decide) cwQ91 c0).mp h; exact absurd h' (by decide)
theorem hN_91_1 (R : CoreRule) : ¬ R.f Q91 c1 := fun h => by have h' := (R.condorcet Q91 c3 vQ91 (by decide) (by decide) cwQ91 c1).mp h; exact absurd h' (by decide)
theorem hN_91_2 (R : CoreRule) : ¬ R.f Q91 c2 := fun h => by have h' := (R.condorcet Q91 c3 vQ91 (by decide) (by decide) cwQ91 c2).mp h; exact absurd h' (by decide)
theorem hM_103_0 (R : CoreRule) : R.f Q103 c0 := (R.condorcet Q103 c0 vQ103 (by decide) (by decide) cwQ103 c0).mpr rfl
theorem hN_103_1 (R : CoreRule) : ¬ R.f Q103 c1 := fun h => by have h' := (R.condorcet Q103 c0 vQ103 (by decide) (by decide) cwQ103 c1).mp h; exact absurd h' (by decide)
theorem hN_103_2 (R : CoreRule) : ¬ R.f Q103 c2 := fun h => by have h' := (R.condorcet Q103 c0 vQ103 (by decide) (by decide) cwQ103 c2).mp h; exact absurd h' (by decide)
theorem hN_103_3 (R : CoreRule) : ¬ R.f Q103 c3 := fun h => by have h' := (R.condorcet Q103 c0 vQ103 (by decide) (by decide) cwQ103 c3).mp h; exact absurd h' (by decide)
theorem hM_104_0 (R : CoreRule) : R.f Q104 c0 := (R.condorcet Q104 c0 vQ104 (by decide) (by decide) cwQ104 c0).mpr rfl
theorem hN_104_1 (R : CoreRule) : ¬ R.f Q104 c1 := fun h => by have h' := (R.condorcet Q104 c0 vQ104 (by decide) (by decide) cwQ104 c1).mp h; exact absurd h' (by decide)
theorem hN_104_2 (R : CoreRule) : ¬ R.f Q104 c2 := fun h => by have h' := (R.condorcet Q104 c0 vQ104 (by decide) (by decide) cwQ104 c2).mp h; exact absurd h' (by decide)
theorem hN_104_3 (R : CoreRule) : ¬ R.f Q104 c3 := fun h => by have h' := (R.condorcet Q104 c0 vQ104 (by decide) (by decide) cwQ104 c3).mp h; exact absurd h' (by decide)
theorem hM_105_0 (R : CoreRule) : R.f Q105 c0 := (R.condorcet Q105 c0 vQ105 (by decide) (by decide) cwQ105 c0).mpr rfl
theorem hN_105_1 (R : CoreRule) : ¬ R.f Q105 c1 := fun h => by have h' := (R.condorcet Q105 c0 vQ105 (by decide) (by decide) cwQ105 c1).mp h; exact absurd h' (by decide)
theorem hN_105_2 (R : CoreRule) : ¬ R.f Q105 c2 := fun h => by have h' := (R.condorcet Q105 c0 vQ105 (by decide) (by decide) cwQ105 c2).mp h; exact absurd h' (by decide)
theorem hN_105_3 (R : CoreRule) : ¬ R.f Q105 c3 := fun h => by have h' := (R.condorcet Q105 c0 vQ105 (by decide) (by decide) cwQ105 c3).mp h; exact absurd h' (by decide)
theorem hM_106_1 (R : CoreRule) : R.f Q106 c1 := (R.condorcet Q106 c1 vQ106 (by decide) (by decide) cwQ106 c1).mpr rfl
theorem hN_106_0 (R : CoreRule) : ¬ R.f Q106 c0 := fun h => by have h' := (R.condorcet Q106 c1 vQ106 (by decide) (by decide) cwQ106 c0).mp h; exact absurd h' (by decide)
theorem hN_106_2 (R : CoreRule) : ¬ R.f Q106 c2 := fun h => by have h' := (R.condorcet Q106 c1 vQ106 (by decide) (by decide) cwQ106 c2).mp h; exact absurd h' (by decide)
theorem hN_106_3 (R : CoreRule) : ¬ R.f Q106 c3 := fun h => by have h' := (R.condorcet Q106 c1 vQ106 (by decide) (by decide) cwQ106 c3).mp h; exact absurd h' (by decide)
theorem hM_107_0 (R : CoreRule) : R.f Q107 c0 := (R.condorcet Q107 c0 vQ107 (by decide) (by decide) cwQ107 c0).mpr rfl
theorem hN_107_1 (R : CoreRule) : ¬ R.f Q107 c1 := fun h => by have h' := (R.condorcet Q107 c0 vQ107 (by decide) (by decide) cwQ107 c1).mp h; exact absurd h' (by decide)
theorem hN_107_2 (R : CoreRule) : ¬ R.f Q107 c2 := fun h => by have h' := (R.condorcet Q107 c0 vQ107 (by decide) (by decide) cwQ107 c2).mp h; exact absurd h' (by decide)
theorem hN_107_3 (R : CoreRule) : ¬ R.f Q107 c3 := fun h => by have h' := (R.condorcet Q107 c0 vQ107 (by decide) (by decide) cwQ107 c3).mp h; exact absurd h' (by decide)
theorem hM_108_0 (R : CoreRule) : R.f Q108 c0 := (R.condorcet Q108 c0 vQ108 (by decide) (by decide) cwQ108 c0).mpr rfl
theorem hN_108_1 (R : CoreRule) : ¬ R.f Q108 c1 := fun h => by have h' := (R.condorcet Q108 c0 vQ108 (by decide) (by decide) cwQ108 c1).mp h; exact absurd h' (by decide)
theorem hN_108_2 (R : CoreRule) : ¬ R.f Q108 c2 := fun h => by have h' := (R.condorcet Q108 c0 vQ108 (by decide) (by decide) cwQ108 c2).mp h; exact absurd h' (by decide)
theorem hN_108_3 (R : CoreRule) : ¬ R.f Q108 c3 := fun h => by have h' := (R.condorcet Q108 c0 vQ108 (by decide) (by decide) cwQ108 c3).mp h; exact absurd h' (by decide)
theorem hM_109_0 (R : CoreRule) : R.f Q109 c0 := (R.condorcet Q109 c0 vQ109 (by decide) (by decide) cwQ109 c0).mpr rfl
theorem hN_109_1 (R : CoreRule) : ¬ R.f Q109 c1 := fun h => by have h' := (R.condorcet Q109 c0 vQ109 (by decide) (by decide) cwQ109 c1).mp h; exact absurd h' (by decide)
theorem hN_109_2 (R : CoreRule) : ¬ R.f Q109 c2 := fun h => by have h' := (R.condorcet Q109 c0 vQ109 (by decide) (by decide) cwQ109 c2).mp h; exact absurd h' (by decide)
theorem hN_109_3 (R : CoreRule) : ¬ R.f Q109 c3 := fun h => by have h' := (R.condorcet Q109 c0 vQ109 (by decide) (by decide) cwQ109 c3).mp h; exact absurd h' (by decide)
theorem hM_110_0 (R : CoreRule) : R.f Q110 c0 := (R.condorcet Q110 c0 vQ110 (by decide) (by decide) cwQ110 c0).mpr rfl
theorem hN_110_1 (R : CoreRule) : ¬ R.f Q110 c1 := fun h => by have h' := (R.condorcet Q110 c0 vQ110 (by decide) (by decide) cwQ110 c1).mp h; exact absurd h' (by decide)
theorem hN_110_2 (R : CoreRule) : ¬ R.f Q110 c2 := fun h => by have h' := (R.condorcet Q110 c0 vQ110 (by decide) (by decide) cwQ110 c2).mp h; exact absurd h' (by decide)
theorem hN_110_3 (R : CoreRule) : ¬ R.f Q110 c3 := fun h => by have h' := (R.condorcet Q110 c0 vQ110 (by decide) (by decide) cwQ110 c3).mp h; exact absurd h' (by decide)
theorem hM_111_3 (R : CoreRule) : R.f Q111 c3 := (R.condorcet Q111 c3 vQ111 (by decide) (by decide) cwQ111 c3).mpr rfl
theorem hN_111_0 (R : CoreRule) : ¬ R.f Q111 c0 := fun h => by have h' := (R.condorcet Q111 c3 vQ111 (by decide) (by decide) cwQ111 c0).mp h; exact absurd h' (by decide)
theorem hN_111_1 (R : CoreRule) : ¬ R.f Q111 c1 := fun h => by have h' := (R.condorcet Q111 c3 vQ111 (by decide) (by decide) cwQ111 c1).mp h; exact absurd h' (by decide)
theorem hN_111_2 (R : CoreRule) : ¬ R.f Q111 c2 := fun h => by have h' := (R.condorcet Q111 c3 vQ111 (by decide) (by decide) cwQ111 c2).mp h; exact absurd h' (by decide)
theorem hM_112_1 (R : CoreRule) : R.f Q112 c1 := (R.condorcet Q112 c1 vQ112 (by decide) (by decide) cwQ112 c1).mpr rfl
theorem hN_112_0 (R : CoreRule) : ¬ R.f Q112 c0 := fun h => by have h' := (R.condorcet Q112 c1 vQ112 (by decide) (by decide) cwQ112 c0).mp h; exact absurd h' (by decide)
theorem hN_112_2 (R : CoreRule) : ¬ R.f Q112 c2 := fun h => by have h' := (R.condorcet Q112 c1 vQ112 (by decide) (by decide) cwQ112 c2).mp h; exact absurd h' (by decide)
theorem hN_112_3 (R : CoreRule) : ¬ R.f Q112 c3 := fun h => by have h' := (R.condorcet Q112 c1 vQ112 (by decide) (by decide) cwQ112 c3).mp h; exact absurd h' (by decide)
theorem hM_113_0 (R : CoreRule) : R.f Q113 c0 := (R.condorcet Q113 c0 vQ113 (by decide) (by decide) cwQ113 c0).mpr rfl
theorem hN_113_1 (R : CoreRule) : ¬ R.f Q113 c1 := fun h => by have h' := (R.condorcet Q113 c0 vQ113 (by decide) (by decide) cwQ113 c1).mp h; exact absurd h' (by decide)
theorem hN_113_2 (R : CoreRule) : ¬ R.f Q113 c2 := fun h => by have h' := (R.condorcet Q113 c0 vQ113 (by decide) (by decide) cwQ113 c2).mp h; exact absurd h' (by decide)
theorem hN_113_3 (R : CoreRule) : ¬ R.f Q113 c3 := fun h => by have h' := (R.condorcet Q113 c0 vQ113 (by decide) (by decide) cwQ113 c3).mp h; exact absurd h' (by decide)
theorem hM_114_0 (R : CoreRule) : R.f Q114 c0 := (R.condorcet Q114 c0 vQ114 (by decide) (by decide) cwQ114 c0).mpr rfl
theorem hN_114_1 (R : CoreRule) : ¬ R.f Q114 c1 := fun h => by have h' := (R.condorcet Q114 c0 vQ114 (by decide) (by decide) cwQ114 c1).mp h; exact absurd h' (by decide)
theorem hN_114_2 (R : CoreRule) : ¬ R.f Q114 c2 := fun h => by have h' := (R.condorcet Q114 c0 vQ114 (by decide) (by decide) cwQ114 c2).mp h; exact absurd h' (by decide)
theorem hN_114_3 (R : CoreRule) : ¬ R.f Q114 c3 := fun h => by have h' := (R.condorcet Q114 c0 vQ114 (by decide) (by decide) cwQ114 c3).mp h; exact absurd h' (by decide)
theorem hM_115_1 (R : CoreRule) : R.f Q115 c1 := (R.condorcet Q115 c1 vQ115 (by decide) (by decide) cwQ115 c1).mpr rfl
theorem hN_115_0 (R : CoreRule) : ¬ R.f Q115 c0 := fun h => by have h' := (R.condorcet Q115 c1 vQ115 (by decide) (by decide) cwQ115 c0).mp h; exact absurd h' (by decide)
theorem hN_115_2 (R : CoreRule) : ¬ R.f Q115 c2 := fun h => by have h' := (R.condorcet Q115 c1 vQ115 (by decide) (by decide) cwQ115 c2).mp h; exact absurd h' (by decide)
theorem hN_115_3 (R : CoreRule) : ¬ R.f Q115 c3 := fun h => by have h' := (R.condorcet Q115 c1 vQ115 (by decide) (by decide) cwQ115 c3).mp h; exact absurd h' (by decide)
theorem hM_116_1 (R : CoreRule) : R.f Q116 c1 := (R.condorcet Q116 c1 vQ116 (by decide) (by decide) cwQ116 c1).mpr rfl
theorem hN_116_0 (R : CoreRule) : ¬ R.f Q116 c0 := fun h => by have h' := (R.condorcet Q116 c1 vQ116 (by decide) (by decide) cwQ116 c0).mp h; exact absurd h' (by decide)
theorem hN_116_2 (R : CoreRule) : ¬ R.f Q116 c2 := fun h => by have h' := (R.condorcet Q116 c1 vQ116 (by decide) (by decide) cwQ116 c2).mp h; exact absurd h' (by decide)
theorem hN_116_3 (R : CoreRule) : ¬ R.f Q116 c3 := fun h => by have h' := (R.condorcet Q116 c1 vQ116 (by decide) (by decide) cwQ116 c3).mp h; exact absurd h' (by decide)
theorem hM_117_3 (R : CoreRule) : R.f Q117 c3 := (R.condorcet Q117 c3 vQ117 (by decide) (by decide) cwQ117 c3).mpr rfl
theorem hN_117_0 (R : CoreRule) : ¬ R.f Q117 c0 := fun h => by have h' := (R.condorcet Q117 c3 vQ117 (by decide) (by decide) cwQ117 c0).mp h; exact absurd h' (by decide)
theorem hN_117_1 (R : CoreRule) : ¬ R.f Q117 c1 := fun h => by have h' := (R.condorcet Q117 c3 vQ117 (by decide) (by decide) cwQ117 c1).mp h; exact absurd h' (by decide)
theorem hN_117_2 (R : CoreRule) : ¬ R.f Q117 c2 := fun h => by have h' := (R.condorcet Q117 c3 vQ117 (by decide) (by decide) cwQ117 c2).mp h; exact absurd h' (by decide)
theorem hM_118_2 (R : CoreRule) : R.f Q118 c2 := (R.condorcet Q118 c2 vQ118 (by decide) (by decide) cwQ118 c2).mpr rfl
theorem hN_118_0 (R : CoreRule) : ¬ R.f Q118 c0 := fun h => by have h' := (R.condorcet Q118 c2 vQ118 (by decide) (by decide) cwQ118 c0).mp h; exact absurd h' (by decide)
theorem hN_118_1 (R : CoreRule) : ¬ R.f Q118 c1 := fun h => by have h' := (R.condorcet Q118 c2 vQ118 (by decide) (by decide) cwQ118 c1).mp h; exact absurd h' (by decide)
theorem hN_118_3 (R : CoreRule) : ¬ R.f Q118 c3 := fun h => by have h' := (R.condorcet Q118 c2 vQ118 (by decide) (by decide) cwQ118 c3).mp h; exact absurd h' (by decide)
theorem hM_119_1 (R : CoreRule) : R.f Q119 c1 := (R.condorcet Q119 c1 vQ119 (by decide) (by decide) cwQ119 c1).mpr rfl
theorem hN_119_0 (R : CoreRule) : ¬ R.f Q119 c0 := fun h => by have h' := (R.condorcet Q119 c1 vQ119 (by decide) (by decide) cwQ119 c0).mp h; exact absurd h' (by decide)
theorem hN_119_2 (R : CoreRule) : ¬ R.f Q119 c2 := fun h => by have h' := (R.condorcet Q119 c1 vQ119 (by decide) (by decide) cwQ119 c2).mp h; exact absurd h' (by decide)
theorem hN_119_3 (R : CoreRule) : ¬ R.f Q119 c3 := fun h => by have h' := (R.condorcet Q119 c1 vQ119 (by decide) (by decide) cwQ119 c3).mp h; exact absurd h' (by decide)
theorem hM_120_1 (R : CoreRule) : R.f Q120 c1 := (R.condorcet Q120 c1 vQ120 (by decide) (by decide) cwQ120 c1).mpr rfl
theorem hN_120_0 (R : CoreRule) : ¬ R.f Q120 c0 := fun h => by have h' := (R.condorcet Q120 c1 vQ120 (by decide) (by decide) cwQ120 c0).mp h; exact absurd h' (by decide)
theorem hN_120_2 (R : CoreRule) : ¬ R.f Q120 c2 := fun h => by have h' := (R.condorcet Q120 c1 vQ120 (by decide) (by decide) cwQ120 c2).mp h; exact absurd h' (by decide)
theorem hN_120_3 (R : CoreRule) : ¬ R.f Q120 c3 := fun h => by have h' := (R.condorcet Q120 c1 vQ120 (by decide) (by decide) cwQ120 c3).mp h; exact absurd h' (by decide)
theorem hM_121_2 (R : CoreRule) : R.f Q121 c2 := (R.condorcet Q121 c2 vQ121 (by decide) (by decide) cwQ121 c2).mpr rfl
theorem hN_121_0 (R : CoreRule) : ¬ R.f Q121 c0 := fun h => by have h' := (R.condorcet Q121 c2 vQ121 (by decide) (by decide) cwQ121 c0).mp h; exact absurd h' (by decide)
theorem hN_121_1 (R : CoreRule) : ¬ R.f Q121 c1 := fun h => by have h' := (R.condorcet Q121 c2 vQ121 (by decide) (by decide) cwQ121 c1).mp h; exact absurd h' (by decide)
theorem hN_121_3 (R : CoreRule) : ¬ R.f Q121 c3 := fun h => by have h' := (R.condorcet Q121 c2 vQ121 (by decide) (by decide) cwQ121 c3).mp h; exact absurd h' (by decide)
theorem hM_122_2 (R : CoreRule) : R.f Q122 c2 := (R.condorcet Q122 c2 vQ122 (by decide) (by decide) cwQ122 c2).mpr rfl
theorem hN_122_0 (R : CoreRule) : ¬ R.f Q122 c0 := fun h => by have h' := (R.condorcet Q122 c2 vQ122 (by decide) (by decide) cwQ122 c0).mp h; exact absurd h' (by decide)
theorem hN_122_1 (R : CoreRule) : ¬ R.f Q122 c1 := fun h => by have h' := (R.condorcet Q122 c2 vQ122 (by decide) (by decide) cwQ122 c1).mp h; exact absurd h' (by decide)
theorem hN_122_3 (R : CoreRule) : ¬ R.f Q122 c3 := fun h => by have h' := (R.condorcet Q122 c2 vQ122 (by decide) (by decide) cwQ122 c3).mp h; exact absurd h' (by decide)
theorem hM_123_3 (R : CoreRule) : R.f Q123 c3 := (R.condorcet Q123 c3 vQ123 (by decide) (by decide) cwQ123 c3).mpr rfl
theorem hN_123_0 (R : CoreRule) : ¬ R.f Q123 c0 := fun h => by have h' := (R.condorcet Q123 c3 vQ123 (by decide) (by decide) cwQ123 c0).mp h; exact absurd h' (by decide)
theorem hN_123_1 (R : CoreRule) : ¬ R.f Q123 c1 := fun h => by have h' := (R.condorcet Q123 c3 vQ123 (by decide) (by decide) cwQ123 c1).mp h; exact absurd h' (by decide)
theorem hN_123_2 (R : CoreRule) : ¬ R.f Q123 c2 := fun h => by have h' := (R.condorcet Q123 c3 vQ123 (by decide) (by decide) cwQ123 c2).mp h; exact absurd h' (by decide)
theorem hM_124_3 (R : CoreRule) : R.f Q124 c3 := (R.condorcet Q124 c3 vQ124 (by decide) (by decide) cwQ124 c3).mpr rfl
theorem hN_124_0 (R : CoreRule) : ¬ R.f Q124 c0 := fun h => by have h' := (R.condorcet Q124 c3 vQ124 (by decide) (by decide) cwQ124 c0).mp h; exact absurd h' (by decide)
theorem hN_124_1 (R : CoreRule) : ¬ R.f Q124 c1 := fun h => by have h' := (R.condorcet Q124 c3 vQ124 (by decide) (by decide) cwQ124 c1).mp h; exact absurd h' (by decide)
theorem hN_124_2 (R : CoreRule) : ¬ R.f Q124 c2 := fun h => by have h' := (R.condorcet Q124 c3 vQ124 (by decide) (by decide) cwQ124 c2).mp h; exact absurd h' (by decide)
theorem hM_125_2 (R : CoreRule) : R.f Q125 c2 := (R.condorcet Q125 c2 vQ125 (by decide) (by decide) cwQ125 c2).mpr rfl
theorem hN_125_0 (R : CoreRule) : ¬ R.f Q125 c0 := fun h => by have h' := (R.condorcet Q125 c2 vQ125 (by decide) (by decide) cwQ125 c0).mp h; exact absurd h' (by decide)
theorem hN_125_1 (R : CoreRule) : ¬ R.f Q125 c1 := fun h => by have h' := (R.condorcet Q125 c2 vQ125 (by decide) (by decide) cwQ125 c1).mp h; exact absurd h' (by decide)
theorem hN_125_3 (R : CoreRule) : ¬ R.f Q125 c3 := fun h => by have h' := (R.condorcet Q125 c2 vQ125 (by decide) (by decide) cwQ125 c3).mp h; exact absurd h' (by decide)
theorem hM_126_2 (R : CoreRule) : R.f Q126 c2 := (R.condorcet Q126 c2 vQ126 (by decide) (by decide) cwQ126 c2).mpr rfl
theorem hN_126_0 (R : CoreRule) : ¬ R.f Q126 c0 := fun h => by have h' := (R.condorcet Q126 c2 vQ126 (by decide) (by decide) cwQ126 c0).mp h; exact absurd h' (by decide)
theorem hN_126_1 (R : CoreRule) : ¬ R.f Q126 c1 := fun h => by have h' := (R.condorcet Q126 c2 vQ126 (by decide) (by decide) cwQ126 c1).mp h; exact absurd h' (by decide)
theorem hN_126_3 (R : CoreRule) : ¬ R.f Q126 c3 := fun h => by have h' := (R.condorcet Q126 c2 vQ126 (by decide) (by decide) cwQ126 c3).mp h; exact absurd h' (by decide)
theorem hM_127_0 (R : CoreRule) : R.f Q127 c0 := (R.condorcet Q127 c0 vQ127 (by decide) (by decide) cwQ127 c0).mpr rfl
theorem hN_127_1 (R : CoreRule) : ¬ R.f Q127 c1 := fun h => by have h' := (R.condorcet Q127 c0 vQ127 (by decide) (by decide) cwQ127 c1).mp h; exact absurd h' (by decide)
theorem hN_127_2 (R : CoreRule) : ¬ R.f Q127 c2 := fun h => by have h' := (R.condorcet Q127 c0 vQ127 (by decide) (by decide) cwQ127 c2).mp h; exact absurd h' (by decide)
theorem hN_127_3 (R : CoreRule) : ¬ R.f Q127 c3 := fun h => by have h' := (R.condorcet Q127 c0 vQ127 (by decide) (by decide) cwQ127 c3).mp h; exact absurd h' (by decide)
theorem hM_128_1 (R : CoreRule) : R.f Q128 c1 := (R.condorcet Q128 c1 vQ128 (by decide) (by decide) cwQ128 c1).mpr rfl
theorem hN_128_0 (R : CoreRule) : ¬ R.f Q128 c0 := fun h => by have h' := (R.condorcet Q128 c1 vQ128 (by decide) (by decide) cwQ128 c0).mp h; exact absurd h' (by decide)
theorem hN_128_2 (R : CoreRule) : ¬ R.f Q128 c2 := fun h => by have h' := (R.condorcet Q128 c1 vQ128 (by decide) (by decide) cwQ128 c2).mp h; exact absurd h' (by decide)
theorem hN_128_3 (R : CoreRule) : ¬ R.f Q128 c3 := fun h => by have h' := (R.condorcet Q128 c1 vQ128 (by decide) (by decide) cwQ128 c3).mp h; exact absurd h' (by decide)
theorem hM_129_0 (R : CoreRule) : R.f Q129 c0 := (R.condorcet Q129 c0 vQ129 (by decide) (by decide) cwQ129 c0).mpr rfl
theorem hN_129_1 (R : CoreRule) : ¬ R.f Q129 c1 := fun h => by have h' := (R.condorcet Q129 c0 vQ129 (by decide) (by decide) cwQ129 c1).mp h; exact absurd h' (by decide)
theorem hN_129_2 (R : CoreRule) : ¬ R.f Q129 c2 := fun h => by have h' := (R.condorcet Q129 c0 vQ129 (by decide) (by decide) cwQ129 c2).mp h; exact absurd h' (by decide)
theorem hN_129_3 (R : CoreRule) : ¬ R.f Q129 c3 := fun h => by have h' := (R.condorcet Q129 c0 vQ129 (by decide) (by decide) cwQ129 c3).mp h; exact absurd h' (by decide)
theorem hM_130_2 (R : CoreRule) : R.f Q130 c2 := (R.condorcet Q130 c2 vQ130 (by decide) (by decide) cwQ130 c2).mpr rfl
theorem hN_130_0 (R : CoreRule) : ¬ R.f Q130 c0 := fun h => by have h' := (R.condorcet Q130 c2 vQ130 (by decide) (by decide) cwQ130 c0).mp h; exact absurd h' (by decide)
theorem hN_130_1 (R : CoreRule) : ¬ R.f Q130 c1 := fun h => by have h' := (R.condorcet Q130 c2 vQ130 (by decide) (by decide) cwQ130 c1).mp h; exact absurd h' (by decide)
theorem hN_130_3 (R : CoreRule) : ¬ R.f Q130 c3 := fun h => by have h' := (R.condorcet Q130 c2 vQ130 (by decide) (by decide) cwQ130 c3).mp h; exact absurd h' (by decide)
theorem hM_131_1 (R : CoreRule) : R.f Q131 c1 := (R.condorcet Q131 c1 vQ131 (by decide) (by decide) cwQ131 c1).mpr rfl
theorem hN_131_0 (R : CoreRule) : ¬ R.f Q131 c0 := fun h => by have h' := (R.condorcet Q131 c1 vQ131 (by decide) (by decide) cwQ131 c0).mp h; exact absurd h' (by decide)
theorem hN_131_2 (R : CoreRule) : ¬ R.f Q131 c2 := fun h => by have h' := (R.condorcet Q131 c1 vQ131 (by decide) (by decide) cwQ131 c2).mp h; exact absurd h' (by decide)
theorem hN_131_3 (R : CoreRule) : ¬ R.f Q131 c3 := fun h => by have h' := (R.condorcet Q131 c1 vQ131 (by decide) (by decide) cwQ131 c3).mp h; exact absurd h' (by decide)
theorem hM_132_0 (R : CoreRule) : R.f Q132 c0 := (R.condorcet Q132 c0 vQ132 (by decide) (by decide) cwQ132 c0).mpr rfl
theorem hN_132_1 (R : CoreRule) : ¬ R.f Q132 c1 := fun h => by have h' := (R.condorcet Q132 c0 vQ132 (by decide) (by decide) cwQ132 c1).mp h; exact absurd h' (by decide)
theorem hN_132_2 (R : CoreRule) : ¬ R.f Q132 c2 := fun h => by have h' := (R.condorcet Q132 c0 vQ132 (by decide) (by decide) cwQ132 c2).mp h; exact absurd h' (by decide)
theorem hN_132_3 (R : CoreRule) : ¬ R.f Q132 c3 := fun h => by have h' := (R.condorcet Q132 c0 vQ132 (by decide) (by decide) cwQ132 c3).mp h; exact absurd h' (by decide)
theorem hM_133_1 (R : CoreRule) : R.f Q133 c1 := (R.condorcet Q133 c1 vQ133 (by decide) (by decide) cwQ133 c1).mpr rfl
theorem hN_133_0 (R : CoreRule) : ¬ R.f Q133 c0 := fun h => by have h' := (R.condorcet Q133 c1 vQ133 (by decide) (by decide) cwQ133 c0).mp h; exact absurd h' (by decide)
theorem hN_133_2 (R : CoreRule) : ¬ R.f Q133 c2 := fun h => by have h' := (R.condorcet Q133 c1 vQ133 (by decide) (by decide) cwQ133 c2).mp h; exact absurd h' (by decide)
theorem hN_133_3 (R : CoreRule) : ¬ R.f Q133 c3 := fun h => by have h' := (R.condorcet Q133 c1 vQ133 (by decide) (by decide) cwQ133 c3).mp h; exact absurd h' (by decide)
theorem hM_134_1 (R : CoreRule) : R.f Q134 c1 := (R.condorcet Q134 c1 vQ134 (by decide) (by decide) cwQ134 c1).mpr rfl
theorem hN_134_0 (R : CoreRule) : ¬ R.f Q134 c0 := fun h => by have h' := (R.condorcet Q134 c1 vQ134 (by decide) (by decide) cwQ134 c0).mp h; exact absurd h' (by decide)
theorem hN_134_2 (R : CoreRule) : ¬ R.f Q134 c2 := fun h => by have h' := (R.condorcet Q134 c1 vQ134 (by decide) (by decide) cwQ134 c2).mp h; exact absurd h' (by decide)
theorem hN_134_3 (R : CoreRule) : ¬ R.f Q134 c3 := fun h => by have h' := (R.condorcet Q134 c1 vQ134 (by decide) (by decide) cwQ134 c3).mp h; exact absurd h' (by decide)
theorem hM_135_0 (R : CoreRule) : R.f Q135 c0 := (R.condorcet Q135 c0 vQ135 (by decide) (by decide) cwQ135 c0).mpr rfl
theorem hN_135_1 (R : CoreRule) : ¬ R.f Q135 c1 := fun h => by have h' := (R.condorcet Q135 c0 vQ135 (by decide) (by decide) cwQ135 c1).mp h; exact absurd h' (by decide)
theorem hN_135_2 (R : CoreRule) : ¬ R.f Q135 c2 := fun h => by have h' := (R.condorcet Q135 c0 vQ135 (by decide) (by decide) cwQ135 c2).mp h; exact absurd h' (by decide)
theorem hN_135_3 (R : CoreRule) : ¬ R.f Q135 c3 := fun h => by have h' := (R.condorcet Q135 c0 vQ135 (by decide) (by decide) cwQ135 c3).mp h; exact absurd h' (by decide)
theorem hM_136_1 (R : CoreRule) : R.f Q136 c1 := (R.condorcet Q136 c1 vQ136 (by decide) (by decide) cwQ136 c1).mpr rfl
theorem hN_136_0 (R : CoreRule) : ¬ R.f Q136 c0 := fun h => by have h' := (R.condorcet Q136 c1 vQ136 (by decide) (by decide) cwQ136 c0).mp h; exact absurd h' (by decide)
theorem hN_136_2 (R : CoreRule) : ¬ R.f Q136 c2 := fun h => by have h' := (R.condorcet Q136 c1 vQ136 (by decide) (by decide) cwQ136 c2).mp h; exact absurd h' (by decide)
theorem hN_136_3 (R : CoreRule) : ¬ R.f Q136 c3 := fun h => by have h' := (R.condorcet Q136 c1 vQ136 (by decide) (by decide) cwQ136 c3).mp h; exact absurd h' (by decide)
theorem hM_137_1 (R : CoreRule) : R.f Q137 c1 := (R.condorcet Q137 c1 vQ137 (by decide) (by decide) cwQ137 c1).mpr rfl
theorem hN_137_0 (R : CoreRule) : ¬ R.f Q137 c0 := fun h => by have h' := (R.condorcet Q137 c1 vQ137 (by decide) (by decide) cwQ137 c0).mp h; exact absurd h' (by decide)
theorem hN_137_2 (R : CoreRule) : ¬ R.f Q137 c2 := fun h => by have h' := (R.condorcet Q137 c1 vQ137 (by decide) (by decide) cwQ137 c2).mp h; exact absurd h' (by decide)
theorem hN_137_3 (R : CoreRule) : ¬ R.f Q137 c3 := fun h => by have h' := (R.condorcet Q137 c1 vQ137 (by decide) (by decide) cwQ137 c3).mp h; exact absurd h' (by decide)
theorem hM_138_2 (R : CoreRule) : R.f Q138 c2 := (R.condorcet Q138 c2 vQ138 (by decide) (by decide) cwQ138 c2).mpr rfl
theorem hN_138_0 (R : CoreRule) : ¬ R.f Q138 c0 := fun h => by have h' := (R.condorcet Q138 c2 vQ138 (by decide) (by decide) cwQ138 c0).mp h; exact absurd h' (by decide)
theorem hN_138_1 (R : CoreRule) : ¬ R.f Q138 c1 := fun h => by have h' := (R.condorcet Q138 c2 vQ138 (by decide) (by decide) cwQ138 c1).mp h; exact absurd h' (by decide)
theorem hN_138_3 (R : CoreRule) : ¬ R.f Q138 c3 := fun h => by have h' := (R.condorcet Q138 c2 vQ138 (by decide) (by decide) cwQ138 c3).mp h; exact absurd h' (by decide)
theorem hM_139_1 (R : CoreRule) : R.f Q139 c1 := (R.condorcet Q139 c1 vQ139 (by decide) (by decide) cwQ139 c1).mpr rfl
theorem hN_139_0 (R : CoreRule) : ¬ R.f Q139 c0 := fun h => by have h' := (R.condorcet Q139 c1 vQ139 (by decide) (by decide) cwQ139 c0).mp h; exact absurd h' (by decide)
theorem hN_139_2 (R : CoreRule) : ¬ R.f Q139 c2 := fun h => by have h' := (R.condorcet Q139 c1 vQ139 (by decide) (by decide) cwQ139 c2).mp h; exact absurd h' (by decide)
theorem hN_139_3 (R : CoreRule) : ¬ R.f Q139 c3 := fun h => by have h' := (R.condorcet Q139 c1 vQ139 (by decide) (by decide) cwQ139 c3).mp h; exact absurd h' (by decide)
theorem hM_140_0 (R : CoreRule) : R.f Q140 c0 := (R.condorcet Q140 c0 vQ140 (by decide) (by decide) cwQ140 c0).mpr rfl
theorem hN_140_1 (R : CoreRule) : ¬ R.f Q140 c1 := fun h => by have h' := (R.condorcet Q140 c0 vQ140 (by decide) (by decide) cwQ140 c1).mp h; exact absurd h' (by decide)
theorem hN_140_2 (R : CoreRule) : ¬ R.f Q140 c2 := fun h => by have h' := (R.condorcet Q140 c0 vQ140 (by decide) (by decide) cwQ140 c2).mp h; exact absurd h' (by decide)
theorem hN_140_3 (R : CoreRule) : ¬ R.f Q140 c3 := fun h => by have h' := (R.condorcet Q140 c0 vQ140 (by decide) (by decide) cwQ140 c3).mp h; exact absurd h' (by decide)
theorem hM_141_1 (R : CoreRule) : R.f Q141 c1 := (R.condorcet Q141 c1 vQ141 (by decide) (by decide) cwQ141 c1).mpr rfl
theorem hN_141_0 (R : CoreRule) : ¬ R.f Q141 c0 := fun h => by have h' := (R.condorcet Q141 c1 vQ141 (by decide) (by decide) cwQ141 c0).mp h; exact absurd h' (by decide)
theorem hN_141_2 (R : CoreRule) : ¬ R.f Q141 c2 := fun h => by have h' := (R.condorcet Q141 c1 vQ141 (by decide) (by decide) cwQ141 c2).mp h; exact absurd h' (by decide)
theorem hN_141_3 (R : CoreRule) : ¬ R.f Q141 c3 := fun h => by have h' := (R.condorcet Q141 c1 vQ141 (by decide) (by decide) cwQ141 c3).mp h; exact absurd h' (by decide)
theorem hM_142_1 (R : CoreRule) : R.f Q142 c1 := (R.condorcet Q142 c1 vQ142 (by decide) (by decide) cwQ142 c1).mpr rfl
theorem hN_142_0 (R : CoreRule) : ¬ R.f Q142 c0 := fun h => by have h' := (R.condorcet Q142 c1 vQ142 (by decide) (by decide) cwQ142 c0).mp h; exact absurd h' (by decide)
theorem hN_142_2 (R : CoreRule) : ¬ R.f Q142 c2 := fun h => by have h' := (R.condorcet Q142 c1 vQ142 (by decide) (by decide) cwQ142 c2).mp h; exact absurd h' (by decide)
theorem hN_142_3 (R : CoreRule) : ¬ R.f Q142 c3 := fun h => by have h' := (R.condorcet Q142 c1 vQ142 (by decide) (by decide) cwQ142 c3).mp h; exact absurd h' (by decide)
theorem hM_143_2 (R : CoreRule) : R.f Q143 c2 := (R.condorcet Q143 c2 vQ143 (by decide) (by decide) cwQ143 c2).mpr rfl
theorem hN_143_0 (R : CoreRule) : ¬ R.f Q143 c0 := fun h => by have h' := (R.condorcet Q143 c2 vQ143 (by decide) (by decide) cwQ143 c0).mp h; exact absurd h' (by decide)
theorem hN_143_1 (R : CoreRule) : ¬ R.f Q143 c1 := fun h => by have h' := (R.condorcet Q143 c2 vQ143 (by decide) (by decide) cwQ143 c1).mp h; exact absurd h' (by decide)
theorem hN_143_3 (R : CoreRule) : ¬ R.f Q143 c3 := fun h => by have h' := (R.condorcet Q143 c2 vQ143 (by decide) (by decide) cwQ143 c3).mp h; exact absurd h' (by decide)
theorem hM_144_2 (R : CoreRule) : R.f Q144 c2 := (R.condorcet Q144 c2 vQ144 (by decide) (by decide) cwQ144 c2).mpr rfl
theorem hN_144_0 (R : CoreRule) : ¬ R.f Q144 c0 := fun h => by have h' := (R.condorcet Q144 c2 vQ144 (by decide) (by decide) cwQ144 c0).mp h; exact absurd h' (by decide)
theorem hN_144_1 (R : CoreRule) : ¬ R.f Q144 c1 := fun h => by have h' := (R.condorcet Q144 c2 vQ144 (by decide) (by decide) cwQ144 c1).mp h; exact absurd h' (by decide)
theorem hN_144_3 (R : CoreRule) : ¬ R.f Q144 c3 := fun h => by have h' := (R.condorcet Q144 c2 vQ144 (by decide) (by decide) cwQ144 c3).mp h; exact absurd h' (by decide)
theorem hM_145_2 (R : CoreRule) : R.f Q145 c2 := (R.condorcet Q145 c2 vQ145 (by decide) (by decide) cwQ145 c2).mpr rfl
theorem hN_145_0 (R : CoreRule) : ¬ R.f Q145 c0 := fun h => by have h' := (R.condorcet Q145 c2 vQ145 (by decide) (by decide) cwQ145 c0).mp h; exact absurd h' (by decide)
theorem hN_145_1 (R : CoreRule) : ¬ R.f Q145 c1 := fun h => by have h' := (R.condorcet Q145 c2 vQ145 (by decide) (by decide) cwQ145 c1).mp h; exact absurd h' (by decide)
theorem hN_145_3 (R : CoreRule) : ¬ R.f Q145 c3 := fun h => by have h' := (R.condorcet Q145 c2 vQ145 (by decide) (by decide) cwQ145 c3).mp h; exact absurd h' (by decide)
theorem hM_146_0 (R : CoreRule) : R.f Q146 c0 := (R.condorcet Q146 c0 vQ146 (by decide) (by decide) cwQ146 c0).mpr rfl
theorem hN_146_1 (R : CoreRule) : ¬ R.f Q146 c1 := fun h => by have h' := (R.condorcet Q146 c0 vQ146 (by decide) (by decide) cwQ146 c1).mp h; exact absurd h' (by decide)
theorem hN_146_2 (R : CoreRule) : ¬ R.f Q146 c2 := fun h => by have h' := (R.condorcet Q146 c0 vQ146 (by decide) (by decide) cwQ146 c2).mp h; exact absurd h' (by decide)
theorem hN_146_3 (R : CoreRule) : ¬ R.f Q146 c3 := fun h => by have h' := (R.condorcet Q146 c0 vQ146 (by decide) (by decide) cwQ146 c3).mp h; exact absurd h' (by decide)
theorem hM_147_1 (R : CoreRule) : R.f Q147 c1 := (R.condorcet Q147 c1 vQ147 (by decide) (by decide) cwQ147 c1).mpr rfl
theorem hN_147_0 (R : CoreRule) : ¬ R.f Q147 c0 := fun h => by have h' := (R.condorcet Q147 c1 vQ147 (by decide) (by decide) cwQ147 c0).mp h; exact absurd h' (by decide)
theorem hN_147_2 (R : CoreRule) : ¬ R.f Q147 c2 := fun h => by have h' := (R.condorcet Q147 c1 vQ147 (by decide) (by decide) cwQ147 c2).mp h; exact absurd h' (by decide)
theorem hN_147_3 (R : CoreRule) : ¬ R.f Q147 c3 := fun h => by have h' := (R.condorcet Q147 c1 vQ147 (by decide) (by decide) cwQ147 c3).mp h; exact absurd h' (by decide)
theorem hM_148_0 (R : CoreRule) : R.f Q148 c0 := (R.condorcet Q148 c0 vQ148 (by decide) (by decide) cwQ148 c0).mpr rfl
theorem hN_148_1 (R : CoreRule) : ¬ R.f Q148 c1 := fun h => by have h' := (R.condorcet Q148 c0 vQ148 (by decide) (by decide) cwQ148 c1).mp h; exact absurd h' (by decide)
theorem hN_148_2 (R : CoreRule) : ¬ R.f Q148 c2 := fun h => by have h' := (R.condorcet Q148 c0 vQ148 (by decide) (by decide) cwQ148 c2).mp h; exact absurd h' (by decide)
theorem hN_148_3 (R : CoreRule) : ¬ R.f Q148 c3 := fun h => by have h' := (R.condorcet Q148 c0 vQ148 (by decide) (by decide) cwQ148 c3).mp h; exact absurd h' (by decide)
theorem hM_149_1 (R : CoreRule) : R.f Q149 c1 := (R.condorcet Q149 c1 vQ149 (by decide) (by decide) cwQ149 c1).mpr rfl
theorem hN_149_0 (R : CoreRule) : ¬ R.f Q149 c0 := fun h => by have h' := (R.condorcet Q149 c1 vQ149 (by decide) (by decide) cwQ149 c0).mp h; exact absurd h' (by decide)
theorem hN_149_2 (R : CoreRule) : ¬ R.f Q149 c2 := fun h => by have h' := (R.condorcet Q149 c1 vQ149 (by decide) (by decide) cwQ149 c2).mp h; exact absurd h' (by decide)
theorem hN_149_3 (R : CoreRule) : ¬ R.f Q149 c3 := fun h => by have h' := (R.condorcet Q149 c1 vQ149 (by decide) (by decide) cwQ149 c3).mp h; exact absurd h' (by decide)
theorem hM_150_0 (R : CoreRule) : R.f Q150 c0 := (R.condorcet Q150 c0 vQ150 (by decide) (by decide) cwQ150 c0).mpr rfl
theorem hN_150_1 (R : CoreRule) : ¬ R.f Q150 c1 := fun h => by have h' := (R.condorcet Q150 c0 vQ150 (by decide) (by decide) cwQ150 c1).mp h; exact absurd h' (by decide)
theorem hN_150_2 (R : CoreRule) : ¬ R.f Q150 c2 := fun h => by have h' := (R.condorcet Q150 c0 vQ150 (by decide) (by decide) cwQ150 c2).mp h; exact absurd h' (by decide)
theorem hN_150_3 (R : CoreRule) : ¬ R.f Q150 c3 := fun h => by have h' := (R.condorcet Q150 c0 vQ150 (by decide) (by decide) cwQ150 c3).mp h; exact absurd h' (by decide)
theorem hM_151_1 (R : CoreRule) : R.f Q151 c1 := (R.condorcet Q151 c1 vQ151 (by decide) (by decide) cwQ151 c1).mpr rfl
theorem hN_151_0 (R : CoreRule) : ¬ R.f Q151 c0 := fun h => by have h' := (R.condorcet Q151 c1 vQ151 (by decide) (by decide) cwQ151 c0).mp h; exact absurd h' (by decide)
theorem hN_151_2 (R : CoreRule) : ¬ R.f Q151 c2 := fun h => by have h' := (R.condorcet Q151 c1 vQ151 (by decide) (by decide) cwQ151 c2).mp h; exact absurd h' (by decide)
theorem hN_151_3 (R : CoreRule) : ¬ R.f Q151 c3 := fun h => by have h' := (R.condorcet Q151 c1 vQ151 (by decide) (by decide) cwQ151 c3).mp h; exact absurd h' (by decide)
theorem hM_152_1 (R : CoreRule) : R.f Q152 c1 := (R.condorcet Q152 c1 vQ152 (by decide) (by decide) cwQ152 c1).mpr rfl
theorem hN_152_0 (R : CoreRule) : ¬ R.f Q152 c0 := fun h => by have h' := (R.condorcet Q152 c1 vQ152 (by decide) (by decide) cwQ152 c0).mp h; exact absurd h' (by decide)
theorem hN_152_2 (R : CoreRule) : ¬ R.f Q152 c2 := fun h => by have h' := (R.condorcet Q152 c1 vQ152 (by decide) (by decide) cwQ152 c2).mp h; exact absurd h' (by decide)
theorem hN_152_3 (R : CoreRule) : ¬ R.f Q152 c3 := fun h => by have h' := (R.condorcet Q152 c1 vQ152 (by decide) (by decide) cwQ152 c3).mp h; exact absurd h' (by decide)
theorem hM_153_3 (R : CoreRule) : R.f Q153 c3 := (R.condorcet Q153 c3 vQ153 (by decide) (by decide) cwQ153 c3).mpr rfl
theorem hN_153_0 (R : CoreRule) : ¬ R.f Q153 c0 := fun h => by have h' := (R.condorcet Q153 c3 vQ153 (by decide) (by decide) cwQ153 c0).mp h; exact absurd h' (by decide)
theorem hN_153_1 (R : CoreRule) : ¬ R.f Q153 c1 := fun h => by have h' := (R.condorcet Q153 c3 vQ153 (by decide) (by decide) cwQ153 c1).mp h; exact absurd h' (by decide)
theorem hN_153_2 (R : CoreRule) : ¬ R.f Q153 c2 := fun h => by have h' := (R.condorcet Q153 c3 vQ153 (by decide) (by decide) cwQ153 c2).mp h; exact absurd h' (by decide)
theorem hM_154_3 (R : CoreRule) : R.f Q154 c3 := (R.condorcet Q154 c3 vQ154 (by decide) (by decide) cwQ154 c3).mpr rfl
theorem hN_154_0 (R : CoreRule) : ¬ R.f Q154 c0 := fun h => by have h' := (R.condorcet Q154 c3 vQ154 (by decide) (by decide) cwQ154 c0).mp h; exact absurd h' (by decide)
theorem hN_154_1 (R : CoreRule) : ¬ R.f Q154 c1 := fun h => by have h' := (R.condorcet Q154 c3 vQ154 (by decide) (by decide) cwQ154 c1).mp h; exact absurd h' (by decide)
theorem hN_154_2 (R : CoreRule) : ¬ R.f Q154 c2 := fun h => by have h' := (R.condorcet Q154 c3 vQ154 (by decide) (by decide) cwQ154 c2).mp h; exact absurd h' (by decide)
theorem hM_155_1 (R : CoreRule) : R.f Q155 c1 := (R.condorcet Q155 c1 vQ155 (by decide) (by decide) cwQ155 c1).mpr rfl
theorem hN_155_0 (R : CoreRule) : ¬ R.f Q155 c0 := fun h => by have h' := (R.condorcet Q155 c1 vQ155 (by decide) (by decide) cwQ155 c0).mp h; exact absurd h' (by decide)
theorem hN_155_2 (R : CoreRule) : ¬ R.f Q155 c2 := fun h => by have h' := (R.condorcet Q155 c1 vQ155 (by decide) (by decide) cwQ155 c2).mp h; exact absurd h' (by decide)
theorem hN_155_3 (R : CoreRule) : ¬ R.f Q155 c3 := fun h => by have h' := (R.condorcet Q155 c1 vQ155 (by decide) (by decide) cwQ155 c3).mp h; exact absurd h' (by decide)
theorem hM_156_2 (R : CoreRule) : R.f Q156 c2 := (R.condorcet Q156 c2 vQ156 (by decide) (by decide) cwQ156 c2).mpr rfl
theorem hN_156_0 (R : CoreRule) : ¬ R.f Q156 c0 := fun h => by have h' := (R.condorcet Q156 c2 vQ156 (by decide) (by decide) cwQ156 c0).mp h; exact absurd h' (by decide)
theorem hN_156_1 (R : CoreRule) : ¬ R.f Q156 c1 := fun h => by have h' := (R.condorcet Q156 c2 vQ156 (by decide) (by decide) cwQ156 c1).mp h; exact absurd h' (by decide)
theorem hN_156_3 (R : CoreRule) : ¬ R.f Q156 c3 := fun h => by have h' := (R.condorcet Q156 c2 vQ156 (by decide) (by decide) cwQ156 c3).mp h; exact absurd h' (by decide)
theorem hM_157_2 (R : CoreRule) : R.f Q157 c2 := (R.condorcet Q157 c2 vQ157 (by decide) (by decide) cwQ157 c2).mpr rfl
theorem hN_157_0 (R : CoreRule) : ¬ R.f Q157 c0 := fun h => by have h' := (R.condorcet Q157 c2 vQ157 (by decide) (by decide) cwQ157 c0).mp h; exact absurd h' (by decide)
theorem hN_157_1 (R : CoreRule) : ¬ R.f Q157 c1 := fun h => by have h' := (R.condorcet Q157 c2 vQ157 (by decide) (by decide) cwQ157 c1).mp h; exact absurd h' (by decide)
theorem hN_157_3 (R : CoreRule) : ¬ R.f Q157 c3 := fun h => by have h' := (R.condorcet Q157 c2 vQ157 (by decide) (by decide) cwQ157 c3).mp h; exact absurd h' (by decide)
theorem hM_158_2 (R : CoreRule) : R.f Q158 c2 := (R.condorcet Q158 c2 vQ158 (by decide) (by decide) cwQ158 c2).mpr rfl
theorem hN_158_0 (R : CoreRule) : ¬ R.f Q158 c0 := fun h => by have h' := (R.condorcet Q158 c2 vQ158 (by decide) (by decide) cwQ158 c0).mp h; exact absurd h' (by decide)
theorem hN_158_1 (R : CoreRule) : ¬ R.f Q158 c1 := fun h => by have h' := (R.condorcet Q158 c2 vQ158 (by decide) (by decide) cwQ158 c1).mp h; exact absurd h' (by decide)
theorem hN_158_3 (R : CoreRule) : ¬ R.f Q158 c3 := fun h => by have h' := (R.condorcet Q158 c2 vQ158 (by decide) (by decide) cwQ158 c3).mp h; exact absurd h' (by decide)
theorem hM_159_1 (R : CoreRule) : R.f Q159 c1 := (R.condorcet Q159 c1 vQ159 (by decide) (by decide) cwQ159 c1).mpr rfl
theorem hN_159_0 (R : CoreRule) : ¬ R.f Q159 c0 := fun h => by have h' := (R.condorcet Q159 c1 vQ159 (by decide) (by decide) cwQ159 c0).mp h; exact absurd h' (by decide)
theorem hN_159_2 (R : CoreRule) : ¬ R.f Q159 c2 := fun h => by have h' := (R.condorcet Q159 c1 vQ159 (by decide) (by decide) cwQ159 c2).mp h; exact absurd h' (by decide)
theorem hN_159_3 (R : CoreRule) : ¬ R.f Q159 c3 := fun h => by have h' := (R.condorcet Q159 c1 vQ159 (by decide) (by decide) cwQ159 c3).mp h; exact absurd h' (by decide)
theorem hM_160_0 (R : CoreRule) : R.f Q160 c0 := (R.condorcet Q160 c0 vQ160 (by decide) (by decide) cwQ160 c0).mpr rfl
theorem hN_160_1 (R : CoreRule) : ¬ R.f Q160 c1 := fun h => by have h' := (R.condorcet Q160 c0 vQ160 (by decide) (by decide) cwQ160 c1).mp h; exact absurd h' (by decide)
theorem hN_160_2 (R : CoreRule) : ¬ R.f Q160 c2 := fun h => by have h' := (R.condorcet Q160 c0 vQ160 (by decide) (by decide) cwQ160 c2).mp h; exact absurd h' (by decide)
theorem hN_160_3 (R : CoreRule) : ¬ R.f Q160 c3 := fun h => by have h' := (R.condorcet Q160 c0 vQ160 (by decide) (by decide) cwQ160 c3).mp h; exact absurd h' (by decide)
theorem hM_161_2 (R : CoreRule) : R.f Q161 c2 := (R.condorcet Q161 c2 vQ161 (by decide) (by decide) cwQ161 c2).mpr rfl
theorem hN_161_0 (R : CoreRule) : ¬ R.f Q161 c0 := fun h => by have h' := (R.condorcet Q161 c2 vQ161 (by decide) (by decide) cwQ161 c0).mp h; exact absurd h' (by decide)
theorem hN_161_1 (R : CoreRule) : ¬ R.f Q161 c1 := fun h => by have h' := (R.condorcet Q161 c2 vQ161 (by decide) (by decide) cwQ161 c1).mp h; exact absurd h' (by decide)
theorem hN_161_3 (R : CoreRule) : ¬ R.f Q161 c3 := fun h => by have h' := (R.condorcet Q161 c2 vQ161 (by decide) (by decide) cwQ161 c3).mp h; exact absurd h' (by decide)
theorem hM_162_0 (R : CoreRule) : R.f Q162 c0 := (R.condorcet Q162 c0 vQ162 (by decide) (by decide) cwQ162 c0).mpr rfl
theorem hN_162_1 (R : CoreRule) : ¬ R.f Q162 c1 := fun h => by have h' := (R.condorcet Q162 c0 vQ162 (by decide) (by decide) cwQ162 c1).mp h; exact absurd h' (by decide)
theorem hN_162_2 (R : CoreRule) : ¬ R.f Q162 c2 := fun h => by have h' := (R.condorcet Q162 c0 vQ162 (by decide) (by decide) cwQ162 c2).mp h; exact absurd h' (by decide)
theorem hN_162_3 (R : CoreRule) : ¬ R.f Q162 c3 := fun h => by have h' := (R.condorcet Q162 c0 vQ162 (by decide) (by decide) cwQ162 c3).mp h; exact absurd h' (by decide)
theorem hM_163_1 (R : CoreRule) : R.f Q163 c1 := (R.condorcet Q163 c1 vQ163 (by decide) (by decide) cwQ163 c1).mpr rfl
theorem hN_163_0 (R : CoreRule) : ¬ R.f Q163 c0 := fun h => by have h' := (R.condorcet Q163 c1 vQ163 (by decide) (by decide) cwQ163 c0).mp h; exact absurd h' (by decide)
theorem hN_163_2 (R : CoreRule) : ¬ R.f Q163 c2 := fun h => by have h' := (R.condorcet Q163 c1 vQ163 (by decide) (by decide) cwQ163 c2).mp h; exact absurd h' (by decide)
theorem hN_163_3 (R : CoreRule) : ¬ R.f Q163 c3 := fun h => by have h' := (R.condorcet Q163 c1 vQ163 (by decide) (by decide) cwQ163 c3).mp h; exact absurd h' (by decide)
theorem hM_164_2 (R : CoreRule) : R.f Q164 c2 := (R.condorcet Q164 c2 vQ164 (by decide) (by decide) cwQ164 c2).mpr rfl
theorem hN_164_0 (R : CoreRule) : ¬ R.f Q164 c0 := fun h => by have h' := (R.condorcet Q164 c2 vQ164 (by decide) (by decide) cwQ164 c0).mp h; exact absurd h' (by decide)
theorem hN_164_1 (R : CoreRule) : ¬ R.f Q164 c1 := fun h => by have h' := (R.condorcet Q164 c2 vQ164 (by decide) (by decide) cwQ164 c1).mp h; exact absurd h' (by decide)
theorem hN_164_3 (R : CoreRule) : ¬ R.f Q164 c3 := fun h => by have h' := (R.condorcet Q164 c2 vQ164 (by decide) (by decide) cwQ164 c3).mp h; exact absurd h' (by decide)
theorem hM_165_2 (R : CoreRule) : R.f Q165 c2 := (R.condorcet Q165 c2 vQ165 (by decide) (by decide) cwQ165 c2).mpr rfl
theorem hN_165_0 (R : CoreRule) : ¬ R.f Q165 c0 := fun h => by have h' := (R.condorcet Q165 c2 vQ165 (by decide) (by decide) cwQ165 c0).mp h; exact absurd h' (by decide)
theorem hN_165_1 (R : CoreRule) : ¬ R.f Q165 c1 := fun h => by have h' := (R.condorcet Q165 c2 vQ165 (by decide) (by decide) cwQ165 c1).mp h; exact absurd h' (by decide)
theorem hN_165_3 (R : CoreRule) : ¬ R.f Q165 c3 := fun h => by have h' := (R.condorcet Q165 c2 vQ165 (by decide) (by decide) cwQ165 c3).mp h; exact absurd h' (by decide)
theorem hM_166_2 (R : CoreRule) : R.f Q166 c2 := (R.condorcet Q166 c2 vQ166 (by decide) (by decide) cwQ166 c2).mpr rfl
theorem hN_166_0 (R : CoreRule) : ¬ R.f Q166 c0 := fun h => by have h' := (R.condorcet Q166 c2 vQ166 (by decide) (by decide) cwQ166 c0).mp h; exact absurd h' (by decide)
theorem hN_166_1 (R : CoreRule) : ¬ R.f Q166 c1 := fun h => by have h' := (R.condorcet Q166 c2 vQ166 (by decide) (by decide) cwQ166 c1).mp h; exact absurd h' (by decide)
theorem hN_166_3 (R : CoreRule) : ¬ R.f Q166 c3 := fun h => by have h' := (R.condorcet Q166 c2 vQ166 (by decide) (by decide) cwQ166 c3).mp h; exact absurd h' (by decide)
theorem hM_167_0 (R : CoreRule) : R.f Q167 c0 := (R.condorcet Q167 c0 vQ167 (by decide) (by decide) cwQ167 c0).mpr rfl
theorem hN_167_1 (R : CoreRule) : ¬ R.f Q167 c1 := fun h => by have h' := (R.condorcet Q167 c0 vQ167 (by decide) (by decide) cwQ167 c1).mp h; exact absurd h' (by decide)
theorem hN_167_2 (R : CoreRule) : ¬ R.f Q167 c2 := fun h => by have h' := (R.condorcet Q167 c0 vQ167 (by decide) (by decide) cwQ167 c2).mp h; exact absurd h' (by decide)
theorem hN_167_3 (R : CoreRule) : ¬ R.f Q167 c3 := fun h => by have h' := (R.condorcet Q167 c0 vQ167 (by decide) (by decide) cwQ167 c3).mp h; exact absurd h' (by decide)
theorem hM_168_2 (R : CoreRule) : R.f Q168 c2 := (R.condorcet Q168 c2 vQ168 (by decide) (by decide) cwQ168 c2).mpr rfl
theorem hN_168_0 (R : CoreRule) : ¬ R.f Q168 c0 := fun h => by have h' := (R.condorcet Q168 c2 vQ168 (by decide) (by decide) cwQ168 c0).mp h; exact absurd h' (by decide)
theorem hN_168_1 (R : CoreRule) : ¬ R.f Q168 c1 := fun h => by have h' := (R.condorcet Q168 c2 vQ168 (by decide) (by decide) cwQ168 c1).mp h; exact absurd h' (by decide)
theorem hN_168_3 (R : CoreRule) : ¬ R.f Q168 c3 := fun h => by have h' := (R.condorcet Q168 c2 vQ168 (by decide) (by decide) cwQ168 c3).mp h; exact absurd h' (by decide)
theorem hM_169_2 (R : CoreRule) : R.f Q169 c2 := (R.condorcet Q169 c2 vQ169 (by decide) (by decide) cwQ169 c2).mpr rfl
theorem hN_169_0 (R : CoreRule) : ¬ R.f Q169 c0 := fun h => by have h' := (R.condorcet Q169 c2 vQ169 (by decide) (by decide) cwQ169 c0).mp h; exact absurd h' (by decide)
theorem hN_169_1 (R : CoreRule) : ¬ R.f Q169 c1 := fun h => by have h' := (R.condorcet Q169 c2 vQ169 (by decide) (by decide) cwQ169 c1).mp h; exact absurd h' (by decide)
theorem hN_169_3 (R : CoreRule) : ¬ R.f Q169 c3 := fun h => by have h' := (R.condorcet Q169 c2 vQ169 (by decide) (by decide) cwQ169 c3).mp h; exact absurd h' (by decide)
theorem hM_170_2 (R : CoreRule) : R.f Q170 c2 := (R.condorcet Q170 c2 vQ170 (by decide) (by decide) cwQ170 c2).mpr rfl
theorem hN_170_0 (R : CoreRule) : ¬ R.f Q170 c0 := fun h => by have h' := (R.condorcet Q170 c2 vQ170 (by decide) (by decide) cwQ170 c0).mp h; exact absurd h' (by decide)
theorem hN_170_1 (R : CoreRule) : ¬ R.f Q170 c1 := fun h => by have h' := (R.condorcet Q170 c2 vQ170 (by decide) (by decide) cwQ170 c1).mp h; exact absurd h' (by decide)
theorem hN_170_3 (R : CoreRule) : ¬ R.f Q170 c3 := fun h => by have h' := (R.condorcet Q170 c2 vQ170 (by decide) (by decide) cwQ170 c3).mp h; exact absurd h' (by decide)
theorem hM_171_0 (R : CoreRule) : R.f Q171 c0 := (R.condorcet Q171 c0 vQ171 (by decide) (by decide) cwQ171 c0).mpr rfl
theorem hN_171_1 (R : CoreRule) : ¬ R.f Q171 c1 := fun h => by have h' := (R.condorcet Q171 c0 vQ171 (by decide) (by decide) cwQ171 c1).mp h; exact absurd h' (by decide)
theorem hN_171_2 (R : CoreRule) : ¬ R.f Q171 c2 := fun h => by have h' := (R.condorcet Q171 c0 vQ171 (by decide) (by decide) cwQ171 c2).mp h; exact absurd h' (by decide)
theorem hN_171_3 (R : CoreRule) : ¬ R.f Q171 c3 := fun h => by have h' := (R.condorcet Q171 c0 vQ171 (by decide) (by decide) cwQ171 c3).mp h; exact absurd h' (by decide)
theorem hM_172_0 (R : CoreRule) : R.f Q172 c0 := (R.condorcet Q172 c0 vQ172 (by decide) (by decide) cwQ172 c0).mpr rfl
theorem hN_172_1 (R : CoreRule) : ¬ R.f Q172 c1 := fun h => by have h' := (R.condorcet Q172 c0 vQ172 (by decide) (by decide) cwQ172 c1).mp h; exact absurd h' (by decide)
theorem hN_172_2 (R : CoreRule) : ¬ R.f Q172 c2 := fun h => by have h' := (R.condorcet Q172 c0 vQ172 (by decide) (by decide) cwQ172 c2).mp h; exact absurd h' (by decide)
theorem hN_172_3 (R : CoreRule) : ¬ R.f Q172 c3 := fun h => by have h' := (R.condorcet Q172 c0 vQ172 (by decide) (by decide) cwQ172 c3).mp h; exact absurd h' (by decide)
theorem hM_173_1 (R : CoreRule) : R.f Q173 c1 := (R.condorcet Q173 c1 vQ173 (by decide) (by decide) cwQ173 c1).mpr rfl
theorem hN_173_0 (R : CoreRule) : ¬ R.f Q173 c0 := fun h => by have h' := (R.condorcet Q173 c1 vQ173 (by decide) (by decide) cwQ173 c0).mp h; exact absurd h' (by decide)
theorem hN_173_2 (R : CoreRule) : ¬ R.f Q173 c2 := fun h => by have h' := (R.condorcet Q173 c1 vQ173 (by decide) (by decide) cwQ173 c2).mp h; exact absurd h' (by decide)
theorem hN_173_3 (R : CoreRule) : ¬ R.f Q173 c3 := fun h => by have h' := (R.condorcet Q173 c1 vQ173 (by decide) (by decide) cwQ173 c3).mp h; exact absurd h' (by decide)
theorem hM_174_2 (R : CoreRule) : R.f Q174 c2 := (R.condorcet Q174 c2 vQ174 (by decide) (by decide) cwQ174 c2).mpr rfl
theorem hN_174_0 (R : CoreRule) : ¬ R.f Q174 c0 := fun h => by have h' := (R.condorcet Q174 c2 vQ174 (by decide) (by decide) cwQ174 c0).mp h; exact absurd h' (by decide)
theorem hN_174_1 (R : CoreRule) : ¬ R.f Q174 c1 := fun h => by have h' := (R.condorcet Q174 c2 vQ174 (by decide) (by decide) cwQ174 c1).mp h; exact absurd h' (by decide)
theorem hN_174_3 (R : CoreRule) : ¬ R.f Q174 c3 := fun h => by have h' := (R.condorcet Q174 c2 vQ174 (by decide) (by decide) cwQ174 c3).mp h; exact absurd h' (by decide)
theorem hM_175_3 (R : CoreRule) : R.f Q175 c3 := (R.condorcet Q175 c3 vQ175 (by decide) (by decide) cwQ175 c3).mpr rfl
theorem hN_175_0 (R : CoreRule) : ¬ R.f Q175 c0 := fun h => by have h' := (R.condorcet Q175 c3 vQ175 (by decide) (by decide) cwQ175 c0).mp h; exact absurd h' (by decide)
theorem hN_175_1 (R : CoreRule) : ¬ R.f Q175 c1 := fun h => by have h' := (R.condorcet Q175 c3 vQ175 (by decide) (by decide) cwQ175 c1).mp h; exact absurd h' (by decide)
theorem hN_175_2 (R : CoreRule) : ¬ R.f Q175 c2 := fun h => by have h' := (R.condorcet Q175 c3 vQ175 (by decide) (by decide) cwQ175 c2).mp h; exact absurd h' (by decide)
theorem hM_176_0 (R : CoreRule) : R.f Q176 c0 := (R.condorcet Q176 c0 vQ176 (by decide) (by decide) cwQ176 c0).mpr rfl
theorem hN_176_1 (R : CoreRule) : ¬ R.f Q176 c1 := fun h => by have h' := (R.condorcet Q176 c0 vQ176 (by decide) (by decide) cwQ176 c1).mp h; exact absurd h' (by decide)
theorem hN_176_2 (R : CoreRule) : ¬ R.f Q176 c2 := fun h => by have h' := (R.condorcet Q176 c0 vQ176 (by decide) (by decide) cwQ176 c2).mp h; exact absurd h' (by decide)
theorem hN_176_3 (R : CoreRule) : ¬ R.f Q176 c3 := fun h => by have h' := (R.condorcet Q176 c0 vQ176 (by decide) (by decide) cwQ176 c3).mp h; exact absurd h' (by decide)
theorem hM_177_0 (R : CoreRule) : R.f Q177 c0 := (R.condorcet Q177 c0 vQ177 (by decide) (by decide) cwQ177 c0).mpr rfl
theorem hN_177_1 (R : CoreRule) : ¬ R.f Q177 c1 := fun h => by have h' := (R.condorcet Q177 c0 vQ177 (by decide) (by decide) cwQ177 c1).mp h; exact absurd h' (by decide)
theorem hN_177_2 (R : CoreRule) : ¬ R.f Q177 c2 := fun h => by have h' := (R.condorcet Q177 c0 vQ177 (by decide) (by decide) cwQ177 c2).mp h; exact absurd h' (by decide)
theorem hN_177_3 (R : CoreRule) : ¬ R.f Q177 c3 := fun h => by have h' := (R.condorcet Q177 c0 vQ177 (by decide) (by decide) cwQ177 c3).mp h; exact absurd h' (by decide)
theorem hM_178_3 (R : CoreRule) : R.f Q178 c3 := (R.condorcet Q178 c3 vQ178 (by decide) (by decide) cwQ178 c3).mpr rfl
theorem hN_178_0 (R : CoreRule) : ¬ R.f Q178 c0 := fun h => by have h' := (R.condorcet Q178 c3 vQ178 (by decide) (by decide) cwQ178 c0).mp h; exact absurd h' (by decide)
theorem hN_178_1 (R : CoreRule) : ¬ R.f Q178 c1 := fun h => by have h' := (R.condorcet Q178 c3 vQ178 (by decide) (by decide) cwQ178 c1).mp h; exact absurd h' (by decide)
theorem hN_178_2 (R : CoreRule) : ¬ R.f Q178 c2 := fun h => by have h' := (R.condorcet Q178 c3 vQ178 (by decide) (by decide) cwQ178 c2).mp h; exact absurd h' (by decide)
theorem hM_179_0 (R : CoreRule) : R.f Q179 c0 := (R.condorcet Q179 c0 vQ179 (by decide) (by decide) cwQ179 c0).mpr rfl
theorem hN_179_1 (R : CoreRule) : ¬ R.f Q179 c1 := fun h => by have h' := (R.condorcet Q179 c0 vQ179 (by decide) (by decide) cwQ179 c1).mp h; exact absurd h' (by decide)
theorem hN_179_2 (R : CoreRule) : ¬ R.f Q179 c2 := fun h => by have h' := (R.condorcet Q179 c0 vQ179 (by decide) (by decide) cwQ179 c2).mp h; exact absurd h' (by decide)
theorem hN_179_3 (R : CoreRule) : ¬ R.f Q179 c3 := fun h => by have h' := (R.condorcet Q179 c0 vQ179 (by decide) (by decide) cwQ179 c3).mp h; exact absurd h' (by decide)
theorem hM_180_0 (R : CoreRule) : R.f Q180 c0 := (R.condorcet Q180 c0 vQ180 (by decide) (by decide) cwQ180 c0).mpr rfl
theorem hN_180_1 (R : CoreRule) : ¬ R.f Q180 c1 := fun h => by have h' := (R.condorcet Q180 c0 vQ180 (by decide) (by decide) cwQ180 c1).mp h; exact absurd h' (by decide)
theorem hN_180_2 (R : CoreRule) : ¬ R.f Q180 c2 := fun h => by have h' := (R.condorcet Q180 c0 vQ180 (by decide) (by decide) cwQ180 c2).mp h; exact absurd h' (by decide)
theorem hN_180_3 (R : CoreRule) : ¬ R.f Q180 c3 := fun h => by have h' := (R.condorcet Q180 c0 vQ180 (by decide) (by decide) cwQ180 c3).mp h; exact absurd h' (by decide)
theorem hM_181_2 (R : CoreRule) : R.f Q181 c2 := (R.condorcet Q181 c2 vQ181 (by decide) (by decide) cwQ181 c2).mpr rfl
theorem hN_181_0 (R : CoreRule) : ¬ R.f Q181 c0 := fun h => by have h' := (R.condorcet Q181 c2 vQ181 (by decide) (by decide) cwQ181 c0).mp h; exact absurd h' (by decide)
theorem hN_181_1 (R : CoreRule) : ¬ R.f Q181 c1 := fun h => by have h' := (R.condorcet Q181 c2 vQ181 (by decide) (by decide) cwQ181 c1).mp h; exact absurd h' (by decide)
theorem hN_181_3 (R : CoreRule) : ¬ R.f Q181 c3 := fun h => by have h' := (R.condorcet Q181 c2 vQ181 (by decide) (by decide) cwQ181 c3).mp h; exact absurd h' (by decide)
theorem hM_182_0 (R : CoreRule) : R.f Q182 c0 := (R.condorcet Q182 c0 vQ182 (by decide) (by decide) cwQ182 c0).mpr rfl
theorem hN_182_1 (R : CoreRule) : ¬ R.f Q182 c1 := fun h => by have h' := (R.condorcet Q182 c0 vQ182 (by decide) (by decide) cwQ182 c1).mp h; exact absurd h' (by decide)
theorem hN_182_2 (R : CoreRule) : ¬ R.f Q182 c2 := fun h => by have h' := (R.condorcet Q182 c0 vQ182 (by decide) (by decide) cwQ182 c2).mp h; exact absurd h' (by decide)
theorem hN_182_3 (R : CoreRule) : ¬ R.f Q182 c3 := fun h => by have h' := (R.condorcet Q182 c0 vQ182 (by decide) (by decide) cwQ182 c3).mp h; exact absurd h' (by decide)
theorem hM_183_3 (R : CoreRule) : R.f Q183 c3 := (R.condorcet Q183 c3 vQ183 (by decide) (by decide) cwQ183 c3).mpr rfl
theorem hN_183_0 (R : CoreRule) : ¬ R.f Q183 c0 := fun h => by have h' := (R.condorcet Q183 c3 vQ183 (by decide) (by decide) cwQ183 c0).mp h; exact absurd h' (by decide)
theorem hN_183_1 (R : CoreRule) : ¬ R.f Q183 c1 := fun h => by have h' := (R.condorcet Q183 c3 vQ183 (by decide) (by decide) cwQ183 c1).mp h; exact absurd h' (by decide)
theorem hN_183_2 (R : CoreRule) : ¬ R.f Q183 c2 := fun h => by have h' := (R.condorcet Q183 c3 vQ183 (by decide) (by decide) cwQ183 c2).mp h; exact absurd h' (by decide)
theorem hM_184_3 (R : CoreRule) : R.f Q184 c3 := (R.condorcet Q184 c3 vQ184 (by decide) (by decide) cwQ184 c3).mpr rfl
theorem hN_184_0 (R : CoreRule) : ¬ R.f Q184 c0 := fun h => by have h' := (R.condorcet Q184 c3 vQ184 (by decide) (by decide) cwQ184 c0).mp h; exact absurd h' (by decide)
theorem hN_184_1 (R : CoreRule) : ¬ R.f Q184 c1 := fun h => by have h' := (R.condorcet Q184 c3 vQ184 (by decide) (by decide) cwQ184 c1).mp h; exact absurd h' (by decide)
theorem hN_184_2 (R : CoreRule) : ¬ R.f Q184 c2 := fun h => by have h' := (R.condorcet Q184 c3 vQ184 (by decide) (by decide) cwQ184 c2).mp h; exact absurd h' (by decide)
theorem hM_185_3 (R : CoreRule) : R.f Q185 c3 := (R.condorcet Q185 c3 vQ185 (by decide) (by decide) cwQ185 c3).mpr rfl
theorem hN_185_0 (R : CoreRule) : ¬ R.f Q185 c0 := fun h => by have h' := (R.condorcet Q185 c3 vQ185 (by decide) (by decide) cwQ185 c0).mp h; exact absurd h' (by decide)
theorem hN_185_1 (R : CoreRule) : ¬ R.f Q185 c1 := fun h => by have h' := (R.condorcet Q185 c3 vQ185 (by decide) (by decide) cwQ185 c1).mp h; exact absurd h' (by decide)
theorem hN_185_2 (R : CoreRule) : ¬ R.f Q185 c2 := fun h => by have h' := (R.condorcet Q185 c3 vQ185 (by decide) (by decide) cwQ185 c2).mp h; exact absurd h' (by decide)
theorem hM_186_2 (R : CoreRule) : R.f Q186 c2 := (R.condorcet Q186 c2 vQ186 (by decide) (by decide) cwQ186 c2).mpr rfl
theorem hN_186_0 (R : CoreRule) : ¬ R.f Q186 c0 := fun h => by have h' := (R.condorcet Q186 c2 vQ186 (by decide) (by decide) cwQ186 c0).mp h; exact absurd h' (by decide)
theorem hN_186_1 (R : CoreRule) : ¬ R.f Q186 c1 := fun h => by have h' := (R.condorcet Q186 c2 vQ186 (by decide) (by decide) cwQ186 c1).mp h; exact absurd h' (by decide)
theorem hN_186_3 (R : CoreRule) : ¬ R.f Q186 c3 := fun h => by have h' := (R.condorcet Q186 c2 vQ186 (by decide) (by decide) cwQ186 c3).mp h; exact absurd h' (by decide)
theorem hM_187_0 (R : CoreRule) : R.f Q187 c0 := (R.condorcet Q187 c0 vQ187 (by decide) (by decide) cwQ187 c0).mpr rfl
theorem hN_187_1 (R : CoreRule) : ¬ R.f Q187 c1 := fun h => by have h' := (R.condorcet Q187 c0 vQ187 (by decide) (by decide) cwQ187 c1).mp h; exact absurd h' (by decide)
theorem hN_187_2 (R : CoreRule) : ¬ R.f Q187 c2 := fun h => by have h' := (R.condorcet Q187 c0 vQ187 (by decide) (by decide) cwQ187 c2).mp h; exact absurd h' (by decide)
theorem hN_187_3 (R : CoreRule) : ¬ R.f Q187 c3 := fun h => by have h' := (R.condorcet Q187 c0 vQ187 (by decide) (by decide) cwQ187 c3).mp h; exact absurd h' (by decide)
theorem hM_188_3 (R : CoreRule) : R.f Q188 c3 := (R.condorcet Q188 c3 vQ188 (by decide) (by decide) cwQ188 c3).mpr rfl
theorem hN_188_0 (R : CoreRule) : ¬ R.f Q188 c0 := fun h => by have h' := (R.condorcet Q188 c3 vQ188 (by decide) (by decide) cwQ188 c0).mp h; exact absurd h' (by decide)
theorem hN_188_1 (R : CoreRule) : ¬ R.f Q188 c1 := fun h => by have h' := (R.condorcet Q188 c3 vQ188 (by decide) (by decide) cwQ188 c1).mp h; exact absurd h' (by decide)
theorem hN_188_2 (R : CoreRule) : ¬ R.f Q188 c2 := fun h => by have h' := (R.condorcet Q188 c3 vQ188 (by decide) (by decide) cwQ188 c2).mp h; exact absurd h' (by decide)
theorem hM_189_3 (R : CoreRule) : R.f Q189 c3 := (R.condorcet Q189 c3 vQ189 (by decide) (by decide) cwQ189 c3).mpr rfl
theorem hN_189_0 (R : CoreRule) : ¬ R.f Q189 c0 := fun h => by have h' := (R.condorcet Q189 c3 vQ189 (by decide) (by decide) cwQ189 c0).mp h; exact absurd h' (by decide)
theorem hN_189_1 (R : CoreRule) : ¬ R.f Q189 c1 := fun h => by have h' := (R.condorcet Q189 c3 vQ189 (by decide) (by decide) cwQ189 c1).mp h; exact absurd h' (by decide)
theorem hN_189_2 (R : CoreRule) : ¬ R.f Q189 c2 := fun h => by have h' := (R.condorcet Q189 c3 vQ189 (by decide) (by decide) cwQ189 c2).mp h; exact absurd h' (by decide)
theorem hM_190_3 (R : CoreRule) : R.f Q190 c3 := (R.condorcet Q190 c3 vQ190 (by decide) (by decide) cwQ190 c3).mpr rfl
theorem hN_190_0 (R : CoreRule) : ¬ R.f Q190 c0 := fun h => by have h' := (R.condorcet Q190 c3 vQ190 (by decide) (by decide) cwQ190 c0).mp h; exact absurd h' (by decide)
theorem hN_190_1 (R : CoreRule) : ¬ R.f Q190 c1 := fun h => by have h' := (R.condorcet Q190 c3 vQ190 (by decide) (by decide) cwQ190 c1).mp h; exact absurd h' (by decide)
theorem hN_190_2 (R : CoreRule) : ¬ R.f Q190 c2 := fun h => by have h' := (R.condorcet Q190 c3 vQ190 (by decide) (by decide) cwQ190 c2).mp h; exact absurd h' (by decide)
theorem hM_191_3 (R : CoreRule) : R.f Q191 c3 := (R.condorcet Q191 c3 vQ191 (by decide) (by decide) cwQ191 c3).mpr rfl
theorem hN_191_0 (R : CoreRule) : ¬ R.f Q191 c0 := fun h => by have h' := (R.condorcet Q191 c3 vQ191 (by decide) (by decide) cwQ191 c0).mp h; exact absurd h' (by decide)
theorem hN_191_1 (R : CoreRule) : ¬ R.f Q191 c1 := fun h => by have h' := (R.condorcet Q191 c3 vQ191 (by decide) (by decide) cwQ191 c1).mp h; exact absurd h' (by decide)
theorem hN_191_2 (R : CoreRule) : ¬ R.f Q191 c2 := fun h => by have h' := (R.condorcet Q191 c3 vQ191 (by decide) (by decide) cwQ191 c2).mp h; exact absurd h' (by decide)
theorem hM_192_0 (R : CoreRule) : R.f Q192 c0 := (R.condorcet Q192 c0 vQ192 (by decide) (by decide) cwQ192 c0).mpr rfl
theorem hN_192_1 (R : CoreRule) : ¬ R.f Q192 c1 := fun h => by have h' := (R.condorcet Q192 c0 vQ192 (by decide) (by decide) cwQ192 c1).mp h; exact absurd h' (by decide)
theorem hN_192_2 (R : CoreRule) : ¬ R.f Q192 c2 := fun h => by have h' := (R.condorcet Q192 c0 vQ192 (by decide) (by decide) cwQ192 c2).mp h; exact absurd h' (by decide)
theorem hN_192_3 (R : CoreRule) : ¬ R.f Q192 c3 := fun h => by have h' := (R.condorcet Q192 c0 vQ192 (by decide) (by decide) cwQ192 c3).mp h; exact absurd h' (by decide)
theorem hM_193_3 (R : CoreRule) : R.f Q193 c3 := (R.condorcet Q193 c3 vQ193 (by decide) (by decide) cwQ193 c3).mpr rfl
theorem hN_193_0 (R : CoreRule) : ¬ R.f Q193 c0 := fun h => by have h' := (R.condorcet Q193 c3 vQ193 (by decide) (by decide) cwQ193 c0).mp h; exact absurd h' (by decide)
theorem hN_193_1 (R : CoreRule) : ¬ R.f Q193 c1 := fun h => by have h' := (R.condorcet Q193 c3 vQ193 (by decide) (by decide) cwQ193 c1).mp h; exact absurd h' (by decide)
theorem hN_193_2 (R : CoreRule) : ¬ R.f Q193 c2 := fun h => by have h' := (R.condorcet Q193 c3 vQ193 (by decide) (by decide) cwQ193 c2).mp h; exact absurd h' (by decide)
theorem hM_194_3 (R : CoreRule) : R.f Q194 c3 := (R.condorcet Q194 c3 vQ194 (by decide) (by decide) cwQ194 c3).mpr rfl
theorem hN_194_0 (R : CoreRule) : ¬ R.f Q194 c0 := fun h => by have h' := (R.condorcet Q194 c3 vQ194 (by decide) (by decide) cwQ194 c0).mp h; exact absurd h' (by decide)
theorem hN_194_1 (R : CoreRule) : ¬ R.f Q194 c1 := fun h => by have h' := (R.condorcet Q194 c3 vQ194 (by decide) (by decide) cwQ194 c1).mp h; exact absurd h' (by decide)
theorem hN_194_2 (R : CoreRule) : ¬ R.f Q194 c2 := fun h => by have h' := (R.condorcet Q194 c3 vQ194 (by decide) (by decide) cwQ194 c2).mp h; exact absurd h' (by decide)
theorem hM_195_3 (R : CoreRule) : R.f Q195 c3 := (R.condorcet Q195 c3 vQ195 (by decide) (by decide) cwQ195 c3).mpr rfl
theorem hN_195_0 (R : CoreRule) : ¬ R.f Q195 c0 := fun h => by have h' := (R.condorcet Q195 c3 vQ195 (by decide) (by decide) cwQ195 c0).mp h; exact absurd h' (by decide)
theorem hN_195_1 (R : CoreRule) : ¬ R.f Q195 c1 := fun h => by have h' := (R.condorcet Q195 c3 vQ195 (by decide) (by decide) cwQ195 c1).mp h; exact absurd h' (by decide)
theorem hN_195_2 (R : CoreRule) : ¬ R.f Q195 c2 := fun h => by have h' := (R.condorcet Q195 c3 vQ195 (by decide) (by decide) cwQ195 c2).mp h; exact absurd h' (by decide)
theorem hM_196_3 (R : CoreRule) : R.f Q196 c3 := (R.condorcet Q196 c3 vQ196 (by decide) (by decide) cwQ196 c3).mpr rfl
theorem hN_196_0 (R : CoreRule) : ¬ R.f Q196 c0 := fun h => by have h' := (R.condorcet Q196 c3 vQ196 (by decide) (by decide) cwQ196 c0).mp h; exact absurd h' (by decide)
theorem hN_196_1 (R : CoreRule) : ¬ R.f Q196 c1 := fun h => by have h' := (R.condorcet Q196 c3 vQ196 (by decide) (by decide) cwQ196 c1).mp h; exact absurd h' (by decide)
theorem hN_196_2 (R : CoreRule) : ¬ R.f Q196 c2 := fun h => by have h' := (R.condorcet Q196 c3 vQ196 (by decide) (by decide) cwQ196 c2).mp h; exact absurd h' (by decide)
theorem hM_197_3 (R : CoreRule) : R.f Q197 c3 := (R.condorcet Q197 c3 vQ197 (by decide) (by decide) cwQ197 c3).mpr rfl
theorem hN_197_0 (R : CoreRule) : ¬ R.f Q197 c0 := fun h => by have h' := (R.condorcet Q197 c3 vQ197 (by decide) (by decide) cwQ197 c0).mp h; exact absurd h' (by decide)
theorem hN_197_1 (R : CoreRule) : ¬ R.f Q197 c1 := fun h => by have h' := (R.condorcet Q197 c3 vQ197 (by decide) (by decide) cwQ197 c1).mp h; exact absurd h' (by decide)
theorem hN_197_2 (R : CoreRule) : ¬ R.f Q197 c2 := fun h => by have h' := (R.condorcet Q197 c3 vQ197 (by decide) (by decide) cwQ197 c2).mp h; exact absurd h' (by decide)
theorem hM_198_3 (R : CoreRule) : R.f Q198 c3 := (R.condorcet Q198 c3 vQ198 (by decide) (by decide) cwQ198 c3).mpr rfl
theorem hN_198_0 (R : CoreRule) : ¬ R.f Q198 c0 := fun h => by have h' := (R.condorcet Q198 c3 vQ198 (by decide) (by decide) cwQ198 c0).mp h; exact absurd h' (by decide)
theorem hN_198_1 (R : CoreRule) : ¬ R.f Q198 c1 := fun h => by have h' := (R.condorcet Q198 c3 vQ198 (by decide) (by decide) cwQ198 c1).mp h; exact absurd h' (by decide)
theorem hN_198_2 (R : CoreRule) : ¬ R.f Q198 c2 := fun h => by have h' := (R.condorcet Q198 c3 vQ198 (by decide) (by decide) cwQ198 c2).mp h; exact absurd h' (by decide)
theorem hM_199_3 (R : CoreRule) : R.f Q199 c3 := (R.condorcet Q199 c3 vQ199 (by decide) (by decide) cwQ199 c3).mpr rfl
theorem hN_199_0 (R : CoreRule) : ¬ R.f Q199 c0 := fun h => by have h' := (R.condorcet Q199 c3 vQ199 (by decide) (by decide) cwQ199 c0).mp h; exact absurd h' (by decide)
theorem hN_199_1 (R : CoreRule) : ¬ R.f Q199 c1 := fun h => by have h' := (R.condorcet Q199 c3 vQ199 (by decide) (by decide) cwQ199 c1).mp h; exact absurd h' (by decide)
theorem hN_199_2 (R : CoreRule) : ¬ R.f Q199 c2 := fun h => by have h' := (R.condorcet Q199 c3 vQ199 (by decide) (by decide) cwQ199 c2).mp h; exact absurd h' (by decide)
theorem hM_200_3 (R : CoreRule) : R.f Q200 c3 := (R.condorcet Q200 c3 vQ200 (by decide) (by decide) cwQ200 c3).mpr rfl
theorem hN_200_0 (R : CoreRule) : ¬ R.f Q200 c0 := fun h => by have h' := (R.condorcet Q200 c3 vQ200 (by decide) (by decide) cwQ200 c0).mp h; exact absurd h' (by decide)
theorem hN_200_1 (R : CoreRule) : ¬ R.f Q200 c1 := fun h => by have h' := (R.condorcet Q200 c3 vQ200 (by decide) (by decide) cwQ200 c1).mp h; exact absurd h' (by decide)
theorem hN_200_2 (R : CoreRule) : ¬ R.f Q200 c2 := fun h => by have h' := (R.condorcet Q200 c3 vQ200 (by decide) (by decide) cwQ200 c2).mp h; exact absurd h' (by decide)
theorem hM_201_3 (R : CoreRule) : R.f Q201 c3 := (R.condorcet Q201 c3 vQ201 (by decide) (by decide) cwQ201 c3).mpr rfl
theorem hN_201_0 (R : CoreRule) : ¬ R.f Q201 c0 := fun h => by have h' := (R.condorcet Q201 c3 vQ201 (by decide) (by decide) cwQ201 c0).mp h; exact absurd h' (by decide)
theorem hN_201_1 (R : CoreRule) : ¬ R.f Q201 c1 := fun h => by have h' := (R.condorcet Q201 c3 vQ201 (by decide) (by decide) cwQ201 c1).mp h; exact absurd h' (by decide)
theorem hN_201_2 (R : CoreRule) : ¬ R.f Q201 c2 := fun h => by have h' := (R.condorcet Q201 c3 vQ201 (by decide) (by decide) cwQ201 c2).mp h; exact absurd h' (by decide)
theorem hM_202_1 (R : CoreRule) : R.f Q202 c1 := (R.condorcet Q202 c1 vQ202 (by decide) (by decide) cwQ202 c1).mpr rfl
theorem hN_202_0 (R : CoreRule) : ¬ R.f Q202 c0 := fun h => by have h' := (R.condorcet Q202 c1 vQ202 (by decide) (by decide) cwQ202 c0).mp h; exact absurd h' (by decide)
theorem hN_202_2 (R : CoreRule) : ¬ R.f Q202 c2 := fun h => by have h' := (R.condorcet Q202 c1 vQ202 (by decide) (by decide) cwQ202 c2).mp h; exact absurd h' (by decide)
theorem hN_202_3 (R : CoreRule) : ¬ R.f Q202 c3 := fun h => by have h' := (R.condorcet Q202 c1 vQ202 (by decide) (by decide) cwQ202 c3).mp h; exact absurd h' (by decide)
theorem hM_203_2 (R : CoreRule) : R.f Q203 c2 := (R.condorcet Q203 c2 vQ203 (by decide) (by decide) cwQ203 c2).mpr rfl
theorem hN_203_0 (R : CoreRule) : ¬ R.f Q203 c0 := fun h => by have h' := (R.condorcet Q203 c2 vQ203 (by decide) (by decide) cwQ203 c0).mp h; exact absurd h' (by decide)
theorem hN_203_1 (R : CoreRule) : ¬ R.f Q203 c1 := fun h => by have h' := (R.condorcet Q203 c2 vQ203 (by decide) (by decide) cwQ203 c1).mp h; exact absurd h' (by decide)
theorem hN_203_3 (R : CoreRule) : ¬ R.f Q203 c3 := fun h => by have h' := (R.condorcet Q203 c2 vQ203 (by decide) (by decide) cwQ203 c3).mp h; exact absurd h' (by decide)
theorem hM_204_2 (R : CoreRule) : R.f Q204 c2 := (R.condorcet Q204 c2 vQ204 (by decide) (by decide) cwQ204 c2).mpr rfl
theorem hN_204_0 (R : CoreRule) : ¬ R.f Q204 c0 := fun h => by have h' := (R.condorcet Q204 c2 vQ204 (by decide) (by decide) cwQ204 c0).mp h; exact absurd h' (by decide)
theorem hN_204_1 (R : CoreRule) : ¬ R.f Q204 c1 := fun h => by have h' := (R.condorcet Q204 c2 vQ204 (by decide) (by decide) cwQ204 c1).mp h; exact absurd h' (by decide)
theorem hN_204_3 (R : CoreRule) : ¬ R.f Q204 c3 := fun h => by have h' := (R.condorcet Q204 c2 vQ204 (by decide) (by decide) cwQ204 c3).mp h; exact absurd h' (by decide)
theorem hM_205_2 (R : CoreRule) : R.f Q205 c2 := (R.condorcet Q205 c2 vQ205 (by decide) (by decide) cwQ205 c2).mpr rfl
theorem hN_205_0 (R : CoreRule) : ¬ R.f Q205 c0 := fun h => by have h' := (R.condorcet Q205 c2 vQ205 (by decide) (by decide) cwQ205 c0).mp h; exact absurd h' (by decide)
theorem hN_205_1 (R : CoreRule) : ¬ R.f Q205 c1 := fun h => by have h' := (R.condorcet Q205 c2 vQ205 (by decide) (by decide) cwQ205 c1).mp h; exact absurd h' (by decide)
theorem hN_205_3 (R : CoreRule) : ¬ R.f Q205 c3 := fun h => by have h' := (R.condorcet Q205 c2 vQ205 (by decide) (by decide) cwQ205 c3).mp h; exact absurd h' (by decide)
theorem hM_206_1 (R : CoreRule) : R.f Q206 c1 := (R.condorcet Q206 c1 vQ206 (by decide) (by decide) cwQ206 c1).mpr rfl
theorem hN_206_0 (R : CoreRule) : ¬ R.f Q206 c0 := fun h => by have h' := (R.condorcet Q206 c1 vQ206 (by decide) (by decide) cwQ206 c0).mp h; exact absurd h' (by decide)
theorem hN_206_2 (R : CoreRule) : ¬ R.f Q206 c2 := fun h => by have h' := (R.condorcet Q206 c1 vQ206 (by decide) (by decide) cwQ206 c2).mp h; exact absurd h' (by decide)
theorem hN_206_3 (R : CoreRule) : ¬ R.f Q206 c3 := fun h => by have h' := (R.condorcet Q206 c1 vQ206 (by decide) (by decide) cwQ206 c3).mp h; exact absurd h' (by decide)
theorem hM_207_3 (R : CoreRule) : R.f Q207 c3 := (R.condorcet Q207 c3 vQ207 (by decide) (by decide) cwQ207 c3).mpr rfl
theorem hN_207_0 (R : CoreRule) : ¬ R.f Q207 c0 := fun h => by have h' := (R.condorcet Q207 c3 vQ207 (by decide) (by decide) cwQ207 c0).mp h; exact absurd h' (by decide)
theorem hN_207_1 (R : CoreRule) : ¬ R.f Q207 c1 := fun h => by have h' := (R.condorcet Q207 c3 vQ207 (by decide) (by decide) cwQ207 c1).mp h; exact absurd h' (by decide)
theorem hN_207_2 (R : CoreRule) : ¬ R.f Q207 c2 := fun h => by have h' := (R.condorcet Q207 c3 vQ207 (by decide) (by decide) cwQ207 c2).mp h; exact absurd h' (by decide)
theorem hM_208_1 (R : CoreRule) : R.f Q208 c1 := (R.condorcet Q208 c1 vQ208 (by decide) (by decide) cwQ208 c1).mpr rfl
theorem hN_208_0 (R : CoreRule) : ¬ R.f Q208 c0 := fun h => by have h' := (R.condorcet Q208 c1 vQ208 (by decide) (by decide) cwQ208 c0).mp h; exact absurd h' (by decide)
theorem hN_208_2 (R : CoreRule) : ¬ R.f Q208 c2 := fun h => by have h' := (R.condorcet Q208 c1 vQ208 (by decide) (by decide) cwQ208 c2).mp h; exact absurd h' (by decide)
theorem hN_208_3 (R : CoreRule) : ¬ R.f Q208 c3 := fun h => by have h' := (R.condorcet Q208 c1 vQ208 (by decide) (by decide) cwQ208 c3).mp h; exact absurd h' (by decide)
theorem hM_209_3 (R : CoreRule) : R.f Q209 c3 := (R.condorcet Q209 c3 vQ209 (by decide) (by decide) cwQ209 c3).mpr rfl
theorem hN_209_0 (R : CoreRule) : ¬ R.f Q209 c0 := fun h => by have h' := (R.condorcet Q209 c3 vQ209 (by decide) (by decide) cwQ209 c0).mp h; exact absurd h' (by decide)
theorem hN_209_1 (R : CoreRule) : ¬ R.f Q209 c1 := fun h => by have h' := (R.condorcet Q209 c3 vQ209 (by decide) (by decide) cwQ209 c1).mp h; exact absurd h' (by decide)
theorem hN_209_2 (R : CoreRule) : ¬ R.f Q209 c2 := fun h => by have h' := (R.condorcet Q209 c3 vQ209 (by decide) (by decide) cwQ209 c2).mp h; exact absurd h' (by decide)
theorem hM_210_1 (R : CoreRule) : R.f Q210 c1 := (R.condorcet Q210 c1 vQ210 (by decide) (by decide) cwQ210 c1).mpr rfl
theorem hN_210_0 (R : CoreRule) : ¬ R.f Q210 c0 := fun h => by have h' := (R.condorcet Q210 c1 vQ210 (by decide) (by decide) cwQ210 c0).mp h; exact absurd h' (by decide)
theorem hN_210_2 (R : CoreRule) : ¬ R.f Q210 c2 := fun h => by have h' := (R.condorcet Q210 c1 vQ210 (by decide) (by decide) cwQ210 c2).mp h; exact absurd h' (by decide)
theorem hN_210_3 (R : CoreRule) : ¬ R.f Q210 c3 := fun h => by have h' := (R.condorcet Q210 c1 vQ210 (by decide) (by decide) cwQ210 c3).mp h; exact absurd h' (by decide)
theorem hM_211_1 (R : CoreRule) : R.f Q211 c1 := (R.condorcet Q211 c1 vQ211 (by decide) (by decide) cwQ211 c1).mpr rfl
theorem hN_211_0 (R : CoreRule) : ¬ R.f Q211 c0 := fun h => by have h' := (R.condorcet Q211 c1 vQ211 (by decide) (by decide) cwQ211 c0).mp h; exact absurd h' (by decide)
theorem hN_211_2 (R : CoreRule) : ¬ R.f Q211 c2 := fun h => by have h' := (R.condorcet Q211 c1 vQ211 (by decide) (by decide) cwQ211 c2).mp h; exact absurd h' (by decide)
theorem hN_211_3 (R : CoreRule) : ¬ R.f Q211 c3 := fun h => by have h' := (R.condorcet Q211 c1 vQ211 (by decide) (by decide) cwQ211 c3).mp h; exact absurd h' (by decide)
theorem hM_212_1 (R : CoreRule) : R.f Q212 c1 := (R.condorcet Q212 c1 vQ212 (by decide) (by decide) cwQ212 c1).mpr rfl
theorem hN_212_0 (R : CoreRule) : ¬ R.f Q212 c0 := fun h => by have h' := (R.condorcet Q212 c1 vQ212 (by decide) (by decide) cwQ212 c0).mp h; exact absurd h' (by decide)
theorem hN_212_2 (R : CoreRule) : ¬ R.f Q212 c2 := fun h => by have h' := (R.condorcet Q212 c1 vQ212 (by decide) (by decide) cwQ212 c2).mp h; exact absurd h' (by decide)
theorem hN_212_3 (R : CoreRule) : ¬ R.f Q212 c3 := fun h => by have h' := (R.condorcet Q212 c1 vQ212 (by decide) (by decide) cwQ212 c3).mp h; exact absurd h' (by decide)
theorem hM_213_3 (R : CoreRule) : R.f Q213 c3 := (R.condorcet Q213 c3 vQ213 (by decide) (by decide) cwQ213 c3).mpr rfl
theorem hN_213_0 (R : CoreRule) : ¬ R.f Q213 c0 := fun h => by have h' := (R.condorcet Q213 c3 vQ213 (by decide) (by decide) cwQ213 c0).mp h; exact absurd h' (by decide)
theorem hN_213_1 (R : CoreRule) : ¬ R.f Q213 c1 := fun h => by have h' := (R.condorcet Q213 c3 vQ213 (by decide) (by decide) cwQ213 c1).mp h; exact absurd h' (by decide)
theorem hN_213_2 (R : CoreRule) : ¬ R.f Q213 c2 := fun h => by have h' := (R.condorcet Q213 c3 vQ213 (by decide) (by decide) cwQ213 c2).mp h; exact absurd h' (by decide)
theorem hM_214_2 (R : CoreRule) : R.f Q214 c2 := (R.condorcet Q214 c2 vQ214 (by decide) (by decide) cwQ214 c2).mpr rfl
theorem hN_214_0 (R : CoreRule) : ¬ R.f Q214 c0 := fun h => by have h' := (R.condorcet Q214 c2 vQ214 (by decide) (by decide) cwQ214 c0).mp h; exact absurd h' (by decide)
theorem hN_214_1 (R : CoreRule) : ¬ R.f Q214 c1 := fun h => by have h' := (R.condorcet Q214 c2 vQ214 (by decide) (by decide) cwQ214 c1).mp h; exact absurd h' (by decide)
theorem hN_214_3 (R : CoreRule) : ¬ R.f Q214 c3 := fun h => by have h' := (R.condorcet Q214 c2 vQ214 (by decide) (by decide) cwQ214 c3).mp h; exact absurd h' (by decide)
theorem hM_215_2 (R : CoreRule) : R.f Q215 c2 := (R.condorcet Q215 c2 vQ215 (by decide) (by decide) cwQ215 c2).mpr rfl
theorem hN_215_0 (R : CoreRule) : ¬ R.f Q215 c0 := fun h => by have h' := (R.condorcet Q215 c2 vQ215 (by decide) (by decide) cwQ215 c0).mp h; exact absurd h' (by decide)
theorem hN_215_1 (R : CoreRule) : ¬ R.f Q215 c1 := fun h => by have h' := (R.condorcet Q215 c2 vQ215 (by decide) (by decide) cwQ215 c1).mp h; exact absurd h' (by decide)
theorem hN_215_3 (R : CoreRule) : ¬ R.f Q215 c3 := fun h => by have h' := (R.condorcet Q215 c2 vQ215 (by decide) (by decide) cwQ215 c3).mp h; exact absurd h' (by decide)
theorem hM_216_2 (R : CoreRule) : R.f Q216 c2 := (R.condorcet Q216 c2 vQ216 (by decide) (by decide) cwQ216 c2).mpr rfl
theorem hN_216_0 (R : CoreRule) : ¬ R.f Q216 c0 := fun h => by have h' := (R.condorcet Q216 c2 vQ216 (by decide) (by decide) cwQ216 c0).mp h; exact absurd h' (by decide)
theorem hN_216_1 (R : CoreRule) : ¬ R.f Q216 c1 := fun h => by have h' := (R.condorcet Q216 c2 vQ216 (by decide) (by decide) cwQ216 c1).mp h; exact absurd h' (by decide)
theorem hN_216_3 (R : CoreRule) : ¬ R.f Q216 c3 := fun h => by have h' := (R.condorcet Q216 c2 vQ216 (by decide) (by decide) cwQ216 c3).mp h; exact absurd h' (by decide)
theorem hM_217_1 (R : CoreRule) : R.f Q217 c1 := (R.condorcet Q217 c1 vQ217 (by decide) (by decide) cwQ217 c1).mpr rfl
theorem hN_217_0 (R : CoreRule) : ¬ R.f Q217 c0 := fun h => by have h' := (R.condorcet Q217 c1 vQ217 (by decide) (by decide) cwQ217 c0).mp h; exact absurd h' (by decide)
theorem hN_217_2 (R : CoreRule) : ¬ R.f Q217 c2 := fun h => by have h' := (R.condorcet Q217 c1 vQ217 (by decide) (by decide) cwQ217 c2).mp h; exact absurd h' (by decide)
theorem hN_217_3 (R : CoreRule) : ¬ R.f Q217 c3 := fun h => by have h' := (R.condorcet Q217 c1 vQ217 (by decide) (by decide) cwQ217 c3).mp h; exact absurd h' (by decide)
theorem hM_218_1 (R : CoreRule) : R.f Q218 c1 := (R.condorcet Q218 c1 vQ218 (by decide) (by decide) cwQ218 c1).mpr rfl
theorem hN_218_0 (R : CoreRule) : ¬ R.f Q218 c0 := fun h => by have h' := (R.condorcet Q218 c1 vQ218 (by decide) (by decide) cwQ218 c0).mp h; exact absurd h' (by decide)
theorem hN_218_2 (R : CoreRule) : ¬ R.f Q218 c2 := fun h => by have h' := (R.condorcet Q218 c1 vQ218 (by decide) (by decide) cwQ218 c2).mp h; exact absurd h' (by decide)
theorem hN_218_3 (R : CoreRule) : ¬ R.f Q218 c3 := fun h => by have h' := (R.condorcet Q218 c1 vQ218 (by decide) (by decide) cwQ218 c3).mp h; exact absurd h' (by decide)
theorem hM_219_3 (R : CoreRule) : R.f Q219 c3 := (R.condorcet Q219 c3 vQ219 (by decide) (by decide) cwQ219 c3).mpr rfl
theorem hN_219_0 (R : CoreRule) : ¬ R.f Q219 c0 := fun h => by have h' := (R.condorcet Q219 c3 vQ219 (by decide) (by decide) cwQ219 c0).mp h; exact absurd h' (by decide)
theorem hN_219_1 (R : CoreRule) : ¬ R.f Q219 c1 := fun h => by have h' := (R.condorcet Q219 c3 vQ219 (by decide) (by decide) cwQ219 c1).mp h; exact absurd h' (by decide)
theorem hN_219_2 (R : CoreRule) : ¬ R.f Q219 c2 := fun h => by have h' := (R.condorcet Q219 c3 vQ219 (by decide) (by decide) cwQ219 c2).mp h; exact absurd h' (by decide)

theorem core_false (R : CoreRule) : False := by
  have hN_70_2 : ¬ R.f Q70 c2 := tr_elim_j R T60 (hM_36_2 R) (hN_193_2 R)
  have hN_85_0 : ¬ R.f Q85 c0 := tr_elim_j R T68 (hM_18_0 R) (hN_178_0 R)
  have hN_82_0 : ¬ R.f Q82 c0 := tr_elim_j R T73 (hM_15_0 R) (hN_157_0 R)
  have hN_87_0 : ¬ R.f Q87 c0 := tr_elim_j R T82 (hM_9_0 R) (hN_106_0 R)
  have hN_54_2 : ¬ R.f Q54 c2 := tr_elim_j R T89 (hM_39_2 R) (hN_153_2 R)
  have hN_48_2 : ¬ R.f Q48 c2 := tr_elim_j R T90 (hM_34_2 R) (hN_140_2 R)
  have hN_32_3 : ¬ R.f Q32 c3 := tr_elim_i R T92 (hM_56_3 R) (hN_155_3 R)
  have hN_72_1 : ¬ R.f Q72 c1 := tr_elim_j R T96 (hM_31_1 R) (hN_198_1 R)
  have hN_47_3 : ¬ R.f Q47 c3 := tr_elim_j R T98 (hM_41_3 R) (hN_135_3 R)
  have hN_50_1 : ¬ R.f Q50 c1 := tr_elim_j R T99 (hM_24_1 R) (hN_127_1 R)
  have hN_23_2 : ¬ R.f Q23 c2 := tr_elim_i R T100 (hM_88_2 R) (hN_200_2 R)
  have hN_27_3 : ¬ R.f Q27 c3 := tr_elim_i R T101 (hM_86_3 R) (hN_212_3 R)
  have hN_14_2 : ¬ R.f Q14 c2 := tr_elim_i R T102 (hM_49_2 R) (hN_110_2 R)
  have hN_35_1 : ¬ R.f Q35 c1 := tr_elim_i R T104 (hM_55_1 R) (hN_154_1 R)
  have hN_14_1 : ¬ R.f Q14 c1 := tr_elim_i R T105 (hM_45_1 R) (hN_108_1 R)
  have hN_26_2 : ¬ R.f Q26 c2 := tr_elim_i R T106 (hM_83_2 R) (hN_208_2 R)
  have hN_26_0 : ¬ R.f Q26 c0 := tr_elim_i R T107 (hM_44_0 R) (hN_120_0 R)
  have hN_30_0 : ¬ R.f Q30 c0 := tr_elim_i R T108 (hM_67_0 R) (hN_184_0 R)
  have hN_13_2 : ¬ R.f Q13 c2 := tr_elim_i R T109 (hM_81_2 R) (hN_137_2 R)
  have hN_33_2 : ¬ R.f Q33 c2 := tr_elim_i R T110 (hM_77_2 R) (hN_209_2 R)
  have hN_20_2 : ¬ R.f Q20 c2 := tr_elim_i R T112 (hM_89_2 R) (hN_195_2 R)
  have hN_11_1 : ¬ R.f Q11 c1 := tr_elim_i R T113 (hM_46_1 R) (hN_105_1 R)
  have hN_22_1 : ¬ R.f Q22 c1 := tr_elim_i R T114 (hM_74_1 R) (hN_186_1 R)
  have hN_11_3 : ¬ R.f Q11 c3 := tr_elim_i R T115 (hM_90_3 R) (hN_143_3 R)
  have hN_25_0 : ¬ R.f Q25 c0 := tr_elim_i R T116 (hM_43_0 R) (hN_116_0 R)
  have hN_21_1 : ¬ R.f Q21 c1 := tr_elim_i R T117 (hM_75_1 R) (hN_187_1 R)
  have hN_12_3 : ¬ R.f Q12 c3 := tr_elim_i R T118 (hM_66_3 R) (hN_118_3 R)
  have hN_17_3 : ¬ R.f Q17 c3 := tr_elim_i R T119 (hM_57_3 R) (hN_146_3 R)
  have hN_35_0 : ¬ R.f Q35 c0 := tr_elim_i R T120 (hM_73_0 R) (hN_205_0 R)
  have hN_23_1 : ¬ R.f Q23 c1 := tr_elim_i R T121 (hM_76_1 R) (hN_190_1 R)
  have hN_16_3 : ¬ R.f Q16 c3 := tr_elim_i R T122 (hM_79_3 R) (hN_163_3 R)
  have hN_33_0 : ¬ R.f Q33 c0 := tr_elim_i R T123 (hM_52_0 R) (hN_149_0 R)
  have hN_38_0 : ¬ R.f Q38 c0 := tr_elim_i R T124 (hM_59_0 R) (hN_158_0 R)
  have hN_40_1 : ¬ R.f Q40 c1 := tr_elim_i R T125 (hM_62_1 R) (hN_175_1 R)
  have hN_16_2 : ¬ R.f Q16 c2 := tr_elim_i R T126 (hM_84_2 R) (hN_167_2 R)
  have hN_38_1 : ¬ R.f Q38 c1 := tr_elim_i R T127 (hM_60_1 R) (hN_166_1 R)
  have hN_37_0 : ¬ R.f Q37 c0 := tr_elim_i R T128 (hM_73_0 R) (hN_206_0 R)
  have hN_29_0 : ¬ R.f Q29 c0 := tr_elim_i R T129 (hM_69_0 R) (hN_183_0 R)
  have hN_10_3 : ¬ R.f Q10 c3 := tr_elim_i R T130 (hM_91_3 R) (hN_130_3 R)
  have hN_10_2 : ¬ R.f Q10 c2 := tr_elim_i R T131 (hM_63_2 R) (hN_114_2 R)
  have hN_32_0 : ¬ R.f Q32 c0 := tr_elim_i R T132 (hM_51_0 R) (hN_147_0 R)
  have hN_30_2 : ¬ R.f Q30 c2 := tr_elim_i R T133 (hM_80_2 R) (hN_213_2 R)
  have hN_25_3 : ¬ R.f Q25 c3 := tr_elim_i R T134 (hM_65_3 R) (hN_172_3 R)
  have hN_28_0 : ¬ R.f Q28 c0 := tr_elim_i R T135 (hM_53_0 R) (hN_151_0 R)
  have hN_19_1 : ¬ R.f Q19 c1 := tr_elim_i R T136 (hM_78_1 R) (hN_180_1 R)
  have hN_27_0 : ¬ R.f Q27 c0 := tr_elim_i R T137 (hM_58_0 R) (hN_156_0 R)
  have hN_40_0 : ¬ R.f Q40 c0 := tr_elim_i R T138 (hM_68_0 R) (hN_185_0 R)
  have hN_21_3 : ¬ R.f Q21 c3 := tr_elim_i R T139 (hM_64_3 R) (hN_162_3 R)
  have hN_61_3 : ¬ R.f Q61 c3 := tr_elim_j R T140 (hM_42_3 R) (hN_173_3 R)
  have hN_19_2 : ¬ R.f Q19 c2 := tr_elim_i R T141 (hM_71_2 R) (hN_177_2 R)
  rcases Classical.em (R.f Q25 c1) with hM_25_1 | hN_25_1
  ·
    have hN_87_1 : ¬ R.f Q87 c1 := tr_elim_j R T11 hM_25_1 (hN_204_1 R)
    have hN_85_1 : ¬ R.f Q85 c1 := tr_elim_j R T28 hM_25_1 (hN_203_1 R)
    rcases Classical.em (R.f Q30 c1) with hM_30_1 | hN_30_1
    ·
      have hN_70_1 : ¬ R.f Q70 c1 := tr_elim_j R T21 hM_30_1 (hN_189_1 R)
      have hN_47_1 : ¬ R.f Q47 c1 := tr_elim_j R T30 hM_30_1 (hN_132_1 R)
      rcases Classical.em (R.f Q10 c0) with hM_10_0 | hN_10_0
      ·
        have hN_70_0 : ¬ R.f Q70 c0 := tr_elim_j R T25 hM_10_0 (hN_119_0 R)
        have hN_61_0 : ¬ R.f Q61 c0 := tr_elim_j R T27 hM_10_0 (hN_112_0 R)
        have hM_70_3 : R.f Q70 c3 := step_single3 R vQ70 (by decide) (by decide) hN_70_0 hN_70_1 hN_70_2
        have hN_19_3 : ¬ R.f Q19 c3 := tr_elim_i R T29 hM_70_3 (hN_176_3 R)
        have hN_14_3 : ¬ R.f Q14 c3 := tr_elim_i R T31 hM_70_3 (hN_148_3 R)
        have hN_23_3 : ¬ R.f Q23 c3 := tr_elim_i R T79 hM_70_3 (hN_182_3 R)
        have hN_35_3 : ¬ R.f Q35 c3 := tr_elim_i R T93 hM_70_3 (hN_192_3 R)
        have hM_14_0 : R.f Q14 c0 := step_single0 R vQ14 (by decide) (by decide) hN_14_1 hN_14_2 hN_14_3
        have hM_19_0 : R.f Q19 c0 := step_single0 R vQ19 (by decide) (by decide) hN_19_1 hN_19_2 hN_19_3
        have hM_23_0 : R.f Q23 c0 := step_single0 R vQ23 (by decide) (by decide) hN_23_1 hN_23_2 hN_23_3
        have hM_35_2 : R.f Q35 c2 := step_single2 R vQ35 (by decide) (by decide) hN_35_0 hN_35_1 hN_35_3
        have hN_47_0 : ¬ R.f Q47 c0 := tr_elim_j R T26 hM_23_0 (hN_122_0 R)
        have hN_50_0 : ¬ R.f Q50 c0 := tr_elim_j R T81 hM_14_0 (hN_111_0 R)
        have hN_87_2 : ¬ R.f Q87 c2 := tr_elim_j R T85 hM_35_2 (hN_219_2 R)
        have hN_48_0 : ¬ R.f Q48 c0 := tr_elim_j R T95 hM_19_0 (hN_117_0 R)
        have hM_47_2 : R.f Q47 c2 := step_single2 R vQ47 (by decide) (by decide) hN_47_0 hN_47_1 hN_47_3
        have hM_87_3 : R.f Q87 c3 := step_single3 R vQ87 (by decide) (by decide) hN_87_0 hN_87_1 hN_87_2
        have hN_37_2 : ¬ R.f Q37 c2 := tr_elim_i R T5 hM_47_2 (hN_134_2 R)
        have hM_94_2 : R.f Q94 c2 := tr_m R T8 (hM_5_2 R) hM_47_2
        have hN_94_0 : ¬ R.f Q94 c0 := tr_nk_i R T8 (hM_5_2 R) hM_47_2 (hN_5_0 R)
        have hN_94_1 : ¬ R.f Q94 c1 := tr_nk_i R T8 (hM_5_2 R) hM_47_2 (hN_5_1 R)
        have hN_94_3 : ¬ R.f Q94 c3 := tr_nk_i R T8 (hM_5_2 R) hM_47_2 (hN_5_3 R)
        have hN_25_2 : ¬ R.f Q25 c2 := tr_elim_i R T14 hM_47_2 (hN_128_2 R)
        have hN_32_2 : ¬ R.f Q32 c2 := tr_elim_i R T48 hM_47_2 (hN_133_2 R)
        have hN_13_3 : ¬ R.f Q13 c3 := tr_elim_i R T69 hM_87_3 (hN_142_3 R)
        have hM_102_3 : R.f Q102 c3 := tr_m R T74 (hM_8_3 R) hM_87_3
        have hN_102_0 : ¬ R.f Q102 c0 := tr_nk_i R T74 (hM_8_3 R) hM_87_3 (hN_8_0 R)
        have hN_102_1 : ¬ R.f Q102 c1 := tr_nk_i R T74 (hM_8_3 R) hM_87_3 (hN_8_1 R)
        have hN_102_2 : ¬ R.f Q102 c2 := tr_nk_i R T74 (hM_8_3 R) hM_87_3 (hN_8_2 R)
        have hN_26_3 : ¬ R.f Q26 c3 := tr_elim_i R T75 hM_87_3 (hN_210_3 R)
        have hN_30_3 : ¬ R.f Q30 c3 := tr_elim_i R T91 hM_87_3 (hN_218_3 R)
        have hM_26_1 : R.f Q26 c1 := step_single1 R vQ26 (by decide) (by decide) hN_26_0 hN_26_2 hN_26_3
        have hM_32_1 : R.f Q32 c1 := step_single1 R vQ32 (by decide) (by decide) hN_32_0 hN_32_2 hN_32_3
        have hN_61_1 : ¬ R.f Q61 c1 := tr_elim_j R T10 hM_32_1 (hN_168_1 R)
        have hN_82_1 : ¬ R.f Q82 c1 := tr_elim_j R T13 hM_26_1 (hN_207_1 R)
        have hM_61_2 : R.f Q61 c2 := step_single2 R vQ61 (by decide) (by decide) hN_61_0 hN_61_1 hN_61_3
        have hN_21_2 : ¬ R.f Q21 c2 := tr_elim_i R T12 hM_61_2 (hN_160_2 R)
        have hN_11_2 : ¬ R.f Q11 c2 := tr_elim_i R T18 hM_61_2 (hN_113_2 R)
        have hN_40_2 : ¬ R.f Q40 c2 := tr_elim_i R T20 hM_61_2 (hN_171_2 R)
        have hM_11_0 : R.f Q11 c0 := step_single0 R vQ11 (by decide) (by decide) hN_11_1 hN_11_2 hN_11_3
        have hM_21_0 : R.f Q21 c0 := step_single0 R vQ21 (by decide) (by decide) hN_21_1 hN_21_2 hN_21_3
        have hM_40_3 : R.f Q40 c3 := step_single3 R vQ40 (by decide) (by decide) hN_40_0 hN_40_1 hN_40_2
        have hN_72_0 : ¬ R.f Q72 c0 := tr_elim_j R T86 hM_11_0 (hN_125_0 R)
        have hN_82_3 : ¬ R.f Q82 c3 := tr_elim_j R T94 hM_40_3 (hN_216_3 R)
        have hM_82_2 : R.f Q82 c2 := step_single2 R vQ82 (by decide) (by decide) hN_82_0 hN_82_1 hN_82_3
        have hN_12_2 : ¬ R.f Q12 c2 := tr_elim_i R T4 hM_82_2 (hN_136_2 R)
        have hN_27_2 : ¬ R.f Q27 c2 := tr_elim_i R T34 hM_82_2 (hN_211_2 R)
        have hM_27_1 : R.f Q27 c1 := step_single1 R vQ27 (by decide) (by decide) hN_27_0 hN_27_2 hN_27_3
        have hN_48_1 : ¬ R.f Q48 c1 := tr_elim_j R T32 hM_27_1 (hN_132_1 R)
        have hN_12_1 : ¬ R.f Q12 c1 := tr_elim_i R T61 hM_27_1 hN_94_1
        have hM_12_0 : R.f Q12 c0 := step_single0 R vQ12 (by decide) (by decide) hN_12_1 hN_12_2 hN_12_3
        have hM_48_3 : R.f Q48 c3 := step_single3 R vQ48 (by decide) (by decide) hN_48_0 hN_48_1 hN_48_2
        have hM_95_3 : R.f Q95 c3 := tr_m R T35 (hM_7_3 R) hM_48_3
        have hN_95_0 : ¬ R.f Q95 c0 := tr_nk_i R T35 (hM_7_3 R) hM_48_3 (hN_7_0 R)
        have hN_95_1 : ¬ R.f Q95 c1 := tr_nk_i R T35 (hM_7_3 R) hM_48_3 (hN_7_1 R)
        have hN_95_2 : ¬ R.f Q95 c2 := tr_nk_i R T35 (hM_7_3 R) hM_48_3 (hN_7_2 R)
        have hN_13_1 : ¬ R.f Q13 c1 := tr_elim_i R T36 hM_30_1 hN_95_1
        have hN_37_3 : ¬ R.f Q37 c3 := tr_elim_i R T44 hM_48_3 (hN_141_3 R)
        have hN_33_3 : ¬ R.f Q33 c3 := tr_elim_i R T78 hM_48_3 (hN_139_3 R)
        have hM_13_0 : R.f Q13 c0 := step_single0 R vQ13 (by decide) (by decide) hN_13_1 hN_13_2 hN_13_3
        have hM_33_1 : R.f Q33 c1 := step_single1 R vQ33 (by decide) (by decide) hN_33_0 hN_33_2 hN_33_3
        have hM_37_1 : R.f Q37 c1 := step_single1 R vQ37 (by decide) (by decide) hN_37_0 hN_37_2 hN_37_3
        have hM_102_1 : R.f Q102 c1 := tr_m R T57 hM_33_1 hM_37_1
        have hN_102_3 : ¬ R.f Q102 c3 := tr_nk_i R T57 hM_33_1 hM_37_1 hN_33_3
        have hM_33_3 : R.f Q33 c3 := tr_back_i R T57 hM_33_1 hM_37_1 hM_102_3
        have hM_37_3 : R.f Q37 c3 := tr_back_j R T57 hM_33_1 hM_37_1 hM_102_3
        have hN_37_1 : ¬ R.f Q37 c1 := tr_elim_j R T57 hM_33_1 hN_102_1
        have hN_33_1 : ¬ R.f Q33 c1 := tr_elim_i R T57 hM_37_1 hN_102_1
        have hN_191_3 : ¬ R.f Q191 c3 := tr_nk_i R T59 hM_33_3 hM_70_3 hN_33_3
        have hN_70_3 : ¬ R.f Q70 c3 := tr_elim_j R T59 hM_33_3 hN_191_3
        have hM_8_1 : R.f Q8 c1 := tr_back_i R T74 (hM_8_3 R) hM_87_3 hM_102_1
        have hM_87_1 : R.f Q87 c1 := tr_back_j R T74 (hM_8_3 R) hM_87_3 hM_102_1
        have hN_87_3 : ¬ R.f Q87 c3 := tr_elim_j R T74 (hM_8_3 R) hN_102_3
        have hN_8_3 : ¬ R.f Q8 c3 := tr_elim_i R T74 hM_87_3 hN_102_3
        have hN_210_1 : ¬ R.f Q210 c1 := tr_nk_j R T75 hM_26_1 hM_87_1 hN_87_1
        have hN_26_1 : ¬ R.f Q26 c1 := tr_elim_i R T75 hM_87_1 hN_210_1
        have hM_139_3 : R.f Q139 c3 := tr_m R T78 hM_33_3 hM_48_3
        have hN_139_1 : ¬ R.f Q139 c1 := tr_nk_i R T78 hM_33_3 hM_48_3 hN_33_1
        have hM_48_1 : R.f Q48 c1 := tr_back_j R T78 hM_33_3 hM_48_3 (hM_139_1 R)
        have hN_48_3 : ¬ R.f Q48 c3 := tr_elim_j R T78 hM_33_3 (hN_139_3 R)
        have hN_10_1 : ¬ R.f Q10 c1 := tr_elim_i R T87 hM_48_1 (hN_104_1 R)
        have hN_218_1 : ¬ R.f Q218 c1 := tr_nk_j R T91 hM_30_1 hM_87_1 hN_87_1
        have hN_30_1 : ¬ R.f Q30 c1 := tr_elim_i R T91 hM_87_1 hN_218_1
        exact (hN_8_1 R) hM_8_1
      ·
        have hM_10_1 : R.f Q10 c1 := step_single1 R vQ10 (by decide) (by decide) hN_10_0 hN_10_2 hN_10_3
        have hN_54_1 : ¬ R.f Q54 c1 := tr_elim_j R T77 hM_10_1 (hN_109_1 R)
        have hN_48_1 : ¬ R.f Q48 c1 := tr_elim_j R T87 hM_10_1 (hN_104_1 R)
        rcases Classical.em (R.f Q70 c0) with hM_70_0 | hN_70_0
        ·
          have hN_12_0 : ¬ R.f Q12 c0 := tr_elim_i R T53 hM_70_0 (hN_120_0 R)
          have hN_16_0 : ¬ R.f Q16 c0 := tr_elim_i R T64 hM_70_0 (hN_159_0 R)
          have hM_16_1 : R.f Q16 c1 := step_single1 R vQ16 (by decide) (by decide) hN_16_0 hN_16_2 hN_16_3
          rcases Classical.em (R.f Q26 c1) with hM_26_1 | hN_26_1
          ·
            have hN_82_1 : ¬ R.f Q82 c1 := tr_elim_j R T13 hM_26_1 (hN_207_1 R)
            rcases Classical.em (R.f Q82 c2) with hM_82_2 | hN_82_2
            ·
              have hN_12_2 : ¬ R.f Q12 c2 := tr_elim_i R T4 hM_82_2 (hN_136_2 R)
              have hN_27_2 : ¬ R.f Q27 c2 := tr_elim_i R T34 hM_82_2 (hN_211_2 R)
              have hN_25_2 : ¬ R.f Q25 c2 := tr_elim_i R T55 hM_82_2 (hN_202_2 R)
              have hM_12_1 : R.f Q12 c1 := step_single1 R vQ12 (by decide) (by decide) hN_12_0 hN_12_2 hN_12_3
              have hM_27_1 : R.f Q27 c1 := step_single1 R vQ27 (by decide) (by decide) hN_27_0 hN_27_2 hN_27_3
              have hM_92_1 : R.f Q92 c1 := tr_m R T38 hM_12_1 hM_16_1
              have hN_92_0 : ¬ R.f Q92 c0 := tr_nk_i R T38 hM_12_1 hM_16_1 hN_12_0
              have hN_92_2 : ¬ R.f Q92 c2 := tr_nk_i R T38 hM_12_1 hM_16_1 hN_12_2
              have hN_92_3 : ¬ R.f Q92 c3 := tr_nk_i R T38 hM_12_1 hM_16_1 hN_12_3
              have hM_94_1 : R.f Q94 c1 := tr_m R T61 hM_12_1 hM_27_1
              have hN_94_0 : ¬ R.f Q94 c0 := tr_nk_i R T61 hM_12_1 hM_27_1 hN_12_0
              have hN_94_2 : ¬ R.f Q94 c2 := tr_nk_i R T61 hM_12_1 hM_27_1 hN_12_2
              have hN_94_3 : ¬ R.f Q94 c3 := tr_nk_i R T61 hM_12_1 hM_27_1 hN_12_3
              have hN_61_1 : ¬ R.f Q61 c1 := tr_elim_j R T84 hM_27_1 (hN_164_1 R)
              have hN_47_2 : ¬ R.f Q47 c2 := tr_elim_j R T8 (hM_5_2 R) hN_94_2
              have hN_61_0 : ¬ R.f Q61 c0 := tr_elim_j R T22 (hM_0_0 R) hN_92_0
              have hM_47_0 : R.f Q47 c0 := step_single0 R vQ47 (by decide) (by decide) hN_47_1 hN_47_2 hN_47_3
              have hM_61_2 : R.f Q61 c2 := step_single2 R vQ61 (by decide) (by decide) hN_61_0 hN_61_1 hN_61_3
              have hM_93_0 : R.f Q93 c0 := tr_m R T9 (hM_1_0 R) hM_47_0
              have hN_93_1 : ¬ R.f Q93 c1 := tr_nk_i R T9 (hM_1_0 R) hM_47_0 (hN_1_1 R)
              have hN_93_2 : ¬ R.f Q93 c2 := tr_nk_i R T9 (hM_1_0 R) hM_47_0 (hN_1_2 R)
              have hN_93_3 : ¬ R.f Q93 c3 := tr_nk_i R T9 (hM_1_0 R) hM_47_0 (hN_1_3 R)
              have hN_21_2 : ¬ R.f Q21 c2 := tr_elim_i R T12 hM_61_2 (hN_160_2 R)
              have hN_11_2 : ¬ R.f Q11 c2 := tr_elim_i R T18 hM_61_2 (hN_113_2 R)
              have hN_40_2 : ¬ R.f Q40 c2 := tr_elim_i R T20 hM_61_2 (hN_171_2 R)
              have hN_23_0 : ¬ R.f Q23 c0 := tr_elim_i R T26 hM_47_0 (hN_122_0 R)
              have hN_21_0 : ¬ R.f Q21 c0 := tr_elim_i R T62 hM_47_0 (hN_121_0 R)
              have hM_11_0 : R.f Q11 c0 := step_single0 R vQ11 (by decide) (by decide) hN_11_1 hN_11_2 hN_11_3
              exact step_contra_empty R vQ21 (by decide) (by decide) hN_21_0 hN_21_1 hN_21_2 hN_21_3
            ·
              have hM_82_3 : R.f Q82 c3 := step_single3 R vQ82 (by decide) (by decide) hN_82_0 hN_82_1 hN_82_2
              have hN_38_3 : ¬ R.f Q38 c3 := tr_elim_i R T1 hM_82_3 (hN_215_3 R)
              have hN_35_3 : ¬ R.f Q35 c3 := tr_elim_i R T72 hM_82_3 (hN_214_3 R)
              have hN_40_3 : ¬ R.f Q40 c3 := tr_elim_i R T94 hM_82_3 (hN_216_3 R)
              have hN_19_3 : ¬ R.f Q19 c3 := tr_elim_i R T97 hM_82_3 (hN_181_3 R)
              have hM_19_0 : R.f Q19 c0 := step_single0 R vQ19 (by decide) (by decide) hN_19_1 hN_19_2 hN_19_3
              have hM_35_2 : R.f Q35 c2 := step_single2 R vQ35 (by decide) (by decide) hN_35_0 hN_35_1 hN_35_3
              have hM_38_2 : R.f Q38 c2 := step_single2 R vQ38 (by decide) (by decide) hN_38_0 hN_38_1 hN_38_3
              have hM_40_2 : R.f Q40 c2 := step_single2 R vQ40 (by decide) (by decide) hN_40_0 hN_40_1 hN_40_3
              have hN_61_2 : ¬ R.f Q61 c2 := tr_elim_j R T20 hM_40_2 (hN_171_2 R)
              have hN_87_2 : ¬ R.f Q87 c2 := tr_elim_j R T85 hM_35_2 (hN_219_2 R)
              have hN_72_2 : ¬ R.f Q72 c2 := tr_elim_j R T88 hM_38_2 (hN_201_2 R)
              have hN_48_0 : ¬ R.f Q48 c0 := tr_elim_j R T95 hM_19_0 (hN_117_0 R)
              have hM_48_3 : R.f Q48 c3 := step_single3 R vQ48 (by decide) (by decide) hN_48_0 hN_48_1 hN_48_2
              have hM_87_3 : R.f Q87 c3 := step_single3 R vQ87 (by decide) (by decide) hN_87_0 hN_87_1 hN_87_2
              have hM_95_3 : R.f Q95 c3 := tr_m R T35 (hM_7_3 R) hM_48_3
              have hN_95_0 : ¬ R.f Q95 c0 := tr_nk_i R T35 (hM_7_3 R) hM_48_3 (hN_7_0 R)
              have hN_95_1 : ¬ R.f Q95 c1 := tr_nk_i R T35 (hM_7_3 R) hM_48_3 (hN_7_1 R)
              have hN_95_2 : ¬ R.f Q95 c2 := tr_nk_i R T35 (hM_7_3 R) hM_48_3 (hN_7_2 R)
              have hN_13_1 : ¬ R.f Q13 c1 := tr_elim_i R T36 hM_30_1 hN_95_1
              have hN_37_3 : ¬ R.f Q37 c3 := tr_elim_i R T44 hM_48_3 (hN_141_3 R)
              have hN_26_3 : ¬ R.f Q26 c3 := tr_elim_i R T51 hM_48_3 (hN_131_3 R)
              have hN_13_3 : ¬ R.f Q13 c3 := tr_elim_i R T69 hM_87_3 (hN_142_3 R)
              have hM_102_3 : R.f Q102 c3 := tr_m R T74 (hM_8_3 R) hM_87_3
              have hN_102_0 : ¬ R.f Q102 c0 := tr_nk_i R T74 (hM_8_3 R) hM_87_3 (hN_8_0 R)
              have hN_102_1 : ¬ R.f Q102 c1 := tr_nk_i R T74 (hM_8_3 R) hM_87_3 (hN_8_1 R)
              have hN_102_2 : ¬ R.f Q102 c2 := tr_nk_i R T74 (hM_8_3 R) hM_87_3 (hN_8_2 R)
              have hN_33_3 : ¬ R.f Q33 c3 := tr_elim_i R T78 hM_48_3 (hN_139_3 R)
              have hN_30_3 : ¬ R.f Q30 c3 := tr_elim_i R T91 hM_87_3 (hN_218_3 R)
              have hM_13_0 : R.f Q13 c0 := step_single0 R vQ13 (by decide) (by decide) hN_13_1 hN_13_2 hN_13_3
              have hM_33_1 : R.f Q33 c1 := step_single1 R vQ33 (by decide) (by decide) hN_33_0 hN_33_2 hN_33_3
              have hN_61_1 : ¬ R.f Q61 c1 := tr_elim_j R T33 hM_33_1 (hN_169_1 R)
              have hN_61_0 : ¬ R.f Q61 c0 := tr_elim_j R T54 hM_13_0 (hN_115_0 R)
              have hN_37_1 : ¬ R.f Q37 c1 := tr_elim_j R T57 hM_33_1 hN_102_1
              have hM_37_2 : R.f Q37 c2 := step_single2 R vQ37 (by decide) (by decide) hN_37_0 hN_37_1 hN_37_3
              exact step_contra_empty R vQ61 (by decide) (by decide) hN_61_0 hN_61_1 hN_61_2 hN_61_3
          ·
            have hM_26_3 : R.f Q26 c3 := step_single3 R vQ26 (by decide) (by decide) hN_26_0 hN_26_1 hN_26_2
            have hN_72_3 : ¬ R.f Q72 c3 := tr_elim_j R T45 hM_26_3 (hN_192_3 R)
            have hN_48_3 : ¬ R.f Q48 c3 := tr_elim_j R T51 hM_26_3 (hN_131_3 R)
            have hN_87_3 : ¬ R.f Q87 c3 := tr_elim_j R T75 hM_26_3 (hN_210_3 R)
            have hN_54_3 : ¬ R.f Q54 c3 := tr_elim_j R T83 hM_26_3 (hN_152_3 R)
            have hM_48_0 : R.f Q48 c0 := step_single0 R vQ48 (by decide) (by decide) hN_48_1 hN_48_2 hN_48_3
            have hM_54_0 : R.f Q54 c0 := step_single0 R vQ54 (by decide) (by decide) hN_54_1 hN_54_2 hN_54_3
            have hM_87_2 : R.f Q87 c2 := step_single2 R vQ87 (by decide) (by decide) hN_87_0 hN_87_1 hN_87_3
            have hN_22_2 : ¬ R.f Q22 c2 := tr_elim_i R T42 hM_87_2 (hN_199_2 R)
            have hN_22_0 : ¬ R.f Q22 c0 := tr_elim_i R T43 hM_48_0 (hN_123_0 R)
            have hM_96_0 : R.f Q96 c0 := tr_m R T65 (hM_2_0 R) hM_54_0
            have hN_96_1 : ¬ R.f Q96 c1 := tr_nk_i R T65 (hM_2_0 R) hM_54_0 (hN_2_1 R)
            have hN_96_2 : ¬ R.f Q96 c2 := tr_nk_i R T65 (hM_2_0 R) hM_54_0 (hN_2_2 R)
            have hN_96_3 : ¬ R.f Q96 c3 := tr_nk_i R T65 (hM_2_0 R) hM_54_0 (hN_2_3 R)
            have hN_35_2 : ¬ R.f Q35 c2 := tr_elim_i R T85 hM_87_2 (hN_219_2 R)
            have hN_19_0 : ¬ R.f Q19 c0 := tr_elim_i R T95 hM_48_0 (hN_117_0 R)
            have hM_19_3 : R.f Q19 c3 := step_single3 R vQ19 (by decide) (by decide) hN_19_0 hN_19_1 hN_19_2
            have hM_22_3 : R.f Q22 c3 := step_single3 R vQ22 (by decide) (by decide) hN_22_0 hN_22_1 hN_22_2
            have hM_35_3 : R.f Q35 c3 := step_single3 R vQ35 (by decide) (by decide) hN_35_0 hN_35_1 hN_35_2
            have hN_70_3 : ¬ R.f Q70 c3 := tr_elim_j R T29 hM_19_3 (hN_176_3 R)
            have hN_50_3 : ¬ R.f Q50 c3 := tr_elim_j R T58 hM_35_3 (hN_144_3 R)
            have hM_99_3 : R.f Q99 c3 := tr_m R T67 hM_22_3 hM_35_3
            have hN_99_0 : ¬ R.f Q99 c0 := tr_nk_i R T67 hM_22_3 hM_35_3 hN_22_0
            have hN_99_1 : ¬ R.f Q99 c1 := tr_nk_i R T67 hM_22_3 hM_35_3 hN_22_1
            have hN_99_2 : ¬ R.f Q99 c2 := tr_nk_i R T67 hM_22_3 hM_35_3 hN_22_2
            have hN_82_3 : ¬ R.f Q82 c3 := tr_elim_j R T72 hM_35_3 (hN_214_3 R)
            have hN_72_2 : ¬ R.f Q72 c2 := tr_elim_j R T0 (hM_6_2 R) hN_99_2
            have hM_72_0 : R.f Q72 c0 := step_single0 R vQ72 (by decide) (by decide) hN_72_1 hN_72_2 hN_72_3
            have hN_17_0 : ¬ R.f Q17 c0 := tr_elim_i R T50 hM_72_0 (hN_161_0 R)
            have hN_11_0 : ¬ R.f Q11 c0 := tr_elim_i R T86 hM_72_0 (hN_125_0 R)
            have hM_11_2 : R.f Q11 c2 := step_single2 R vQ11 (by decide) (by decide) hN_11_0 hN_11_1 hN_11_3
            have hN_50_2 : ¬ R.f Q50 c2 := tr_elim_j R T7 hM_11_2 (hN_107_2 R)
            have hN_61_2 : ¬ R.f Q61 c2 := tr_elim_j R T18 hM_11_2 (hN_113_2 R)
            have hM_50_0 : R.f Q50 c0 := step_single0 R vQ50 (by decide) (by decide) hN_50_1 hN_50_2 hN_50_3
            have hN_20_0 : ¬ R.f Q20 c0 := tr_elim_i R T40 hM_50_0 (hN_124_0 R)
            have hN_14_0 : ¬ R.f Q14 c0 := tr_elim_i R T81 hM_50_0 (hN_111_0 R)
            have hM_14_3 : R.f Q14 c3 := step_single3 R vQ14 (by decide) (by decide) hN_14_0 hN_14_1 hN_14_2
            have hN_20_3 : ¬ R.f Q20 c3 := tr_elim_j R T2 hM_14_3 hN_96_3
            have hM_20_1 : R.f Q20 c1 := step_single1 R vQ20 (by decide) (by decide) hN_20_0 hN_20_2 hN_20_3
            have hN_82_1 : ¬ R.f Q82 c1 := tr_elim_j R T46 hM_20_1 (hN_194_1 R)
            have hM_82_2 : R.f Q82 c2 := step_single2 R vQ82 (by decide) (by decide) hN_82_0 hN_82_1 hN_82_3
            have hN_12_2 : ¬ R.f Q12 c2 := tr_elim_i R T4 hM_82_2 (hN_136_2 R)
            have hN_27_2 : ¬ R.f Q27 c2 := tr_elim_i R T34 hM_82_2 (hN_211_2 R)
            have hN_25_2 : ¬ R.f Q25 c2 := tr_elim_i R T55 hM_82_2 (hN_202_2 R)
            have hM_12_1 : R.f Q12 c1 := step_single1 R vQ12 (by decide) (by decide) hN_12_0 hN_12_2 hN_12_3
            have hM_27_1 : R.f Q27 c1 := step_single1 R vQ27 (by decide) (by decide) hN_27_0 hN_27_2 hN_27_3
            have hM_92_1 : R.f Q92 c1 := tr_m R T38 hM_12_1 hM_16_1
            have hN_92_0 : ¬ R.f Q92 c0 := tr_nk_i R T38 hM_12_1 hM_16_1 hN_12_0
            have hN_92_2 : ¬ R.f Q92 c2 := tr_nk_i R T38 hM_12_1 hM_16_1 hN_12_2
            have hN_92_3 : ¬ R.f Q92 c3 := tr_nk_i R T38 hM_12_1 hM_16_1 hN_12_3
            have hM_94_1 : R.f Q94 c1 := tr_m R T61 hM_12_1 hM_27_1
            have hN_94_0 : ¬ R.f Q94 c0 := tr_nk_i R T61 hM_12_1 hM_27_1 hN_12_0
            have hN_94_2 : ¬ R.f Q94 c2 := tr_nk_i R T61 hM_12_1 hM_27_1 hN_12_2
            have hN_94_3 : ¬ R.f Q94 c3 := tr_nk_i R T61 hM_12_1 hM_27_1 hN_12_3
            have hN_61_1 : ¬ R.f Q61 c1 := tr_elim_j R T84 hM_27_1 (hN_164_1 R)
            have hM_61_0 : R.f Q61 c0 := step_single0 R vQ61 (by decide) (by decide) hN_61_1 hN_61_2 hN_61_3
            have hN_47_2 : ¬ R.f Q47 c2 := tr_elim_j R T8 (hM_5_2 R) hN_94_2
            have hM_92_0 : R.f Q92 c0 := tr_m R T22 (hM_0_0 R) hM_61_0
            have hN_92_1 : ¬ R.f Q92 c1 := tr_nk_i R T22 (hM_0_0 R) hM_61_0 (hN_0_1 R)
            have hM_0_1 : R.f Q0 c1 := tr_back_i R T22 (hM_0_0 R) hM_61_0 hM_92_1
            have hM_61_1 : R.f Q61 c1 := tr_back_j R T22 (hM_0_0 R) hM_61_0 hM_92_1
            have hN_61_0 : ¬ R.f Q61 c0 := tr_elim_j R T22 (hM_0_0 R) hN_92_0
            have hN_0_0 : ¬ R.f Q0 c0 := tr_elim_i R T22 hM_61_0 hN_92_0
            have hN_112_1 : ¬ R.f Q112 c1 := tr_nk_j R T27 hM_10_1 hM_61_1 hN_61_1
            have hN_10_1 : ¬ R.f Q10 c1 := tr_elim_i R T27 hM_61_1 hN_112_1
            have hN_33_1 : ¬ R.f Q33 c1 := tr_elim_i R T33 hM_61_1 (hN_169_1 R)
            have hM_12_0 : R.f Q12 c0 := tr_back_i R T38 hM_12_1 hM_16_1 hM_92_0
            have hM_16_0 : R.f Q16 c0 := tr_back_j R T38 hM_12_1 hM_16_1 hM_92_0
            have hN_16_1 : ¬ R.f Q16 c1 := tr_elim_j R T38 hM_12_1 hN_92_1
            have hN_12_1 : ¬ R.f Q12 c1 := tr_elim_i R T38 hM_16_1 hN_92_1
            have hM_120_0 : R.f Q120 c0 := tr_m R T53 hM_12_0 hM_70_0
            have hN_120_1 : ¬ R.f Q120 c1 := tr_nk_i R T53 hM_12_0 hM_70_0 hN_12_1
            have hM_70_1 : R.f Q70 c1 := tr_back_j R T53 hM_12_0 hM_70_0 (hM_120_1 R)
            have hN_70_0 : ¬ R.f Q70 c0 := tr_elim_j R T53 hM_12_0 (hN_120_0 R)
            have hN_13_0 : ¬ R.f Q13 c0 := tr_elim_i R T54 hM_61_0 (hN_115_0 R)
            have hN_94_1 : ¬ R.f Q94 c1 := tr_nk_i R T61 hM_12_1 hM_27_1 hN_12_1
            have hN_27_1 : ¬ R.f Q27 c1 := tr_elim_j R T61 hM_12_1 hN_94_1
            have hN_28_1 : ¬ R.f Q28 c1 := tr_elim_i R T63 hM_61_1 (hN_165_1 R)
            have hM_159_0 : R.f Q159 c0 := tr_m R T64 hM_16_0 hM_70_0
            have hN_159_1 : ¬ R.f Q159 c1 := tr_nk_i R T64 hM_16_0 hM_70_0 hN_16_1
            have hM_164_1 : R.f Q164 c1 := tr_m R T84 hM_27_1 hM_61_1
            have hN_164_2 : ¬ R.f Q164 c2 := tr_nk_i R T84 hM_27_1 hM_61_1 hN_27_2
            have hM_27_2 : R.f Q27 c2 := tr_back_i R T84 hM_27_1 hM_61_1 (hM_164_2 R)
            have hM_61_2 : R.f Q61 c2 := tr_back_j R T84 hM_27_1 hM_61_1 (hM_164_2 R)
            exact hN_0_0 (hM_0_0 R)
        ·
          have hM_70_3 : R.f Q70 c3 := step_single3 R vQ70 (by decide) (by decide) hN_70_0 hN_70_1 hN_70_2
          have hN_19_3 : ¬ R.f Q19 c3 := tr_elim_i R T29 hM_70_3 (hN_176_3 R)
          have hN_14_3 : ¬ R.f Q14 c3 := tr_elim_i R T31 hM_70_3 (hN_148_3 R)
          have hN_23_3 : ¬ R.f Q23 c3 := tr_elim_i R T79 hM_70_3 (hN_182_3 R)
          have hN_35_3 : ¬ R.f Q35 c3 := tr_elim_i R T93 hM_70_3 (hN_192_3 R)
          have hM_14_0 : R.f Q14 c0 := step_single0 R vQ14 (by decide) (by decide) hN_14_1 hN_14_2 hN_14_3
          have hM_19_0 : R.f Q19 c0 := step_single0 R vQ19 (by decide) (by decide) hN_19_1 hN_19_2 hN_19_3
          have hM_23_0 : R.f Q23 c0 := step_single0 R vQ23 (by decide) (by decide) hN_23_1 hN_23_2 hN_23_3
          have hM_35_2 : R.f Q35 c2 := step_single2 R vQ35 (by decide) (by decide) hN_35_0 hN_35_1 hN_35_3
          have hN_47_0 : ¬ R.f Q47 c0 := tr_elim_j R T26 hM_23_0 (hN_122_0 R)
          have hN_50_0 : ¬ R.f Q50 c0 := tr_elim_j R T81 hM_14_0 (hN_111_0 R)
          have hN_87_2 : ¬ R.f Q87 c2 := tr_elim_j R T85 hM_35_2 (hN_219_2 R)
          have hN_48_0 : ¬ R.f Q48 c0 := tr_elim_j R T95 hM_19_0 (hN_117_0 R)
          have hM_47_2 : R.f Q47 c2 := step_single2 R vQ47 (by decide) (by decide) hN_47_0 hN_47_1 hN_47_3
          have hM_48_3 : R.f Q48 c3 := step_single3 R vQ48 (by decide) (by decide) hN_48_0 hN_48_1 hN_48_2
          have hM_87_3 : R.f Q87 c3 := step_single3 R vQ87 (by decide) (by decide) hN_87_0 hN_87_1 hN_87_2
          have hN_37_2 : ¬ R.f Q37 c2 := tr_elim_i R T5 hM_47_2 (hN_134_2 R)
          have hM_94_2 : R.f Q94 c2 := tr_m R T8 (hM_5_2 R) hM_47_2
          have hN_94_0 : ¬ R.f Q94 c0 := tr_nk_i R T8 (hM_5_2 R) hM_47_2 (hN_5_0 R)
          have hN_94_1 : ¬ R.f Q94 c1 := tr_nk_i R T8 (hM_5_2 R) hM_47_2 (hN_5_1 R)
          have hN_94_3 : ¬ R.f Q94 c3 := tr_nk_i R T8 (hM_5_2 R) hM_47_2 (hN_5_3 R)
          have hN_25_2 : ¬ R.f Q25 c2 := tr_elim_i R T14 hM_47_2 (hN_128_2 R)
          have hM_95_3 : R.f Q95 c3 := tr_m R T35 (hM_7_3 R) hM_48_3
          have hN_95_0 : ¬ R.f Q95 c0 := tr_nk_i R T35 (hM_7_3 R) hM_48_3 (hN_7_0 R)
          have hN_95_1 : ¬ R.f Q95 c1 := tr_nk_i R T35 (hM_7_3 R) hM_48_3 (hN_7_1 R)
          have hN_95_2 : ¬ R.f Q95 c2 := tr_nk_i R T35 (hM_7_3 R) hM_48_3 (hN_7_2 R)
          have hN_13_1 : ¬ R.f Q13 c1 := tr_elim_i R T36 hM_30_1 hN_95_1
          have hN_37_3 : ¬ R.f Q37 c3 := tr_elim_i R T44 hM_48_3 (hN_141_3 R)
          have hN_32_2 : ¬ R.f Q32 c2 := tr_elim_i R T48 hM_47_2 (hN_133_2 R)
          have hN_26_3 : ¬ R.f Q26 c3 := tr_elim_i R T51 hM_48_3 (hN_131_3 R)
          have hN_13_3 : ¬ R.f Q13 c3 := tr_elim_i R T69 hM_87_3 (hN_142_3 R)
          have hM_102_3 : R.f Q102 c3 := tr_m R T74 (hM_8_3 R) hM_87_3
          have hN_102_0 : ¬ R.f Q102 c0 := tr_nk_i R T74 (hM_8_3 R) hM_87_3 (hN_8_0 R)
          have hN_102_1 : ¬ R.f Q102 c1 := tr_nk_i R T74 (hM_8_3 R) hM_87_3 (hN_8_1 R)
          have hN_102_2 : ¬ R.f Q102 c2 := tr_nk_i R T74 (hM_8_3 R) hM_87_3 (hN_8_2 R)
          have hN_33_3 : ¬ R.f Q33 c3 := tr_elim_i R T78 hM_48_3 (hN_139_3 R)
          have hN_30_3 : ¬ R.f Q30 c3 := tr_elim_i R T91 hM_87_3 (hN_218_3 R)
          have hM_13_0 : R.f Q13 c0 := step_single0 R vQ13 (by decide) (by decide) hN_13_1 hN_13_2 hN_13_3
          have hM_26_1 : R.f Q26 c1 := step_single1 R vQ26 (by decide) (by decide) hN_26_0 hN_26_2 hN_26_3
          have hM_32_1 : R.f Q32 c1 := step_single1 R vQ32 (by decide) (by decide) hN_32_0 hN_32_2 hN_32_3
          have hM_33_1 : R.f Q33 c1 := step_single1 R vQ33 (by decide) (by decide) hN_33_0 hN_33_2 hN_33_3
          have hM_37_1 : R.f Q37 c1 := step_single1 R vQ37 (by decide) (by decide) hN_37_0 hN_37_2 hN_37_3
          have hN_61_1 : ¬ R.f Q61 c1 := tr_elim_j R T10 hM_32_1 (hN_168_1 R)
          have hN_82_1 : ¬ R.f Q82 c1 := tr_elim_j R T13 hM_26_1 (hN_207_1 R)
          have hN_61_0 : ¬ R.f Q61 c0 := tr_elim_j R T54 hM_13_0 (hN_115_0 R)
          have hM_102_1 : R.f Q102 c1 := tr_m R T57 hM_33_1 hM_37_1
          have hN_102_3 : ¬ R.f Q102 c3 := tr_nk_i R T57 hM_33_1 hM_37_1 hN_33_3
          have hM_33_3 : R.f Q33 c3 := tr_back_i R T57 hM_33_1 hM_37_1 hM_102_3
          have hM_37_3 : R.f Q37 c3 := tr_back_j R T57 hM_33_1 hM_37_1 hM_102_3
          have hN_37_1 : ¬ R.f Q37 c1 := tr_elim_j R T57 hM_33_1 hN_102_1
          have hN_33_1 : ¬ R.f Q33 c1 := tr_elim_i R T57 hM_37_1 hN_102_1
          have hN_191_3 : ¬ R.f Q191 c3 := tr_nk_i R T59 hM_33_3 hM_70_3 hN_33_3
          have hN_70_3 : ¬ R.f Q70 c3 := tr_elim_j R T59 hM_33_3 hN_191_3
          have hM_8_1 : R.f Q8 c1 := tr_back_i R T74 (hM_8_3 R) hM_87_3 hM_102_1
          have hM_87_1 : R.f Q87 c1 := tr_back_j R T74 (hM_8_3 R) hM_87_3 hM_102_1
          have hN_87_3 : ¬ R.f Q87 c3 := tr_elim_j R T74 (hM_8_3 R) hN_102_3
          have hN_8_3 : ¬ R.f Q8 c3 := tr_elim_i R T74 hM_87_3 hN_102_3
          have hN_210_1 : ¬ R.f Q210 c1 := tr_nk_j R T75 hM_26_1 hM_87_1 hN_87_1
          have hN_26_1 : ¬ R.f Q26 c1 := tr_elim_i R T75 hM_87_1 hN_210_1
          have hM_139_3 : R.f Q139 c3 := tr_m R T78 hM_33_3 hM_48_3
          have hN_139_1 : ¬ R.f Q139 c1 := tr_nk_i R T78 hM_33_3 hM_48_3 hN_33_1
          have hM_48_1 : R.f Q48 c1 := tr_back_j R T78 hM_33_3 hM_48_3 (hM_139_1 R)
          have hN_48_3 : ¬ R.f Q48 c3 := tr_elim_j R T78 hM_33_3 (hN_139_3 R)
          have hM_104_1 : R.f Q104 c1 := tr_m R T87 hM_10_1 hM_48_1
          have hN_104_0 : ¬ R.f Q104 c0 := tr_nk_i R T87 hM_10_1 hM_48_1 hN_10_0
          have hM_10_0 : R.f Q10 c0 := tr_back_i R T87 hM_10_1 hM_48_1 (hM_104_0 R)
          have hM_48_0 : R.f Q48 c0 := tr_back_j R T87 hM_10_1 hM_48_1 (hM_104_0 R)
          have hN_10_1 : ¬ R.f Q10 c1 := tr_elim_i R T87 hM_48_1 (hN_104_1 R)
          have hN_218_1 : ¬ R.f Q218 c1 := tr_nk_j R T91 hM_30_1 hM_87_1 hN_87_1
          have hN_30_1 : ¬ R.f Q30 c1 := tr_elim_i R T91 hM_87_1 hN_218_1
          have hM_117_0 : R.f Q117 c0 := tr_m R T95 hM_19_0 hM_48_0
          have hN_117_3 : ¬ R.f Q117 c3 := tr_nk_i R T95 hM_19_0 hM_48_0 hN_19_3
          have hM_19_3 : R.f Q19 c3 := tr_back_i R T95 hM_19_0 hM_48_0 (hM_117_3 R)
          have hN_19_0 : ¬ R.f Q19 c0 := tr_elim_i R T95 hM_48_0 (hN_117_0 R)
          have hN_82_3 : ¬ R.f Q82 c3 := tr_elim_j R T97 hM_19_3 (hN_181_3 R)
          exact (hN_8_1 R) hM_8_1
    ·
      have hM_30_3 : R.f Q30 c3 := step_single3 R vQ30 (by decide) (by decide) hN_30_0 hN_30_1 hN_30_2
      have hN_85_3 : ¬ R.f Q85 c3 := tr_elim_j R T52 hM_30_3 (hN_217_3 R)
      have hN_87_3 : ¬ R.f Q87 c3 := tr_elim_j R T91 hM_30_3 (hN_218_3 R)
      have hM_85_2 : R.f Q85 c2 := step_single2 R vQ85 (by decide) (by decide) hN_85_0 hN_85_1 hN_85_3
      have hM_87_2 : R.f Q87 c2 := step_single2 R vQ87 (by decide) (by decide) hN_87_0 hN_87_1 hN_87_3
      have hN_21_2 : ¬ R.f Q21 c2 := tr_elim_i R T3 hM_85_2 (hN_196_2 R)
      have hN_22_2 : ¬ R.f Q22 c2 := tr_elim_i R T42 hM_87_2 (hN_199_2 R)
      have hM_101_2 : R.f Q101 c2 := tr_m R T66 (hM_6_2 R) hM_85_2
      have hN_101_0 : ¬ R.f Q101 c0 := tr_nk_i R T66 (hM_6_2 R) hM_85_2 (hN_6_0 R)
      have hN_101_1 : ¬ R.f Q101 c1 := tr_nk_i R T66 (hM_6_2 R) hM_85_2 (hN_6_1 R)
      have hN_101_3 : ¬ R.f Q101 c3 := tr_nk_i R T66 (hM_6_2 R) hM_85_2 (hN_6_3 R)
      have hN_35_2 : ¬ R.f Q35 c2 := tr_elim_i R T85 hM_87_2 (hN_219_2 R)
      have hM_21_0 : R.f Q21 c0 := step_single0 R vQ21 (by decide) (by decide) hN_21_1 hN_21_2 hN_21_3
      have hM_35_3 : R.f Q35 c3 := step_single3 R vQ35 (by decide) (by decide) hN_35_0 hN_35_1 hN_35_2
      have hN_50_3 : ¬ R.f Q50 c3 := tr_elim_j R T58 hM_35_3 (hN_144_3 R)
      have hN_47_0 : ¬ R.f Q47 c0 := tr_elim_j R T62 hM_21_0 (hN_121_0 R)
      have hN_82_3 : ¬ R.f Q82 c3 := tr_elim_j R T72 hM_35_3 (hN_214_3 R)
      have hN_70_3 : ¬ R.f Q70 c3 := tr_elim_j R T93 hM_35_3 (hN_192_3 R)
      rcases Classical.em (R.f Q70 c0) with hM_70_0 | hN_70_0
      ·
        have hN_10_0 : ¬ R.f Q10 c0 := tr_elim_i R T25 hM_70_0 (hN_119_0 R)
        have hN_12_0 : ¬ R.f Q12 c0 := tr_elim_i R T53 hM_70_0 (hN_120_0 R)
        have hN_16_0 : ¬ R.f Q16 c0 := tr_elim_i R T64 hM_70_0 (hN_159_0 R)
        have hM_10_1 : R.f Q10 c1 := step_single1 R vQ10 (by decide) (by decide) hN_10_0 hN_10_2 hN_10_3
        have hM_16_1 : R.f Q16 c1 := step_single1 R vQ16 (by decide) (by decide) hN_16_0 hN_16_2 hN_16_3
        have hN_54_1 : ¬ R.f Q54 c1 := tr_elim_j R T77 hM_10_1 (hN_109_1 R)
        have hN_47_1 : ¬ R.f Q47 c1 := tr_elim_j R T80 hM_10_1 (hN_103_1 R)
        have hN_48_1 : ¬ R.f Q48 c1 := tr_elim_j R T87 hM_10_1 (hN_104_1 R)
        have hM_47_2 : R.f Q47 c2 := step_single2 R vQ47 (by decide) (by decide) hN_47_0 hN_47_1 hN_47_3
        have hN_37_2 : ¬ R.f Q37 c2 := tr_elim_i R T5 hM_47_2 (hN_134_2 R)
        have hM_94_2 : R.f Q94 c2 := tr_m R T8 (hM_5_2 R) hM_47_2
        have hN_94_0 : ¬ R.f Q94 c0 := tr_nk_i R T8 (hM_5_2 R) hM_47_2 (hN_5_0 R)
        have hN_94_1 : ¬ R.f Q94 c1 := tr_nk_i R T8 (hM_5_2 R) hM_47_2 (hN_5_1 R)
        have hN_94_3 : ¬ R.f Q94 c3 := tr_nk_i R T8 (hM_5_2 R) hM_47_2 (hN_5_3 R)
        have hN_25_2 : ¬ R.f Q25 c2 := tr_elim_i R T14 hM_47_2 (hN_128_2 R)
        have hN_32_2 : ¬ R.f Q32 c2 := tr_elim_i R T48 hM_47_2 (hN_133_2 R)
        have hM_32_1 : R.f Q32 c1 := step_single1 R vQ32 (by decide) (by decide) hN_32_0 hN_32_2 hN_32_3
        have hN_61_1 : ¬ R.f Q61 c1 := tr_elim_j R T10 hM_32_1 (hN_168_1 R)
        rcases Classical.em (R.f Q82 c1) with hM_82_1 | hN_82_1
        ·
          have hN_26_1 : ¬ R.f Q26 c1 := tr_elim_i R T13 hM_82_1 (hN_207_1 R)
          have hN_20_1 : ¬ R.f Q20 c1 := tr_elim_i R T46 hM_82_1 (hN_194_1 R)
          have hM_26_3 : R.f Q26 c3 := step_single3 R vQ26 (by decide) (by decide) hN_26_0 hN_26_1 hN_26_2
          have hN_72_3 : ¬ R.f Q72 c3 := tr_elim_j R T45 hM_26_3 (hN_192_3 R)
          have hN_48_3 : ¬ R.f Q48 c3 := tr_elim_j R T51 hM_26_3 (hN_131_3 R)
          have hN_54_3 : ¬ R.f Q54 c3 := tr_elim_j R T83 hM_26_3 (hN_152_3 R)
          have hM_48_0 : R.f Q48 c0 := step_single0 R vQ48 (by decide) (by decide) hN_48_1 hN_48_2 hN_48_3
          have hM_54_0 : R.f Q54 c0 := step_single0 R vQ54 (by decide) (by decide) hN_54_1 hN_54_2 hN_54_3
          have hN_22_0 : ¬ R.f Q22 c0 := tr_elim_i R T43 hM_48_0 (hN_123_0 R)
          have hM_96_0 : R.f Q96 c0 := tr_m R T65 (hM_2_0 R) hM_54_0
          have hN_96_1 : ¬ R.f Q96 c1 := tr_nk_i R T65 (hM_2_0 R) hM_54_0 (hN_2_1 R)
          have hN_96_2 : ¬ R.f Q96 c2 := tr_nk_i R T65 (hM_2_0 R) hM_54_0 (hN_2_2 R)
          have hN_96_3 : ¬ R.f Q96 c3 := tr_nk_i R T65 (hM_2_0 R) hM_54_0 (hN_2_3 R)
          have hN_19_0 : ¬ R.f Q19 c0 := tr_elim_i R T95 hM_48_0 (hN_117_0 R)
          have hM_19_3 : R.f Q19 c3 := step_single3 R vQ19 (by decide) (by decide) hN_19_0 hN_19_1 hN_19_2
          have hM_22_3 : R.f Q22 c3 := step_single3 R vQ22 (by decide) (by decide) hN_22_0 hN_22_1 hN_22_2
          have hM_99_3 : R.f Q99 c3 := tr_m R T67 hM_22_3 hM_35_3
          have hN_99_0 : ¬ R.f Q99 c0 := tr_nk_i R T67 hM_22_3 hM_35_3 hN_22_0
          have hN_99_1 : ¬ R.f Q99 c1 := tr_nk_i R T67 hM_22_3 hM_35_3 hN_22_1
          have hN_99_2 : ¬ R.f Q99 c2 := tr_nk_i R T67 hM_22_3 hM_35_3 hN_22_2
          have hN_72_2 : ¬ R.f Q72 c2 := tr_elim_j R T0 (hM_6_2 R) hN_99_2
          have hM_72_0 : R.f Q72 c0 := step_single0 R vQ72 (by decide) (by decide) hN_72_1 hN_72_2 hN_72_3
          have hN_17_0 : ¬ R.f Q17 c0 := tr_elim_i R T50 hM_72_0 (hN_161_0 R)
          have hN_11_0 : ¬ R.f Q11 c0 := tr_elim_i R T86 hM_72_0 (hN_125_0 R)
          have hM_11_2 : R.f Q11 c2 := step_single2 R vQ11 (by decide) (by decide) hN_11_0 hN_11_1 hN_11_3
          have hN_50_2 : ¬ R.f Q50 c2 := tr_elim_j R T7 hM_11_2 (hN_107_2 R)
          have hN_61_2 : ¬ R.f Q61 c2 := tr_elim_j R T18 hM_11_2 (hN_113_2 R)
          have hM_50_0 : R.f Q50 c0 := step_single0 R vQ50 (by decide) (by decide) hN_50_1 hN_50_2 hN_50_3
          have hM_61_0 : R.f Q61 c0 := step_single0 R vQ61 (by decide) (by decide) hN_61_1 hN_61_2 hN_61_3
          have hM_92_0 : R.f Q92 c0 := tr_m R T22 (hM_0_0 R) hM_61_0
          have hN_92_1 : ¬ R.f Q92 c1 := tr_nk_i R T22 (hM_0_0 R) hM_61_0 (hN_0_1 R)
          have hN_92_2 : ¬ R.f Q92 c2 := tr_nk_i R T22 (hM_0_0 R) hM_61_0 (hN_0_2 R)
          have hN_92_3 : ¬ R.f Q92 c3 := tr_nk_i R T22 (hM_0_0 R) hM_61_0 (hN_0_3 R)
          have hN_12_1 : ¬ R.f Q12 c1 := tr_elim_i R T38 hM_16_1 hN_92_1
          have hN_20_0 : ¬ R.f Q20 c0 := tr_elim_i R T40 hM_50_0 (hN_124_0 R)
          have hN_13_0 : ¬ R.f Q13 c0 := tr_elim_i R T54 hM_61_0 (hN_115_0 R)
          have hN_14_0 : ¬ R.f Q14 c0 := tr_elim_i R T81 hM_50_0 (hN_111_0 R)
          have hM_12_2 : R.f Q12 c2 := step_single2 R vQ12 (by decide) (by decide) hN_12_0 hN_12_1 hN_12_3
          have hM_14_3 : R.f Q14 c3 := step_single3 R vQ14 (by decide) (by decide) hN_14_0 hN_14_1 hN_14_2
          have hM_20_3 : R.f Q20 c3 := step_single3 R vQ20 (by decide) (by decide) hN_20_0 hN_20_1 hN_20_2
          have hM_96_3 : R.f Q96 c3 := tr_m R T2 hM_14_3 hM_20_3
          have hN_96_0 : ¬ R.f Q96 c0 := tr_nk_i R T2 hM_14_3 hM_20_3 hN_14_0
          have hM_14_0 : R.f Q14 c0 := tr_back_i R T2 hM_14_3 hM_20_3 hM_96_0
          have hM_20_0 : R.f Q20 c0 := tr_back_j R T2 hM_14_3 hM_20_3 hM_96_0
          have hN_20_3 : ¬ R.f Q20 c3 := tr_elim_j R T2 hM_14_3 hN_96_3
          have hN_14_3 : ¬ R.f Q14 c3 := tr_elim_i R T2 hM_20_3 hN_96_3
          have hN_82_2 : ¬ R.f Q82 c2 := tr_elim_j R T4 hM_12_2 (hN_136_2 R)
          have hN_148_0 : ¬ R.f Q148 c0 := tr_nk_i R T31 hM_14_0 hM_70_0 hN_14_0
          have hN_70_0 : ¬ R.f Q70 c0 := tr_elim_j R T31 hM_14_0 hN_148_0
          have hM_124_0 : R.f Q124 c0 := tr_m R T40 hM_20_0 hM_50_0
          have hN_124_3 : ¬ R.f Q124 c3 := tr_nk_i R T40 hM_20_0 hM_50_0 hN_20_3
          have hM_50_3 : R.f Q50 c3 := tr_back_j R T40 hM_20_0 hM_50_0 (hM_124_3 R)
          have hN_50_0 : ¬ R.f Q50 c0 := tr_elim_j R T40 hM_20_0 (hN_124_0 R)
          have hM_144_3 : R.f Q144 c3 := tr_m R T58 hM_35_3 hM_50_3
          have hN_144_2 : ¬ R.f Q144 c2 := tr_nk_i R T58 hM_35_3 hM_50_3 hN_35_2
          have hM_35_2 : R.f Q35 c2 := tr_back_i R T58 hM_35_3 hM_50_3 (hM_144_2 R)
          have hM_50_2 : R.f Q50 c2 := tr_back_j R T58 hM_35_3 hM_50_3 (hM_144_2 R)
          have hN_35_3 : ¬ R.f Q35 c3 := tr_elim_i R T58 hM_50_3 (hN_144_3 R)
          have hM_2_3 : R.f Q2 c3 := tr_back_i R T65 (hM_2_0 R) hM_54_0 hM_96_3
          have hM_54_3 : R.f Q54 c3 := tr_back_j R T65 (hM_2_0 R) hM_54_0 hM_96_3
          have hN_54_0 : ¬ R.f Q54 c0 := tr_elim_j R T65 (hM_2_0 R) hN_96_0
          have hN_2_0 : ¬ R.f Q2 c0 := tr_elim_i R T65 hM_54_0 hN_96_0
          have hN_99_3 : ¬ R.f Q99 c3 := tr_nk_j R T67 hM_22_3 hM_35_3 hN_35_3
          have hN_22_3 : ¬ R.f Q22 c3 := tr_elim_i R T67 hM_35_3 hN_99_3
          have hN_150_0 : ¬ R.f Q150 c0 := tr_nk_i R T76 hM_14_0 hM_72_0 hN_14_0
          have hN_72_0 : ¬ R.f Q72 c0 := tr_elim_j R T76 hM_14_0 hN_150_0
          have hM_111_0 : R.f Q111 c0 := tr_m R T81 hM_14_0 hM_50_0
          have hN_111_3 : ¬ R.f Q111 c3 := tr_nk_i R T81 hM_14_0 hM_50_0 hN_14_3
          have hM_152_3 : R.f Q152 c3 := tr_m R T83 hM_26_3 hM_54_3
          have hN_152_1 : ¬ R.f Q152 c1 := tr_nk_i R T83 hM_26_3 hM_54_3 hN_26_1
          have hM_26_1 : R.f Q26 c1 := tr_back_i R T83 hM_26_3 hM_54_3 (hM_152_1 R)
          have hM_54_1 : R.f Q54 c1 := tr_back_j R T83 hM_26_3 hM_54_3 (hM_152_1 R)
          have hN_26_3 : ¬ R.f Q26 c3 := tr_elim_i R T83 hM_54_3 (hN_152_3 R)
          have hM_219_2 : R.f Q219 c2 := tr_m R T85 hM_35_2 hM_87_2
          have hN_219_3 : ¬ R.f Q219 c3 := tr_nk_i R T85 hM_35_2 hM_87_2 hN_35_3
          have hM_87_3 : R.f Q87 c3 := tr_back_j R T85 hM_35_2 hM_87_2 (hM_219_3 R)
          have hN_87_2 : ¬ R.f Q87 c2 := tr_elim_j R T85 hM_35_2 (hN_219_2 R)
          have hM_218_3 : R.f Q218 c3 := tr_m R T91 hM_30_3 hM_87_3
          have hN_218_1 : ¬ R.f Q218 c1 := tr_nk_i R T91 hM_30_3 hM_87_3 hN_30_1
          have hM_30_1 : R.f Q30 c1 := tr_back_i R T91 hM_30_3 hM_87_3 (hM_218_1 R)
          have hM_87_1 : R.f Q87 c1 := tr_back_j R T91 hM_30_3 hM_87_3 (hM_218_1 R)
          have hN_30_3 : ¬ R.f Q30 c3 := tr_elim_i R T91 hM_87_3 (hN_218_3 R)
          have hM_98_3 : R.f Q98 c3 := tr_m R T111 hM_20_3 hM_26_3
          have hN_98_0 : ¬ R.f Q98 c0 := tr_nk_i R T111 hM_20_3 hM_26_3 hN_20_0
          have hN_98_1 : ¬ R.f Q98 c1 := tr_nk_i R T111 hM_20_3 hM_26_3 hN_20_1
          have hN_98_2 : ¬ R.f Q98 c2 := tr_nk_i R T111 hM_20_3 hM_26_3 hN_20_2
          have hN_98_3 : ¬ R.f Q98 c3 := tr_nk_i R T111 hM_20_3 hM_26_3 hN_20_3
          exact hN_2_0 (hM_2_0 R)
        ·
          have hM_82_2 : R.f Q82 c2 := step_single2 R vQ82 (by decide) (by decide) hN_82_0 hN_82_1 hN_82_3
          have hN_12_2 : ¬ R.f Q12 c2 := tr_elim_i R T4 hM_82_2 (hN_136_2 R)
          have hN_27_2 : ¬ R.f Q27 c2 := tr_elim_i R T34 hM_82_2 (hN_211_2 R)
          have hM_12_1 : R.f Q12 c1 := step_single1 R vQ12 (by decide) (by decide) hN_12_0 hN_12_2 hN_12_3
          have hM_27_1 : R.f Q27 c1 := step_single1 R vQ27 (by decide) (by decide) hN_27_0 hN_27_2 hN_27_3
          have hM_92_1 : R.f Q92 c1 := tr_m R T38 hM_12_1 hM_16_1
          have hN_92_0 : ¬ R.f Q92 c0 := tr_nk_i R T38 hM_12_1 hM_16_1 hN_12_0
          have hN_92_2 : ¬ R.f Q92 c2 := tr_nk_i R T38 hM_12_1 hM_16_1 hN_12_2
          have hN_92_3 : ¬ R.f Q92 c3 := tr_nk_i R T38 hM_12_1 hM_16_1 hN_12_3
          have hM_94_1 : R.f Q94 c1 := tr_m R T61 hM_12_1 hM_27_1
          have hN_94_2 : ¬ R.f Q94 c2 := tr_nk_i R T61 hM_12_1 hM_27_1 hN_12_2
          have hM_12_2 : R.f Q12 c2 := tr_back_i R T61 hM_12_1 hM_27_1 hM_94_2
          have hM_27_2 : R.f Q27 c2 := tr_back_j R T61 hM_12_1 hM_27_1 hM_94_2
          have hN_27_1 : ¬ R.f Q27 c1 := tr_elim_j R T61 hM_12_1 hN_94_1
          have hN_12_1 : ¬ R.f Q12 c1 := tr_elim_i R T61 hM_27_1 hN_94_1
          exact hN_12_1 hM_12_1
      ·
        have hM_70_1 : R.f Q70 c1 := step_single1 R vQ70 (by decide) (by decide) hN_70_0 hN_70_2 hN_70_3
        have hN_29_1 : ¬ R.f Q29 c1 := tr_elim_i R T16 hM_70_1 (hN_188_1 R)
        have hM_98_1 : R.f Q98 c1 := tr_m R T49 (hM_4_1 R) hM_70_1
        have hN_98_0 : ¬ R.f Q98 c0 := tr_nk_i R T49 (hM_4_1 R) hM_70_1 (hN_4_0 R)
        have hN_98_2 : ¬ R.f Q98 c2 := tr_nk_i R T49 (hM_4_1 R) hM_70_1 (hN_4_2 R)
        have hN_98_3 : ¬ R.f Q98 c3 := tr_nk_i R T49 (hM_4_1 R) hM_70_1 (hN_4_3 R)
        have hN_33_1 : ¬ R.f Q33 c1 := tr_elim_i R T59 hM_70_1 (hN_191_1 R)
        have hM_33_3 : R.f Q33 c3 := step_single3 R vQ33 (by decide) (by decide) hN_33_0 hN_33_1 hN_33_2
        have hN_48_3 : ¬ R.f Q48 c3 := tr_elim_j R T78 hM_33_3 (hN_139_3 R)
        rcases Classical.em (R.f Q82 c1) with hM_82_1 | hN_82_1
        ·
          have hN_26_1 : ¬ R.f Q26 c1 := tr_elim_i R T13 hM_82_1 (hN_207_1 R)
          have hN_20_1 : ¬ R.f Q20 c1 := tr_elim_i R T46 hM_82_1 (hN_194_1 R)
          have hM_26_3 : R.f Q26 c3 := step_single3 R vQ26 (by decide) (by decide) hN_26_0 hN_26_1 hN_26_2
          have hN_72_3 : ¬ R.f Q72 c3 := tr_elim_j R T45 hM_26_3 (hN_192_3 R)
          have hN_54_3 : ¬ R.f Q54 c3 := tr_elim_j R T83 hM_26_3 (hN_152_3 R)
          have hN_20_3 : ¬ R.f Q20 c3 := tr_elim_i R T111 hM_26_3 hN_98_3
          have hM_20_0 : R.f Q20 c0 := step_single0 R vQ20 (by decide) (by decide) hN_20_1 hN_20_2 hN_20_3
          have hN_50_0 : ¬ R.f Q50 c0 := tr_elim_j R T40 hM_20_0 (hN_124_0 R)
          have hM_50_2 : R.f Q50 c2 := step_single2 R vQ50 (by decide) (by decide) hN_50_0 hN_50_1 hN_50_3
          have hN_11_2 : ¬ R.f Q11 c2 := tr_elim_i R T7 hM_50_2 (hN_107_2 R)
          have hN_25_2 : ¬ R.f Q25 c2 := tr_elim_i R T37 hM_50_2 (hN_129_2 R)
          have hM_11_0 : R.f Q11 c0 := step_single0 R vQ11 (by decide) (by decide) hN_11_1 hN_11_2 hN_11_3
          have hN_72_0 : ¬ R.f Q72 c0 := tr_elim_j R T86 hM_11_0 (hN_125_0 R)
          have hM_72_2 : R.f Q72 c2 := step_single2 R vQ72 (by decide) (by decide) hN_72_0 hN_72_1 hN_72_3
          have hM_99_2 : R.f Q99 c2 := tr_m R T0 (hM_6_2 R) hM_72_2
          have hN_99_0 : ¬ R.f Q99 c0 := tr_nk_i R T0 (hM_6_2 R) hM_72_2 (hN_6_0 R)
          have hN_99_1 : ¬ R.f Q99 c1 := tr_nk_i R T0 (hM_6_2 R) hM_72_2 (hN_6_1 R)
          have hN_99_3 : ¬ R.f Q99 c3 := tr_nk_i R T0 (hM_6_2 R) hM_72_2 (hN_6_3 R)
          have hN_29_2 : ¬ R.f Q29 c2 := tr_elim_i R T41 hM_72_2 (hN_197_2 R)
          have hN_22_3 : ¬ R.f Q22 c3 := tr_elim_i R T67 hM_35_3 hN_99_3
          have hN_38_2 : ¬ R.f Q38 c2 := tr_elim_i R T88 hM_72_2 (hN_201_2 R)
          have hM_22_0 : R.f Q22 c0 := step_single0 R vQ22 (by decide) (by decide) hN_22_1 hN_22_2 hN_22_3
          have hM_29_3 : R.f Q29 c3 := step_single3 R vQ29 (by decide) (by decide) hN_29_0 hN_29_1 hN_29_2
          have hM_38_3 : R.f Q38 c3 := step_single3 R vQ38 (by decide) (by decide) hN_38_0 hN_38_1 hN_38_2
          have hN_48_0 : ¬ R.f Q48 c0 := tr_elim_j R T43 hM_22_0 (hN_123_0 R)
          have hM_101_3 : R.f Q101 c3 := tr_m R T47 hM_29_3 hM_38_3
          have hN_101_2 : ¬ R.f Q101 c2 := tr_nk_i R T47 hM_29_3 hM_38_3 hN_29_2
          have hM_29_2 : R.f Q29 c2 := tr_back_i R T47 hM_29_3 hM_38_3 hM_101_2
          have hM_38_2 : R.f Q38 c2 := tr_back_j R T47 hM_29_3 hM_38_3 hM_101_2
          have hN_38_3 : ¬ R.f Q38 c3 := tr_elim_j R T47 hM_29_3 hN_101_3
          have hN_29_3 : ¬ R.f Q29 c3 := tr_elim_i R T47 hM_38_3 hN_101_3
          have hM_6_3 : R.f Q6 c3 := tr_back_i R T66 (hM_6_2 R) hM_85_2 hM_101_3
          have hM_85_3 : R.f Q85 c3 := tr_back_j R T66 (hM_6_2 R) hM_85_2 hM_101_3
          have hN_85_2 : ¬ R.f Q85 c2 := tr_elim_j R T66 (hM_6_2 R) hN_101_2
          have hN_6_2 : ¬ R.f Q6 c2 := tr_elim_i R T66 hM_85_2 hN_101_2
          have hM_201_2 : R.f Q201 c2 := tr_m R T88 hM_38_2 hM_72_2
          have hN_201_3 : ¬ R.f Q201 c3 := tr_nk_i R T88 hM_38_2 hM_72_2 hN_38_3
          have hM_72_3 : R.f Q72 c3 := tr_back_j R T88 hM_38_2 hM_72_2 (hM_201_3 R)
          have hN_72_2 : ¬ R.f Q72 c2 := tr_elim_j R T88 hM_38_2 (hN_201_2 R)
          exact hN_6_2 (hM_6_2 R)
        ·
          have hM_82_2 : R.f Q82 c2 := step_single2 R vQ82 (by decide) (by decide) hN_82_0 hN_82_1 hN_82_3
          have hN_12_2 : ¬ R.f Q12 c2 := tr_elim_i R T4 hM_82_2 (hN_136_2 R)
          have hN_27_2 : ¬ R.f Q27 c2 := tr_elim_i R T34 hM_82_2 (hN_211_2 R)
          have hN_25_2 : ¬ R.f Q25 c2 := tr_elim_i R T55 hM_82_2 (hN_202_2 R)
          have hM_27_1 : R.f Q27 c1 := step_single1 R vQ27 (by decide) (by decide) hN_27_0 hN_27_2 hN_27_3
          have hN_48_1 : ¬ R.f Q48 c1 := tr_elim_j R T32 hM_27_1 (hN_132_1 R)
          have hN_61_1 : ¬ R.f Q61 c1 := tr_elim_j R T84 hM_27_1 (hN_164_1 R)
          have hM_48_0 : R.f Q48 c0 := step_single0 R vQ48 (by decide) (by decide) hN_48_1 hN_48_2 hN_48_3
          have hN_22_0 : ¬ R.f Q22 c0 := tr_elim_i R T43 hM_48_0 (hN_123_0 R)
          have hN_19_0 : ¬ R.f Q19 c0 := tr_elim_i R T95 hM_48_0 (hN_117_0 R)
          have hM_19_3 : R.f Q19 c3 := step_single3 R vQ19 (by decide) (by decide) hN_19_0 hN_19_1 hN_19_2
          have hM_22_3 : R.f Q22 c3 := step_single3 R vQ22 (by decide) (by decide) hN_22_0 hN_22_1 hN_22_2
          have hN_72_3 : ¬ R.f Q72 c3 := tr_elim_j R T56 hM_19_3 (hN_179_3 R)
          have hM_99_3 : R.f Q99 c3 := tr_m R T67 hM_22_3 hM_35_3
          have hN_99_0 : ¬ R.f Q99 c0 := tr_nk_i R T67 hM_22_3 hM_35_3 hN_22_0
          have hN_99_1 : ¬ R.f Q99 c1 := tr_nk_i R T67 hM_22_3 hM_35_3 hN_22_1
          have hN_99_2 : ¬ R.f Q99 c2 := tr_nk_i R T67 hM_22_3 hM_35_3 hN_22_2
          have hN_72_2 : ¬ R.f Q72 c2 := tr_elim_j R T0 (hM_6_2 R) hN_99_2
          have hM_72_0 : R.f Q72 c0 := step_single0 R vQ72 (by decide) (by decide) hN_72_1 hN_72_2 hN_72_3
          have hN_12_0 : ¬ R.f Q12 c0 := tr_elim_i R T6 hM_72_0 (hN_126_0 R)
          have hN_17_0 : ¬ R.f Q17 c0 := tr_elim_i R T50 hM_72_0 (hN_161_0 R)
          have hN_11_0 : ¬ R.f Q11 c0 := tr_elim_i R T86 hM_72_0 (hN_125_0 R)
          have hM_11_2 : R.f Q11 c2 := step_single2 R vQ11 (by decide) (by decide) hN_11_0 hN_11_1 hN_11_3
          have hM_12_1 : R.f Q12 c1 := step_single1 R vQ12 (by decide) (by decide) hN_12_0 hN_12_2 hN_12_3
          have hN_50_2 : ¬ R.f Q50 c2 := tr_elim_j R T7 hM_11_2 (hN_107_2 R)
          have hN_61_2 : ¬ R.f Q61 c2 := tr_elim_j R T18 hM_11_2 (hN_113_2 R)
          have hM_94_1 : R.f Q94 c1 := tr_m R T61 hM_12_1 hM_27_1
          have hN_94_0 : ¬ R.f Q94 c0 := tr_nk_i R T61 hM_12_1 hM_27_1 hN_12_0
          have hN_94_2 : ¬ R.f Q94 c2 := tr_nk_i R T61 hM_12_1 hM_27_1 hN_12_2
          have hN_94_3 : ¬ R.f Q94 c3 := tr_nk_i R T61 hM_12_1 hM_27_1 hN_12_3
          have hM_50_0 : R.f Q50 c0 := step_single0 R vQ50 (by decide) (by decide) hN_50_1 hN_50_2 hN_50_3
          have hM_61_0 : R.f Q61 c0 := step_single0 R vQ61 (by decide) (by decide) hN_61_1 hN_61_2 hN_61_3
          have hN_47_2 : ¬ R.f Q47 c2 := tr_elim_j R T8 (hM_5_2 R) hN_94_2
          have hM_92_0 : R.f Q92 c0 := tr_m R T22 (hM_0_0 R) hM_61_0
          have hN_92_1 : ¬ R.f Q92 c1 := tr_nk_i R T22 (hM_0_0 R) hM_61_0 (hN_0_1 R)
          have hN_92_2 : ¬ R.f Q92 c2 := tr_nk_i R T22 (hM_0_0 R) hM_61_0 (hN_0_2 R)
          have hN_92_3 : ¬ R.f Q92 c3 := tr_nk_i R T22 (hM_0_0 R) hM_61_0 (hN_0_3 R)
          have hN_10_0 : ¬ R.f Q10 c0 := tr_elim_i R T27 hM_61_0 (hN_112_0 R)
          have hN_16_1 : ¬ R.f Q16 c1 := tr_elim_j R T38 hM_12_1 hN_92_1
          have hN_20_0 : ¬ R.f Q20 c0 := tr_elim_i R T40 hM_50_0 (hN_124_0 R)
          have hN_13_0 : ¬ R.f Q13 c0 := tr_elim_i R T54 hM_61_0 (hN_115_0 R)
          have hN_14_0 : ¬ R.f Q14 c0 := tr_elim_i R T81 hM_50_0 (hN_111_0 R)
          have hM_10_1 : R.f Q10 c1 := step_single1 R vQ10 (by decide) (by decide) hN_10_0 hN_10_2 hN_10_3
          have hM_14_3 : R.f Q14 c3 := step_single3 R vQ14 (by decide) (by decide) hN_14_0 hN_14_1 hN_14_2
          have hM_16_0 : R.f Q16 c0 := step_single0 R vQ16 (by decide) (by decide) hN_16_1 hN_16_2 hN_16_3
          have hM_47_1 : R.f Q47 c1 := step_single1 R vQ47 (by decide) (by decide) hN_47_0 hN_47_2 hN_47_3
          have hN_54_1 : ¬ R.f Q54 c1 := tr_elim_j R T77 hM_10_1 (hN_109_1 R)
          have hM_103_1 : R.f Q103 c1 := tr_m R T80 hM_10_1 hM_47_1
          have hN_103_0 : ¬ R.f Q103 c0 := tr_nk_i R T80 hM_10_1 hM_47_1 hN_10_0
          have hM_10_0 : R.f Q10 c0 := tr_back_i R T80 hM_10_1 hM_47_1 (hM_103_0 R)
          have hM_47_0 : R.f Q47 c0 := tr_back_j R T80 hM_10_1 hM_47_1 (hM_103_0 R)
          have hN_47_1 : ¬ R.f Q47 c1 := tr_elim_j R T80 hM_10_1 (hN_103_1 R)
          have hN_10_1 : ¬ R.f Q10 c1 := tr_elim_i R T80 hM_47_1 (hN_103_1 R)
          have hN_104_0 : ¬ R.f Q104 c0 := tr_nk_i R T87 hM_10_0 hM_48_0 hN_10_0
          have hN_48_0 : ¬ R.f Q48 c0 := tr_elim_j R T87 hM_10_0 hN_104_0
          exact hN_10_0 hM_10_0
  ·
    have hM_25_2 : R.f Q25 c2 := step_single2 R vQ25 (by decide) (by decide) hN_25_0 hN_25_1 hN_25_3
    have hN_47_2 : ¬ R.f Q47 c2 := tr_elim_j R T14 hM_25_2 (hN_128_2 R)
    have hN_50_2 : ¬ R.f Q50 c2 := tr_elim_j R T37 hM_25_2 (hN_129_2 R)
    have hN_82_2 : ¬ R.f Q82 c2 := tr_elim_j R T55 hM_25_2 (hN_202_2 R)
    rcases Classical.em (R.f Q35 c2) with hM_35_2 | hN_35_2
    ·
      have hN_87_2 : ¬ R.f Q87 c2 := tr_elim_j R T85 hM_35_2 (hN_219_2 R)
      rcases Classical.em (R.f Q30 c1) with hM_30_1 | hN_30_1
      ·
        have hN_70_1 : ¬ R.f Q70 c1 := tr_elim_j R T21 hM_30_1 (hN_189_1 R)
        have hN_47_1 : ¬ R.f Q47 c1 := tr_elim_j R T30 hM_30_1 (hN_132_1 R)
        have hM_47_0 : R.f Q47 c0 := step_single0 R vQ47 (by decide) (by decide) hN_47_1 hN_47_2 hN_47_3
        have hM_93_0 : R.f Q93 c0 := tr_m R T9 (hM_1_0 R) hM_47_0
        have hN_93_1 : ¬ R.f Q93 c1 := tr_nk_i R T9 (hM_1_0 R) hM_47_0 (hN_1_1 R)
        have hN_93_2 : ¬ R.f Q93 c2 := tr_nk_i R T9 (hM_1_0 R) hM_47_0 (hN_1_2 R)
        have hN_93_3 : ¬ R.f Q93 c3 := tr_nk_i R T9 (hM_1_0 R) hM_47_0 (hN_1_3 R)
        have hN_23_0 : ¬ R.f Q23 c0 := tr_elim_i R T26 hM_47_0 (hN_122_0 R)
        have hN_21_0 : ¬ R.f Q21 c0 := tr_elim_i R T62 hM_47_0 (hN_121_0 R)
        have hM_21_2 : R.f Q21 c2 := step_single2 R vQ21 (by decide) (by decide) hN_21_0 hN_21_1 hN_21_3
        have hM_23_3 : R.f Q23 c3 := step_single3 R vQ23 (by decide) (by decide) hN_23_0 hN_23_1 hN_23_2
        have hN_85_2 : ¬ R.f Q85 c2 := tr_elim_j R T3 hM_21_2 (hN_196_2 R)
        have hN_61_2 : ¬ R.f Q61 c2 := tr_elim_j R T12 hM_21_2 (hN_160_2 R)
        have hN_70_3 : ¬ R.f Q70 c3 := tr_elim_j R T79 hM_23_3 (hN_182_3 R)
        have hM_70_0 : R.f Q70 c0 := step_single0 R vQ70 (by decide) (by decide) hN_70_1 hN_70_2 hN_70_3
        have hN_10_0 : ¬ R.f Q10 c0 := tr_elim_i R T25 hM_70_0 (hN_119_0 R)
        have hN_12_0 : ¬ R.f Q12 c0 := tr_elim_i R T53 hM_70_0 (hN_120_0 R)
        have hN_16_0 : ¬ R.f Q16 c0 := tr_elim_i R T64 hM_70_0 (hN_159_0 R)
        have hM_10_1 : R.f Q10 c1 := step_single1 R vQ10 (by decide) (by decide) hN_10_0 hN_10_2 hN_10_3
        have hM_16_1 : R.f Q16 c1 := step_single1 R vQ16 (by decide) (by decide) hN_16_0 hN_16_2 hN_16_3
        have hN_87_1 : ¬ R.f Q87 c1 := tr_elim_j R T23 hM_16_1 (hN_170_1 R)
        have hN_54_1 : ¬ R.f Q54 c1 := tr_elim_j R T77 hM_10_1 (hN_109_1 R)
        have hN_48_1 : ¬ R.f Q48 c1 := tr_elim_j R T87 hM_10_1 (hN_104_1 R)
        have hM_87_3 : R.f Q87 c3 := step_single3 R vQ87 (by decide) (by decide) hN_87_0 hN_87_1 hN_87_2
        have hN_13_3 : ¬ R.f Q13 c3 := tr_elim_i R T69 hM_87_3 (hN_142_3 R)
        have hM_102_3 : R.f Q102 c3 := tr_m R T74 (hM_8_3 R) hM_87_3
        have hN_102_0 : ¬ R.f Q102 c0 := tr_nk_i R T74 (hM_8_3 R) hM_87_3 (hN_8_0 R)
        have hN_102_1 : ¬ R.f Q102 c1 := tr_nk_i R T74 (hM_8_3 R) hM_87_3 (hN_8_1 R)
        have hN_102_2 : ¬ R.f Q102 c2 := tr_nk_i R T74 (hM_8_3 R) hM_87_3 (hN_8_2 R)
        have hN_26_3 : ¬ R.f Q26 c3 := tr_elim_i R T75 hM_87_3 (hN_210_3 R)
        have hN_30_3 : ¬ R.f Q30 c3 := tr_elim_i R T91 hM_87_3 (hN_218_3 R)
        have hM_26_1 : R.f Q26 c1 := step_single1 R vQ26 (by decide) (by decide) hN_26_0 hN_26_2 hN_26_3
        have hN_82_1 : ¬ R.f Q82 c1 := tr_elim_j R T13 hM_26_1 (hN_207_1 R)
        have hM_82_3 : R.f Q82 c3 := step_single3 R vQ82 (by decide) (by decide) hN_82_0 hN_82_1 hN_82_2
        have hN_38_3 : ¬ R.f Q38 c3 := tr_elim_i R T1 hM_82_3 (hN_215_3 R)
        have hN_35_3 : ¬ R.f Q35 c3 := tr_elim_i R T72 hM_82_3 (hN_214_3 R)
        have hN_40_3 : ¬ R.f Q40 c3 := tr_elim_i R T94 hM_82_3 (hN_216_3 R)
        have hN_19_3 : ¬ R.f Q19 c3 := tr_elim_i R T97 hM_82_3 (hN_181_3 R)
        have hM_19_0 : R.f Q19 c0 := step_single0 R vQ19 (by decide) (by decide) hN_19_1 hN_19_2 hN_19_3
        have hM_38_2 : R.f Q38 c2 := step_single2 R vQ38 (by decide) (by decide) hN_38_0 hN_38_1 hN_38_3
        have hM_40_2 : R.f Q40 c2 := step_single2 R vQ40 (by decide) (by decide) hN_40_0 hN_40_1 hN_40_3
        have hN_72_2 : ¬ R.f Q72 c2 := tr_elim_j R T88 hM_38_2 (hN_201_2 R)
        have hN_48_0 : ¬ R.f Q48 c0 := tr_elim_j R T95 hM_19_0 (hN_117_0 R)
        have hM_48_3 : R.f Q48 c3 := step_single3 R vQ48 (by decide) (by decide) hN_48_0 hN_48_1 hN_48_2
        have hM_95_3 : R.f Q95 c3 := tr_m R T35 (hM_7_3 R) hM_48_3
        have hN_95_0 : ¬ R.f Q95 c0 := tr_nk_i R T35 (hM_7_3 R) hM_48_3 (hN_7_0 R)
        have hN_95_1 : ¬ R.f Q95 c1 := tr_nk_i R T35 (hM_7_3 R) hM_48_3 (hN_7_1 R)
        have hN_95_2 : ¬ R.f Q95 c2 := tr_nk_i R T35 (hM_7_3 R) hM_48_3 (hN_7_2 R)
        have hN_13_1 : ¬ R.f Q13 c1 := tr_elim_i R T36 hM_30_1 hN_95_1
        have hN_37_3 : ¬ R.f Q37 c3 := tr_elim_i R T44 hM_48_3 (hN_141_3 R)
        have hN_33_3 : ¬ R.f Q33 c3 := tr_elim_i R T78 hM_48_3 (hN_139_3 R)
        have hM_13_0 : R.f Q13 c0 := step_single0 R vQ13 (by decide) (by decide) hN_13_1 hN_13_2 hN_13_3
        have hM_33_1 : R.f Q33 c1 := step_single1 R vQ33 (by decide) (by decide) hN_33_0 hN_33_2 hN_33_3
        have hN_61_1 : ¬ R.f Q61 c1 := tr_elim_j R T33 hM_33_1 (hN_169_1 R)
        have hN_61_0 : ¬ R.f Q61 c0 := tr_elim_j R T54 hM_13_0 (hN_115_0 R)
        have hN_37_1 : ¬ R.f Q37 c1 := tr_elim_j R T57 hM_33_1 hN_102_1
        have hM_37_2 : R.f Q37 c2 := step_single2 R vQ37 (by decide) (by decide) hN_37_0 hN_37_1 hN_37_3
        exact step_contra_empty R vQ61 (by decide) (by decide) hN_61_0 hN_61_1 hN_61_2 hN_61_3
      ·
        have hM_30_3 : R.f Q30 c3 := step_single3 R vQ30 (by decide) (by decide) hN_30_0 hN_30_1 hN_30_2
        have hN_85_3 : ¬ R.f Q85 c3 := tr_elim_j R T52 hM_30_3 (hN_217_3 R)
        have hN_87_3 : ¬ R.f Q87 c3 := tr_elim_j R T91 hM_30_3 (hN_218_3 R)
        have hM_87_1 : R.f Q87 c1 := step_single1 R vQ87 (by decide) (by decide) hN_87_0 hN_87_2 hN_87_3
        have hN_16_1 : ¬ R.f Q16 c1 := tr_elim_i R T23 hM_87_1 (hN_170_1 R)
        have hN_17_1 : ¬ R.f Q17 c1 := tr_elim_i R T39 hM_87_1 (hN_174_1 R)
        have hM_100_1 : R.f Q100 c1 := tr_m R T71 (hM_3_1 R) hM_87_1
        have hN_100_0 : ¬ R.f Q100 c0 := tr_nk_i R T71 (hM_3_1 R) hM_87_1 (hN_3_0 R)
        have hN_100_2 : ¬ R.f Q100 c2 := tr_nk_i R T71 (hM_3_1 R) hM_87_1 (hN_3_2 R)
        have hN_100_3 : ¬ R.f Q100 c3 := tr_nk_i R T71 (hM_3_1 R) hM_87_1 (hN_3_3 R)
        have hM_16_0 : R.f Q16 c0 := step_single0 R vQ16 (by decide) (by decide) hN_16_1 hN_16_2 hN_16_3
        have hN_70_0 : ¬ R.f Q70 c0 := tr_elim_j R T64 hM_16_0 (hN_159_0 R)
        rcases Classical.em (R.f Q33 c1) with hM_33_1 | hN_33_1
        ·
          have hN_61_1 : ¬ R.f Q61 c1 := tr_elim_j R T33 hM_33_1 (hN_169_1 R)
          have hN_70_1 : ¬ R.f Q70 c1 := tr_elim_j R T59 hM_33_1 (hN_191_1 R)
          have hM_70_3 : R.f Q70 c3 := step_single3 R vQ70 (by decide) (by decide) hN_70_0 hN_70_1 hN_70_2
          have hN_19_3 : ¬ R.f Q19 c3 := tr_elim_i R T29 hM_70_3 (hN_176_3 R)
          have hN_14_3 : ¬ R.f Q14 c3 := tr_elim_i R T31 hM_70_3 (hN_148_3 R)
          have hN_23_3 : ¬ R.f Q23 c3 := tr_elim_i R T79 hM_70_3 (hN_182_3 R)
          have hN_35_3 : ¬ R.f Q35 c3 := tr_elim_i R T93 hM_70_3 (hN_192_3 R)
          have hM_14_0 : R.f Q14 c0 := step_single0 R vQ14 (by decide) (by decide) hN_14_1 hN_14_2 hN_14_3
          have hM_19_0 : R.f Q19 c0 := step_single0 R vQ19 (by decide) (by decide) hN_19_1 hN_19_2 hN_19_3
          have hM_23_0 : R.f Q23 c0 := step_single0 R vQ23 (by decide) (by decide) hN_23_1 hN_23_2 hN_23_3
          have hN_47_0 : ¬ R.f Q47 c0 := tr_elim_j R T26 hM_23_0 (hN_122_0 R)
          have hN_50_0 : ¬ R.f Q50 c0 := tr_elim_j R T81 hM_14_0 (hN_111_0 R)
          have hN_48_0 : ¬ R.f Q48 c0 := tr_elim_j R T95 hM_19_0 (hN_117_0 R)
          have hM_47_1 : R.f Q47 c1 := step_single1 R vQ47 (by decide) (by decide) hN_47_0 hN_47_2 hN_47_3
          have hM_50_3 : R.f Q50 c3 := step_single3 R vQ50 (by decide) (by decide) hN_50_0 hN_50_1 hN_50_2
          have hN_38_3 : ¬ R.f Q38 c3 := tr_elim_i R T15 hM_50_3 (hN_145_3 R)
          have hN_28_3 : ¬ R.f Q28 c3 := tr_elim_i R T17 hM_50_3 (hN_138_3 R)
          have hN_10_1 : ¬ R.f Q10 c1 := tr_elim_i R T80 hM_47_1 (hN_103_1 R)
          have hM_10_0 : R.f Q10 c0 := step_single0 R vQ10 (by decide) (by decide) hN_10_1 hN_10_2 hN_10_3
          have hM_38_2 : R.f Q38 c2 := step_single2 R vQ38 (by decide) (by decide) hN_38_0 hN_38_1 hN_38_3
          have hN_61_0 : ¬ R.f Q61 c0 := tr_elim_j R T27 hM_10_0 (hN_112_0 R)
          have hN_72_2 : ¬ R.f Q72 c2 := tr_elim_j R T88 hM_38_2 (hN_201_2 R)
          have hM_61_2 : R.f Q61 c2 := step_single2 R vQ61 (by decide) (by decide) hN_61_0 hN_61_1 hN_61_3
          have hN_21_2 : ¬ R.f Q21 c2 := tr_elim_i R T12 hM_61_2 (hN_160_2 R)
          have hN_11_2 : ¬ R.f Q11 c2 := tr_elim_i R T18 hM_61_2 (hN_113_2 R)
          have hN_40_2 : ¬ R.f Q40 c2 := tr_elim_i R T20 hM_61_2 (hN_171_2 R)
          have hM_11_0 : R.f Q11 c0 := step_single0 R vQ11 (by decide) (by decide) hN_11_1 hN_11_2 hN_11_3
          have hM_21_0 : R.f Q21 c0 := step_single0 R vQ21 (by decide) (by decide) hN_21_1 hN_21_2 hN_21_3
          have hM_40_3 : R.f Q40 c3 := step_single3 R vQ40 (by decide) (by decide) hN_40_0 hN_40_1 hN_40_2
          have hN_72_0 : ¬ R.f Q72 c0 := tr_elim_j R T86 hM_11_0 (hN_125_0 R)
          have hN_82_3 : ¬ R.f Q82 c3 := tr_elim_j R T94 hM_40_3 (hN_216_3 R)
          have hM_72_3 : R.f Q72 c3 := step_single3 R vQ72 (by decide) (by decide) hN_72_0 hN_72_1 hN_72_2
          have hM_82_1 : R.f Q82 c1 := step_single1 R vQ82 (by decide) (by decide) hN_82_0 hN_82_2 hN_82_3
          have hN_26_1 : ¬ R.f Q26 c1 := tr_elim_i R T13 hM_82_1 (hN_207_1 R)
          have hN_26_3 : ¬ R.f Q26 c3 := tr_elim_i R T45 hM_72_3 (hN_192_3 R)
          have hN_20_1 : ¬ R.f Q20 c1 := tr_elim_i R T46 hM_82_1 (hN_194_1 R)
          exact step_contra_empty R vQ26 (by decide) (by decide) hN_26_0 hN_26_1 hN_26_2 hN_26_3
        ·
          have hM_33_3 : R.f Q33 c3 := step_single3 R vQ33 (by decide) (by decide) hN_33_0 hN_33_1 hN_33_2
          have hN_48_3 : ¬ R.f Q48 c3 := tr_elim_j R T78 hM_33_3 (hN_139_3 R)
          rcases Classical.em (R.f Q48 c0) with hM_48_0 | hN_48_0
          ·
            have hN_22_0 : ¬ R.f Q22 c0 := tr_elim_i R T43 hM_48_0 (hN_123_0 R)
            have hN_19_0 : ¬ R.f Q19 c0 := tr_elim_i R T95 hM_48_0 (hN_117_0 R)
            have hM_19_3 : R.f Q19 c3 := step_single3 R vQ19 (by decide) (by decide) hN_19_0 hN_19_1 hN_19_2
            have hN_70_3 : ¬ R.f Q70 c3 := tr_elim_j R T29 hM_19_3 (hN_176_3 R)
            have hN_72_3 : ¬ R.f Q72 c3 := tr_elim_j R T56 hM_19_3 (hN_179_3 R)
            have hN_82_3 : ¬ R.f Q82 c3 := tr_elim_j R T97 hM_19_3 (hN_181_3 R)
            have hM_70_1 : R.f Q70 c1 := step_single1 R vQ70 (by decide) (by decide) hN_70_0 hN_70_2 hN_70_3
            have hM_82_1 : R.f Q82 c1 := step_single1 R vQ82 (by decide) (by decide) hN_82_0 hN_82_2 hN_82_3
            have hN_26_1 : ¬ R.f Q26 c1 := tr_elim_i R T13 hM_82_1 (hN_207_1 R)
            have hN_29_1 : ¬ R.f Q29 c1 := tr_elim_i R T16 hM_70_1 (hN_188_1 R)
            have hN_20_1 : ¬ R.f Q20 c1 := tr_elim_i R T46 hM_82_1 (hN_194_1 R)
            have hM_98_1 : R.f Q98 c1 := tr_m R T49 (hM_4_1 R) hM_70_1
            have hN_98_0 : ¬ R.f Q98 c0 := tr_nk_i R T49 (hM_4_1 R) hM_70_1 (hN_4_0 R)
            have hN_98_2 : ¬ R.f Q98 c2 := tr_nk_i R T49 (hM_4_1 R) hM_70_1 (hN_4_2 R)
            have hN_98_3 : ¬ R.f Q98 c3 := tr_nk_i R T49 (hM_4_1 R) hM_70_1 (hN_4_3 R)
            have hM_26_3 : R.f Q26 c3 := step_single3 R vQ26 (by decide) (by decide) hN_26_0 hN_26_1 hN_26_2
            have hN_54_3 : ¬ R.f Q54 c3 := tr_elim_j R T83 hM_26_3 (hN_152_3 R)
            have hN_20_3 : ¬ R.f Q20 c3 := tr_elim_i R T111 hM_26_3 hN_98_3
            have hM_20_0 : R.f Q20 c0 := step_single0 R vQ20 (by decide) (by decide) hN_20_1 hN_20_2 hN_20_3
            have hN_50_0 : ¬ R.f Q50 c0 := tr_elim_j R T40 hM_20_0 (hN_124_0 R)
            have hM_50_3 : R.f Q50 c3 := step_single3 R vQ50 (by decide) (by decide) hN_50_0 hN_50_1 hN_50_2
            have hN_38_3 : ¬ R.f Q38 c3 := tr_elim_i R T15 hM_50_3 (hN_145_3 R)
            have hN_28_3 : ¬ R.f Q28 c3 := tr_elim_i R T17 hM_50_3 (hN_138_3 R)
            have hN_35_3 : ¬ R.f Q35 c3 := tr_elim_i R T58 hM_50_3 (hN_144_3 R)
            have hM_38_2 : R.f Q38 c2 := step_single2 R vQ38 (by decide) (by decide) hN_38_0 hN_38_1 hN_38_3
            have hN_72_2 : ¬ R.f Q72 c2 := tr_elim_j R T88 hM_38_2 (hN_201_2 R)
            have hM_72_0 : R.f Q72 c0 := step_single0 R vQ72 (by decide) (by decide) hN_72_1 hN_72_2 hN_72_3
            have hN_12_0 : ¬ R.f Q12 c0 := tr_elim_i R T6 hM_72_0 (hN_126_0 R)
            have hN_17_0 : ¬ R.f Q17 c0 := tr_elim_i R T50 hM_72_0 (hN_161_0 R)
            have hN_11_0 : ¬ R.f Q11 c0 := tr_elim_i R T86 hM_72_0 (hN_125_0 R)
            have hM_11_2 : R.f Q11 c2 := step_single2 R vQ11 (by decide) (by decide) hN_11_0 hN_11_1 hN_11_3
            have hM_17_2 : R.f Q17 c2 := step_single2 R vQ17 (by decide) (by decide) hN_17_0 hN_17_1 hN_17_3
            have hN_61_2 : ¬ R.f Q61 c2 := tr_elim_j R T18 hM_11_2 (hN_113_2 R)
            have hM_97_2 : R.f Q97 c2 := tr_m R T24 hM_17_2 hM_25_2
            have hN_97_0 : ¬ R.f Q97 c0 := tr_nk_i R T24 hM_17_2 hM_25_2 hN_17_0
            have hN_97_1 : ¬ R.f Q97 c1 := tr_nk_i R T24 hM_17_2 hM_25_2 hN_17_1
            have hN_97_3 : ¬ R.f Q97 c3 := tr_nk_i R T24 hM_17_2 hM_25_2 hN_17_3
            have hM_93_2 : R.f Q93 c2 := tr_m R T70 hM_11_2 hM_17_2
            have hN_93_0 : ¬ R.f Q93 c0 := tr_nk_i R T70 hM_11_2 hM_17_2 hN_11_0
            have hN_93_1 : ¬ R.f Q93 c1 := tr_nk_i R T70 hM_11_2 hM_17_2 hN_11_1
            have hN_93_3 : ¬ R.f Q93 c3 := tr_nk_i R T70 hM_11_2 hM_17_2 hN_11_3
            have hN_47_0 : ¬ R.f Q47 c0 := tr_elim_j R T9 (hM_1_0 R) hN_93_0
            have hN_61_1 : ¬ R.f Q61 c1 := tr_elim_j R T19 (hM_3_1 R) hN_97_1
            have hM_47_1 : R.f Q47 c1 := step_single1 R vQ47 (by decide) (by decide) hN_47_0 hN_47_2 hN_47_3
            have hM_61_0 : R.f Q61 c0 := step_single0 R vQ61 (by decide) (by decide) hN_61_1 hN_61_2 hN_61_3
            have hM_92_0 : R.f Q92 c0 := tr_m R T22 (hM_0_0 R) hM_61_0
            have hN_92_1 : ¬ R.f Q92 c1 := tr_nk_i R T22 (hM_0_0 R) hM_61_0 (hN_0_1 R)
            have hN_92_2 : ¬ R.f Q92 c2 := tr_nk_i R T22 (hM_0_0 R) hM_61_0 (hN_0_2 R)
            have hN_92_3 : ¬ R.f Q92 c3 := tr_nk_i R T22 (hM_0_0 R) hM_61_0 (hN_0_3 R)
            have hN_10_0 : ¬ R.f Q10 c0 := tr_elim_i R T27 hM_61_0 (hN_112_0 R)
            have hN_13_0 : ¬ R.f Q13 c0 := tr_elim_i R T54 hM_61_0 (hN_115_0 R)
            have hN_10_1 : ¬ R.f Q10 c1 := tr_elim_i R T80 hM_47_1 (hN_103_1 R)
            exact step_contra_empty R vQ10 (by decide) (by decide) hN_10_0 hN_10_1 hN_10_2 hN_10_3
          ·
            have hM_48_1 : R.f Q48 c1 := step_single1 R vQ48 (by decide) (by decide) hN_48_0 hN_48_2 hN_48_3
            have hN_27_1 : ¬ R.f Q27 c1 := tr_elim_i R T32 hM_48_1 (hN_132_1 R)
            have hN_10_1 : ¬ R.f Q10 c1 := tr_elim_i R T87 hM_48_1 (hN_104_1 R)
            have hM_10_0 : R.f Q10 c0 := step_single0 R vQ10 (by decide) (by decide) hN_10_1 hN_10_2 hN_10_3
            have hM_27_2 : R.f Q27 c2 := step_single2 R vQ27 (by decide) (by decide) hN_27_0 hN_27_1 hN_27_3
            have hN_61_0 : ¬ R.f Q61 c0 := tr_elim_j R T27 hM_10_0 (hN_112_0 R)
            rcases Classical.em (R.f Q61 c1) with hM_61_1 | hN_61_1
            ·
              have hN_32_1 : ¬ R.f Q32 c1 := tr_elim_i R T10 hM_61_1 (hN_168_1 R)
              have hM_97_1 : R.f Q97 c1 := tr_m R T19 (hM_3_1 R) hM_61_1
              have hN_97_0 : ¬ R.f Q97 c0 := tr_nk_i R T19 (hM_3_1 R) hM_61_1 (hN_3_0 R)
              have hN_97_2 : ¬ R.f Q97 c2 := tr_nk_i R T19 (hM_3_1 R) hM_61_1 (hN_3_2 R)
              have hN_97_3 : ¬ R.f Q97 c3 := tr_nk_i R T19 (hM_3_1 R) hM_61_1 (hN_3_3 R)
              have hN_17_2 : ¬ R.f Q17 c2 := tr_elim_i R T24 hM_25_2 hN_97_2
              have hN_28_1 : ¬ R.f Q28 c1 := tr_elim_i R T63 hM_61_1 (hN_165_1 R)
              have hM_17_0 : R.f Q17 c0 := step_single0 R vQ17 (by decide) (by decide) hN_17_1 hN_17_2 hN_17_3
              have hM_32_2 : R.f Q32 c2 := step_single2 R vQ32 (by decide) (by decide) hN_32_0 hN_32_1 hN_32_3
              have hN_72_0 : ¬ R.f Q72 c0 := tr_elim_j R T50 hM_17_0 (hN_161_0 R)
              have hN_28_2 : ¬ R.f Q28 c2 := tr_elim_i R T103 hM_32_2 hN_100_2
              have hM_28_3 : R.f Q28 c3 := step_single3 R vQ28 (by decide) (by decide) hN_28_0 hN_28_1 hN_28_2
              have hN_50_3 : ¬ R.f Q50 c3 := tr_elim_j R T17 hM_28_3 (hN_138_3 R)
              have hM_50_0 : R.f Q50 c0 := step_single0 R vQ50 (by decide) (by decide) hN_50_1 hN_50_2 hN_50_3
              have hN_20_0 : ¬ R.f Q20 c0 := tr_elim_i R T40 hM_50_0 (hN_124_0 R)
              have hN_14_0 : ¬ R.f Q14 c0 := tr_elim_i R T81 hM_50_0 (hN_111_0 R)
              have hM_14_3 : R.f Q14 c3 := step_single3 R vQ14 (by decide) (by decide) hN_14_0 hN_14_1 hN_14_2
              have hN_70_3 : ¬ R.f Q70 c3 := tr_elim_j R T31 hM_14_3 (hN_148_3 R)
              have hN_72_3 : ¬ R.f Q72 c3 := tr_elim_j R T76 hM_14_3 (hN_150_3 R)
              have hM_70_1 : R.f Q70 c1 := step_single1 R vQ70 (by decide) (by decide) hN_70_0 hN_70_2 hN_70_3
              have hM_72_2 : R.f Q72 c2 := step_single2 R vQ72 (by decide) (by decide) hN_72_0 hN_72_1 hN_72_3
              have hM_99_2 : R.f Q99 c2 := tr_m R T0 (hM_6_2 R) hM_72_2
              have hN_99_0 : ¬ R.f Q99 c0 := tr_nk_i R T0 (hM_6_2 R) hM_72_2 (hN_6_0 R)
              have hN_99_1 : ¬ R.f Q99 c1 := tr_nk_i R T0 (hM_6_2 R) hM_72_2 (hN_6_1 R)
              have hN_99_3 : ¬ R.f Q99 c3 := tr_nk_i R T0 (hM_6_2 R) hM_72_2 (hN_6_3 R)
              have hN_29_1 : ¬ R.f Q29 c1 := tr_elim_i R T16 hM_70_1 (hN_188_1 R)
              have hN_29_2 : ¬ R.f Q29 c2 := tr_elim_i R T41 hM_72_2 (hN_197_2 R)
              have hM_98_1 : R.f Q98 c1 := tr_m R T49 (hM_4_1 R) hM_70_1
              have hN_98_0 : ¬ R.f Q98 c0 := tr_nk_i R T49 (hM_4_1 R) hM_70_1 (hN_4_0 R)
              have hN_98_2 : ¬ R.f Q98 c2 := tr_nk_i R T49 (hM_4_1 R) hM_70_1 (hN_4_2 R)
              have hN_98_3 : ¬ R.f Q98 c3 := tr_nk_i R T49 (hM_4_1 R) hM_70_1 (hN_4_3 R)
              have hN_38_2 : ¬ R.f Q38 c2 := tr_elim_i R T88 hM_72_2 (hN_201_2 R)
              have hM_29_3 : R.f Q29 c3 := step_single3 R vQ29 (by decide) (by decide) hN_29_0 hN_29_1 hN_29_2
              have hM_38_3 : R.f Q38 c3 := step_single3 R vQ38 (by decide) (by decide) hN_38_0 hN_38_1 hN_38_2
              have hN_82_3 : ¬ R.f Q82 c3 := tr_elim_j R T1 hM_38_3 (hN_215_3 R)
              have hM_101_3 : R.f Q101 c3 := tr_m R T47 hM_29_3 hM_38_3
              have hN_101_0 : ¬ R.f Q101 c0 := tr_nk_i R T47 hM_29_3 hM_38_3 hN_29_0
              have hN_101_1 : ¬ R.f Q101 c1 := tr_nk_i R T47 hM_29_3 hM_38_3 hN_29_1
              have hN_101_2 : ¬ R.f Q101 c2 := tr_nk_i R T47 hM_29_3 hM_38_3 hN_29_2
              have hN_85_2 : ¬ R.f Q85 c2 := tr_elim_j R T66 (hM_6_2 R) hN_101_2
              have hM_82_1 : R.f Q82 c1 := step_single1 R vQ82 (by decide) (by decide) hN_82_0 hN_82_2 hN_82_3
              have hM_85_1 : R.f Q85 c1 := step_single1 R vQ85 (by decide) (by decide) hN_85_0 hN_85_2 hN_85_3
              have hN_26_1 : ¬ R.f Q26 c1 := tr_elim_i R T13 hM_82_1 (hN_207_1 R)
              have hN_20_1 : ¬ R.f Q20 c1 := tr_elim_i R T46 hM_82_1 (hN_194_1 R)
              have hM_20_3 : R.f Q20 c3 := step_single3 R vQ20 (by decide) (by decide) hN_20_0 hN_20_1 hN_20_2
              have hM_26_3 : R.f Q26 c3 := step_single3 R vQ26 (by decide) (by decide) hN_26_0 hN_26_1 hN_26_2
              have hM_96_3 : R.f Q96 c3 := tr_m R T2 hM_14_3 hM_20_3
              have hN_96_0 : ¬ R.f Q96 c0 := tr_nk_i R T2 hM_14_3 hM_20_3 hN_14_0
              have hN_96_1 : ¬ R.f Q96 c1 := tr_nk_i R T2 hM_14_3 hM_20_3 hN_14_1
              have hN_96_2 : ¬ R.f Q96 c2 := tr_nk_i R T2 hM_14_3 hM_20_3 hN_14_2
              have hN_54_0 : ¬ R.f Q54 c0 := tr_elim_j R T65 (hM_2_0 R) hN_96_0
              have hN_54_3 : ¬ R.f Q54 c3 := tr_elim_j R T83 hM_26_3 (hN_152_3 R)
              have hM_98_3 : R.f Q98 c3 := tr_m R T111 hM_20_3 hM_26_3
              have hN_98_1 : ¬ R.f Q98 c1 := tr_nk_i R T111 hM_20_3 hM_26_3 hN_20_1
              have hM_20_1 : R.f Q20 c1 := tr_back_i R T111 hM_20_3 hM_26_3 hM_98_1
              have hM_26_1 : R.f Q26 c1 := tr_back_j R T111 hM_20_3 hM_26_3 hM_98_1
              have hN_26_3 : ¬ R.f Q26 c3 := tr_elim_j R T111 hM_20_3 hN_98_3
              have hN_20_3 : ¬ R.f Q20 c3 := tr_elim_i R T111 hM_26_3 hN_98_3
              exact hN_20_1 hM_20_1
            ·
              have hM_61_2 : R.f Q61 c2 := step_single2 R vQ61 (by decide) (by decide) hN_61_0 hN_61_1 hN_61_3
              have hN_21_2 : ¬ R.f Q21 c2 := tr_elim_i R T12 hM_61_2 (hN_160_2 R)
              have hN_11_2 : ¬ R.f Q11 c2 := tr_elim_i R T18 hM_61_2 (hN_113_2 R)
              have hN_40_2 : ¬ R.f Q40 c2 := tr_elim_i R T20 hM_61_2 (hN_171_2 R)
              have hM_11_0 : R.f Q11 c0 := step_single0 R vQ11 (by decide) (by decide) hN_11_1 hN_11_2 hN_11_3
              have hM_21_0 : R.f Q21 c0 := step_single0 R vQ21 (by decide) (by decide) hN_21_1 hN_21_2 hN_21_3
              have hM_40_3 : R.f Q40 c3 := step_single3 R vQ40 (by decide) (by decide) hN_40_0 hN_40_1 hN_40_2
              have hN_47_0 : ¬ R.f Q47 c0 := tr_elim_j R T62 hM_21_0 (hN_121_0 R)
              have hN_72_0 : ¬ R.f Q72 c0 := tr_elim_j R T86 hM_11_0 (hN_125_0 R)
              have hN_82_3 : ¬ R.f Q82 c3 := tr_elim_j R T94 hM_40_3 (hN_216_3 R)
              have hM_47_1 : R.f Q47 c1 := step_single1 R vQ47 (by decide) (by decide) hN_47_0 hN_47_2 hN_47_3
              have hM_82_1 : R.f Q82 c1 := step_single1 R vQ82 (by decide) (by decide) hN_82_0 hN_82_2 hN_82_3
              have hN_26_1 : ¬ R.f Q26 c1 := tr_elim_i R T13 hM_82_1 (hN_207_1 R)
              have hN_20_1 : ¬ R.f Q20 c1 := tr_elim_i R T46 hM_82_1 (hN_194_1 R)
              have hM_26_3 : R.f Q26 c3 := step_single3 R vQ26 (by decide) (by decide) hN_26_0 hN_26_1 hN_26_2
              have hN_72_3 : ¬ R.f Q72 c3 := tr_elim_j R T45 hM_26_3 (hN_192_3 R)
              have hN_54_3 : ¬ R.f Q54 c3 := tr_elim_j R T83 hM_26_3 (hN_152_3 R)
              have hM_72_2 : R.f Q72 c2 := step_single2 R vQ72 (by decide) (by decide) hN_72_0 hN_72_1 hN_72_3
              have hM_99_2 : R.f Q99 c2 := tr_m R T0 (hM_6_2 R) hM_72_2
              have hN_99_0 : ¬ R.f Q99 c0 := tr_nk_i R T0 (hM_6_2 R) hM_72_2 (hN_6_0 R)
              have hN_99_1 : ¬ R.f Q99 c1 := tr_nk_i R T0 (hM_6_2 R) hM_72_2 (hN_6_1 R)
              have hN_99_3 : ¬ R.f Q99 c3 := tr_nk_i R T0 (hM_6_2 R) hM_72_2 (hN_6_3 R)
              have hN_29_2 : ¬ R.f Q29 c2 := tr_elim_i R T41 hM_72_2 (hN_197_2 R)
              have hN_38_2 : ¬ R.f Q38 c2 := tr_elim_i R T88 hM_72_2 (hN_201_2 R)
              have hM_38_3 : R.f Q38 c3 := step_single3 R vQ38 (by decide) (by decide) hN_38_0 hN_38_1 hN_38_2
              have hN_50_3 : ¬ R.f Q50 c3 := tr_elim_j R T15 hM_38_3 (hN_145_3 R)
              have hM_50_0 : R.f Q50 c0 := step_single0 R vQ50 (by decide) (by decide) hN_50_1 hN_50_2 hN_50_3
              have hN_20_0 : ¬ R.f Q20 c0 := tr_elim_i R T40 hM_50_0 (hN_124_0 R)
              have hN_14_0 : ¬ R.f Q14 c0 := tr_elim_i R T81 hM_50_0 (hN_111_0 R)
              have hM_14_3 : R.f Q14 c3 := step_single3 R vQ14 (by decide) (by decide) hN_14_0 hN_14_1 hN_14_2
              have hM_20_3 : R.f Q20 c3 := step_single3 R vQ20 (by decide) (by decide) hN_20_0 hN_20_1 hN_20_2
              have hM_96_3 : R.f Q96 c3 := tr_m R T2 hM_14_3 hM_20_3
              have hN_96_0 : ¬ R.f Q96 c0 := tr_nk_i R T2 hM_14_3 hM_20_3 hN_14_0
              have hN_96_1 : ¬ R.f Q96 c1 := tr_nk_i R T2 hM_14_3 hM_20_3 hN_14_1
              have hN_96_2 : ¬ R.f Q96 c2 := tr_nk_i R T2 hM_14_3 hM_20_3 hN_14_2
              have hN_70_3 : ¬ R.f Q70 c3 := tr_elim_j R T31 hM_14_3 (hN_148_3 R)
              have hN_54_0 : ¬ R.f Q54 c0 := tr_elim_j R T65 (hM_2_0 R) hN_96_0
              have hM_98_3 : R.f Q98 c3 := tr_m R T111 hM_20_3 hM_26_3
              have hN_98_0 : ¬ R.f Q98 c0 := tr_nk_i R T111 hM_20_3 hM_26_3 hN_20_0
              have hN_98_1 : ¬ R.f Q98 c1 := tr_nk_i R T111 hM_20_3 hM_26_3 hN_20_1
              have hN_98_2 : ¬ R.f Q98 c2 := tr_nk_i R T111 hM_20_3 hM_26_3 hN_20_2
              have hM_54_1 : R.f Q54 c1 := step_single1 R vQ54 (by decide) (by decide) hN_54_0 hN_54_2 hN_54_3
              have hM_70_1 : R.f Q70 c1 := step_single1 R vQ70 (by decide) (by decide) hN_70_0 hN_70_2 hN_70_3
              have hN_29_1 : ¬ R.f Q29 c1 := tr_elim_i R T16 hM_70_1 (hN_188_1 R)
              have hM_98_1 : R.f Q98 c1 := tr_m R T49 (hM_4_1 R) hM_70_1
              have hN_98_3 : ¬ R.f Q98 c3 := tr_nk_i R T49 (hM_4_1 R) hM_70_1 (hN_4_3 R)
              have hM_4_3 : R.f Q4 c3 := tr_back_i R T49 (hM_4_1 R) hM_70_1 hM_98_3
              have hM_70_3 : R.f Q70 c3 := tr_back_j R T49 (hM_4_1 R) hM_70_1 hM_98_3
              have hN_70_1 : ¬ R.f Q70 c1 := tr_elim_j R T49 (hM_4_1 R) hN_98_1
              have hN_4_1 : ¬ R.f Q4 c1 := tr_elim_i R T49 hM_70_1 hN_98_1
              have hN_191_3 : ¬ R.f Q191 c3 := tr_nk_j R T59 hM_33_3 hM_70_3 hN_70_3
              have hN_33_3 : ¬ R.f Q33 c3 := tr_elim_i R T59 hM_70_3 hN_191_3
              have hN_23_3 : ¬ R.f Q23 c3 := tr_elim_i R T79 hM_70_3 (hN_182_3 R)
              have hN_35_3 : ¬ R.f Q35 c3 := tr_elim_i R T93 hM_70_3 (hN_192_3 R)
              have hM_20_1 : R.f Q20 c1 := tr_back_i R T111 hM_20_3 hM_26_3 hM_98_1
              have hM_26_1 : R.f Q26 c1 := tr_back_j R T111 hM_20_3 hM_26_3 hM_98_1
              have hN_26_3 : ¬ R.f Q26 c3 := tr_elim_j R T111 hM_20_3 hN_98_3
              have hN_20_3 : ¬ R.f Q20 c3 := tr_elim_i R T111 hM_26_3 hN_98_3
              exact hN_4_1 (hM_4_1 R)
    ·
      have hM_35_3 : R.f Q35 c3 := step_single3 R vQ35 (by decide) (by decide) hN_35_0 hN_35_1 hN_35_2
      have hN_50_3 : ¬ R.f Q50 c3 := tr_elim_j R T58 hM_35_3 (hN_144_3 R)
      have hN_82_3 : ¬ R.f Q82 c3 := tr_elim_j R T72 hM_35_3 (hN_214_3 R)
      have hN_70_3 : ¬ R.f Q70 c3 := tr_elim_j R T93 hM_35_3 (hN_192_3 R)
      have hM_50_0 : R.f Q50 c0 := step_single0 R vQ50 (by decide) (by decide) hN_50_1 hN_50_2 hN_50_3
      have hM_82_1 : R.f Q82 c1 := step_single1 R vQ82 (by decide) (by decide) hN_82_0 hN_82_2 hN_82_3
      have hN_26_1 : ¬ R.f Q26 c1 := tr_elim_i R T13 hM_82_1 (hN_207_1 R)
      have hN_20_0 : ¬ R.f Q20 c0 := tr_elim_i R T40 hM_50_0 (hN_124_0 R)
      have hN_20_1 : ¬ R.f Q20 c1 := tr_elim_i R T46 hM_82_1 (hN_194_1 R)
      have hN_14_0 : ¬ R.f Q14 c0 := tr_elim_i R T81 hM_50_0 (hN_111_0 R)
      have hM_14_3 : R.f Q14 c3 := step_single3 R vQ14 (by decide) (by decide) hN_14_0 hN_14_1 hN_14_2
      have hM_20_3 : R.f Q20 c3 := step_single3 R vQ20 (by decide) (by decide) hN_20_0 hN_20_1 hN_20_2
      have hM_26_3 : R.f Q26 c3 := step_single3 R vQ26 (by decide) (by decide) hN_26_0 hN_26_1 hN_26_2
      have hM_96_3 : R.f Q96 c3 := tr_m R T2 hM_14_3 hM_20_3
      have hN_96_0 : ¬ R.f Q96 c0 := tr_nk_i R T2 hM_14_3 hM_20_3 hN_14_0
      have hN_96_1 : ¬ R.f Q96 c1 := tr_nk_i R T2 hM_14_3 hM_20_3 hN_14_1
      have hN_96_2 : ¬ R.f Q96 c2 := tr_nk_i R T2 hM_14_3 hM_20_3 hN_14_2
      have hN_72_3 : ¬ R.f Q72 c3 := tr_elim_j R T45 hM_26_3 (hN_192_3 R)
      have hN_48_3 : ¬ R.f Q48 c3 := tr_elim_j R T51 hM_26_3 (hN_131_3 R)
      have hN_54_0 : ¬ R.f Q54 c0 := tr_elim_j R T65 (hM_2_0 R) hN_96_0
      have hN_87_3 : ¬ R.f Q87 c3 := tr_elim_j R T75 hM_26_3 (hN_210_3 R)
      have hN_54_3 : ¬ R.f Q54 c3 := tr_elim_j R T83 hM_26_3 (hN_152_3 R)
      have hM_98_3 : R.f Q98 c3 := tr_m R T111 hM_20_3 hM_26_3
      have hN_98_0 : ¬ R.f Q98 c0 := tr_nk_i R T111 hM_20_3 hM_26_3 hN_20_0
      have hN_98_1 : ¬ R.f Q98 c1 := tr_nk_i R T111 hM_20_3 hM_26_3 hN_20_1
      have hN_98_2 : ¬ R.f Q98 c2 := tr_nk_i R T111 hM_20_3 hM_26_3 hN_20_2
      have hM_54_1 : R.f Q54 c1 := step_single1 R vQ54 (by decide) (by decide) hN_54_0 hN_54_2 hN_54_3
      have hN_70_1 : ¬ R.f Q70 c1 := tr_elim_j R T49 (hM_4_1 R) hN_98_1
      have hN_10_1 : ¬ R.f Q10 c1 := tr_elim_i R T77 hM_54_1 (hN_109_1 R)
      have hM_10_0 : R.f Q10 c0 := step_single0 R vQ10 (by decide) (by decide) hN_10_1 hN_10_2 hN_10_3
      have hM_70_0 : R.f Q70 c0 := step_single0 R vQ70 (by decide) (by decide) hN_70_1 hN_70_2 hN_70_3
      have hM_119_0 : R.f Q119 c0 := tr_m R T25 hM_10_0 hM_70_0
      have hN_119_1 : ¬ R.f Q119 c1 := tr_nk_i R T25 hM_10_0 hM_70_0 hN_10_1
      have hM_10_1 : R.f Q10 c1 := tr_back_i R T25 hM_10_0 hM_70_0 (hM_119_1 R)
      have hM_70_1 : R.f Q70 c1 := tr_back_j R T25 hM_10_0 hM_70_0 (hM_119_1 R)
      have hN_70_0 : ¬ R.f Q70 c0 := tr_elim_j R T25 hM_10_0 (hN_119_0 R)
      have hN_10_0 : ¬ R.f Q10 c0 := tr_elim_i R T25 hM_70_0 (hN_119_0 R)
      have hN_61_0 : ¬ R.f Q61 c0 := tr_elim_j R T27 hM_10_0 (hN_112_0 R)
      have hM_98_1 : R.f Q98 c1 := tr_m R T49 (hM_4_1 R) hM_70_1
      have hN_98_3 : ¬ R.f Q98 c3 := tr_nk_i R T49 (hM_4_1 R) hM_70_1 (hN_4_3 R)
      have hM_4_3 : R.f Q4 c3 := tr_back_i R T49 (hM_4_1 R) hM_70_1 hM_98_3
      have hM_70_3 : R.f Q70 c3 := tr_back_j R T49 (hM_4_1 R) hM_70_1 hM_98_3
      have hN_4_1 : ¬ R.f Q4 c1 := tr_elim_i R T49 hM_70_1 hN_98_1
      have hN_12_0 : ¬ R.f Q12 c0 := tr_elim_i R T53 hM_70_0 (hN_120_0 R)
      have hN_33_1 : ¬ R.f Q33 c1 := tr_elim_i R T59 hM_70_1 (hN_191_1 R)
      have hN_16_0 : ¬ R.f Q16 c0 := tr_elim_i R T64 hM_70_0 (hN_159_0 R)
      have hM_109_1 : R.f Q109 c1 := tr_m R T77 hM_10_1 hM_54_1
      have hN_109_0 : ¬ R.f Q109 c0 := tr_nk_i R T77 hM_10_1 hM_54_1 hN_10_0
      have hM_54_0 : R.f Q54 c0 := tr_back_j R T77 hM_10_1 hM_54_1 (hM_109_0 R)
      have hN_54_1 : ¬ R.f Q54 c1 := tr_elim_j R T77 hM_10_1 (hN_109_1 R)
      have hN_23_3 : ¬ R.f Q23 c3 := tr_elim_i R T79 hM_70_3 (hN_182_3 R)
      have hN_47_1 : ¬ R.f Q47 c1 := tr_elim_j R T80 hM_10_1 (hN_103_1 R)
      have hN_48_1 : ¬ R.f Q48 c1 := tr_elim_j R T87 hM_10_1 (hN_104_1 R)
      have hM_192_3 : R.f Q192 c3 := tr_m R T93 hM_35_3 hM_70_3
      have hN_192_0 : ¬ R.f Q192 c0 := tr_nk_i R T93 hM_35_3 hM_70_3 hN_35_0
      have hM_35_0 : R.f Q35 c0 := tr_back_i R T93 hM_35_3 hM_70_3 (hM_192_0 R)
      have hN_35_3 : ¬ R.f Q35 c3 := tr_elim_i R T93 hM_70_3 (hN_192_3 R)
      have hM_20_1 : R.f Q20 c1 := tr_back_i R T111 hM_20_3 hM_26_3 hM_98_1
      have hM_26_1 : R.f Q26 c1 := tr_back_j R T111 hM_20_3 hM_26_3 hM_98_1
      have hN_26_3 : ¬ R.f Q26 c3 := tr_elim_j R T111 hM_20_3 hN_98_3
      have hN_20_3 : ¬ R.f Q20 c3 := tr_elim_i R T111 hM_26_3 hN_98_3
      have hM_205_0 : R.f Q205 c0 := tr_m R T120 hM_35_0 (hM_73_0 R)
      have hN_205_2 : ¬ R.f Q205 c2 := tr_nk_i R T120 hM_35_0 (hM_73_0 R) hN_35_2
      have hM_35_2 : R.f Q35 c2 := tr_back_i R T120 hM_35_0 (hM_73_0 R) (hM_205_2 R)
      have hM_73_2 : R.f Q73 c2 := tr_back_j R T120 hM_35_0 (hM_73_0 R) (hM_205_2 R)
      have hN_73_0 : ¬ R.f Q73 c0 := tr_elim_j R T120 hM_35_0 (hN_205_0 R)
      have hN_37_2 : ¬ R.f Q37 c2 := tr_elim_i R T128 hM_73_2 (hN_206_2 R)
      exact hN_4_1 (hM_4_1 R)

end Reinforcement
