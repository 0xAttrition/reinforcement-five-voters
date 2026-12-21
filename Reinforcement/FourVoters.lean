module

public import Reinforcement.Defs

@[expose] public section

/-! Four voters: elect the Condorcet winner if there is one, otherwise the plurality winners. -/

namespace Reinforcement

def isTop {m : Nat} (b : Ballot m) (x : Fin m) : Bool :=
  match b with
  | h :: _ => h == x
  | [] => false

def pluralityScore {m : Nat} (P : Profile m) (x : Fin m) : Nat :=
  P.countP (fun b => isTop b x)

def IsPluralityWinner {m : Nat} (P : Profile m) (x : Fin m) : Prop :=
  ∀ y : Fin m, pluralityScore P y ≤ pluralityScore P x

def CondorcetPlurality (m : Nat) (P : Profile m) (x : Fin m) : Prop :=
  IsCondorcetWinner P x ∨ ((∀ z : Fin m, ¬ IsCondorcetWinner P z) ∧ IsPluralityWinner P x)


theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    have ha : a ∈ l₂ := hsub a (by simp)
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have ha_not_t : a ∉ t := (List.nodup_cons.mp hnd).1
    have hsub_t : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => ha_not_t (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
    have ih := nodup_length_le_of_subset t (l₂.erase a) hnd_t hsub_t
    have hlen_erase : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

theorem mem_of_validBallot {m : Nat} {b : Ballot m} (hb : ValidBallot m b) (x : Fin m) : x ∈ b := by
  apply Classical.byContradiction
  intro hnot
  have hsub : ∀ z ∈ b, z ∈ (List.finRange m).erase x := by
    intro z hz
    have hne : z ≠ x := fun heq => hnot (heq ▸ hz)
    exact (List.mem_erase_of_ne hne).mpr (List.mem_finRange z)
  have hle := nodup_length_le_of_subset b ((List.finRange m).erase x) hb.2 hsub
  have hmem_fr : x ∈ List.finRange m := List.mem_finRange x
  have hlen_er : ((List.finRange m).erase x).length = m - 1 := by
    rw [List.length_erase_of_mem hmem_fr, List.length_finRange]
  have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hblen : b.length = m := hb.1
  omega

theorem idxOf_ne_of_ne {m : Nat} {b : Ballot m} (hb : ValidBallot m b) {x y : Fin m} (hne : x ≠ y) :
    b.idxOf x ≠ b.idxOf y := by
  intro heq
  have hx := mem_of_validBallot hb x
  have hy := mem_of_validBallot hb y
  have h1 : b[b.idxOf x]'(List.idxOf_lt_length_of_mem hx) = x := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
  have h2 : b[b.idxOf y]'(List.idxOf_lt_length_of_mem hy) = y := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
  have h3 : b[b.idxOf x]'(List.idxOf_lt_length_of_mem hx) = b[b.idxOf y]'(List.idxOf_lt_length_of_mem hy) := by
    congr 1
  exact hne (h1.symm.trans (h3.trans h2))

theorem prefers_asymm {m : Nat} {b : Ballot m} (hb : ValidBallot m b) {x y : Fin m} (hne : x ≠ y) :
    prefers b x y = !prefers b y x := by
  simp only [prefers]
  have hne_idx := idxOf_ne_of_ne hb hne
  by_cases h : b.idxOf x < b.idxOf y
  · have h2 : ¬ (b.idxOf y < b.idxOf x) := by omega
    simp [h, h2]
  · have h2 : b.idxOf y < b.idxOf x := by omega
    simp [h, h2]

theorem prefers_of_isTop {m : Nat} {b : Ballot m} (hb : ValidBallot m b) {x y : Fin m}
    (htop : isTop b x = true) (hne : x ≠ y) : prefers b x y = true := by
  cases b with
  | nil => simp [isTop] at htop
  | cons h t =>
    simp only [isTop, beq_iff_eq] at htop
    subst htop
    simp only [prefers, decide_eq_true_eq]
    have hx0 : (h :: t).idxOf h = 0 := by simp [List.idxOf, List.findIdx, List.findIdx.go]
    have hne_idx := idxOf_ne_of_ne hb hne
    omega

theorem pairwiseCount_add_symm {m : Nat} {P : Profile m} (hV : ValidProfile m P)
    {x y : Fin m} (hne : x ≠ y) :
    pairwiseCount P x y + pairwiseCount P y x = P.length := by
  induction P with
  | nil => simp [pairwiseCount]
  | cons b t ih =>
    have hb : ValidBallot m b := hV b (by simp)
    have hVt : ValidProfile m t := fun b' hb' => hV b' (by simp [hb'])
    have iht := ih hVt
    simp only [pairwiseCount, List.countP_cons, List.length_cons] at iht ⊢
    rw [prefers_asymm hb hne]
    cases prefers b y x <;> simp <;> omega

theorem pairwiseCount_append {m : Nat} (P₁ P₂ : Profile m) (x y : Fin m) :
    pairwiseCount (P₁ ++ P₂) x y = pairwiseCount P₁ x y + pairwiseCount P₂ x y := by
  simp [pairwiseCount, List.countP_append]

theorem pluralityScore_append {m : Nat} (P₁ P₂ : Profile m) (x : Fin m) :
    pluralityScore (P₁ ++ P₂) x = pluralityScore P₁ x + pluralityScore P₂ x := by
  simp [pluralityScore, List.countP_append]

theorem pluralityScore_le_pairwiseCount {m : Nat} {P : Profile m} (hV : ValidProfile m P)
    {x y : Fin m} (hne : x ≠ y) :
    pluralityScore P x ≤ pairwiseCount P x y := by
  induction P with
  | nil => simp [pluralityScore, pairwiseCount]
  | cons b t ih =>
    have hb : ValidBallot m b := hV b (by simp)
    have hVt : ValidProfile m t := fun b' hb' => hV b' (by simp [hb'])
    have iht := ih hVt
    simp only [pluralityScore, pairwiseCount, List.countP_cons] at iht ⊢
    cases ht : isTop b x
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have hp := prefers_of_isTop hb ht hne
      simp only [hp, ↓reduceIte]; omega

theorem pluralityScore_sum_pair_le {m : Nat} {P : Profile m} {x y : Fin m} (hne : x ≠ y) :
    pluralityScore P x + pluralityScore P y ≤ P.length := by
  induction P with
  | nil => simp [pluralityScore]
  | cons b t ih =>
    simp only [pluralityScore, List.countP_cons, List.length_cons] at ih ⊢
    cases b with
    | nil =>
      have h1 : isTop ([] : Ballot m) x = false := rfl
      have h2 : isTop ([] : Ballot m) y = false := rfl
      rw [h1, h2]; simp; omega
    | cons h tl =>
      have h1 : isTop (h :: tl) x = (h == x) := rfl
      have h2 : isTop (h :: tl) y = (h == y) := rfl
      rw [h1, h2]
      by_cases hx : h = x
      · have hy : h ≠ y := fun heq => hne (hx.symm.trans heq)
        simp [hx, hne]; omega
      · by_cases hy : h = y
        · simp [hy, Ne.symm hne]; omega
        · simp [hx, hy]; omega

theorem condorcet_unique {m : Nat} {P : Profile m} (hV : ValidProfile m P) {x y : Fin m}
    (hx : IsCondorcetWinner P x) (hy : IsCondorcetWinner P y) : x = y := by
  apply Classical.byContradiction
  intro hne
  have h1 : 2 * pairwiseCount P x y > P.length := hx y (Ne.symm hne)
  have h2 : 2 * pairwiseCount P y x > P.length := hy x hne
  have hsum := pairwiseCount_add_symm hV hne
  omega

theorem condorcet_of_majority_plurality {m : Nat} {P : Profile m} (hV : ValidProfile m P)
    {x : Fin m} (hmaj : 2 * pluralityScore P x > P.length) : IsCondorcetWinner P x := by
  intro y hy
  have hle := pluralityScore_le_pairwiseCount hV (Ne.symm hy)
  unfold winsPairwise
  omega

theorem not_condorcet_of_other_half_plurality {m : Nat} {P : Profile m} (hV : ValidProfile m P)
    {x y : Fin m} (hne : x ≠ y) (hhalf : 2 * pluralityScore P x ≥ P.length) :
    ¬ IsCondorcetWinner P y := by
  intro hcw
  have hwin : 2 * pairwiseCount P y x > P.length := hcw x hne
  have hle := pluralityScore_le_pairwiseCount hV hne
  have hsum := pairwiseCount_add_symm hV hne
  omega

theorem exists_top_of_validBallot {m : Nat} {b : Ballot m} (hm : 1 ≤ m) (hb : ValidBallot m b) :
    ∃ x : Fin m, isTop b x = true := by
  cases b with
  | nil => have := hb.1; simp at this; omega
  | cons h _ => exact ⟨h, by simp [isTop]⟩

theorem exists_pos_plurality_of_nonempty {m : Nat} {P : Profile m} (hm : 1 ≤ m)
    (hV : ValidProfile m P) (h1 : 1 ≤ P.length) : ∃ x : Fin m, 1 ≤ pluralityScore P x := by
  cases P with
  | nil => simp at h1
  | cons b t =>
    rcases exists_top_of_validBallot hm (hV b (by simp)) with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    simp [pluralityScore, hx]

theorem exists_plurality_winner {m : Nat} (hm : 1 ≤ m) (P : Profile m) :
    ∃ x : Fin m, IsPluralityWinner P x := by
  -- Find max over List.finRange m
  have hne : (List.finRange m) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  suffices ∀ (l : List (Fin m)), l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, pluralityScore P y ≤ pluralityScore P x by
    rcases this (List.finRange m) hne with ⟨x, _, hx⟩
    exact ⟨x, fun y => hx y (List.mem_finRange y)⟩
  intro l
  induction l with
  | nil => intro h; exact False.elim (h rfl)
  | cons a t ih =>
    intro _
    cases t with
    | nil => exact ⟨a, by simp, fun y hy => by simp at hy; subst hy; exact Nat.le_refl _⟩
    | cons b tl =>
      rcases ih (by simp) with ⟨x, hx_mem, hx_max⟩
      by_cases hcmp : pluralityScore P x ≤ pluralityScore P a
      · refine ⟨a, by simp, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Nat.le_refl _
        · exact Nat.le_trans (hx_max y hy') hcmp
      · refine ⟨x, by simp [hx_mem], fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact hx_max y hy'

theorem plurality_winner_pos {m : Nat} {P : Profile m} (hm : 1 ≤ m) (hV : ValidProfile m P)
    (h1 : 1 ≤ P.length) {x : Fin m} (hpw : IsPluralityWinner P x) : 1 ≤ pluralityScore P x := by
  rcases exists_pos_plurality_of_nonempty hm hV h1 with ⟨z, hz⟩
  exact Nat.le_trans hz (hpw z)

theorem size1_has_cw {m : Nat} {P : Profile m} (hm : 1 ≤ m) (hV : ValidProfile m P)
    (h1 : P.length = 1) : ∃ x : Fin m, IsCondorcetWinner P x ∧ pluralityScore P x = 1 := by
  rcases exists_pos_plurality_of_nonempty hm hV (by omega) with ⟨x, hx⟩
  have hle : pluralityScore P x ≤ P.length := List.countP_le_length
  have heq : pluralityScore P x = 1 := by omega
  exact ⟨x, condorcet_of_majority_plurality hV (by omega), heq⟩

theorem size2_cw_score {m : Nat} {P : Profile m} (_hV : ValidProfile m P)
    (h2 : P.length = 2) {x : Fin m} (hcw : IsCondorcetWinner P x) :
    ∀ y : Fin m, y ≠ x → pairwiseCount P x y = 2 := by
  intro y hy
  have h1 : 2 * pairwiseCount P x y > P.length := hcw y hy
  have hle : pairwiseCount P x y ≤ P.length := List.countP_le_length
  omega


theorem cp_nonempty {m : Nat} (hm : 1 ≤ m) (P : Profile m) :
    ∃ x : Fin m, CondorcetPlurality m P x := by
  by_cases hcw : ∃ z : Fin m, IsCondorcetWinner P z
  · rcases hcw with ⟨z, hz⟩; exact ⟨z, Or.inl hz⟩
  · rcases exists_plurality_winner hm P with ⟨x, hx⟩
    exact ⟨x, Or.inr ⟨fun z hz => hcw ⟨z, hz⟩, hx⟩⟩

theorem cp_anon {m : Nat} {P₁ P₂ : Profile m} (hP : P₁.Perm P₂) (x : Fin m) :
    CondorcetPlurality m P₁ x ↔ CondorcetPlurality m P₂ x := by
  have hlen : P₁.length = P₂.length := hP.length_eq
  have hpw : ∀ a b, pairwiseCount P₁ a b = pairwiseCount P₂ a b :=
    fun a b => List.Perm.countP_eq (fun bal => prefers bal a b) hP
  have hpl : ∀ a, pluralityScore P₁ a = pluralityScore P₂ a :=
    fun a => List.Perm.countP_eq (fun bal => isTop bal a) hP
  have hcw : ∀ z, IsCondorcetWinner P₁ z ↔ IsCondorcetWinner P₂ z := by
    intro z
    simp only [IsCondorcetWinner, winsPairwise, hlen, hpw]
  have hplw : ∀ z, IsPluralityWinner P₁ z ↔ IsPluralityWinner P₂ z := by
    intro z
    simp only [IsPluralityWinner, hpl]
  simp only [CondorcetPlurality, hcw, hplw]

theorem cp_condorcet {m : Nat} {P : Profile m} (hV : ValidProfile m P) {x : Fin m}
    (hcw : IsCondorcetWinner P x) (y : Fin m) :
    CondorcetPlurality m P y ↔ y = x := by
  constructor
  · rintro (hy | ⟨hno, _⟩)
    · exact condorcet_unique hV hy hcw
    · exact False.elim (hno x hcw)
  · intro heq; subst heq; exact Or.inl hcw

-- Core reinforcement proof for ALL m ≥ 1 and P₁.length + P₂.length ≤ 4!
theorem cp_reinf_le4 {m : Nat} (hm : 1 ≤ m) {P₁ P₂ : Profile m}
    (hV1 : ValidProfile m P₁) (hV2 : ValidProfile m P₂)
    (h1 : 1 ≤ P₁.length) (h2 : 1 ≤ P₂.length) (h12 : P₁.length + P₂.length ≤ 4)
    (hEx : ∃ x : Fin m, CondorcetPlurality m P₁ x ∧ CondorcetPlurality m P₂ x) :
    ∀ y : Fin m, CondorcetPlurality m (P₁ ++ P₂) y ↔
      (CondorcetPlurality m P₁ y ∧ CondorcetPlurality m P₂ y) := by
  have hV12 : ValidProfile m (P₁ ++ P₂) := by
    intro b hb; rcases List.mem_append.mp hb with h | h
    · exact hV1 b h
    · exact hV2 b h
  rcases hEx with ⟨x, hx1, hx2⟩
  -- Case 1: x is CW of BOTH P₁ and P₂ -> x is CW of P₁ ++ P₂!
  by_cases hcw12 : IsCondorcetWinner P₁ x ∧ IsCondorcetWinner P₂ x
  · have hcw_sum : IsCondorcetWinner (P₁ ++ P₂) x := by
      intro z hz
      have w1 := hcw12.1 z hz
      have w2 := hcw12.2 z hz
      unfold winsPairwise at w1 w2 ⊢
      rw [pairwiseCount_append, List.length_append]
      omega
    intro y
    rw [cp_condorcet hV12 hcw_sum, cp_condorcet hV1 hcw12.1, cp_condorcet hV2 hcw12.2]
    simp
  -- Helper: when x is a CW of one side (of size 1 or 2) and a plurality winner (no CW) on the other:
  -- Check all remaining cases by (P₁.length, P₂.length) ∈ {(1,2),(2,1),(1,3),(3,1),(2,2)}!
  -- Wait: if P₁.length = 1, x MUST be CW of P₁ (and pluralityScore P₁ x = 1)!
  -- If P₂.length = 1, x MUST be CW of P₂ (and pluralityScore P₂ x = 1)!
  have h_cw_if_1 : ∀ {Q : Profile m}, ValidProfile m Q → Q.length = 1 →
      CondorcetPlurality m Q x → IsCondorcetWinner Q x ∧ pluralityScore Q x = 1 := by
    intro Q hVQ hQ1 hQx
    rcases size1_has_cw hm hVQ hQ1 with ⟨z, hzcw, hzpl⟩
    have hxz : x = z := (cp_condorcet hVQ hzcw x).mp hQx
    subst hxz
    exact ⟨hzcw, hzpl⟩

  -- Handle Case 2: one side has CW x, the other has NO CW (so x is plurality winner there)
  have h_one_cw : ∀ {A B : Profile m}, ValidProfile m A → ValidProfile m B →
      1 ≤ A.length → 1 ≤ B.length → A.length + B.length ≤ 4 →
      IsCondorcetWinner A x → (∀ z, ¬ IsCondorcetWinner B z) → IsPluralityWinner B x →
      ∀ y : Fin m, CondorcetPlurality m (A ++ B) y ↔ (y = x) := by
    intro A B hVA hVB hA1 hB1 hAB hcwA hnoB hpwB y
    have hVAB : ValidProfile m (A ++ B) := by
      intro b hb; rcases List.mem_append.mp hb with h | h
      · exact hVA b h
      · exact hVB b h
    have hplB_pos : 1 ≤ pluralityScore B x := plurality_winner_pos hm hVB hB1 hpwB
    -- Note: B cannot have length 1 (size 1 always has CW!), so B.length ∈ {2, 3}
    have hB_ge2 : 2 ≤ B.length := by
      apply Classical.byContradiction
      intro hlt
      have hB1' : B.length = 1 := by omega
      rcases size1_has_cw hm hVB hB1' with ⟨z, hzcw, _⟩
      exact hnoB z hzcw
    -- Thus A.length ∈ {1, 2}!
    by_cases hA_is1 : A.length = 1
    · rcases h_cw_if_1 hVA hA_is1 (Or.inl hcwA) with ⟨_, hplA1⟩
      -- Now B.length is 2 or 3
      by_cases hB_is2 : B.length = 2
      · -- 1 + 2 = 3: pluralityScore (A ++ B) x ≥ 1 + 1 = 2 > 3/2 -> x is CW!
        have hcw_sum : IsCondorcetWinner (A ++ B) x := by
          apply condorcet_of_majority_plurality hVAB
          rw [pluralityScore_append, List.length_append]
          omega
        exact cp_condorcet hVAB hcw_sum y
      · -- 1 + 3 = 4: B.length = 3, no CW in B -> every candidate has pluralityScore B ≤ 1!
        have hB_is3 : B.length = 3 := by omega
        have hplB_le1 : ∀ z, pluralityScore B z ≤ 1 := by
          intro z
          apply Classical.byContradiction
          intro hgt
          exact hnoB z (condorcet_of_majority_plurality hVB (by omega))
        have hplB_x1 : pluralityScore B x = 1 := by
          have := hplB_le1 x; omega
        -- In A ++ B (length 4): pluralityScore x = 2, every other z has pluralityScore ≤ 1!
        have hplAB_x : pluralityScore (A ++ B) x = 2 := by
          rw [pluralityScore_append]; omega
        have hplAB_other : ∀ z, z ≠ x → pluralityScore (A ++ B) z ≤ 1 := by
          intro z hz
          have hplA_z : pluralityScore A z = 0 := by
            have := pluralityScore_sum_pair_le (P := A) (Ne.symm hz)
            omega
          have := hplB_le1 z
          rw [pluralityScore_append]
          omega
        -- Therefore no z ≠ x can be CW of A ++ B (since 2 * pluralityScore x = 4 ≥ 4)!
        have hno_other_cw : ∀ z, z ≠ x → ¬ IsCondorcetWinner (A ++ B) z := by
          intro z hz
          exact not_condorcet_of_other_half_plurality hVAB (Ne.symm hz) (by rw [List.length_append]; omega)
        -- If x IS CW of A ++ B, then CondorcetPlurality (A ++ B) y ↔ y = x.
        -- If x is NOT CW of A ++ B, then NO candidate is CW, and x is the UNIQUE plurality winner!
        by_cases hcw_x : IsCondorcetWinner (A ++ B) x
        · exact cp_condorcet hVAB hcw_x y
        · have hno_all : ∀ z, ¬ IsCondorcetWinner (A ++ B) z := by
            intro z
            by_cases hz : z = x
            · subst hz; exact hcw_x
            · exact hno_other_cw z hz
          constructor
          · rintro (hcwy | ⟨_, hpwy⟩)
            · exact False.elim (hno_all y hcwy)
            · apply Classical.byContradiction
              intro hne
              have h1 := hpwy x
              have h2 := hplAB_other y hne
              omega
          · intro heq; rw [heq]
            refine Or.inr ⟨hno_all, fun z => ?_⟩
            by_cases hz : z = x
            · subst hz; exact Nat.le_refl _
            · have := hplAB_other z hz; omega
    · -- A.length = 2 and B.length = 2!
      have hA_is2 : A.length = 2 := by omega
      have hB_is2 : B.length = 2 := by omega
      -- Since x is CW of A (length 2), pairwiseCount A x z = 2 for all z ≠ x!
      -- Since pluralityScore B x ≥ 1, pairwiseCount B x z ≥ 1 for all z ≠ x!
      -- Hence pairwiseCount (A ++ B) x z ≥ 3 > 4/2 -> x is CW of A ++ B!
      have hcw_sum : IsCondorcetWinner (A ++ B) x := by
        intro z hz
        have hA2 := size2_cw_score hVA hA_is2 hcwA z hz
        have hB1' := pluralityScore_le_pairwiseCount hVB (Ne.symm hz)
        unfold winsPairwise
        rw [pairwiseCount_append, List.length_append]
        omega
      exact cp_condorcet hVAB hcw_sum y

  -- Dispatch on hx1, hx2!
  rcases hx1 with hcw1 | ⟨hno1, hpw1⟩
  · rcases hx2 with hcw2 | ⟨hno2, hpw2⟩
    · exact False.elim (hcw12 ⟨hcw1, hcw2⟩)
    · intro y
      rw [h_one_cw hV1 hV2 h1 h2 h12 hcw1 hno2 hpw2 y, cp_condorcet hV1 hcw1 y]
      constructor
      · intro heq; subst heq; exact ⟨rfl, Or.inr ⟨hno2, hpw2⟩⟩
      · rintro ⟨heq, _⟩; exact heq
  · rcases hx2 with hcw2 | ⟨hno2, hpw2⟩
    · intro y
      have hperm : (P₁ ++ P₂).Perm (P₂ ++ P₁) := List.perm_append_comm
      rw [cp_anon hperm y, h_one_cw hV2 hV1 h2 h1 (by omega) hcw2 hno1 hpw1 y, cp_condorcet hV2 hcw2 y]
      constructor
      · intro heq; subst heq; exact ⟨Or.inr ⟨hno1, hpw1⟩, rfl⟩
      · rintro ⟨_, heq⟩; exact heq
    · -- Case 3: NEITHER P₁ nor P₂ has a CW!
      -- Since size 1 always has a CW, P₁.length ≥ 2 and P₂.length ≥ 2 -> BOTH have length 2!
      have h1_ge2 : 2 ≤ P₁.length := by
        apply Classical.byContradiction
        intro hlt
        rcases size1_has_cw hm hV1 (by omega) with ⟨z, hzcw, _⟩
        exact hno1 z hzcw
      have h2_ge2 : 2 ≤ P₂.length := by
        apply Classical.byContradiction
        intro hlt
        rcases size1_has_cw hm hV2 (by omega) with ⟨z, hzcw, _⟩
        exact hno2 z hzcw
      have hL1 : P₁.length = 2 := by omega
      have hL2 : P₂.length = 2 := by omega
      -- In a size-2 profile with NO CW, every candidate has pluralityScore ≤ 1!
      have hle1 : ∀ z, pluralityScore P₁ z ≤ 1 := by
        intro z; apply Classical.byContradiction; intro hgt; exact hno1 z (condorcet_of_majority_plurality hV1 (by omega))
      have hle2 : ∀ z, pluralityScore P₂ z ≤ 1 := by
        intro z; apply Classical.byContradiction; intro hgt; exact hno2 z (condorcet_of_majority_plurality hV2 (by omega))
      have hx_s1 : pluralityScore P₁ x = 1 := by
        have := plurality_winner_pos hm hV1 h1 hpw1; have := hle1 x; omega
      have hx_s2 : pluralityScore P₂ x = 1 := by
        have := plurality_winner_pos hm hV2 h2 hpw2; have := hle2 x; omega
      -- So in P₁ ++ P₂ (length 4): pluralityScore x = 2, and every z has pluralityScore ≤ 2!
      -- Moreover, z has pluralityScore (P₁ ++ P₂) z = 2 iff pluralityScore P₁ z = 1 ∧ pluralityScore P₂ z = 1!
      -- Could ANY candidate z be CW of P₁ ++ P₂?
      --   * For z ≠ x: 2 * pluralityScore (P₁ ++ P₂) x = 4 ≥ 4 -> z CANNOT be CW!
      --   * What about x itself? Could x be CW of P₁ ++ P₂?!
      --     Wait: in P₁ (length 2, no CW), there is SOME y₁ ≠ x with pluralityScore P₁ y₁ = 1!
      --     Wait: if P₁ has tops {x, y₁} and P₂ has tops {x, y₂} with y₁ ≠ y₂,
      --     COULD x BE THE CW OF P₁ ++ P₂?!
      --     YES!! If y₁ ≠ y₂, then x is the UNIQUE plurality winner of P₁ ++ P₂ (score 2 vs 1, 1)!
      --     AND whether x is CW of P₁ ++ P₂ OR NOT, CondorcetPlurality (P₁ ++ P₂) y ↔ y = x
      --     which EQUALS (CondorcetPlurality P₁ y ∧ CondorcetPlurality P₂ y) since ONLY x has score 1 in BOTH!
      --     AND if y₁ = y₂ (so y₁ ALSO has score 1 in BOTH P₁ and P₂):
      --     Then BOTH x and y₁ have pluralityScore = 2 in P₁ ++ P₂!
      --     So NEITHER x nor y₁ can be CW (each blocks the other with 2 * 2 ≥ 4!!), AND no other z can be CW!
      --     So P₁ ++ P₂ has NO CW, and its Plurality winners are EXACTLY {z | score1 z = 1 ∧ score2 z = 1}!
      have hpw_iff_1 : ∀ z, IsPluralityWinner P₁ z ↔ pluralityScore P₁ z = 1 := by
        intro z; constructor
        · intro h; have := h x; have := hle1 z; omega
        · intro h w; have := hle1 w; omega
      have hpw_iff_2 : ∀ z, IsPluralityWinner P₂ z ↔ pluralityScore P₂ z = 1 := by
        intro z; constructor
        · intro h; have := h x; have := hle2 z; omega
        · intro h w; have := hle2 w; omega
      have hno_other_cw : ∀ z, z ≠ x → ¬ IsCondorcetWinner (P₁ ++ P₂) z := by
        intro z hz
        apply not_condorcet_of_other_half_plurality hV12 (Ne.symm hz)
        rw [pluralityScore_append, List.length_append]; omega
      by_cases hex2 : ∃ w : Fin m, w ≠ x ∧ pluralityScore P₁ w = 1 ∧ pluralityScore P₂ w = 1
      · -- There is a second shared plurality winner w ≠ x -> x ALSO cannot be CW!
        rcases hex2 with ⟨w, hwx, hw1, hw2⟩
        have hno_x_cw : ¬ IsCondorcetWinner (P₁ ++ P₂) x := by
          apply not_condorcet_of_other_half_plurality hV12 hwx
          rw [pluralityScore_append, List.length_append]; omega
        have hno_all : ∀ z, ¬ IsCondorcetWinner (P₁ ++ P₂) z := by
          intro z; by_cases hz : z = x
          · subst hz; exact hno_x_cw
          · exact hno_other_cw z hz
        intro y
        simp only [CondorcetPlurality, hno1, hno2, hno_all, not_false_eq_true, implies_true,
          false_or, true_and, hpw_iff_1, hpw_iff_2]
        constructor
        · intro hpwy
          have hyx := hpwy x
          have h1y := hle1 y; have h2y := hle2 y
          rw [pluralityScore_append, pluralityScore_append] at hyx
          omega
        · rintro ⟨hy1, hy2⟩ z
          have h1z := hle1 z; have h2z := hle2 z
          rw [pluralityScore_append, pluralityScore_append]
          omega
      · -- x is the UNIQUE candidate with score 1 in BOTH P₁ and P₂!
        have huniq : ∀ y : Fin m, (pluralityScore P₁ y = 1 ∧ pluralityScore P₂ y = 1) ↔ y = x := by
          intro y; constructor
          · rintro ⟨hy1, hy2⟩
            apply Classical.byContradiction
            intro hne
            exact hex2 ⟨y, hne, hy1, hy2⟩
          · intro heq; subst heq; exact ⟨hx_s1, hx_s2⟩
        intro y
        have hrhs : (CondorcetPlurality m P₁ y ∧ CondorcetPlurality m P₂ y) ↔ y = x := by
          simp only [CondorcetPlurality, hno1, hno2, not_false_eq_true, implies_true,
            false_or, true_and, hpw_iff_1, hpw_iff_2, huniq]
        rw [hrhs]
        by_cases hcwx : IsCondorcetWinner (P₁ ++ P₂) x
        · exact cp_condorcet hV12 hcwx y
        · have hno_all : ∀ z, ¬ IsCondorcetWinner (P₁ ++ P₂) z := by
            intro z; by_cases hz : z = x
            · subst hz; exact hcwx
            · exact hno_other_cw z hz
          constructor
          · rintro (hcwy | ⟨_, hpwy⟩)
            · exact False.elim (hno_all y hcwy)
            · have hyx := hpwy x
              have h1y := hle1 y; have h2y := hle2 y
              rw [pluralityScore_append, pluralityScore_append] at hyx
              exact (huniq y).mp (by omega)
          · intro heq; rw [heq]
            refine Or.inr ⟨hno_all, fun z => ?_⟩
            have h1z := hle1 z; have h2z := hle2 z
            rw [pluralityScore_append, pluralityScore_append]
            omega


theorem exists_min_of_nat (P : Nat → Prop) : ∀ n, P n → ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hlt : ∃ j < n, P j
    · rcases hlt with ⟨j, hjlt, hj⟩
      exact ih j hjlt hj
    · refine ⟨n, hn, fun j hj => ?_⟩
      apply Classical.byContradiction
      intro hnot
      exact hlt ⟨j, by omega, hj⟩

theorem exists_min_cp {m : Nat} (hm : 1 ≤ m) (P : Profile m) :
    ∃ x : Fin m, CondorcetPlurality m P x ∧ ∀ y : Fin m, CondorcetPlurality m P y → x.val ≤ y.val := by
  rcases cp_nonempty hm P with ⟨⟨k0, hk0⟩, h0⟩
  have hEx := exists_min_of_nat (fun k => ∃ hk : k < m, CondorcetPlurality m P ⟨k, hk⟩) k0 ⟨hk0, h0⟩
  rcases hEx with ⟨k, ⟨hk, hcp⟩, hmin⟩
  exact ⟨⟨k, hk⟩, hcp, fun ⟨j, hj⟩ hjcp => hmin j ⟨hj, hjcp⟩⟩

noncomputable def CondorcetPluralityLex (m : Nat) (hm : 1 ≤ m) (P : Profile m) : Fin m :=
  Classical.choose (exists_min_cp hm P)

theorem cpLex_spec {m : Nat} (hm : 1 ≤ m) (P : Profile m) :
    CondorcetPlurality m P (CondorcetPluralityLex m hm P) ∧
    ∀ y : Fin m, CondorcetPlurality m P y → (CondorcetPluralityLex m hm P).val ≤ y.val :=
  Classical.choose_spec (exists_min_cp hm P)

theorem cpLex_anon {m : Nat} (hm : 1 ≤ m) {P₁ P₂ : Profile m} (hP : P₁.Perm P₂) :
    CondorcetPluralityLex m hm P₁ = CondorcetPluralityLex m hm P₂ := by
  have s1 := cpLex_spec hm P₁
  have s2 := cpLex_spec hm P₂
  have hle1 : (CondorcetPluralityLex m hm P₁).val ≤ (CondorcetPluralityLex m hm P₂).val :=
    s1.2 _ ((cp_anon hP _).mpr s2.1)
  have hle2 : (CondorcetPluralityLex m hm P₂).val ≤ (CondorcetPluralityLex m hm P₁).val :=
    s2.2 _ ((cp_anon hP _).mp s1.1)
  exact Fin.ext (Nat.le_antisymm hle1 hle2)

theorem cpLex_condorcet {m : Nat} (hm : 1 ≤ m) {P : Profile m} (hV : ValidProfile m P)
    {x : Fin m} (hcw : IsCondorcetWinner P x) :
    CondorcetPluralityLex m hm P = x :=
  (cp_condorcet hV hcw _).mp (cpLex_spec hm P).1

theorem cpLex_reinf_le4 {m : Nat} (hm : 1 ≤ m) {P₁ P₂ : Profile m} {x : Fin m}
    (hV1 : ValidProfile m P₁) (hV2 : ValidProfile m P₂)
    (h1 : 1 ≤ P₁.length) (h2 : 1 ≤ P₂.length) (h12 : P₁.length + P₂.length ≤ 4)
    (hx1 : CondorcetPluralityLex m hm P₁ = x) (hx2 : CondorcetPluralityLex m hm P₂ = x) :
    CondorcetPluralityLex m hm (P₁ ++ P₂) = x := by
  have s1 := cpLex_spec hm P₁
  have s2 := cpLex_spec hm P₂
  have s12 := cpLex_spec hm (P₁ ++ P₂)
  rw [hx1] at s1
  rw [hx2] at s2
  have hiff := cp_reinf_le4 hm hV1 hV2 h1 h2 h12 ⟨x, s1.1, s2.1⟩
  have h_in : CondorcetPlurality m (P₁ ++ P₂) x := (hiff x).mpr ⟨s1.1, s2.1⟩
  have hle1 : (CondorcetPluralityLex m hm (P₁ ++ P₂)).val ≤ x.val := s12.2 x h_in
  have h_in1 : CondorcetPlurality m P₁ (CondorcetPluralityLex m hm (P₁ ++ P₂)) :=
    ((hiff _).mp s12.1).1
  have hle2 : x.val ≤ (CondorcetPluralityLex m hm (P₁ ++ P₂)).val := s1.2 _ h_in1
  exact Fin.ext (Nat.le_antisymm hle1 hle2)

def fourSet {m : Nat} (hm : 1 ≤ m) : SetRule m 4 where
  f P := CondorcetPlurality m P
  nonempty P _ _ _ := cp_nonempty hm P
  anon _ _ _ hP x := cp_anon hP x
  condorcet _ _ hV _ _ hC y := cp_condorcet hV hC y
  reinf _ _ hV1 hV2 h1 h2 h12 hEx := cp_reinf_le4 hm hV1 hV2 h1 h2 h12 hEx

noncomputable def fourSingle {m : Nat} (hm : 1 ≤ m) : SingleRule m 4 where
  g P := CondorcetPluralityLex m hm P
  anon _ _ _ hP := cpLex_anon hm hP
  condorcet _ _ hV _ _ hC := cpLex_condorcet hm hV hC
  reinf _ _ _ hV1 hV2 h1 h2 h12 hx1 hx2 := cpLex_reinf_le4 hm hV1 hV2 h1 h2 h12 hx1 hx2

end Reinforcement
