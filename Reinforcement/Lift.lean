module

public import Reinforcement.Core

@[expose] public section

namespace Reinforcement

/-! ## More than four candidates -/

section Lift
variable {k : Nat}

def emb (x : Fin 4) : Fin (k + 4) := ⟨x.val, by omega⟩
def low (j : Fin k) : Fin (k + 4) := ⟨j.val + 4, by omega⟩
def tail (k : Nat) : List (Fin (k + 4)) := (List.finRange k).map low
/-- Put the extra candidates at the bottom of a ballot on four candidates. -/
def liftB (b : Ballot 4) : Ballot (k + 4) := b.map emb ++ tail k
def liftP (P : Profile 4) : Profile (k + 4) := P.map liftB

theorem emb_inj {x y : Fin 4} (h : (emb x : Fin (k + 4)) = emb y) : x = y := by
  have := congrArg Fin.val h; exact Fin.ext this

theorem emb_or_low (x : Fin (k + 4)) : (∃ a : Fin 4, x = emb a) ∨ (∃ j : Fin k, x = low j) := by
  by_cases h : x.val < 4
  · exact Or.inl ⟨⟨x.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨x.val - 4, by omega⟩, Fin.ext (by simp only [low]; omega)⟩

theorem emb_ne_low (a : Fin 4) (j : Fin k) : (emb a : Fin (k + 4)) ≠ low j := by
  intro h; have := congrArg Fin.val h; simp only [emb, low] at this; omega

theorem nodup_map_inj {α β : Type} (g : α → β) (hg : ∀ a b, g a = g b → a = b) :
    ∀ l : List α, l.Nodup → (l.map g).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj g hg l h.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hab⟩
    exact h.1 (hg _ _ hab ▸ hb)

theorem mem_of_valid4 {b : Ballot 4} (h : ValidBallot 4 b) (x : Fin 4) : x ∈ b := by
  rcases h with ⟨hl, hn⟩
  match b, hl with
  | [p, q, r, s], _ =>
    revert hn; revert p q r s x; decide

theorem liftB_valid {b : Ballot 4} (h : ValidBallot 4 b) : ValidBallot (k + 4) (liftB b) := by
  constructor
  · simp only [liftB, tail, List.length_append, List.length_map, List.length_finRange, h.1]; omega
  · unfold liftB
    rw [List.nodup_append]
    refine ⟨nodup_map_inj _ (fun _ _ => emb_inj) _ h.2, nodup_map_inj _ ?_ _ (List.nodup_finRange k), ?_⟩
    · intro a b hab
      have := congrArg Fin.val hab; simp only [low] at this; exact Fin.ext (by omega)
    · intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
      exact emb_ne_low a j hxy

theorem liftP_valid {P : Profile 4} (h : ValidProfile 4 P) : ValidProfile (k + 4) (liftP P) := by
  intro b hb
  rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
  exact liftB_valid (h c hc)

theorem idxOf_map_emb (x : Fin 4) : ∀ b : Ballot 4, (b.map (emb (k := k))).idxOf (emb x) = b.idxOf x
  | [] => rfl
  | y :: b => by
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, idxOf_map_emb x b]
    by_cases h : y = x
    · subst h; simp
    · have h' : (emb y : Fin (k + 4)) ≠ emb x := fun e => h (emb_inj e)
      simp [h, h']

theorem idx_emb {b : Ballot 4} (h : ValidBallot 4 b) (x : Fin 4) :
    (liftB (k := k) b).idxOf (emb x) = b.idxOf x := by
  have hm : (emb x : Fin (k + 4)) ∈ b.map emb := List.mem_map.mpr ⟨x, mem_of_valid4 h x, rfl⟩
  rw [liftB, List.idxOf_append, ite_eq_left hm, idxOf_map_emb]

theorem idx_low {b : Ballot 4} (h : ValidBallot 4 b) (j : Fin k) :
    4 ≤ (liftB (k := k) b).idxOf (low j) := by
  have hm : (low j : Fin (k + 4)) ∉ b.map emb := by
    intro hm; rcases List.mem_map.mp hm with ⟨a, _, ha⟩; exact emb_ne_low a j ha
  rw [liftB, List.idxOf_append, ite_eq_right hm, List.length_map, h.1]; omega

theorem prefers_emb {b : Ballot 4} (h : ValidBallot 4 b) (x y : Fin 4) :
    prefers (liftB (k := k) b) (emb x) (emb y) = prefers b x y := by
  simp only [prefers, idx_emb h]

theorem prefers_low {b : Ballot 4} (h : ValidBallot 4 b) (x : Fin 4) (j : Fin k) :
    prefers (liftB (k := k) b) (emb x) (low j) = true := by
  have h1 := idx_low (k := k) h j
  have h2 := List.idxOf_lt_length_iff.mpr (mem_of_valid4 h x)
  have h3 := h.1
  simp only [prefers, idx_emb h, decide_eq_true_eq]; omega

theorem countP_lift {P : Profile 4} (hP : ValidProfile 4 P) {p : Ballot (k + 4) → Bool}
    {q : Ballot 4 → Bool} (h : ∀ b, ValidBallot 4 b → p (liftB b) = q b) :
    (liftP (k := k) P).countP p = P.countP q := by
  rw [liftP, List.countP_map]
  apply List.countP_congr
  intro b hb
  simp only [Function.comp, h b (hP b hb)]

theorem countP_all {α : Type} {p : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = true) → l.countP p = l.length :=
  fun h => List.countP_eq_length.mpr h

theorem lift_cw {P : Profile 4} (hP : ValidProfile 4 P) (h1 : 1 ≤ P.length) {x : Fin 4}
    (h : IsCondorcetWinner P x) : IsCondorcetWinner (liftP (k := k) P) (emb x) := by
  intro y hy
  unfold winsPairwise pairwiseCount
  rcases emb_or_low y with ⟨a, rfl⟩ | ⟨j, rfl⟩
  · rw [countP_lift hP (fun b hb => prefers_emb hb x a), liftP, List.length_map]
    exact h a (fun e => hy (e ▸ rfl))
  · rw [countP_lift (q := fun _ => true) hP (fun b hb => prefers_low hb x j),
      countP_all (fun _ _ => rfl), liftP, List.length_map]
    omega

/-- With 2 or 3 voters, a candidate that every voter puts below the top four never wins. -/
theorem low_loses (R : SetRule (k + 4) 5) {P : Profile 4} (hP : ValidProfile 4 P)
    (h2 : 2 ≤ P.length) (h3 : P.length ≤ 3) (j : Fin k) : ¬ R.f (liftP P) (low j) := by
  intro hd
  match P, hP, h2, h3, hd with
  | (b₀ :: P'), hP, h2, h3, hd =>
  have hb₀ : ValidBallot 4 b₀ := hP b₀ (List.mem_cons_self ..)
  match b₀, hb₀, hP, h2, h3, hd with
  | (a :: t), hb₀, hP, h2, h3, hd =>
  -- the added ballot: `low j` first, then the first voter's ranking
  let w : Ballot (k + 4) := liftB (a :: t)
  let v : Ballot (k + 4) := low j :: w.erase (low j)
  have hw : ValidBallot (k + 4) w := liftB_valid hb₀
  have hmem : (low j : Fin (k + 4)) ∈ w :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
  have hv : ValidBallot (k + 4) v := by
    constructor
    · simp only [v, List.length_cons, List.length_erase_of_mem hmem, hw.1]; omega
    · simp only [v, List.nodup_cons]
      exact ⟨hw.2.not_mem_erase, hw.2.erase _⟩
  have hav : v = low j :: emb a :: (t.map emb ++ tail k).erase (low j) := by
    have hne : ((emb a : Fin (k + 4)) == low j) = false := by
      simp only [beq_eq_false_iff_ne]; exact emb_ne_low a j
    simp only [v, w, liftB, List.map_cons, List.cons_append, List.erase_cons, hne]; rfl
  have hvd : ∀ y, y ≠ (low j : Fin (k + 4)) → prefers v (low j) y = true := by
    intro y hy
    have : (low j == y) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => hy e.symm
    simp [prefers, v, List.idxOf_cons, this]
  have hva : ∀ y, y ≠ (low j : Fin (k + 4)) → y ≠ emb a → prefers v (emb a) y = true := by
    intro y hy hya
    have e1 : (low j == y) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => hy e.symm
    have e2 : (emb a == y) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => hya e.symm
    have e3 : ((low j : Fin (k + 4)) == emb a) = false := by
      simp only [beq_eq_false_iff_ne]; exact fun e => emb_ne_low a j e.symm
    simp [prefers, hav, List.idxOf_cons, e1, e2, e3]
  let n := P'.length
  have hn1 : 1 ≤ n := by simp only [List.length_cons] at h2; show 1 ≤ P'.length; omega
  have hn2 : n ≤ 2 := by simp only [List.length_cons] at h3; show P'.length ≤ 2; omega
  let V : Profile (k + 4) := List.replicate n v
  have hV : ValidProfile (k + 4) V := by
    intro b hb; rw [List.eq_of_mem_replicate hb]; exact hv
  have hVl : V.length = n := List.length_replicate ..
  have hcV : ∀ {x y}, prefers v x y = true → V.countP (fun b => prefers b x y) = n := by
    intro x y hxy
    rw [countP_all (fun b hb => by rw [List.eq_of_mem_replicate hb]; exact hxy), hVl]
  have hfV : R.f V (low j) := by
    refine (R.condorcet V (low j) hV (by omega) (by omega) ?_ (low j)).mpr rfl
    intro y hy
    unfold winsPairwise pairwiseCount
    rw [hcV (hvd y hy), hVl]; omega
  let L : Profile (k + 4) := liftP ((a :: t) :: P')
  have hL : ValidProfile (k + 4) L := liftP_valid hP
  have hLl : L.length = n + 1 := by simp only [L, liftP, List.length_map, List.length_cons, n]
  have hall : R.f (L ++ V) (low j) :=
    (R.reinf L V hL hV (by omega) (by omega) (by omega) ⟨low j, hd, hfV⟩ (low j)).mpr ⟨hd, hfV⟩
  have hLV : ValidProfile (k + 4) (L ++ V) := by
    intro b hb; rcases List.mem_append.mp hb with h | h
    · exact hL b h
    · exact hV b h
  have hcw : IsCondorcetWinner (L ++ V) (emb a) := by
    intro y hy
    unfold winsPairwise pairwiseCount
    rw [List.countP_append, List.length_append, hLl, hVl]
    by_cases hyd : y = low j
    · subst hyd
      have : L.countP (fun b => prefers b (emb a) (low j)) = n + 1 := by
        rw [countP_all, hLl]
        intro b hb
        rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
        exact prefers_low (hP c hc) a j
      omega
    · rw [hcV (hva y hyd hy)]
      have : 1 ≤ L.countP (fun b => prefers b (emb a) y) := by
        apply List.countP_pos_iff.mpr
        refine ⟨w, List.mem_cons_self .., ?_⟩
        have e : (emb a == y) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => hy e.symm
        simp [prefers, w, liftB, List.idxOf_cons, e]
      omega
  have := (R.condorcet (L ++ V) (emb a) hLV (by rw [List.length_append]; omega)
    (by rw [List.length_append]; omega) hcw (low j)).mp hall
  exact emb_ne_low a j this.symm

def SetRule.toCore (R : SetRule (k + 4) 5) : CoreRule where
  f P x := R.f (liftP P) (emb x)
  nonempty P hP h2 h3 := by
    rcases R.nonempty (liftP P) (liftP_valid hP) (by simp only [liftP, List.length_map]; omega)
      (by simp only [liftP, List.length_map]; omega) with ⟨x, hx⟩
    rcases emb_or_low x with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨a, hx⟩
    · exact absurd hx (low_loses R hP h2 h3 j)
  anon P₁ P₂ hV hP x := R.anon _ _ (liftP_valid hV) (hP.map _) _
  condorcet P x hV h1 h5 hC y := by
    have := R.condorcet (liftP P) (emb x) (liftP_valid hV) (by simpa only [liftP, List.length_map] using h1)
      (by simpa only [liftP, List.length_map] using h5) (lift_cw hV h1 hC) (emb y)
    exact this.trans ⟨emb_inj, fun e => e ▸ rfl⟩
  reinf P₁ P₂ hV1 hV2 h1 h2 h12 hEx y := by
    rcases hEx with ⟨x, hx⟩
    have := R.reinf (liftP P₁) (liftP P₂) (liftP_valid hV1) (liftP_valid hV2)
      (by simpa only [liftP, List.length_map] using h1) (by simpa only [liftP, List.length_map] using h2)
      (by simpa only [liftP, List.length_map] using h12) ⟨emb x, hx⟩ (emb y)
    simpa only [liftP, List.map_append] using this

end Lift

end Reinforcement
