import Decoder

/- A bit follows the start of each constant forward window. Between such
   starts it holds its value. This construction also works at the ends. -/
namespace Recover

noncomputable def smooth (w : Words) (M k : Nat) : Words := by
  classical
  exact Nat.rec (w 0) fun t prev i =>
    if Fixed w i (t+1) (min (M-1) (t+1+k)) (w (t+1) i)
    then w (t+1) i else prev i

def Jump (v : Words) (i t : Nat) := 0 < t ∧ v (t-1) i ≠ v t i

section
variable {w : Words} {M k x y i : Nat} {b : Bool}

theorem smooth_start (f : Fixed w i x (min (M-1) (x+k)) b) (xm : x < M) :
    smooth w M k x i = b := by
  have e := f x (by omega) (by omega)
  cases x with
  | zero => exact e
  | succ t =>
    unfold smooth
    simp only
    rw [if_pos (show Fixed w i (t+1) _ (w (t+1) i) by rw [e]; exact f), e]

theorem smooth_keep (f : Fixed w i x y b) (a : smooth w M k x i = b) :
    Fixed (smooth w M k) i x y b := by
  intro j
  induction j with
  | zero =>
    intro h _
    have : x = 0 := by omega
    exact this ▸ a
  | succ t ih =>
    intro h l
    by_cases e : x = t+1
    · exact e ▸ a
    have p := ih (by omega) (by omega)
    unfold smooth at p ⊢
    simp only
    split
    · exact f _ h l
    · exact p

theorem smooth_stable (h : Jump (smooth w M k) i x) :
    Fixed (smooth w M k) i x (min (M-1) (x+k)) (smooth w M k x i) := by
  apply smooth_keep _ rfl
  rcases h with ⟨pos,ne⟩
  cases x with
  | zero => omega
  | succ t =>
    unfold smooth at ne ⊢
    simp only [Nat.add_sub_cancel] at ne ⊢
    split
    next f => exact f
    next f => rw [if_neg f] at ne; exact (ne rfl).elim

theorem smooth_witness (h : Witness w M k x y i) (xy : x < y) (ym : y < M) :
    Witness (smooth w M k) M k x y i := by
  obtain ⟨b,f,g⟩ := h
  refine ⟨b, smooth_keep f ?_, smooth_keep g (smooth_start g ym)⟩
  by_cases l : x ≤ k
  · rw [Nat.sub_eq_zero_of_le l]
    exact f 0 (by omega) (by omega)
  apply smooth_start _ (by omega)
  intro j a c
  exact f j a (by omega)

theorem no_jump {v : Words} {t : Nat} (f : Fixed v i x y b) (a : x < t) (c : t ≤ y) :
    ¬ Jump v i t := by
  intro h
  exact h.2 ((f _ (by omega) (by omega)).trans (f _ (by omega) (by omega)).symm)

-- The first departure from b lasts at least k+1 positions or to the end.
-- A second departure in the gap would persist up to y.
theorem isolated (h : Witness w M k x y i) (xy : x < y) (ym : y < M)
    (short : y ≤ x + 2*k + 2) :
    ∃ t, x < t ∧ t ≤ y ∧ Jump (smooth w M k) i t ∧
      ∀ s, x-k < s → s ≤ y+k → s < M → Jump (smooth w M k) i s → s = t := by
  let v := smooth w M k
  obtain ⟨b,f,g⟩ := smooth_witness h xy ym
  have fx : v x i = b := f _ (by omega) (by omega)
  have gy : v y i = !b := g _ (by omega) (by omega)
  let P := fun z => z ≤ y ∧ Fixed v i x z b
  obtain ⟨z,⟨zy,F⟩,last⟩ := greatest (P:=P) (m:=y) (fun _ hz => hz.1)
    ⟨by omega, by intro j jl jr; rw [show j = x by omega]; exact fx⟩
  have xz := last x ⟨by omega, by intro j jl jr; rw [show j = x by omega]; exact fx⟩
  have lt : z < y := by
    apply Nat.lt_of_not_ge
    intro he
    have eq := (F y (by omega) he).symm.trans gy
    cases b <;> contradiction
  have nb : v (z+1) i ≠ b := by
    intro e
    have := last (z+1) ⟨by omega, by
      intro j jl jr
      by_cases u : j = z+1
      · exact u ▸ e
      exact F j jl (by omega)⟩
    omega
  have jump : Jump v i (z+1) := by
    refine ⟨by omega, fun e => nb (e.symm.trans (F _ (by omega) (by omega)))⟩
  refine ⟨z+1,by omega,by omega,jump,?_⟩
  intro s a c sm js
  change Jump v i s at js
  by_cases sx : s ≤ x
  · exact (no_jump f a sx js).elim
  by_cases sz : s ≤ z
  · exact (no_jump F (by omega) sz js).elim
  by_cases ys : y < s
  · exact (no_jump g ys (by omega) js).elim
  by_cases e : s = z+1
  · exact e
  have tail : Fixed v i (z+1) y (v y i) := by
    intro j
    induction j with
    | zero => omega
    | succ t ih =>
      intro h₁ h₂
      by_cases ht : t = z
      · rw [ht, gy]
        revert nb; cases b <;> cases v (z+1) i <;> decide
      by_cases eq : v t i = v (t+1) i
      · exact eq.symm.trans (ih (by omega) (by omega))
      have jt : Jump v i (t+1) := ⟨by omega,eq⟩
      have l : z+1+k < t+1 := by
        apply Nat.lt_of_not_ge
        intro u
        exact no_jump (smooth_stable jump) (by omega) (by omega) jt
      exact (smooth_stable jt y (by omega) (by omega)).symm
  exact (no_jump tail (by omega) (by omega) js).elim
end
end Recover

#print axioms Recover.smooth_start
#print axioms Recover.smooth_keep
#print axioms Recover.smooth_stable
#print axioms Recover.smooth_witness
#print axioms Recover.no_jump
#print axioms Recover.isolated
