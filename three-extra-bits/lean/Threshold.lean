import Cutoff

namespace Cuts
open Recover
variable {f : Count} {B k d i j a b : Nat}

-- Equality in a (d,1) box forces its row bound to be attained.
theorem Box.full_row (s : Box f B k a b (i+1) 1) (h : Law f B k d)
    (full : b+1 = a + pascal (i+1) 1) : k+(i+1) ≤ f (a-k) b := by
  apply Nat.le_of_not_gt
  intro low
  have smaller : Box f B k a b i 1 :=
    ⟨s.start,s.order,s.stop,s.short,by omega,s.col⟩
  have bound := smaller.bound h
  rw [pascal_one] at full bound
  omega

def Tight (f : Count) (k b d : Nat) :=
  k+d ≤ f (b-k-d) b ∧ k+d ≤ f (b-k-2*d) (b-d)

-- Follow right children of a full box to budgets (d,2).
-- Its right child has budgets (d,1). Its left child's right child
-- has budgets (d-1,1). Including the split adds one to the latter row.
theorem Box.tight (s : Box f B k a b (i+2) (j+2)) (h : Law f B k d)
    (full : b+1 = a + pascal (i+2) (j+2)) : Tight f k b (i+2) := by
  induction j generalizing a with
  | succ j ih =>
    obtain ⟨_,_,_,R,_,e⟩ := s.full_split h full
    exact ih R e
  | zero =>
    obtain ⟨t,H,L,R,el,er⟩ := s.full_split h full
    have right := R.full_row h er
    rw [pascal_one] at er
    have ta := H.1
    obtain ⟨u,G,_,S,_,es⟩ := L.full_split h (by omega)
    have prev := S.full_row h es
    rw [pascal_one] at es
    have au := S.start
    have ua := G.1
    have ub := G.2.1
    have inc := (H.2.2 (u-k) t (by omega) (by omega) (by omega)
      (by have := H.2.1; omega) (by have := s.stop; have := H.2.1; omega)).1
    unfold Tight
    rw [show b-k-(i+2) = t-k by omega,show b-k-2*(i+2) = u-k by omega,
      show b-(i+2) = t by omega]
    exact ⟨right,by omega⟩

theorem pascal_right (hd : 4 ≤ d) (hi : 2 ≤ i) : 2*d+1 ≤ pascal i (d-1) := by
  have two (j : Nat) (lo : 3 ≤ j) : 2*j+3 ≤ pascal 2 j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : j = 2
      · subst j; simp [pascal]
      rw [pascal_step 1 j, pascal_swap 1 j.succ, pascal_one,show 1+1 = (2:Nat) by rfl]
      have := ih (by omega)
      omega
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i = 1
    · subst i
      change 2*d+1 ≤ pascal 2 (d-1)
      have := two (d-1) (by omega)
      omega
    have := ih (by omega)
    have eq : pascal (i+1) (d-1) = pascal i (d-1) + pascal (i+1) (d-2) := by
      have eq := pascal_step i (d-2)
      rwa [show d-2+1 = d-1 by omega] at eq
    omega

-- Descend on the left until the cut t is at or before b-k-d.
-- Its right child has at least 2d leaves even with one leaf lost.
-- The cut would add a new coordinate to one of the two saturated rows.
theorem left_obstruction (h : Law f B k d) (hd : 4 ≤ d)
    (tight : Tight f k b d) (bb : b+k ≤ B) (large : 2*k+2*d+1 ≤ b)
    {i z : Nat} (s : Box f B k k z i d) (hi : 2 ≤ i)
    (endpt : b-k-d ≤ z) (near : k + pascal i d ≤ z+2) : False := by
  obtain ⟨t,H,_,_,L,R⟩ := s.split h (by omega)
  have l := L.bound h
  have r := R.bound h
  have eq : pascal i d = pascal (i-1) d + pascal i (d-1) := by
    cases i <;> cases d <;> first | omega | simp only [pascal_step,Nat.add_sub_cancel]
  have kt := H.1
  by_cases tmax : t ≤ b-k-d
  · by_cases zb : b ≤ z+k
    · have inc := (H.2.2 (t-1) b (by omega) (by omega) (by omega) zb (by omega)).2
      have sat := Nat.le_trans tight.1 (h.mono tmax (Nat.le_refl b))
      have := h.cap (t-1) b
      omega
    have := pascal_right hd hi
    have far : t ≤ b-k-2*d := by omega
    have inc := (H.2.2 (t-1) (b-d) (by omega) (by omega) (by omega) (by omega) (by omega)).2
    have sat := Nat.le_trans tight.2 (h.mono far (Nat.le_refl (b-d)))
    have := h.cap (t-1) (b-d)
    omega
  have step : 2 ≤ i-1 := by
    apply Nat.le_of_not_gt
    intro lt
    have e : i-1 = 1 := by omega
    rw [e, pascal_swap 1 d, pascal_one] at l
    omega
  exact left_obstruction h hd tight bb large L step (by omega) (by omega)
termination_by i
decreasing_by omega

theorem full_end (s : Box f B k a b d (d-1)) (h : Law f B k d)
    (hd : 4 ≤ d) (full : b+1 = a + pascal d (d-1)) : Tight f k b d := by
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (show 3 ≤ d by omega)
  rw [show d = i+1+2 by omega] at s full ⊢
  rw [show i+1+2-1 = i+2 by omega] at s full
  exact s.tight h full

-- At most one leaf missing, so at least one child is full.
theorem boundary (h : Law f B k d) (hd : 4 ≤ d)
    (large : 3*k+2*d+1 ≤ B) (short : B ≤ 4*k+2)
    (near : 2*k + pascal d d ≤ B+2) : False := by
  have s := central_box h (by omega) short
  obtain ⟨t,H,_,_,L,R⟩ := s.split h (by omega)
  have kt := H.1
  have tb := H.2.1
  have l := L.bound h
  have r := R.bound h
  have eq : pascal d d = pascal (d-1) d + pascal d (d-1) := by
    cases d
    · omega
    simp only [pascal_step,Nat.add_sub_cancel]
  by_cases e : B-k+1 = t + pascal d (d-1)
  · exact left_obstruction h hd (full_end R h hd e) (by omega) (by omega)
      s (by omega) (by omega) (by omega)
  have leftFull : t = k + pascal (d-1) d := by omega
  have ref := h.mirror_law
  have tight := full_end L.reflect ref hd (by rw [pascal_swap d (d-1)]; omega)
  exact left_obstruction ref hd tight (by omega) (by omega)
    (central_box ref (by omega) short) (by omega) (by omega) (by omega)

theorem loss {w M m} (r : Recoverable w (k+d) M k) (hd : 4 ≤ d)
    (far : k+2*d+1 ≤ m) (short : m ≤ 2*k+2) (near : pascal d d ≤ m+2) :
    M ≤ 2*k + m := by
  apply Nat.le_of_not_gt
  intro len
  exact boundary (rank_law (supply_of_recoverable r len)) hd (by omega) (by omega) (by omega)

-- Numerical inequalities for the breakpoints.
theorem diagonal (d : Nat) : pascal (d+1) (d+1) = 2 * pascal (d+1) d := by
  rw [pascal_step d d, pascal_swap d (d+1)]
  omega

theorem diagonal_growth (d : Nat) : 2 * pascal d d ≤ pascal (d+1) (d+1) := by
  rw [diagonal]
  cases d with
  | zero => simp [pascal]
  | succ u =>
    rw [pascal_step (u+1) u]
    omega

theorem large_size (hd : 4 ≤ d) : 6*d+2 ≤ pascal d d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : d = 3
    · subst d; simp [pascal]
    have := ih (by omega)
    have := diagonal_growth d
    omega

def K (d : Nat) := T d - 1 - 2*d

-- The eventual upper bound holds without any restriction on k.
theorem eventual_upper {w M} (r : Recoverable w (k+d) M k) :
    M ≤ 2*k + T d := binomial r

theorem first_loss {w M} (r : Recoverable w (k+d) M k) (hd : 4 ≤ d)
    (hk : k = K d-1) : M ≤ 2*k + (T d-1) := by
  unfold K T at hk
  unfold T
  have := large_size hd
  apply loss r hd <;> omega

theorem second_loss {w M} (r : Recoverable w (k+d) M k) (hd : 4 ≤ d)
    (lo : T d / 2 - 2 ≤ k) (hi : k ≤ K d-2) : M ≤ 2*k + (T d-2) := by
  unfold K T at hi
  unfold T at lo ⊢
  have := large_size hd
  have even : pascal d d = 2 * pascal d (d-1) := by
    cases d
    · omega
    exact diagonal _
  apply loss r hd <;> omega

theorem near_upper {w M} (r : Recoverable w (k+d) M k) (hd : 4 ≤ d)
    (lo : K d-d ≤ k) (hi : k ≤ K d-2) : M ≤ 2*k + (T d-2) := by
  apply second_loss r hd _ hi
  unfold K T at lo
  unfold T
  have := large_size hd
  omega
end Cuts

#print axioms Cuts.Box.full_row
#print axioms Cuts.Box.tight
#print axioms Cuts.pascal_right
#print axioms Cuts.left_obstruction
#print axioms Cuts.full_end
#print axioms Cuts.boundary
#print axioms Cuts.loss
#print axioms Cuts.diagonal
#print axioms Cuts.diagonal_growth
#print axioms Cuts.large_size
#print axioms Cuts.eventual_upper
#print axioms Cuts.first_loss
#print axioms Cuts.second_loss
#print axioms Cuts.near_upper
