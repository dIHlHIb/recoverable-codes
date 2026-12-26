import Rank
namespace Cuts
open Recover

-- binom(i+j,i) by the two boundary values and Pascal's recursion.
def pascal : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | i+1, j+1 => pascal i (j+1) + pascal (i+1) j

theorem pascal_step (i j : Nat) :
    pascal (i+1) (j+1) = pascal i (j+1) + pascal (i+1) j := by rw [pascal]

theorem pascal_pos (i j : Nat) : 1 ≤ pascal i j := by
  induction i generalizing j with
  | zero => simp [pascal]
  | succ i ih =>
    cases j with
    | zero => simp [pascal]
    | succ j => rw [pascal]; have := ih (j+1); omega

theorem pascal_swap (i j : Nat) : pascal i j = pascal j i := by
  induction i generalizing j with
  | zero => cases j <;> simp [pascal]
  | succ i ih =>
    induction j with
    | zero => simp [pascal]
    | succ j jh => rw [pascal_step i j, pascal_step j i, ih (j+1), jh, Nat.add_comm]

theorem pascal_one (i : Nat) : pascal i 1 = i+1 := by
  induction i with
  | zero => simp [pascal]
  | succ i ih => simp only [pascal_step i 0,show pascal (i+1) 0 = 1 by rw [pascal],ih]

-- The two budgets bound the numbers of bits changing on (a-k,b]
-- and (a,b+k] beyond the k compulsory ones in each.
structure Box (f : Count) (B k a b i j : Nat) : Prop where
  start : k ≤ a
  order : a ≤ b
  stop : b+k ≤ B
  short : b ≤ a+2*k+2
  row : f (a-k) b ≤ k+i
  col : f a (b+k) ≤ k+j

variable {f : Count} {B k d a b i j : Nat}

theorem Box.reflect (s : Box f B k a b i j) :
    Box (mirror f B) B k (B-b) (B-a) j i := by
  obtain ⟨ka,ab,bb,sh,l,r⟩ := s
  refine ⟨by omega,by omega,by omega,by omega,?_,?_⟩
  · unfold mirror
    rw [show B-(B-a) = a by omega, show B-(B-b-k) = b+k by omega]
    exact r
  · unfold mirror
    rw [show B-(B-a+k) = a-k by omega,show B-(B-b) = b by omega]
    exact l

theorem Box.split (s : Box f B k a b i j) (h : Law f B k d) (lt : a < b) :
    ∃ t, Split f B k a b t ∧ 0 < i ∧ 0 < j ∧
      Box f B k a (t-1) (i-1) j ∧ Box f B k t b i (j-1) := by
  obtain ⟨ka,ab,bb,sh,l,r⟩ := s
  obtain ⟨t,H⟩ := h.cut lt (by omega) sh
  obtain ⟨at',tb,cut⟩ := H
  have decL := (cut (a-k) b (by omega) (by omega) tb (by omega) (by omega)).1
  have decR := (cut a (b+k) (by omega) at' (by omega) (by omega) bb).2
  have baseL := h.short_rank (l:=a-k) (r:=a) (by omega) (by omega)
  have baseR := h.short_rank (l:=b) (r:=b+k) bb (by omega)
  have ml : f (a-k) a ≤ f (a-k) (t-1) := h.mono (by omega) (by omega)
  have mr : f b (b+k) ≤ f t (b+k) := h.mono (by omega) (by omega)
  refine ⟨t,⟨at',tb,cut⟩,by omega,by omega,?_,?_⟩
  · refine ⟨ka,by omega,by omega,by omega,by omega,?_⟩
    exact Nat.le_trans (h.mono (by omega) (by omega)) r
  · refine ⟨by omega,tb,bb,by omega,?_,by omega⟩
    exact Nat.le_trans (h.mono (by omega) (by omega)) l

theorem Box.bound {a b i j : Nat} (s : Box f B k a b i j) (h : Law f B k d) :
    b+1 ≤ a + pascal i j := by
  by_cases lt : a < b
  · obtain ⟨t,H,ip,jp,L,R⟩ := s.split h lt
    have l := L.bound h
    have r := R.bound h
    have eq : pascal i j = pascal (i-1) j + pascal i (j-1) := by
      cases i <;> cases j <;> first | omega | simp only [pascal_step,Nat.add_sub_cancel]
    have := H.1
    omega
  have := pascal_pos i j
  omega
termination_by i+j
decreasing_by all_goals omega

theorem Box.full_split (s : Box f B k a b (i+1) (j+1)) (h : Law f B k d)
    (full : b+1 = a + pascal (i+1) (j+1)) :
    ∃ t, Split f B k a b t ∧ Box f B k a (t-1) i (j+1) ∧
      Box f B k t b (i+1) j ∧ t = a + pascal i (j+1) ∧ b+1 = t + pascal (i+1) j := by
  rw [pascal] at full
  have := pascal_pos i (j+1)
  have := pascal_pos (i+1) j
  obtain ⟨t,H,_,_,L,R⟩ := s.split h (by omega)
  have l := L.bound h
  have r := R.bound h
  simp only [Nat.add_sub_cancel] at l r L R
  refine ⟨t,H,L,R,by omega,by omega⟩

theorem central_box (h : Law f B k d) (lo : 2*k ≤ B) (sh : B ≤ 4*k+2) :
    Box f B k k (B-k) d d :=
  ⟨by omega,by omega,by omega,by omega,h.cap _ _,h.cap _ _⟩

-- A prefix with m+1 central entries and a short central span.
theorem short_bound {w M m} (r : Recoverable w (k+d) M k)
    (len : 2*k+m < M) (short : m ≤ 2*k+2) : m+1 ≤ pascal d d := by
  have h := rank_law (supply_of_recoverable r len)
  have := (central_box h (by omega) (by omega)).bound h
  omega

theorem cutoff {w M} (r : Recoverable w (k+d) M k)
    (short : pascal d d ≤ 2*k+2) : M ≤ 2*k + pascal d d := by
  apply Nat.le_of_not_gt
  intro len
  have := short_bound r len short
  omega

end Cuts

#print axioms Cuts.pascal_step
#print axioms Cuts.pascal_pos
#print axioms Cuts.pascal_swap
#print axioms Cuts.pascal_one
#print axioms Cuts.Box.reflect
#print axioms Cuts.Box.split
#print axioms Cuts.Box.bound
#print axioms Cuts.Box.full_split
#print axioms Cuts.central_box
#print axioms Cuts.short_bound
#print axioms Cuts.cutoff
