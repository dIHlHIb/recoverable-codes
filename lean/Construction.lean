import Order
namespace Recover

-- m = T-1, n = k+d. Physical coordinate i is numbered from 1.
-- In a reused coordinate the central cuts are i and i+n.
-- Positions of the two tails are 1..k and k+m+1..2k+m.
-- Initial symbols are chosen independently, so a discarded first
-- flip is represented by time zero.
def L (d i : Nat) := front d d i - d
def R (d k m i : Nat) := 2*k+m+1+d-front d d (m+1-i)
def column (d k m i j : Nat) : Bool :=
  if m < i then decide (i-d ≤ j ∧ j < k+i)
  else if j < L d i then true
  else if j < k+i then false
  else if i+(k+d) ≤ m then
    if j < k+(i+(k+d)) then true else decide (R d k m (i+(k+d)) ≤ j)
  else decide (j < R d k m i)
def construction (d k m : Nat) : Words := fun j i => column d k m (i+1) j

structure Params (d k m : Nat) : Prop where
  dp : 0 < d
  kp : 0 < k
  size : bin d d = m+1
  lower : d ≤ m
  space : m ≤ k+2*d

variable {d k m : Nat}
theorem times (h : Params d k m) (i : Nat) (hi : 0 < i) (im : i ≤ m) :
    L d i < i ∧ 2*k+i < R d k m i := by
  obtain ⟨_,_,e,_,_⟩ := h
  obtain ⟨j,l,r,p,q,_⟩ := divide d d (i-1) i (by omega) (by omega)
  have z : j = i := by omega
  subst j
  unfold L R; rw [e] at q; omega

theorem tailRank (h : Params d k m) (s : Nat) (sp : 0 < s) (sk : s ≤ k)
    (sm : s+d ≤ m) :
    ∃ i, 0 < i ∧ i ≤ m ∧ i ≤ k+d ∧ front d d i = s+d := by
  obtain ⟨_,_,e,_,_⟩ := h
  obtain ⟨i,p,q,u,v⟩ := onto d d (s+d) (by omega) (by omega)
  exact ⟨i,p,by omega,by omega,u⟩

theorem leftTail (h : Params d k m) (s : Nat) (sp : 0 < s) (sk : s ≤ k) :
    ∃ i, 0 < i ∧ i ≤ k+d ∧ ∃ b,
      (∀ j, j < s → column d k m i j = b) ∧
      ∀ j, s ≤ j → j ≤ s+k → column d k m i j = !b := by
  by_cases sm : s+d ≤ m
  · obtain ⟨i,p,q,c,u⟩ := tailRank h s sp sk sm
    have e : L d i = s := by unfold L; omega
    have := (times h i p q).1
    refine ⟨i,p,c,true,?_,?_⟩
    · intro j l; rw [column,if_neg (by omega),if_pos (by omega)]
    intro j l r
    rw [column,if_neg (by omega),if_neg (by omega),if_pos (by omega)]; rfl
  have := h.dp
  refine ⟨s+d,by omega,by omega,false,?_,?_⟩
  all_goals intro j l; rw [column,if_pos (by omega)]; simp; omega

theorem rightTail (h : Params d k m) (s : Nat) (sp : 0 < s) (sk : s ≤ k) :
    ∃ i, 0 < i ∧ i ≤ k+d ∧ ∃ b,
      (∀ j, k+m-s ≤ j → j ≤ 2*k+m-s → column d k m i j = b) ∧
      ∀ j, 2*k+m-s < j → column d k m i j = !b := by
  have hm := h.space
  have hk := h.kp
  by_cases sm : s+d ≤ m
  · obtain ⟨t,p,q,c,u⟩ := tailRank h s sp sk sm
    let a := m+1-t
    have pa : 0 < a := by unfold a; omega
    have am : a ≤ m := by unfold a; omega
    have after : m < a+(k+d) := by unfold a; omega
    have e : R d k m a = 2*k+m+1-s := by
      unfold R; rw [show m+1-a=t by unfold a; omega,u]; omega
    have z := (times h a pa am).2
    by_cases single : a ≤ k+d
    · have := (times h a pa am).1
      refine ⟨a,pa,single,true,?_,?_⟩
      · intro j l r
        rw [column,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
        simp; omega
      intro j l
      rw [column,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      simp; omega
    let i := a-(k+d)
    have pi : 0 < i := by unfold i; omega
    have ai : i+(k+d) = a := by unfold i; omega
    have := (times h i pi (by omega)).1
    refine ⟨i,pi,by omega,false,?_,?_⟩
    · intro j l r
      rw [column,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
          if_neg (by omega),ai]
      simp; omega
    intro j l
    rw [column,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
        if_neg (by omega),ai]
    simp; omega
  have := h.dp
  refine ⟨k+m+1-s,by omega,by omega,true,?_,?_⟩
  · intro j l r; rw [column,if_pos (by omega)]; simp; omega
  intro j l; rw [column,if_pos (by omega)]; simp; omega

theorem middle (h : Params d k m) (x y : Nat) (xy : x < y) (ym : y ≤ m) :
    ∃ i, 0 < i ∧ i ≤ k+d ∧ ∃ b,
      (∀ j, x ≤ j → j ≤ k+x → column d k m i j = b) ∧
      ∀ j, k+y ≤ j → j ≤ 2*k+y → column d k m i j = !b := by
  have hm := h.space
  have e := h.size
  have kp := h.kp
  obtain ⟨a,p,q,u,v,w,z⟩ := divide d d x y xy (by omega)
  rw [e] at v z
  have l : L d a ≤ x := by unfold L; omega
  have r : 2*k+y < R d k m a := by unfold R; omega
  by_cases first : a ≤ k+d
  · refine ⟨a,by omega,first,false,?_,?_⟩
    · intro j jl jr
      rw [column,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    intro j jl jr
    rw [column,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    split
    · rw [if_pos (by omega)]; rfl
    simp; omega
  let i := a-(k+d)
  have pi : 0 < i := by unfold i; omega
  have ai : i+(k+d) = a := by unfold i; omega
  have := (times h i pi (by omega)).1
  refine ⟨i,pi,by omega,true,?_,?_⟩
  · intro j jl jr
    rw [column,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
        if_pos (by omega)]
  intro j jl jr
  rw [column,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
      if_neg (by omega),ai]
  simp; omega

theorem built (h : Params d k m) :
    Recoverable (construction d k m) (k+d) (2*k+m+1) k := by
  apply decode (by omega)
  intro x y xy ym
  by_cases left : y ≤ k
  · obtain ⟨i,p,q,b,u,v⟩ := leftTail h y (by omega) left
    refine ⟨i-1,by omega,b,?_,?_⟩
    · intro j jl jr; rw [construction,show i-1+1=i by omega]; exact u j (by omega)
    intro j jl jr; rw [construction,show i-1+1=i by omega]; exact v j jl (by omega)
  by_cases right : k+m ≤ x
  · obtain ⟨i,p,q,b,u,v⟩ := rightTail h (2*k+m-x) (by omega) (by omega)
    refine ⟨i-1,by omega,b,?_,?_⟩
    · intro j jl jr; rw [construction,show i-1+1=i by omega]; exact u j (by omega) (by omega)
    intro j jl jr; rw [construction,show i-1+1=i by omega]; exact v j (by omega)
  have := h.dp
  have := h.lower
  obtain ⟨i,p,q,b,u,v⟩ := middle h (x-k) (min (y-k) m) (by omega) (by omega)
  refine ⟨i-1,by omega,b,?_,?_⟩
  · intro j jl jr; rw [construction,show i-1+1=i by omega]; exact u j jl (by omega)
  intro j jl jr; rw [construction,show i-1+1=i by omega]; exact v j (by omega) (by omega)
#print axioms built
end Recover

-- Reports for the named results.
#print axioms Recover.times
#print axioms Recover.tailRank
#print axioms Recover.leftTail
#print axioms Recover.rightTail
#print axioms Recover.middle
