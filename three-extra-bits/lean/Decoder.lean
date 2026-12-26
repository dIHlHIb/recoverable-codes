import Std
namespace Recover
-- Zero-based positions and coordinates, restricted to M and n below.
abbrev Words := Nat → Nat → Bool
def Fixed (w : Words) (i l r : Nat) (b : Bool) :=
  ∀ j, l ≤ j → j ≤ r → w j i = b
def Face (w : Words) (n l r : Nat) (u : Nat → Bool) :=
  ∀ i, i < n → ∀ b, Fixed w i l r b → u i = b
def Recoverable (w : Words) (n M k : Nat) :=
  ∃ D : (Nat → Bool) → Nat, (∀ u, D u < M) ∧
    ∀ l r, l ≤ r → r < M → r ≤ l+k → ∀ u, Face w n l r u → l ≤ D u ∧ D u ≤ r

def Witness (w : Words) (M k x y i : Nat) :=
  ∃ b, Fixed w i (x-k) x b ∧ Fixed w i y (min (M-1) (y+k)) (!b)
def Separated (w : Words) (n M k : Nat) :=
  ∀ x y, x < y → y < M → ∃ i, i < n ∧ Witness w M k x y i

theorem greatest {P : Nat → Prop} {m : Nat} (b : ∀ i, P i → i ≤ m) (a : P 0) :
    ∃ i, P i ∧ ∀ j, P j → j ≤ i := by
  induction m with
  | zero => exact ⟨0,a,b⟩
  | succ m ih =>
    by_cases h : P (m+1)
    · exact ⟨_,h,b⟩
    exact ih (by intro i hi; have := b i hi; have : i ≠ m+1 := by intro e; exact h (e ▸ hi)
                 omega)

theorem decode {w n M k} (pos : 0 < M) (s : Separated w n M k) : Recoverable w n M k := by
  let P := fun (u : Nat → Bool) l => l = 0 ∨ ∃ r, l ≤ r ∧ r < M ∧ r ≤ l+k ∧ Face w n l r u
  have bound (u i) (h : P u i) : i < M := by
    rcases h with h|⟨r,l,r',_⟩ <;> omega
  have ex (u) := greatest (P:=P u) (m:=M) (fun i h => Nat.le_of_lt (bound u i h)) (.inl rfl)
  let D := fun u => Classical.choose (ex u)
  have good (u) : P u (D u) ∧ ∀ j, P u j → j ≤ D u := Classical.choose_spec (ex u)
  refine ⟨D,fun u => bound u _ (good u).1,?_⟩
  intro l r lr rm rk u hu
  refine ⟨(good u).2 l (.inr ⟨r,lr,rm,rk,hu⟩),Nat.le_of_not_gt ?_⟩
  intro h
  rcases (good u).1 with e|⟨v,dv,vm,vk,hv⟩
  · omega
  obtain ⟨i,hi,b,f,g⟩ := s r (D u) h (by omega)
  have a := hu i hi b (by intro j hj h'; exact f j (by omega) h')
  have c := hv i hi (!b) (by intro j hj h'; exact g j hj (by omega))
  cases b <;> simp_all

theorem separate {w n M k} (d : Recoverable w n M k) : Separated w n M k := by
  classical
  obtain ⟨D,_,hd⟩ := d
  intro x y xy ym
  apply Classical.byContradiction
  intro h
  let u := fun i => if Fixed w i (x-k) x (w x i) then w x i else w y i
  have a : Face w n (x-k) x u := by
    intro i _ b hb
    have e := hb x (by omega) (by omega)
    unfold u
    rw [if_pos (by rw [e]; exact hb), e]
  have c : Face w n y (min (M-1) (y+k)) u := by
    intro i hi b hb
    unfold u; split
    next f =>
      cases e : w x i
      · cases b
        · rfl
        rw [e] at f; exact (h ⟨i,hi,false,f,hb⟩).elim
      cases b
      · rw [e] at f; exact (h ⟨i,hi,true,f,hb⟩).elim
      rfl
    exact hb y (by omega) (by omega)
  have := hd _ _ (by omega) (by omega) (by omega) u a
  have := hd y (min (M-1) (y+k)) (by omega) (by omega) (by omega) u c
  omega

theorem criterion {w n M k} (pos : 0 < M) :
    Recoverable w n M k ↔ Separated w n M k := ⟨separate,decode pos⟩

def constantOn (w : Words) (i l r : Nat) (b : Bool) :=
  (List.range (r+1)).all fun j => decide (j < l) || (w j i == b)
theorem fixedOf {w i l r b} (h : constantOn w i l r b = true) : Fixed w i l r b := by
  intro j lj jr
  have e := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  exact e.resolve_left (by omega)

def check (w : Words) (n M k : Nat) :=
  (List.range M).all fun y => (List.range y).all fun x =>
    (List.range n).any fun i =>
      constantOn w i (x-k) x (w x i) && constantOn w i y (min (M-1) (y+k)) (!(w x i))
theorem sound {w n M k} (pos : 0 < M) (h : check w n M k = true) : Recoverable w n M k := by
  apply decode pos
  intro x y xy ym
  obtain ⟨i,hi,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h y (List.mem_range.mpr ym)) x (List.mem_range.mpr xy))
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
  exact ⟨i,List.mem_range.mp hi,_,fixedOf a,fixedOf b⟩

def walk (flips : List Nat) : Words :=
  fun j i => decide ((flips.take j).count i % 2 = 1)
#print axioms criterion
#print axioms sound
end Recover

-- Reports for the remaining results.
#print axioms Recover.greatest
#print axioms Recover.decode
#print axioms Recover.separate
#print axioms Recover.fixedOf
