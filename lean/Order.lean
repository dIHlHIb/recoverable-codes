import Tree
namespace Recover

theorem edges (a b : Nat) (ha : 0 < a) (hb : 0 < b) : a+b ≤ bin a b := by
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    induction b with
    | zero => omega
    | succ b jh =>
      rw [bin]
      have := positive a (b+1)
      have := positive (a+1) b
      by_cases u : a = 0
      · by_cases v : b = 0
        · omega
        have := jh (by omega); omega
      have := ih (b+1) (by omega) (by omega); omega

theorem oneR (a : Nat) : bin a 1 = a+1 := by
  induction a with
  | zero => simp [bin]
  | succ a ih => rw [bin,ih,bin]

theorem oneL (a : Nat) : bin 1 a = a+1 := by
  induction a with
  | zero => simp [bin]
  | succ a ih => rw [bin,ih,bin]; omega

theorem reflect (a b : Nat) : bin a b = bin b a := by
  induction a generalizing b with
  | zero => cases b <;> simp [bin]
  | succ a ih =>
    induction b with
    | zero => simp [bin]
    | succ b jh => rw [bin, show bin (b+1) (a+1) = bin b (a+1) + bin (b+1) a by rw [bin], ih (b+1), jh,Nat.add_comm]

-- One-based preorder rank of the internal node cutting just before j.
-- On the final (a,1) comb all left endpoints agree, so break ties
-- by increasing cut. This keeps the rightmost a ranks in place.
def front : Nat → Nat → Nat → Nat
  | 0, _, j => j
  | _+1, 0, j => j
  | _+1, 1, j => j
  | a+1,b+2,j =>
    let l := bin a (b+2)
    if j < l then 1 + front a (b+2) j
    else if j = l then 1 else l + front (a+1) (b+1) (j-l)

theorem splitF (a b j : Nat) (hb : 2 ≤ b) :
    front (a+1) b j =
      if j < bin a b then 1 + front a b j
      else if j = bin a b then 1 else bin a b + front (a+1) (b-1) (j-bin a b) := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hb
  rw [hv,Nat.add_comm 2 v,front]; rfl

theorem onto (a b r : Nat) (pr : 0 < r) (hr : r < bin a b) :
    ∃ j, 0 < j ∧ j < bin a b ∧ front a b j = r ∧
      (bin a b ≤ j+a → j = r) := by
  induction a generalizing b r with
  | zero => rw [bin] at hr; omega
  | succ a ih =>
    induction b generalizing r with
    | zero => rw [bin] at hr; omega
    | succ b jh =>
      by_cases hb : b = 0
      · subst b; exact ⟨r,pr,hr,by rw [front],fun _ => rfl⟩
      have bound := edges (a+1) b (by omega) (by omega)
      have lp := positive a (b+1)
      rw [bin] at hr ⊢
      by_cases e : r = 1
      · refine ⟨bin a (b+1),lp,by omega,?_,by omega⟩
        rw [splitF a _ _ (by omega),if_neg (by omega),if_pos rfl,e]
      by_cases c : r ≤ bin a (b+1)
      · obtain ⟨j,p,q,z,_⟩ := ih (b+1) (r-1) (by omega) (by omega)
        refine ⟨j,p,by omega,?_,by omega⟩
        rw [splitF a _ _ (by omega),if_pos q,z]; omega
      obtain ⟨j,p,q,z,t⟩ := jh (r-bin a (b+1)) (by omega) (by omega)
      refine ⟨bin a (b+1)+j,by omega,by omega,?_,?_⟩
      · rw [splitF a _ _ (by omega),if_neg (by omega),if_neg (by omega),
          Nat.add_sub_cancel_left,Nat.add_sub_cancel,z]; omega
      intro g; have := t (by omega); omega

-- The cut of the first divergence. The last two implications control
-- a coordinate used twice in the centre.
theorem divide (a b x y : Nat) (xy : x < y) (hy : y < bin a b) :
    ∃ j, x < j ∧ j ≤ y ∧ front a b j ≤ x+a ∧
      front b a (bin a b-j) + y ≤ bin a b-1+b ∧
      (j ≤ b → y ≤ b) ∧ (bin a b ≤ j+a → bin a b ≤ x+1+a) := by
  induction a generalizing b x y with
  | zero => rw [bin] at hy; omega
  | succ a ih =>
    induction b generalizing x y with
    | zero => rw [bin] at hy; omega
    | succ b jh =>
      let l := bin a (b+1)
      let r := bin (a+1) b
      have eq : bin (a+1) (b+1) = l+r := by rw [bin]
      have ref : bin b (a+1) = r := reflect _ _
      have lp : 0 < l := positive _ _
      have rp : 0 < r := positive _ _
      have al : 0 < a → a+(b+1) ≤ l := fun h => edges _ _ h (by omega)
      have br : 0 < b → a+1+b ≤ r := fun h => edges _ _ (by omega) h
      have az : a = 0 → l = 1 := by intro e; simp [l,e,bin]
      have bz : b = 0 → r = 1 := by intro e; simp [r,e,bin]
      by_cases left : y < l
      · obtain ⟨j,u,v,f,g,t,o⟩ := ih (b+1) x y xy left
        change front (b+1) a (l-j)+y ≤ l-1+(b+1) at g
        refine ⟨j,u,v,?_,?_,t,?_⟩
        · by_cases e : b = 0
          · subst b; rw [front]; have : l = a+1 := oneR _; omega
          rw [splitF a _ _ (by omega),if_pos (show j < l by omega)]; omega
        · rw [splitF b _ _ (by omega),ref,if_neg (by omega),if_neg (by omega),
            show bin (a+1) (b+1)-j-r = l-j by omega, Nat.add_sub_cancel]
          omega
        change l ≤ j+a → l ≤ x+1+a at o
        intro; omega
      by_cases right : l ≤ x
      · obtain ⟨j,u,v,f,g,t,o⟩ := jh (x-l) (y-l) (by omega) (by omega)
        change front b (a+1) (r-j)+(y-l) ≤ r-1+b at g
        refine ⟨l+j,by omega,by omega,?_,?_,?_,?_⟩
        · rw [splitF a _ _ (by omega),if_neg (show ¬ l+j < l by omega),
            if_neg (show l+j ≠ l by omega), Nat.add_sub_cancel_left,Nat.add_sub_cancel]
          omega
        · by_cases e : a = 0
          · subst a; rw [front]; have : r = b+1 := oneL _; omega
          rw [splitF b _ _ (by omega),ref,if_pos (by omega),
            show bin (a+1) (b+1)-(l+j) = r-j by omega]; omega
        · intro; omega
        change r ≤ j+(a+1) → r ≤ (x-l)+1+(a+1) at o
        intro; omega
      refine ⟨l,by omega,by omega,?_,?_,?_,?_⟩
      · by_cases e : b = 0
        · subst b; rw [front]; have : l = a+1 := oneR _; omega
        rw [splitF a _ _ (by omega),if_neg (show ¬l < l by omega),if_pos rfl]; omega
      · by_cases e : a = 0
        · subst a; rw [front]; have : r = b+1 := oneL _; omega
        rw [splitF b _ _ (by omega),ref,if_neg (by omega),if_pos (by omega)]; omega
      · intro e
        by_cases u : a = 0
        · subst a; rw [oneL] at hy; omega
        omega
      intro e
      by_cases u : b = 0
      · subst b; rw [oneR]; omega
      omega
end Recover

-- Reports for the named results.
#print axioms Recover.edges
#print axioms Recover.oneR
#print axioms Recover.oneL
#print axioms Recover.reflect
#print axioms Recover.splitF
#print axioms Recover.onto
#print axioms Recover.divide
