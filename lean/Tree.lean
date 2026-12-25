import Decoder
namespace Recover
variable {w : Words} {n M k : Nat}
def QuietBit (w : Words) (M k z i : Nat) :=
  ∀ t, z < t → t ≤ z+k → ¬ Witness w M k (t-1) t i
theorem uniqueStep {t u i} (h : Witness w M k (t-1) t i)
    (g : Witness w M k (u-1) u i) (p : 0 < t) (l : t < u) (r : u ≤ t+k) (e : u < M) : False := by
  obtain ⟨b,_,a⟩ := h
  obtain ⟨c,d,f⟩ := g
  have e1 := (a (u-1) (by omega) (by omega)).symm.trans (d (u-1) (by omega) (by omega))
  have e2 := (a u (by omega) (by omega)).symm.trans (f u (by omega) (by omega))
  cases b <;> cases c <;> contradiction

theorem pigeon {l r : List Nat} (nd : l.Nodup) (sub : ∀ i ∈ l, i ∈ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    have ha := sub a (by simp)
    have b := ih (r:=r.erase a) nl (by
      intro i hi
      have e : i ≠ a := by intro E; exact na (E ▸ hi)
      exact (List.mem_erase_of_ne e).mpr (sub i (by simp [hi])))
    have h := List.count_pos_iff.mpr ha
    have hr : r.length > 0 := by cases r <;> simp_all
    rw [List.length_erase_of_mem ha] at b
    rw [List.length_cons]; omega

theorem capacity (s : Separated w n M k) (z : Nat) (e : z+k < M)
    (l : List Nat) (nd : l.Nodup) (bound : ∀ i ∈ l, i < n)
    (quiet : ∀ i ∈ l, QuietBit w M k z i) : l.length + k ≤ n := by
  have grow (m : Nat) (hm : m ≤ k) : ∃ r : List Nat, r.Nodup ∧ r.length = l.length + m ∧
      ∀ i ∈ r, i < n ∧ (i ∈ l ∨ ∃ t, z < t ∧ t ≤ z+m ∧ Witness w M k (t-1) t i) := by
    induction m with
    | zero => exact ⟨l,nd,rfl,fun i hi => ⟨bound i hi,.inl hi⟩⟩
    | succ m ih =>
      obtain ⟨r,h1,h2,h3⟩ := ih (by omega)
      obtain ⟨i,hi,g⟩ := s (z+m+1-1) (z+m+1) (by omega) (by omega)
      refine ⟨i::r,List.nodup_cons.mpr ⟨?_,h1⟩,by rw [List.length_cons,h2]; omega,?_⟩
      · intro h
        rcases (h3 i h).2 with a|⟨t,p,q,u⟩
        · exact quiet i a _ (by omega) (by omega) g
        exact uniqueStep u g (by omega) (by omega) (by omega) (by omega)
      intro j hj
      rcases List.mem_cons.mp hj with rfl|a
      · exact ⟨hi,.inr ⟨_,by omega,by omega,g⟩⟩
      obtain ⟨b,c⟩ := h3 j a
      refine ⟨b,?_⟩
      rcases c with c|⟨t,p,q,u⟩
      · exact .inl c
      exact .inr ⟨t,p,by omega,u⟩
  obtain ⟨r,h1,h2,h3⟩ := grow k (by omega)
  have b := pigeon (r:=List.range n) h1 (fun i hi => List.mem_range.mpr (h3 i hi).1)
  rw [List.length_range,h2] at b; exact b

-- Starts of full fixed windows of opposite colours are > k apart.
def AtBit (w : Words) (k i z : Nat) (b : Bool) := Fixed w i z (z+k) b
theorem space {i x y b c} (a : AtBit w k i x b) (d : AtBit w k i y c)
    (bc : b ≠ c) : x+k < y ∨ y+k < x := by
  by_cases h : x+k < y
  · exact .inl h
  by_cases g : y+k < x
  · exact .inr g
  exact (bc ((a (max x y) (by omega) (by omega)).symm.trans
    (d _ (by omega) (by omega)))).elim

theorem least {P : Nat → Prop} (ex : ∃ x, P x) : ∃ x, P x ∧ ∀ j, P j → x ≤ j := by
  obtain ⟨x,h⟩ := ex
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases g : ∃ j, j < x ∧ P j
    · obtain ⟨j,l,p⟩ := g; exact ih j l p
    exact ⟨x,h,fun j p => Nat.le_of_not_gt fun lt => g ⟨j,lt,p⟩⟩

def Uniform (w : Words) (k i x y : Nat) (b : Bool) :=
  ∀ z, x ≤ z → z ≤ y+k → ∀ c, AtBit w k i z c → c = b

theorem cut {i x y b} (a : AtBit w k i x b) (d : AtBit w k i (y+k) (!b))
    (xy : x ≤ y) (short : y ≤ x+2*k+2) :
    ∃ h, x < h ∧ h ≤ y ∧ Uniform w k i x (h-1) b ∧ Uniform w k i h y (!b) := by
  obtain ⟨p,⟨xp,hp⟩,minp⟩ := least (P:=fun z => x ≤ z ∧ AtBit w k i z (!b)) ⟨y+k,by omega,d⟩
  have e : b ≠ (!b) := by cases b <;> decide
  have := space a hp e
  have py := minp (y+k) ⟨by omega,d⟩
  refine ⟨p-k,by omega,by omega,?_,?_⟩
  · intro z l r c f
    by_cases g : c = b
    · exact g
    have u : c = (!b) := by cases b <;> cases c <;> simp_all
    have := minp z ⟨l, u ▸ f⟩; omega
  intro z l r c f
  by_cases g : c = (!b)
  · exact g
  have := space f hp g
  have := space f d g
  omega

theorem fixedPair {i x y} (e : y+2*k < M) (a : Witness w M k (x+k) (y+k) i) :
    ∃ b, AtBit w k i x b ∧ AtBit w k i (y+k) (!b) := by
  obtain ⟨b,l,r⟩ := a
  rw [Nat.add_sub_cancel] at l
  rw [Nat.min_eq_right (by omega)] at r
  exact ⟨b,l,r⟩

theorem noPair {i x y b u v} (a : Uniform w k i x y b) (e : y+2*k < M)
    (l : x ≤ u) (uv : u < v) (r : v ≤ y) :
    ¬ Witness w M k (u+k) (v+k) i := by
  intro g
  obtain ⟨c,h,j⟩ := fixedPair (by omega) g
  have := a u l (by omega) _ h
  have := a (v+k) (by omega) (by omega) _ j
  cases c <;> simp_all

theorem quietLeft {i x y b z} (a : Uniform w k i x y b) (f : AtBit w k i x b)
    (e : y+2*k < M) (l : x ≤ z) (r : z ≤ y) : QuietBit w M k z i := by
  intro t p q g
  obtain ⟨c,h,j⟩ := g
  have u : AtBit w k i t (!c) := by rw [Nat.min_eq_right (by omega)] at j; exact j
  have eq := a t (by omega) (by omega) _ u
  have eq' : c = b := by
    by_cases v : t ≤ x+k
    · exact (h (t-1) (by omega) (by omega)).symm.trans (f _ (by omega) (by omega))
    apply a (t-1-k) (by omega) (by omega)
    unfold AtBit; rw [Nat.sub_add_cancel (by omega)]; exact h
  cases c <;> simp_all

theorem quietRight {i x y b z} (a : Uniform w k i x y b) (f : AtBit w k i (y+k) b)
    (e : y+2*k < M) (l : x ≤ z) (r : z ≤ y) : QuietBit w M k (z+k) i := by
  intro t p q g
  obtain ⟨c,h,j⟩ := g
  have eq := a (t-1-k) (by omega) (by omega) c (by
    unfold AtBit; rw [Nat.sub_add_cancel (by omega)]; exact h)
  have eq' : (!c) = b := by
    by_cases v : y+k < t
    · exact (j t (by omega) (by omega)).symm.trans (f _ (by omega) (by omega))
    apply a t (by omega) (by omega)
    rw [Nat.min_eq_right (by omega)] at j; exact j
  cases c <;> simp_all

-- Pascal recurrence for (a+b choose a).
def bin : Nat → Nat → Nat
  | 0,_ => 1
  | _+1,0 => 1
  | a+1,b+1 => bin a (b+1) + bin (a+1) b

theorem positive (a b : Nat) : 0 < bin a b := by
  induction a generalizing b with
  | zero => simp [bin]
  | succ a ih =>
    cases b with
    | zero => simp [bin]
    | succ b => rw [bin]; have := ih (b+1); omega

structure Path (w : Words) (n M k x y off : Nat) (s : List Nat) : Prop where
  nd : s.Nodup
  bound : ∀ i ∈ s, i < n
  quiet : ∀ i ∈ s, ∀ z, x ≤ z → z ≤ y → QuietBit w M k (z+off) i
  used : ∀ i ∈ s, ∀ u v, x ≤ u → u < v → v ≤ y → ¬ Witness w M k (u+k) (v+k) i

theorem Path.restrict {x y off s u v} (p : Path w n M k x y off s)
    (a : x ≤ u) (b : v ≤ y) : Path w n M k u v off s :=
  ⟨p.nd,p.bound,fun i h z l r => p.quiet i h z (by omega) (by omega),
   fun i h j t l lt r => p.used i h j t (by omega) lt (by omega)⟩

theorem Path.add {x y off s i b} (p : Path w n M k x y off s)
    (e : y+2*k < M) (hi : i < n) (ne : i ∉ s)
    (a : Uniform w k i x y b) (q : ∀ z, x ≤ z → z ≤ y → QuietBit w M k (z+off) i) :
    Path w n M k x y off (i::s) := by
  refine ⟨List.nodup_cons.mpr ⟨ne,p.nd⟩,?_,?_,?_⟩
  · intro j h; rcases List.mem_cons.mp h with rfl|g
    · exact hi
    exact p.bound _ g
  · intro j h; rcases List.mem_cons.mp h with rfl|g
    · exact q
    exact p.quiet _ g
  intro j h; rcases List.mem_cons.mp h with rfl|g
  · exact fun _ _ l lt r => noPair a e l lt r
  exact p.used _ g

theorem tree (s : Separated w n M k) {x y : Nat} (xy : x ≤ y)
    (e : y+2*k < M) (short : y ≤ x+2*k+2)
    {L R : List Nat} (l : Path w n M k x y 0 L) (r : Path w n M k x y k R)
    {a b : Nat} (al : a + L.length + k = n) (br : b + R.length + k = n) :
    y+1 ≤ x + bin a b := by
  by_cases h : x = y
  · have := positive a b; omega
  obtain ⟨i,hi,wi⟩ := s (x+k) (y+k) (by omega) (by omega)
  obtain ⟨c,f,g⟩ := fixedPair e wi
  obtain ⟨m,lm,mr,u,v⟩ := cut f g xy short
  have pl : Path w n M k x (m-1) 0 (i::L) :=
    (l.restrict (by omega) (by omega)).add (by omega) hi
      (fun hl => l.used i hl x y (by omega) (by omega) (by omega) wi)
      u (fun z p q => quietLeft u f (by omega) p q)
  have pr : Path w n M k m y k (i::R) :=
    (r.restrict (by omega) (by omega)).add e hi
      (fun hr => r.used i hr x y (by omega) (by omega) (by omega) wi)
      v (fun z p q => quietRight v g e p q)
  have cl := capacity s x (by omega) _ pl.nd pl.bound (fun _ hi => pl.quiet _ hi x (by omega) (by omega))
  have cr := capacity s (y+k) (by omega) _ pr.nd pr.bound (fun _ hi => pr.quiet _ hi y (by omega) (by omega))
  rw [List.length_cons] at cl cr
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have left := tree s (by omega) (by omega) (by omega) pl (r.restrict (by omega) (by omega))
        (a:=a) (by rw [List.length_cons]; omega) br
      have right := tree s (by omega) e (by omega) (l.restrict (by omega) (by omega)) pr
        al (b:=b) (by rw [List.length_cons]; omega)
      rw [bin]; omega
termination_by y-x
decreasing_by all_goals omega

theorem shortUpper {d} (h : Recoverable w (k+d) M k) (short : bin d d ≤ 2*k+2) :
    M ≤ 2*k + bin d d := by
  apply Nat.le_of_not_gt
  intro e
  have empty (off) : Path w (k+d) M k 0 (bin d d) off [] :=
    ⟨by simp,by simp,by simp,by simp⟩
  have := tree (separate h) (by omega) (by omega) (by omega) (empty 0) (empty k)
    (a:=d) (b:=d) (by simp; omega) (by simp; omega)
  omega

theorem upper3 {k M w} (hk : 9 ≤ k) (h : Recoverable w (k+3) M k) :
    M ≤ 2*k+20 := by
  have e : bin 3 3 = 20 := by simp [bin]
  simpa only [e] using shortUpper h (by omega)
#print axioms shortUpper
#print axioms upper3
end Recover

-- Reports for the named results.
#print axioms Recover.uniqueStep
#print axioms Recover.pigeon
#print axioms Recover.capacity
#print axioms Recover.space
#print axioms Recover.least
#print axioms Recover.cut
#print axioms Recover.fixedPair
#print axioms Recover.noPair
#print axioms Recover.quietLeft
#print axioms Recover.quietRight
#print axioms Recover.positive
#print axioms Recover.Path.restrict
#print axioms Recover.Path.add
#print axioms Recover.tree
