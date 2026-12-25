import Tree
namespace Recover.Skew
abbrev Col := Nat → Int
def mul (f g : Col) : Col := fun i => f i * g i
def one : Col := fun _ => 1
def scale (z : Int) (f : Col) : Col := fun i => z * f i
def add (f g : Col) : Col := fun i => f i + g i

inductive Span (l : List Col) : Col → Prop where
  | zero : Span l (fun _ => 0)
  | basic {f} : f ∈ l → Span l f
  | sum {f g} : Span l f → Span l g → Span l (add f g)
  | times (z : Int) {f} : Span l f → Span l (scale z f)

variable {l r : List Col} {f g : Col}
theorem pivot (h : Span l f) (i : Nat) (ne : f i ≠ 0) : ∃ u ∈ l, u i ≠ 0 := by
  induction h with
  | zero => exact (ne rfl).elim
  | basic m => exact ⟨_,m,ne⟩
  | @sum a b _ _ ha hb =>
    by_cases e : a i = 0
    · apply hb; intro g; exact ne (by simp [add,e,g])
    exact ha e
  | times z _ ih => apply ih; intro e; exact ne (by simp [scale,e])

def elim (u : Col) (i : Nat) (f : Col) : Col := fun j => u i*f j - f i*u j

theorem reduce (i : Nat) (u : Col) (h : Span l f)
    (cover : ∀ a ∈ l, a = u ∨ a ∈ r) : Span (r.map (elim u i)) (elim u i f) := by
  induction h with
  | zero =>
    rw [show elim u i (fun _ => 0) = (fun _ => 0) by funext; simp [elim]]
    exact .zero
  | @basic a ha =>
    rcases cover a ha with e|e
    · subst a; rw [show elim u i u = (fun _ => 0) by funext; simp [elim]]; exact .zero
    exact .basic (List.mem_map.mpr ⟨a,e,rfl⟩)
  | @sum a b _ _ ha hb =>
    rw [show elim u i (add a b) = add (elim u i a) (elim u i b) by
      funext j; simp only [elim,add,Int.mul_add,Int.add_mul]; omega]
    exact .sum ha hb
  | @times z a _ ha =>
    rw [show elim u i (scale z a) = scale z (elim u i a) by
      funext j; simp only [elim,scale,Int.mul_sub]
      congr 1 <;> ac_rfl]
    exact .times _ ha

-- Triangular independence, eliminating without division over the integers.
theorem rank (i m : Nat) (h : ∀ j, i ≤ j → j < i+m →
    ∃ f, Span l f ∧ f j ≠ 0 ∧ ∀ k, i ≤ k → k < j → f k = 0) : m ≤ l.length := by
  induction m generalizing i l with
  | zero => omega
  | succ m ih =>
    obtain ⟨f,hf,ne,_⟩ := h i (by omega) (by omega)
    obtain ⟨u,hu,nu⟩ := pivot hf i ne
    obtain ⟨a,b,e⟩ := List.append_of_mem hu
    have t := ih (l:=(a++b).map (elim u i)) (i+1) (by
      intro j p q
      obtain ⟨g,hg,ng,hz⟩ := h j (by omega) (by omega)
      have z := hz i (by omega) (by omega)
      refine ⟨elim u i g,reduce i u hg ?_,?_,?_⟩
      · intro x hx; rw [e] at hx
        simp only [List.mem_append,List.mem_cons] at hx ⊢
        exact hx.elim (fun c => .inr (.inl c)) (fun c => c.elim .inl (fun d => .inr (.inr d)))
      · simpa [elim,z] using Int.mul_ne_zero nu ng
      intro k h1 h2; simp [elim,z,hz k (by omega) h2])
    rw [List.length_map,List.length_append] at t
    rw [e,List.length_append,List.length_cons]; omega

-- Homogeneous monomials of degree b in a+1 coefficient functions.
def basis : Nat → Nat → (Nat → Col) → List Col
  | _,0,_ => [one]
  | 0,b+1,c => (basis 0 b c).map (mul (c 0))
  | a+1,b+1,c => (basis (a+1) b c).map (mul (c 0)) ++
      basis a (b+1) (fun i => c (i+1))

theorem size (a b : Nat) (c) : (basis a b c).length = bin a b := by
  induction a generalizing b c with
  | zero =>
    induction b with
    | zero => simp [basis,bin]
    | succ b h => rw [basis,List.length_map,h,bin,bin]
  | succ a ih =>
    induction b generalizing c with
    | zero => rw [basis,bin]; rfl
    | succ b jh => rw [basis,List.length_append,List.length_map,ih,jh,bin,Nat.add_comm]

theorem includeTail (a b : Nat) (c : Nat → Col)
    (h : f ∈ basis a b (fun i => c (i+1))) : f ∈ basis (a+1) b c := by
  cases b with
  | zero => rw [basis] at h ⊢; exact h
  | succ b => rw [basis]; exact List.mem_append.mpr (.inr h)

theorem insert (a b i : Nat) (le : i ≤ a) (c : Nat → Col) (h : f ∈ basis a b c) :
    mul (c i) f ∈ basis a (b+1) c := by
  induction a generalizing b i c f with
  | zero =>
    have : i = 0 := by omega
    subst i; rw [basis]; exact List.mem_map.mpr ⟨_,h,rfl⟩
  | succ a ih =>
    induction b generalizing f with
    | zero =>
      cases i with
      | zero => rw [basis]; exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,h,rfl⟩))
      | succ i =>
        apply includeTail
        exact ih 0 i (by omega) (fun j => c (j+1)) (by rw [basis] at h ⊢; exact h)
    | succ b jh =>
      rw [basis]
      cases i with
      | zero => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,h,rfl⟩))
      | succ i =>
        rw [basis] at h
        rcases List.mem_append.mp h with m|m
        · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
          exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,jh hv,
            by funext; simp only [mul]; ac_rfl⟩))
        exact List.mem_append.mpr (.inr (ih _ i (by omega) _ m))

-- Reports for the named results.
#print axioms Recover.Skew.pivot
#print axioms Recover.Skew.reduce
#print axioms Recover.Skew.rank
#print axioms Recover.Skew.size
#print axioms Recover.Skew.includeTail
#print axioms Recover.Skew.insert
