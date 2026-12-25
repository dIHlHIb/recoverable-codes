import Span
namespace Recover.Skew

def eval (c : Nat → Int) (z : Int) : Nat → Int
  | 0 => c 0
  | n+1 => eval c z n + c (n+1)*z^(n+1)

theorem es (c : Nat → Int) (z : Int) (j : Nat) : eval c z (j+1) = eval c z j + c (j+1)*z^(j+1) := rfl
def extend (a : Int) (c : Nat → Int) : Nat → Int
  | 0 => -(a*c 0)
  | j+1 => c j - a*c (j+1)

theorem step (a z : Int) (c : Nat → Int) (n : Nat) :
    eval (extend a c) z (n+1) = z*eval c z n - a*eval c z (n+1) := by
  induction n with
  | zero =>
    simp only [eval,extend,Int.pow_succ,Int.pow_zero,Int.one_mul,Int.sub_mul,Int.mul_add,Int.mul_assoc]
    rw [Int.mul_comm z]; omega
  | succ n ih =>
    rw [eval,ih,extend,Int.sub_mul,
        show c (n+1)*z^(n+2) = z*(c (n+1)*z^(n+1)) by rw [Int.pow_succ]; ac_rfl,
        Int.mul_assoc a]
    rw [es c z (n+1),Int.mul_add a,es c z n,Int.mul_add z]
    omega

-- Build a degree at most d polynomial with precisely the listed roots.
theorem roots (d : Nat) (l : List Int) (h : l.length ≤ d) :
    ∃ c : Nat → Int, (∀ j, d < j → c j = 0) ∧ ∀ z, eval c z d = 0 ↔ z ∈ l := by
  induction d generalizing l with
  | zero =>
    cases l with
    | nil => exact ⟨fun i => if i=0 then 1 else 0,by simp [eval]; intros; omega⟩
    | cons => simp at h
  | succ d ih =>
    cases l with
    | nil =>
      obtain ⟨c,u,v⟩ := ih [] (by simp)
      exact ⟨c,fun j e => u j (by omega),fun z => by rw [eval,u _ (by omega),Int.zero_mul,Int.add_zero]; exact v z⟩
    | cons a l =>
      rw [List.length_cons] at h
      obtain ⟨c,u,v⟩ := ih l (by omega)
      refine ⟨extend a c,?_,?_⟩
      · intro j e; cases j with
        | zero => omega
        | succ j => rw [extend,u _ (by omega),u (j+1) (by omega)]; simp
      intro z
      rw [step,es c z d,u _ (by omega),Int.zero_mul,Int.add_zero,
          ← Int.sub_mul,Int.mul_eq_zero,Int.sub_eq_zero,v,List.mem_cons]

variable {l r : List Col} {f g : Col}
theorem distribute (h : Span l f) (p : ∀ a ∈ l, Span r (mul g a)) :
    Span r (mul g f) := by
  induction h with
  | zero =>
    rw [show mul g (fun _ => 0) = (fun _ => 0) by funext; simp [mul]]
    exact .zero
  | basic m => exact p _ m
  | @sum a b _ _ ha hb =>
    rw [show mul g (add a b) = add (mul g a) (mul g b) by funext; simp [add,mul,Int.mul_add]]
    exact .sum ha hb
  | @times z a _ ha =>
    rw [show mul g (scale z a) = scale z (mul g a) by funext; simp only [mul,scale]; ac_rfl]
    exact .times _ ha

def value (c : Nat → Col) (a : Nat) (z : Int) : Col := fun j => eval (fun i => c i j) z a

theorem liftDegree (a b : Nat) (c : Nat → Col) (z : Int) (h : Span (basis a b c) f) :
    Span (basis a (b+1) c) (mul (value c a z) f) := by
  apply distribute h
  intro v hv
  have aux (j : Nat) (hj : j ≤ a) : Span (basis a (b+1) c) (mul (value c j z) v) := by
    induction j with
    | zero => exact .basic (insert a b 0 hj c hv)
    | succ j ih =>
      rw [show mul (value c (j+1) z) v =
          add (mul (value c j z) v) (scale (z^(j+1)) (mul (c (j+1)) v)) by
            funext; simp only [mul,value,eval,add,scale,Int.add_mul]; congr 1; ac_rfl]
      exact .sum (ih (by omega)) (.times _ (.basic (insert a b (j+1) hj c hv)))
  exact aux _ (by omega)

def product (c : Nat → Col) (a : Nat) : List Int → Col
  | [] => one
  | z::zs => mul (value c a z) (product c a zs)

theorem productSpan (c : Nat → Col) (a) (l : List Int) :
    Span (basis a l.length c) (product c a l) := by
  induction l with
  | nil => rw [product,List.length_nil,basis]; exact .basic (by simp)
  | cons z zs ih => rw [product,List.length_cons]; exact liftDegree a _ c z ih

theorem productZero (c : Nat → Col) (a) (l : List Int) (j) :
    product c a l j = 0 ↔ ∃ z ∈ l, value c a z j = 0 := by
  induction l with
  | nil => simp [product,one]
  | cons z zs ih => simp [product,mul,Int.mul_eq_zero,ih]

theorem skew (a b m : Nat) (A B : Nat → List Int)
    (ca : ∀ i, (A i).length ≤ a) (cb : ∀ i, i < m → (B i).length = b)
    (diag : ∀ i, i < m → ∀ z ∈ B i, z ∉ A i)
    (cross : ∀ i j, i < j → j < m → ∃ z ∈ B j, z ∈ A i) :
    m ≤ bin a b := by
  let c := fun j i => Classical.choose (roots a (A i) (ca i)) j
  have eq (i z) : value c a z i = 0 ↔ z ∈ A i :=
    (Classical.choose_spec (roots a (A i) (ca i))).2 z
  rw [← size a b c]
  apply rank 0
  intro j _ hj
  have h := productSpan c a (B j)
  rw [cb j (by omega)] at h
  refine ⟨_,h,?_,?_⟩
  · intro hz
    obtain ⟨z,u,v⟩ := (productZero ..).mp hz
    exact diag j (by omega) z u ((eq _ _).mp v)
  intro i _ ij
  obtain ⟨z,u,v⟩ := cross i j ij (by omega)
  exact (productZero ..).mpr ⟨z,u,(eq _ _).mpr v⟩
#print axioms skew
end Recover.Skew

-- Reports for the named results.
#print axioms Recover.Skew.es
#print axioms Recover.Skew.step
#print axioms Recover.Skew.roots
#print axioms Recover.Skew.distribute
#print axioms Recover.Skew.liftDegree
#print axioms Recover.Skew.productSpan
#print axioms Recover.Skew.productZero
