import Span
namespace Skew

/- For column j use the polynomial with roots in B j. Its values at a
   fixed integer, across all columns, lie in the span of b+1 coefficient
   vectors. The product of a such values needs only binom(a+b,a)
   monomial vectors. This avoids determinants and field arithmetic. -/
def evalAt (t : Int) : List Int → Int
  | [] => 0
  | c::cs => c + t * evalAt t cs

def shift (c : Int) : List Int → List Int
  | [] => [c]
  | u::us => (c+u)::us

-- Multiply a coefficient list by X+z.
def linear (z : Int) : List Int → List Int
  | [] => [0]
  | u::us => (z*u)::shift u (linear z us)

def polynomial : List Nat → List Int
  | [] => [1]
  | r::rs => linear (-(r : Int)) (polynomial rs)

theorem degree_linear (z : Int) (cs : List Int) :
    (linear z cs).length = cs.length+1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [linear]
    cases e : linear z cs <;> rw [e] at ih <;> simp [shift] at * <;> omega

theorem degree (rs : List Nat) : (polynomial rs).length = rs.length+1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [polynomial,degree_linear,ih,List.length_cons]

theorem value_shift (t c : Int) (cs : List Int) :
    evalAt t (shift c cs) = c + evalAt t cs := by
  cases cs <;> simp [shift,evalAt,Int.add_assoc]

theorem value_linear (t z : Int) (cs : List Int) :
    evalAt t (linear z cs) = (z+t) * evalAt t cs := by
  induction cs with
  | nil => simp [evalAt,linear]
  | cons c cs ih =>
    rw [linear,evalAt,value_shift,ih,evalAt]
    simp only [Int.add_mul,Int.mul_add]
    ac_rfl

theorem root (t : Nat) (rs : List Nat) :
    evalAt t (polynomial rs) = 0 ↔ t ∈ rs := by
  induction rs with
  | nil => simp [polynomial,evalAt]
  | cons r rs ih =>
    rw [polynomial,value_linear,Int.mul_eq_zero,ih,List.mem_cons]
    have eq : -(r : Int) + t = 0 ↔ t = r := by omega
    rw [eq]

def columns (cs : Nat → List Int) : Nat → List Vec
  | 0 => []
  | b+1 => (fun j => (cs j).headD 0) :: columns (fun j => (cs j).tail) b

theorem length_columns (cs : Nat → List Int) (b : Nat) : (columns cs b).length = b := by
  induction b generalizing cs with
  | zero => rfl
  | succ b ih => rw [columns,List.length_cons,ih]

theorem eval_span (t : Int) (cs : Nat → List Int) (b : Nat)
    (len : ∀ j, (cs j).length ≤ b) :
    Span (columns cs b) (fun j => evalAt t (cs j)) := by
  induction b generalizing cs with
  | zero =>
    have eq : (fun j => evalAt t (cs j)) = fun _ => 0 := by
      funext j
      have nil : cs j = [] := by simpa using len j
      rw [nil,evalAt]
    rw [eq]
    exact .zero
  | succ b ih =>
    have tail := ih (fun j => (cs j).tail) (by
      intro j
      rw [List.length_tail]
      have := len j
      omega)
    have eq : (fun j => evalAt t (cs j)) =
        fun j => (cs j).headD 0 + t * evalAt t (cs j).tail := by
      funext j
      cases cs j <;> simp [evalAt]
    rw [eq,columns]
    exact .add (.gen List.mem_cons_self) (.scale t (tail.enlarge (by
      intro v hv; exact List.mem_cons_of_mem _ hv)))

def row (B : Nat → List Nat) : List Nat → Vec
  | [] => fun _ => 1
  | x::xs => product (fun j => evalAt x (polynomial (B j))) (row B xs)

theorem row_zero (B : Nat → List Nat) (xs : List Nat) (j : Nat) :
    row B xs j = 0 ↔ ∃ t ∈ xs, t ∈ B j := by
  induction xs with
  | nil => simp [row]
  | cons x xs ih =>
    rw [row,product,Int.mul_eq_zero,root,ih]
    simp

theorem row_span {b : Nat} (B : Nat → List Nat) (xs : List Nat)
    (len : ∀ j, (B j).length ≤ b) :
    Span (monomials xs.length (columns (fun j => polynomial (B j)) (b+1))) (row B xs) := by
  induction xs with
  | nil => exact .gen (by simp [row,monomials])
  | cons x xs ih =>
    rw [row,List.length_cons]
    apply multiply _ ih
    exact eval_span _ _ _ (by intro j; rw [degree]; have := len j; omega)

-- No requirement on pairs below the diagonal. Repetitions inside a
-- list are harmless, so padding the first set is particularly simple.
theorem pairs {n a b : Nat} (A B : Nat → List Nat)
    (left : ∀ i, i < n → (A i).length = a)
    (right : ∀ j, (B j).length ≤ b)
    (apart : ∀ i, i < n → ¬ ∃ t ∈ A i, t ∈ B i)
    (cross : ∀ i j, i < j → j < n → ∃ t ∈ A i, t ∈ B j) :
    n ≤ Cuts.pascal a b := by
  let g := columns (fun j => polynomial (B j)) (b+1)
  rw [← size_monomials a g (length_columns _ _)]
  apply triangular
  intro i lt
  have s := row_span B (A i) right
  rw [left i lt] at s
  exact ⟨_,s,fun e => apart i lt ((row_zero _ _ _).mp e),
    fun j ij jn => (row_zero _ _ _).mpr (cross i j ij jn)⟩
end Skew

#print axioms Skew.degree_linear
#print axioms Skew.degree
#print axioms Skew.value_shift
#print axioms Skew.value_linear
#print axioms Skew.root
#print axioms Skew.length_columns
#print axioms Skew.eval_span
#print axioms Skew.row_zero
#print axioms Skew.row_span
#print axioms Skew.pairs
