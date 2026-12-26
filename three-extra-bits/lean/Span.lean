import Pascal
namespace Skew

/- Integer row vectors indexed by the columns. We use only closure
   under addition and scaling. Elimination never needs division. -/
abbrev Vec := Nat → Int

inductive Span (g : List Vec) : Vec → Prop where
  | gen {f} (mem : f ∈ g) : Span g f
  | zero : Span g (fun _ => 0)
  | add {u v} (hu : Span g u) (hv : Span g v) : Span g (fun j => u j + v j)
  | scale (a : Int) {u} (hu : Span g u) : Span g (fun j => a * u j)

variable {f u v : Vec} {g h : List Vec} {n a b : Nat}
theorem Span.enlarge (s : Span g f) (sub : g ⊆ h) : Span h f := by
  induction s with
  | gen mem => exact .gen (sub mem)
  | zero => exact .zero
  | add _ _ l r => exact .add l r
  | scale c _ ih => exact .scale c ih

theorem Span.vanish (s : Span g f) (all : ∀ v ∈ g, v n = 0) : f n = 0 := by
  induction s with
  | gen mem => exact all _ mem
  | zero => rfl
  | add _ _ l r => simp [l,r]
  | scale c _ ih => simp [ih]

def elimCol (v : Vec) (n : Nat) (f : Vec) : Vec :=
  fun j => v n * f j - f n * v j

theorem Span.elim (s : Span g f) {l r : List Vec} (e : g = l ++ v :: r) (n : Nat) :
    Span ((l ++ r).map (elimCol v n)) (elimCol v n f) := by
  induction s with
  | @gen f mem =>
    rw [e,List.mem_append,List.mem_cons] at mem
    rcases mem with m|eq|m
    · exact .gen (List.mem_map_of_mem (List.mem_append.mpr (.inl m)))
    · subst f
      rw [show elimCol v n v = fun _ => 0 by funext; simp [elimCol]]
      exact .zero
    exact .gen (List.mem_map_of_mem (List.mem_append.mpr (.inr m)))
  | zero =>
    rw [show elimCol v n (fun _ => 0) = fun _ => 0 by funext; simp [elimCol]]
    exact .zero
  | @add u w _ _ h₁ h₂ =>
    have eq : elimCol v n (fun i => u i + w i) =
        fun i => elimCol v n u i + elimCol v n w i := by
      funext i
      simp only [elimCol,Int.mul_add,Int.add_mul]
      omega
    rw [eq]
    exact .add h₁ h₂
  | @scale c u _ ih =>
    have eq : elimCol v n (fun i => c * u i) = fun i => c * elimCol v n u i := by
      funext i
      simp only [elimCol,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm (v n) c]
    rw [eq]
    exact .scale c ih

-- A triangular family with nonzero diagonal needs at least n generators.
theorem triangular (rows : ∀ i, i < n → ∃ f, Span g f ∧ f i ≠ 0 ∧
    ∀ j, i < j → j < n → f j = 0) : n ≤ g.length := by
  induction n generalizing g with
  | zero => omega
  | succ n ih =>
    obtain ⟨w,s,nz,_⟩ := rows n (by omega)
    have pick : ∃ v ∈ g, v n ≠ 0 := by
      apply Classical.byContradiction
      intro none
      exact nz (s.vanish (by
        intro v m
        exact Classical.byContradiction fun e => none ⟨v,m,e⟩))
    obtain ⟨v,m,ne⟩ := pick
    obtain ⟨l,r,e⟩ := List.mem_iff_append.mp m
    have lower : n ≤ ((l ++ r).map (elimCol v n)).length := by
      apply ih
      intro i lt
      obtain ⟨f,S,d,z⟩ := rows i (by omega)
      have last := z n lt (by omega)
      refine ⟨_,S.elim e n,?_,?_⟩
      · simpa [elimCol,last] using Int.mul_ne_zero ne d
      · intro j ij jn
        simp [elimCol,last,z j ij (by omega)]
    rw [e,List.length_append,List.length_cons]
    rw [List.length_map,List.length_append] at lower
    omega

def product (u v : Vec) : Vec := fun j => u j * v j

-- All degree a monomials on the generators in g, in multiset order.
def monomials : Nat → List Vec → List Vec
  | 0, _ => [fun _ => 1]
  | _+1, [] => []
  | t+1, w::ws =>
      (monomials t (w::ws)).map (product w) ++ monomials (t+1) ws

theorem size_monomials (a : Nat) (g : List Vec) (len : g.length = b+1) :
    (monomials a g).length = Cuts.pascal a b := by
  induction a generalizing g b with
  | zero => simp [monomials,Cuts.pascal]
  | succ a ih =>
    induction b generalizing g with
    | zero =>
      cases g with
      | nil => simp at len
      | cons x xs =>
        have e : xs = [] := by simpa using len
        subst xs
        rw [monomials,List.length_append,List.length_map,ih _ len,monomials]
        cases a <;> simp [Cuts.pascal]
    | succ b inner =>
      cases g with
      | nil => simp at len
      | cons x xs =>
        rw [monomials,List.length_append,List.length_map,ih _ len,
          inner xs (by simpa using len), Cuts.pascal_step]

theorem single (hf : f ∈ g) : product f (fun _ => 1) ∈ monomials 1 g := by
  induction g with
  | nil => simp at hf
  | cons x xs ih =>
    rw [monomials,List.mem_append]
    rcases List.mem_cons.mp hf with rfl|m
    · exact .inl (List.mem_map_of_mem (by simp [monomials]))
    exact .inr (ih m)

theorem times_gen (hf : f ∈ g) (hu : u ∈ monomials a g) :
    product f u ∈ monomials (a+1) g := by
  induction a generalizing g u with
  | zero =>
    simp only [monomials,List.mem_singleton] at hu
    exact hu.symm ▸ single hf
  | succ a ih =>
    induction g with
    | nil => simp at hf
    | cons w ws inner =>
      rw [monomials,List.mem_append]
      rcases List.mem_cons.mp hf with eq|m
      · subst w
        exact .inl (List.mem_map_of_mem hu)
      rw [monomials,List.mem_append] at hu
      rcases hu with hit|tail
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hit
        have comm : product f (product w v) = product w (product f v) := by
          funext i; exact Int.mul_left_comm _ _ _
        rw [comm]
        exact .inl (List.mem_map_of_mem (ih (List.mem_cons.mpr (.inr m)) hv))
      exact .inr (inner m tail)

theorem multiply_one (hf : f ∈ g) (s : Span (monomials a g) u) :
    Span (monomials (a+1) g) (product f u) := by
  induction s with
  | gen mem => exact .gen (times_gen hf mem)
  | zero =>
    rw [show product f (fun _ => 0) = fun _ => 0 by funext; simp [product]]
    exact .zero
  | @add u v _ _ l r =>
    unfold product
    simp only [Int.mul_add]
    exact .add l r
  | @scale c u _ ih =>
    rw [show product f (fun j => c * u j) = (fun j => c * product f u j) by
      funext i; exact Int.mul_left_comm _ _ _]
    exact .scale c ih

theorem multiply (hf : Span g f) (s : Span (monomials a g) u) :
    Span (monomials (a+1) g) (product f u) := by
  induction hf with
  | gen mem => exact multiply_one mem s
  | zero =>
    rw [show product (fun _ => 0) u = fun _ => 0 by funext; simp [product]]
    exact .zero
  | add _ _ l r =>
    unfold product
    simp only [Int.add_mul]
    exact .add l r
  | scale c _ ih =>
    unfold product
    simp only [Int.mul_assoc]
    exact .scale c ih

end Skew

#print axioms Skew.Span.enlarge
#print axioms Skew.Span.vanish
#print axioms Skew.Span.elim
#print axioms Skew.triangular
#print axioms Skew.size_monomials
#print axioms Skew.single
#print axioms Skew.times_gen
#print axioms Skew.multiply_one
#print axioms Skew.multiply
