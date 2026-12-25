import Tree
namespace Recover

def pulse (k : Nat) : Words :=
  fun j i => decide (i < j ∧ j ≤ i+k+1)

theorem linearLower (k d : Nat) (hd : 1 ≤ d) :
    Recoverable (pulse k) (k+d) (2*k+2) k := by
  apply decode (by omega)
  intro x y xy ym
  by_cases a : y ≤ k+1
  · refine ⟨y-1,by omega,false,?_,?_⟩
    all_goals intro j l r; simp [pulse]; omega
  by_cases b : x ≤ k
  · refine ⟨k,by omega,false,?_,?_⟩
    all_goals intro j l r; simp [pulse]; omega
  refine ⟨x-k-1,by omega,true,?_,?_⟩
  all_goals intro j l r; simp [pulse]; omega

-- The quantifiers give an explicit constant and threshold for Question 1.
theorem fixedExcess (d : Nat) (hd : 1 ≤ d) :
    ∃ C, ∀ k, C ≤ k →
      (∃ w, Recoverable w (k+d) (2*k+2) k) ∧
      ∀ w M, Recoverable w (k+d) M k → M ≤ 2*k+C :=
  ⟨bin d d,fun k hk => ⟨⟨_,linearLower k d hd⟩,fun _ _ h => shortUpper h (by omega)⟩⟩
#print axioms linearLower
#print axioms fixedExcess
end Recover
