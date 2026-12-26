import Walks
namespace Recover

-- Recoverable lists have no repeated word, so the lists count toward M(n,k).
theorem distinct {w n M k x y} (h : Recoverable w n M k) (xy : x < y) (ym : y < M) :
    ∃ i, i < n ∧ w x i ≠ w y i := by
  obtain ⟨i,hi,b,f,g⟩ := separate h x y xy ym
  refine ⟨i,hi,?_⟩
  rw [f x (by omega) (by omega),g y (by omega) (by omega)]
  cases b <;> decide
end Recover

-- Reports for the remaining results.
#print axioms Recover.distinct
