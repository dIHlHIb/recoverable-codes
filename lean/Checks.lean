import Fixed
import AllSizes
import Family
namespace Recover

-- The words of the list that belong to a short face are precisely
-- the words at the positions of the interval.
theorem preservation {w n M k} (h : Recoverable w n M k)
    {l r j} (lr : l ≤ r) (rm : r < M) (rk : r ≤ l+k) (jm : j < M) :
    Face w n l r (w j) ↔ l ≤ j ∧ j ≤ r := by
  have singleton : Face w n j j (w j) := fun _ _ _ f => f j (by omega) (by omega)
  obtain ⟨D,_,spec⟩ := h
  have := spec j j (by omega) jm (by omega) _ singleton
  constructor
  · intro f
    have := spec l r lr rm rk _ f
    omega
  · exact fun ⟨a,b⟩ _ _ _ f => f j a b

theorem exactFour (k : Nat) (hk : 61 ≤ k) :
    (∃ w, Recoverable w (k+4) (2*k+70) k) ∧
    ∀ w M, Recoverable w (k+4) M k → M ≤ 2*k+70 := by
  have e : bin 4 4 = 70 := by simp [bin]
  simpa only [e] using exactCapacity k 4 (by omega) (by decide) (by omega)

-- Here the threshold fails. The general upper bound still applies.
theorem belowThreshold :
    Recoverable (pulse 1) 4 4 1 ∧
    (∀ w M, Recoverable w 4 M 1 → M ≤ 22) := by
  have e : bin 3 3 = 20 := by simp [bin]
  exact ⟨linearLower 1 3 (by decide), by
    simpa only [e] using (theoremOne 1 3 (by decide) (by decide)).1⟩
end Recover

-- Reports for the named results.
#print axioms Recover.preservation
#print axioms Recover.exactFour
#print axioms Recover.belowThreshold
