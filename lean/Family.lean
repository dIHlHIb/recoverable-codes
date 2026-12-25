import Capacity
import Example
namespace Recover
theorem exactThree (k : Nat) (hk : 13 ≤ k) :
    (∃ w, Recoverable w (k+3) (2*k+20) k) ∧
    ∀ w M, Recoverable w (k+3) M k → M ≤ 2*k+20 := by
  have e : bin 3 3 = 20 := by simp [bin]
  simpa only [e] using exactCapacity k 3 (by omega) (by decide) (by omega)

theorem questionTwo : ¬ (∀ k, 7 ≤ k → ∀ w M, Recoverable w (k+3) M k → M ≤ 2*k+18) := by
  intro h
  obtain ⟨w,hw⟩ := (exactThree 13 (by decide)).1
  have := h 13 (by decide) w _ hw
  omega
#print axioms exactThree
#print axioms questionTwo
end Recover
