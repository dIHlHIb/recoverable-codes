import Polynomial
import Capacity

namespace Recover
noncomputable section
open Classical
variable {w : Words} {n k M d : Nat}

def ids (w : Words) (n k x : Nat) :=
  (List.range n).filter fun i => decide (AtBit w k i x (w x i))

theorem listed {i x} : i ∈ ids w n k x ↔ i < n ∧ AtBit w k i x (w x i) := by
  simp [ids]

theorem few (h : Separated w (k+d) M k) {x} (e : x+k < M) :
    (ids w (k+d) k x).length ≤ d := by
  have nd : (ids w (k+d) k x).Nodup := List.nodup_range.sublist List.filter_sublist
  have t := capacity h x e _ nd (fun _ hi => (listed.mp hi).1) (by
    intro i hi j l r adj
    have a := (listed.mp hi).2
    obtain ⟨b,f,g⟩ := adj
    have z := (a (j-1) (by omega) (by omega)).symm.trans (f (j-1) (by omega) (by omega))
    have u := (a j (by omega) r).symm.trans (g j (by omega) (by omega))
    cases b <;> simp_all)
  omega

def literal (i : Nat) (b : Bool) : Int := 2*(i:Int)+b.toNat

theorem inj {i j : Nat} {a b : Bool} (h : literal i a = literal j b) : i = j ∧ a = b := by
  cases a <;> cases b <;> simp [literal] at * <;> omega

def leftSet (w : Words) (k d m x : Nat) :=
  if x < m then (ids w (k+d) k x).map (fun i => literal i (w x i)) else []

def rightSet (w : Words) (k d y : Nat) :=
  let s := ids w (k+d) k (y+k)
  (s.map fun i => literal i (!(w (y+k) i))) ++ List.replicate (d-s.length) (-1)

theorem allUpper (h : Recoverable w (k+d) M k) : M ≤ 2*k + bin d d := by
  have s := separate h
  let m := M-2*k
  suffices m ≤ bin d d by unfold m at *; omega
  have e (x) (hx : x < m) : x+2*k < M := by unfold m at hx; omega
  apply Skew.skew d d m (leftSet w k d m) (rightSet w k d)
  · intro i
    unfold leftSet; split
    next u =>
      rw [List.length_map]
      have := e i u
      exact few s (by omega)
    simp
  · intro j hj
    have := e j hj
    have := few s (x:=j+k) (by omega)
    simp only [rightSet,List.length_append,List.length_map,List.length_replicate]
    omega
  · intro x hx z hz ha
    rw [leftSet,if_pos hx] at ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hz with hz|hz
    · obtain ⟨j,hj,eq⟩ := List.mem_map.mp hz
      obtain ⟨rfl,g⟩ := inj eq
      have u := (listed.mp hi).2 (x+k) (by omega) (by omega)
      rw [u] at g
      cases E : w x j <;> simp [E] at g
    have u := (List.mem_replicate.mp hz).2
    unfold literal at u; omega
  intro x y xy hy
  have := e y hy
  obtain ⟨i,hi,u⟩ := s (x+k) (y+k) (by omega) (by omega)
  obtain ⟨b,f,g⟩ := fixedPair (by omega) u
  have fx := f x (by omega) (by omega)
  have gy := g (y+k) (by omega) (by omega)
  refine ⟨literal i b, List.mem_append.mpr (.inl (List.mem_map.mpr
    ⟨i,listed.mpr ⟨hi,by rw [gy]; exact g⟩, by simp [gy]⟩)),?_⟩
  rw [leftSet,if_pos (by omega)]
  exact List.mem_map.mpr ⟨i,listed.mpr ⟨hi,by rw [fx]; exact f⟩,by rw [fx]⟩

-- Both clauses of Theorem 1, including simultaneous changes.
theorem theoremOne (k d : Nat) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    (∀ w M, Recoverable w (k+d) M k → M ≤ 2*k + bin d d) ∧
    (max 1 (bin d d-1-2*d) ≤ k → ∃ w, Recoverable w (k+d) (2*k+bin d d) k) :=
  ⟨fun _ _ h => allUpper h,fun h => generalLower k d hk hd (by omega)⟩
#print axioms allUpper
#print axioms theoremOne
end
end Recover

-- Reports for the named results.
#print axioms Recover.listed
#print axioms Recover.few
#print axioms Recover.inj
