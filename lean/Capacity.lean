import Construction
namespace Recover

def cube3 := [false,true].flatMap fun a => [false,true].flatMap fun b =>
  [false,true].map fun c (i : Nat) => if i = 0 then a else if i = 1 then b else c

theorem threeBits {w M k} (h : Recoverable w 3 M k) : M ≤ 8 := by
  obtain ⟨D,_,d⟩ := h
  have sub : ∀ j ∈ List.range M, j ∈ cube3.map D := by
    intro j hj
    let z := fun i : Nat => if i = 0 then w j 0 else if i = 1 then w j 1 else w j 2
    have hz : z ∈ cube3 := by
      unfold cube3
      apply List.mem_flatMap.mpr
      refine ⟨w j 0,by cases w j 0 <;> simp,List.mem_flatMap.mpr ?_⟩
      refine ⟨w j 1,by cases w j 1 <;> simp,List.mem_map.mpr ⟨w j 2,by cases w j 2 <;> simp,rfl⟩⟩
    have hh : Face w 3 j j z := by
      intro i hi b f
      have e := f j (by omega) (by omega)
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> exact e
    have := d j j (by omega) (List.mem_range.mp hj) (by omega) z hh
    exact List.mem_map.mpr ⟨z,hz,by omega⟩
  have a := pigeon List.nodup_range sub
  rw [List.length_range,List.length_map] at a
  exact a

theorem growth (d : Nat) (hd : 3 ≤ d) : 4*d ≤ bin d d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : d = 2
    · subst d; simp [bin]
    have u := ih (by omega)
    have e : bin d d ≤ bin d (d+1) := by
      cases d with
      | zero => simp [bin]
      | succ j =>
        rw [show bin (j+1) (j+2) = bin j (j+2) + bin (j+1) (j+1) by rw [bin]]
        omega
    rw [bin, reflect (d+1) d]; omega

theorem generalLower (k d : Nat) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (ht : bin d d - 1 - 2*d ≤ k) :
    ∃ w, Recoverable w (k+d) (2*k + bin d d) k := by
  have := edges d d hd hd
  have p : Params d k (bin d d-1) := ⟨hd,hk,by omega,by omega,by omega⟩
  have h := built p
  rw [show 2*k+(bin d d-1)+1 = 2*k+bin d d by omega] at h
  exact ⟨_,h⟩

-- Theorem 1, equality range. bin d d is the central binomial
-- coefficient by Pascal's recurrence in Tree.lean.
theorem exactCapacity (k d : Nat) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (ht : bin d d - 1 - 2*d ≤ k) :
    (∃ w, Recoverable w (k+d) (2*k + bin d d) k) ∧
    ∀ w M, Recoverable w (k+d) M k → M ≤ 2*k + bin d d := by
  refine ⟨generalLower k d hk hd ht,?_⟩
  intro w M h
  by_cases a : d = 1
  · subst d; apply shortUpper h; rw [oneR]; omega
  by_cases b : d = 2
  · subst d
    have u : bin 2 2 = 6 := by simp [bin]
    by_cases e : k = 1
    · subst k; have m := threeBits h; omega
    exact shortUpper h (by omega)
  have := growth d (by omega)
  exact shortUpper h (by omega)
#print axioms threeBits
#print axioms generalLower
#print axioms exactCapacity
end Recover

-- Reports for the named results.
#print axioms Recover.growth
