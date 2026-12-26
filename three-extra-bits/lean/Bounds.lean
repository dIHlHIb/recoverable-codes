import Isolation

namespace Cuts
open Recover

-- At each cut t we retain two independent promises. They need not
-- hold for the same coordinate, even when both endpoints improve.
abbrev State := Array (Nat × Nat)
def spanAt (s : State) (t : Nat) := s[t]?.getD (0,0)
def initial (B k : Nat) : State :=
  Array.ofFn (n:=B+1) (fun t => (t.val-1-k, t.val+k))
def extend (s : State) (t lo hi : Nat) : State :=
  let a := spanAt s t
  s.setIfInBounds t (min a.1 lo, max a.2 hi)

def Left (v : Words) (n t lo : Nat) :=
  ∃ i, i < n ∧ Jump v i t ∧ ∀ u, lo < u → u < t → ¬ Jump v i u
def Right (v : Words) (n B t hi : Nat) :=
  ∃ i, i < n ∧ Jump v i t ∧ ∀ u, t < u → u ≤ hi → u ≤ B → ¬ Jump v i u

def Valid (v : Words) (n B : Nat) (s : State) :=
  s.size = B+1 ∧ ∀ t, 0 < t → t ≤ B →
    Left v n t (spanAt s t).1 ∧ Right v n B t (spanAt s t).2

-- B is the proposed upper bound. Work on cuts 1 through B of
-- an arbitrary longer list, without assuming its length is B+1.
def Supply (v : Words) (n B k : Nat) :=
  ∀ x y, x < y → y ≤ B → y ≤ x + 2*k + 2 →
    ∃ t, x < t ∧ t ≤ y ∧ Left v n t (x-k) ∧ Right v n B t (y+k)

variable {v : Words} {n B k t lo hi : Nat} {s : State}

theorem supply_of_recoverable {w M} (h : Recoverable w n M k) (long : B < M) :
    Supply (smooth w M k) n B k := by
  intro x y xy yB short
  obtain ⟨i,lt,f⟩ := separate h x y xy (by omega)
  obtain ⟨t,a,b,j,unique⟩ := isolated f xy (by omega) short
  refine ⟨t,a,b,⟨i,lt,j,?_⟩,⟨i,lt,j,?_⟩⟩
  · intro u l r j'
    have := unique u l (by omega) (by omega) j'
    omega
  · intro u l r ub j'
    have := unique u (by omega) r (by omega) j'
    omega

theorem start_valid (a : Supply v n B k) : Valid v n B (initial B k) := by
  refine ⟨by simp [initial],?_⟩
  intro t p b
  obtain ⟨u,l,r,L,R⟩ := a (t-1) t (by omega) b (by omega)
  have e : u = t := by omega
  subst u
  simp [spanAt,initial,Array.getElem?_ofFn,show t < B+1 by omega]
  exact ⟨L,R⟩

theorem extend_valid (a : Valid v n B s) (b : t ≤ B)
    (L : Left v n t lo) (R : Right v n B t hi) :
    Valid v n B (extend s t lo hi) := by
  obtain ⟨size,h⟩ := a
  refine ⟨by simp [extend,size],?_⟩
  intro u pu bu
  obtain ⟨l,r⟩ := h u pu bu
  by_cases e : t = u
  · subst u
    have eq : spanAt (extend s t lo hi) t =
        (min (spanAt s t).1 lo, max (spanAt s t).2 hi) := by
      simp [spanAt,extend,Array.getElem?_setIfInBounds,show t < s.size by omega]
    rw [eq]
    constructor
    · change Left v n t (min _ _)
      rcases Nat.le_total (spanAt s t).1 lo with le|le
      · rwa [Nat.min_eq_left le]
      · rwa [Nat.min_eq_right le]
    · change Right v n B t (max _ _)
      rcases Nat.le_total (spanAt s t).2 hi with le|le
      · rwa [Nat.max_eq_right le]
      · rwa [Nat.max_eq_left le]
  · have eq : spanAt (extend s t lo hi) u = spanAt s u := by
      simp [spanAt,extend,Array.getElem?_setIfInBounds,e]
    rw [eq]
    exact ⟨l,r⟩

-- A list of different bits with a jump somewhere in [a,b].
def Used (v : Words) (n a b : Nat) (bits : List Nat) :=
  bits.Nodup ∧ ∀ i ∈ bits, i < n ∧ ∃ t, a ≤ t ∧ t ≤ b ∧ Jump v i t

theorem count_bits {bits pool : List Nat} (d : bits.Nodup) (sub : bits ⊆ pool) :
    bits.length ≤ pool.length := by
  induction bits generalizing pool with
  | nil => simp
  | cons i rest ih =>
    obtain ⟨fresh,dr⟩ := List.nodup_cons.mp d
    obtain ⟨mem,sr⟩ := List.cons_subset.mp sub
    have small : rest ⊆ pool.erase i := by
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact fresh hj
      exact (List.mem_erase_of_ne ne).mpr (sr hj)
    have := ih dr small
    rw [List.length_erase_of_mem mem] at this
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

variable {bits : List Nat} {a b : Nat}

theorem used_bound (h : Used v n a b bits) : bits.length ≤ n := by
  rw [← List.length_range (n:=n)]
  apply count_bits h.1
  intro i hi
  exact List.mem_range.mpr (h.2 i hi).1

-- Grow the interval from either end. Only the new cut's promise
-- pointing inward is used. The other cuts may have simultaneous jumps.
theorem grow_left (h : Used v n a b bits) (o : t < a) (reach : b ≤ hi)
    (tb : t ≤ b) (bB : b ≤ B) (R : Right v n B t hi) :
    ∃ i, Used v n t b (i :: bits) := by
  obtain ⟨i,lt,j,ex⟩ := R
  refine ⟨i,List.nodup_cons.mpr ⟨?_,h.1⟩,?_⟩
  · intro mem
    obtain ⟨_,u,l,r,j'⟩ := h.2 i mem
    exact ex u (by omega) (by omega) (by omega) j'
  · intro z mem
    rcases List.mem_cons.mp mem with e|m
    · subst z
      exact ⟨lt,t,by omega,by omega,j⟩
    obtain ⟨lt',u,l,r,j'⟩ := h.2 z m
    exact ⟨lt',u,by omega,r,j'⟩

theorem grow_right (h : Used v n a b bits) (o : b < t) (reach : lo < a)
    (at_ : a ≤ t) (L : Left v n t lo) :
    ∃ i, Used v n a t (i :: bits) := by
  obtain ⟨i,lt,j,ex⟩ := L
  refine ⟨i,List.nodup_cons.mpr ⟨?_,h.1⟩,?_⟩
  · intro mem
    obtain ⟨_,u,l,r,j'⟩ := h.2 i mem
    exact ex u (by omega) (by omega) j'
  · intro z mem
    rcases List.mem_cons.mp mem with e|m
    · subst z
      exact ⟨lt,t,by omega,by omega,j⟩
    obtain ⟨lt',u,l,r,j'⟩ := h.2 z m
    exact ⟨lt',u,l,by omega,j'⟩

end Cuts

#print axioms Cuts.supply_of_recoverable
#print axioms Cuts.start_valid
#print axioms Cuts.extend_valid
#print axioms Cuts.count_bits
#print axioms Cuts.used_bound
#print axioms Cuts.grow_left
#print axioms Cuts.grow_right
