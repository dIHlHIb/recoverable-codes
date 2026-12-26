import Bounds

namespace Cuts
open Recover

/- Preorder stream, one byte per number, offset by 48.
   0,t₀,...,tₙ    start with t₀ and grow the interval n times
   x,y            split on (x,y), followed by y-x child records
   This format reserves x=0. Only the generator needs to choose pairs. -/

def digit (c : ByteArray) (p : Nat) : Nat :=
  if h : p < c.size then
    let z := c[p].toNat
    if 48 ≤ z then z-48 else 256
  else 256

def grow (c : ByteArray) (B : Nat) (s : State) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | m+1, p, a, b =>
    let t := digit c p
    if 0 < t ∧ t ≤ B then
      if t < a ∧ b ≤ (spanAt s t).2 then grow c B s m (p+1) t b
      else if b < t ∧ (spanAt s t).1 < a then grow c B s m (p+1) a t
      else false
    else false

def leaf (c : ByteArray) (n B : Nat) (s : State) (p : Nat) : Bool :=
  let t := digit c p
  decide (0 < t ∧ t ≤ B) && grow c B s n (p+1) t t

abbrev Reader := State → Nat → Option Nat

-- Exactly one child per cut, from start through start+count-1.
def children (read : Reader) (s : State) (lo hi : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, p => some p
  | count+1, start, p =>
    match read (extend s start lo hi) p with
    | none => none
    | some q => children read s lo hi count (start+1) q

def replay (c : ByteArray) (n B k : Nat) : Nat → Reader
  | 0, _, _ => none
  | depth+1, s, p =>
    let x := digit c p
    if x = 0 then
      if leaf c n B s (p+1) then some (p+n+2) else none
    else
      let y := digit c (p+1)
      if x < y ∧ y ≤ B ∧ y ≤ x + 2*k + 2 then
        children (replay c n B k depth) s (x-k) (y+k) (y-x) (x+1) (p+2)
      else none

def accept (n B k : Nat) (data : String) : Bool :=
  let c := data.toUTF8
  replay c n B k 64 (initial B k) 0 == some c.size

variable {c : ByteArray} {v : Words} {n B k p q a b m depth : Nat} {s : State}

theorem grow_bound (valid : Valid v n B s) {bits : List Nat}
    (ab : a ≤ b) (bb : b ≤ B) (u : Used v n a b bits)
    (ok : grow c B s m p a b = true) : bits.length + m ≤ n := by
  induction m generalizing bits a b p with
  | zero => exact used_bound u
  | succ m ih =>
    simp only [grow] at ok
    split at ok
    next range =>
      obtain ⟨L,R⟩ := valid.2 _ range.1 range.2
      split at ok
      next test =>
        obtain ⟨i,h⟩ := grow_left u test.1 test.2 (by omega) bb R
        have := ih (by omega) bb h ok
        rw [List.length_cons] at this
        omega
      split at ok
      next test =>
        obtain ⟨i,h⟩ := grow_right u test.1 test.2 (by omega) L
        have := ih (by omega) range.2 h ok
        rw [List.length_cons] at this
        omega
      contradiction
    contradiction

theorem leaf_false (valid : Valid v n B s) (ok : leaf c n B s p = true) : False := by
  simp only [leaf,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨pos,bt⟩,grow_ok⟩ := ok
  obtain ⟨i,lt,j,_⟩ := (valid.2 _ pos bt).1
  have u : Used v n (digit c p) (digit c p) [i] := by
    refine ⟨by simp,?_⟩
    intro z hz
    simp only [List.mem_singleton] at hz
    subst z
    exact ⟨lt,_,Nat.le_refl _,Nat.le_refl _,j⟩
  have := grow_bound valid (Nat.le_refl _) bt u grow_ok
  simp at this
  omega

theorem read_child {read : Reader} {start t lo hi : Nat}
    (ok : children read s lo hi m start p = some q) (l : start ≤ t) (r : t < start+m) :
    ∃ i j, read (extend s t lo hi) i = some j := by
  induction m generalizing start p with
  | zero => omega
  | succ m ih =>
    simp only [children] at ok
    split at ok
    · contradiction
    next mid h =>
      by_cases e : start = t
      · subst t; exact ⟨_,_,h⟩
      exact ih ok (by omega) (by omega)

theorem replay_false (supply : Supply v n B k) (valid : Valid v n B s)
    (ok : replay c n B k depth s p = some q) : False := by
  induction depth generalizing s p q with
  | zero => simp [replay] at ok
  | succ d ih =>
    simp only [replay] at ok
    split at ok
    · split at ok
      next h => exact leaf_false valid h
      contradiction
    split at ok
    next h =>
      obtain ⟨xy,yB,short⟩ := h
      obtain ⟨t,l,r,L,R⟩ := supply _ _ xy yB short
      obtain ⟨i,j,child⟩ := read_child (t:=t) ok (by omega) (by omega)
      exact ih (extend_valid valid (by omega) L R) child
    contradiction

theorem upper {data : String} (cert : accept n B k data = true)
    {w M} (h : Recoverable w n M k) : M ≤ B := by
  apply Nat.le_of_not_gt
  intro long
  have supply := supply_of_recoverable h long
  unfold accept at cert
  exact replay_false supply (start_valid supply) (beq_iff_eq.mp cert)

end Cuts

#print axioms Cuts.grow_bound
#print axioms Cuts.leaf_false
#print axioms Cuts.read_child
#print axioms Cuts.replay_false
#print axioms Cuts.upper
