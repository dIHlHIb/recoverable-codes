import Profiles
import Skew
namespace Cuts
open Recover

-- Positive integers for literals. Zero is reserved for padding.
def literal (i : Nat) (b : Bool) := 2*i + if b then 1 else 2

theorem distinct_literals (i j : Nat) (u : Nat → Bool) :
    literal i (u i) ≠ literal j (!(u j)) := by
  intro e
  have ij : i = j := by
    unfold literal at e
    split at e <;> split at e <;> omega
  subst j
  cases h : u i <;> simp [h,literal] at e

noncomputable def still (v : Words) (n l r : Nat) : List Nat := by
  classical
  exact (List.range n).filter fun i => decide (∀ t, l < t → t ≤ r → ¬ Jump v i t)

variable {v w : Words} {B k d m M x y l r i : Nat}

theorem still_mem {n} : i ∈ still v n l r ↔
    i < n ∧ ∀ t, l < t → t ≤ r → ¬ Jump v i t := by
  simp [still]

theorem still_small (h : Law (rank v (k+d)) B k d) (rb : r ≤ B) (len : r = l+k) :
    (still v (k+d) l r).length ≤ d := by
  have nd : (still v (k+d) l r).Nodup := List.filter_sublist.nodup List.nodup_range
  have sub : still v (k+d) l r ⊆ List.range (k+d) := List.filter_sublist.subset
  have := silent_count h (l:=l) rb (by omega) nd sub
    (fun _ m => (still_mem.mp m).2)
  omega

noncomputable def before (v : Words) (k d x : Nat) :=
  (still v (k+d) x (k+x)).map fun i => literal i (v (k+x) i)
noncomputable def after (v : Words) (k d y : Nat) :=
  (still v (k+d) (k+y) (2*k+y)).map fun i => literal i (!(v (k+y) i))

theorem diagonal_disjoint (v : Words) (k d x : Nat) :
    ¬ ∃ t ∈ before v k d x ++ List.replicate (d - (before v k d x).length) 0,
      t ∈ after v k d x := by
  rintro ⟨t,l,r⟩
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp r
  rcases List.mem_append.mp l with hit|pad
  · obtain ⟨i,_,e⟩ := List.mem_map.mp hit
    exact distinct_literals i j (v (k+x)) e
  · have eq := (List.mem_replicate.mp pad).2
    unfold literal at eq
    split at eq <;> omega

theorem crossing (r : Recoverable w (k+d) M k) (xy : x < y) (ym : 2*k+y < M) :
    ∃ t ∈ before (smooth w M k) k d x, t ∈ after (smooth w M k) k d y := by
  obtain ⟨i,lt,wit⟩ := separate r (k+x) (k+y) (by omega) (by omega)
  obtain ⟨b,F,G⟩ := smooth_witness wit (by omega) (by omega)
  refine ⟨literal i b,List.mem_map.mpr ⟨i,still_mem.mpr ⟨lt,?_⟩,?_⟩,
    List.mem_map.mpr ⟨i,still_mem.mpr ⟨lt,?_⟩,?_⟩⟩
  · intro t l u; exact no_jump F (by omega) u
  · rw [F _ (by omega) (by omega)]
  · intro t l u; exact no_jump G l (by omega)
  · rw [G _ (by omega) (by omega),Bool.not_not]

-- No assumption on the length of a gap.
theorem center (r : Recoverable w (k+d) M k) (len : 2*k+m < M) :
    m+1 ≤ pascal d d := by
  let v := smooth w M k
  have h : Law (rank v (k+d)) (2*k+m) k d := rank_law (supply_of_recoverable r len)
  let A := fun x => before v k d x ++ List.replicate (d - (before v k d x).length) 0
  let D := fun y => after v k d (min y m)
  apply Skew.pairs A D
  · intro x xm
    have small : (before v k d x).length ≤ d := by
      rw [before,List.length_map]
      exact still_small h (by omega) (by omega)
    unfold A
    rw [List.length_append,List.length_replicate]
    omega
  · intro y
    unfold D after
    rw [List.length_map]
    exact still_small h (by omega) (by omega)
  · intro x xm
    unfold D
    rw [Nat.min_eq_left (by omega : x ≤ m)]
    exact diagonal_disjoint v k d x
  · intro x y xy ym
    obtain ⟨t,a,b⟩ := crossing r xy (by omega)
    unfold D
    rw [Nat.min_eq_left (by omega : y ≤ m)]
    exact ⟨t,List.mem_append.mpr (.inl a),b⟩

def T (d : Nat) := pascal d d

theorem binomial (r : Recoverable w (k+d) M k) : M ≤ 2*k + T d := by
  apply Nat.le_of_not_gt
  intro longer
  have h := center r longer
  unfold T at h
  omega

-- Upper direction of Theorem 2. Any upper bound u on feasible spans
-- strictly below T gives the advertised upper bound on the list length.
theorem finite_upper (r : Recoverable w (k+d) M k)
    {u : Nat} (limit : ∀ m, 1 ≤ m → m < T d → Feasible k m d → m ≤ u) :
    M ≤ 2*k+u+1 := by
  have := binomial r
  apply Nat.le_of_not_gt
  intro longer
  have := limit (u+1) (by omega) (by omega) (profiles_of_recoverable r (by omega))
  omega

theorem feasible_one (k : Nat) (hd : 1 ≤ d) : Feasible k 1 d := by
  let p : Profile := ⟨fun t => decide (t = 1),0,1⟩
  refine ⟨[p],?_,?_,?_⟩
  · intro q h
    have : q = p := List.mem_singleton.mp h
    subst q
    simp [Profile.Legal,p]
  · intro x y l r
    have ex : x = 0 := by omega
    have ey : y = 1 := by omega
    subst x; subst y
    refine ⟨p,by simp,?_⟩
    simp [Profile.Covers,p,changes]
  · refine ⟨by simp; omega,?_,?_⟩
    · intro x _
      exact Nat.le_trans (List.length_filter_le _ _) (by simp; omega)
    · intro y _
      exact Nat.le_trans (List.length_filter_le _ _) (by simp; omega)

theorem finite_max_upper (k : Nat) (hd : 1 ≤ d) :
    ∃ u, 1 ≤ u ∧ u < T d ∧ Feasible k u d ∧
      (∀ m, 1 ≤ m → m < T d → Feasible k m d → m ≤ u) ∧
      ∀ w M, Recoverable w (k+d) M k → M ≤ 2*k+u+1 := by
  have big : 1 < T d := by
    unfold T
    cases d with
    | zero => omega
    | succ i =>
      rw [pascal_step]
      have := pascal_pos (i+1) i
      have := pascal_pos i (i+1)
      omega
  let P := fun m => m = 0 ∨ (1 ≤ m ∧ m < T d ∧ Feasible k m d)
  obtain ⟨u,prop,maximal⟩ := greatest (P:=P) (m:=T d)
    (by intro m p; rcases p with e|⟨_,h,_⟩ <;> omega) (.inl rfl)
  have pos := maximal 1 (.inr ⟨by decide,big,feasible_one k hd⟩)
  obtain ⟨_,lt,good⟩ := prop.resolve_left (by omega)
  have limit : ∀ m, 1 ≤ m → m < T d → Feasible k m d → m ≤ u :=
    fun m a b h => maximal m (.inr ⟨a,b,h⟩)
  exact ⟨u,pos,lt,good,limit,fun _ _ r => finite_upper r limit⟩
end Cuts

#print axioms Cuts.distinct_literals
#print axioms Cuts.still_mem
#print axioms Cuts.still_small
#print axioms Cuts.diagonal_disjoint
#print axioms Cuts.crossing
#print axioms Cuts.center
#print axioms Cuts.binomial
#print axioms Cuts.finite_upper
#print axioms Cuts.feasible_one
#print axioms Cuts.finite_max_upper
