import Pascal
namespace Cuts
open Recover

-- Central positions 0,...,m correspond to absolute positions k,...,k+m.
structure Profile where
  steps : Nat → Bool
  L : Nat
  R : Nat

def Profile.Legal (p : Profile) (k m : Nat) :=
  (∃ t, p.steps t = true) ∧ p.R ≤ m ∧
  (∀ t, p.steps t = true → p.L < t ∧ t ≤ p.R) ∧
  ∀ t u, p.steps t = true → p.steps u = true → t < u → t+k < u

-- Cardinality of the support in (x,y].
def changes (s : Nat → Bool) (x : Nat) : Nat → Nat
  | 0 => 0
  | u+1 => changes s x u + if x < u+1 ∧ s (u+1) = true then 1 else 0

def Profile.Covers (p : Profile) (k x y : Nat) :=
  p.L ≤ x ∧ y ≤ p.R ∧
  (∀ t, p.steps t = true → ¬ ((x < t+k ∧ t ≤ x) ∨ (y < t ∧ t ≤ y+k))) ∧
  changes p.steps x y % 2 = 1

-- Equivalently the three terms of C(P) are all at most d.
def Budget (ps : List Profile) (k m d : Nat) :=
  ps.length ≤ k+d ∧
  (∀ x, x ≤ m → (ps.filter fun p => decide (p.L ≤ x)).length ≤ d+x) ∧
  (∀ y, y ≤ m → (ps.filter fun p => decide (y ≤ p.R)).length ≤ d+(m-y))

def Feasible (k m d : Nat) :=
  ∃ ps : List Profile, (∀ p ∈ ps, p.Legal k m) ∧
    (∀ x y, x < y → y ≤ m → ∃ p ∈ ps, p.Covers k x y) ∧ Budget ps k m d

-- A column of a smoothed list with its two tail restrictions.
structure Records (v : Words) (k m i : Nat) (p : Profile) : Prop where
  events : ∀ t, p.steps t = true ↔ 0 < t ∧ t ≤ m ∧ Jump v i (k+t)
  left : p.L ≤ k ∧ (p.L = 0 ∨ Jump v i p.L)
  last : ∀ t, t ≤ k → Jump v i t → t ≤ p.L
  right : p.R ≤ m ∧ (0 < p.R → ∀ t, k+m < t → t ≤ 2*k+p.R → ¬ Jump v i t)
  best : ∀ y, y ≤ m → (∀ t, k+m < t → t ≤ 2*k+y → ¬ Jump v i t) → y ≤ p.R

theorem records_exist (v : Words) (k m i : Nat) : ∃ p, Records v k m i p := by
  classical
  obtain ⟨l,hL,eL⟩ := greatest (m:=k)
    (P:=fun t => t ≤ k ∧ (t = 0 ∨ Jump v i t))
    (fun _ h => h.1) ⟨by omega,.inl rfl⟩
  obtain ⟨r,hR,eR⟩ := greatest (m:=m)
    (P:=fun y => y ≤ m ∧ (0 < y → ∀ t, k+m < t → t ≤ 2*k+y → ¬ Jump v i t))
    (fun _ h => h.1) ⟨by omega,by omega⟩
  · refine ⟨⟨fun t => decide (0 < t ∧ t ≤ m ∧ Jump v i (k+t)),l,r⟩,
      fun _ => by simp,hL,fun t a j => eL t ⟨a,.inr j⟩,
      hR,fun y a e => eR y ⟨a,fun _ => e⟩⟩

variable {v w : Words} {k m i x y M d B : Nat} {p : Profile}

-- The right endpoint can be zero when m < k and the coordinate is
-- inactive. Only coordinates with a central jump need a profile.
def Active (p : Profile) := ∃ t, p.steps t = true

theorem apart {u t : Nat} (jt : Jump (smooth w M k) i t)
    (ju : Jump (smooth w M k) i u) (tu : t < u) (um : u < M) : t+k < u := by
  apply Nat.lt_of_not_ge
  intro h
  exact no_jump (smooth_stable jt) tu (by omega) ju

theorem Records.legal (h : Records (smooth w M k) k m i p)
    (len : 2*k+m < M) (act : Active p) : p.Legal k m := by
  refine ⟨act,h.right.1,?_,?_⟩
  · intro t ht
    obtain ⟨pos,tm,j⟩ := (h.events t).mp ht
    constructor
    · rcases h.left with ⟨_,e|l⟩
      · omega
      have := apart l j (by omega) (by omega)
      omega
    · apply h.best t tm
      intro u a b ju
      have := apart j ju (by omega) (by omega)
      omega
  · intro t u ht hu tu
    obtain ⟨_,_,jt⟩ := (h.events t).mp ht
    obtain ⟨_,um,ju⟩ := (h.events u).mp hu
    have := apart jt ju (by omega) (by omega)
    omega

theorem no_events {s : Nat → Bool} (h : ∀ t, x < t → t ≤ y → s t ≠ true) :
    changes s x y = 0 := by
  induction y with
  | zero => rfl
  | succ y ih =>
    rw [changes,ih (fun t a b => h t a (by omega)),if_neg]
    exact fun e => h _ e.1 (by omega) e.2

theorem Records.parity (h : Records v k m i p) (xy : x ≤ y) (ym : y ≤ m) :
    changes p.steps x y % 2 = if v (k+x) i = v (k+y) i then 0 else 1 := by
  induction y with
  | zero =>
    have : x = 0 := by omega
    simp [this,changes]
  | succ y ih =>
    by_cases eq : x = y+1
    · subst x
      rw [no_events (by intro t a b; omega)]
      simp
    have ev : p.steps (y+1) = true ↔ v (k+y) i ≠ v (k+(y+1)) i := by
      rw [h.events, and_iff_right (by omega), and_iff_right (by omega)]
      unfold Jump
      rw [and_iff_right (by omega),show k+(y+1)-1 = k+y by omega]
    simp only [changes,show x < y+1 by omega,true_and,ev]
    rw [← Nat.mod_add_mod,
      ih (by omega) (by omega)]
    cases v (k+x) i <;> cases v (k+y) i <;> cases v (k+(y+1)) i <;> decide

theorem Records.covers (h : Records v k m i p) (len : 2*k+m < M)
    (xy : x < y) (ym : y ≤ m) (witness : Witness v M k (k+x) (k+y) i) :
    Active p ∧ p.Covers k x y := by
  obtain ⟨b,F,G⟩ := witness
  have odd := h.parity (Nat.le_of_lt xy) ym
  rw [F _ (by omega) (by omega),G _ (by omega) (by omega),
      if_neg (by cases b <;> decide)] at odd
  refine ⟨?_,?_,?_,?_,odd⟩
  · apply Classical.byContradiction
    intro none
    rw [no_events (fun t _ _ e => none ⟨t,e⟩)] at odd
    contradiction
  · rcases h.left with ⟨_,e|j⟩
    · omega
    apply Nat.le_of_not_gt
    intro lt
    exact no_jump F (by omega) (by omega) j
  · apply h.best y ym
    intro t a b
    exact no_jump G (by omega) (by omega)
  · intro t ht bad
    have jt := ((h.events t).mp ht).2.2
    rcases bad with l|r
    · exact no_jump F (by omega) (by omega) jt
    exact no_jump G (by omega) (by omega) jt

-- Disjointly count the bits with no jump on (l,r] and the bits with a
-- jump there. On a short tail segment the second count is at least r-l.
theorem silent_count (h : Law (rank v (k+d)) B k d) {l r : Nat}
    (rb : r ≤ B) (short : r ≤ l+k+1) {ids : List Nat}
    (nd : ids.Nodup) (sub : ids ⊆ List.range (k+d))
    (quiet : ∀ i ∈ ids, ∀ t, l < t → t ≤ r → ¬ Jump v i t) :
    ids.length + r ≤ k+d+l := by
  obtain ⟨bits,⟨dist,mem⟩,e⟩ := (rank_spec v (k+d) l r).1
  have dis : (ids ++ bits).Nodup := by
    refine List.pairwise_append.mpr ⟨nd,dist,?_⟩
    intro i hi j hj eq
    subst j
    obtain ⟨_,t,a,b,jmp⟩ := mem i hj
    exact quiet i hi t a b jmp
  have all : ids ++ bits ⊆ List.range (k+d) :=
    List.append_subset.mpr ⟨sub,fun _ m => List.mem_range.mpr (mem _ m).1⟩
  have len := count_bits dis all
  rw [List.length_append,e,List.length_range] at len
  have := h.short_rank rb short
  omega

theorem tails {ps : Nat → Profile} {ids : List Nat}
    (h : Law (rank v (k+d)) (2*k+m) k d)
    (nd : ids.Nodup) (sub : ids ⊆ List.range (k+d))
    (recs : ∀ i, Records v k m i (ps i))
    (legal : ∀ i ∈ ids, (ps i).Legal k m) : Budget (ids.map ps) k m d := by
  refine ⟨?_,?_,?_⟩
  · rw [List.length_map]
    simpa using count_bits nd sub
  · intro x _
    rw [List.filter_map,List.length_map]
    have a := silent_count h (l:=x) (r:=k) (by omega) (by omega)
      (ids:=ids.filter ((fun p : Profile => decide (p.L ≤ x)) ∘ ps))
      (List.filter_sublist.nodup nd) (fun _ m => sub (List.mem_filter.mp m).1) (by
          intro i hi t l r jt
          have small : (ps i).L ≤ x := of_decide_eq_true (List.mem_filter.mp hi).2
          have := (recs i).last t r jt
          omega)
    omega
  · intro y ym
    rw [List.filter_map,List.length_map]
    have a := silent_count h (l:=k+m) (r:=2*k+y) (by omega) (by omega)
      (ids:=ids.filter ((fun p : Profile => decide (y ≤ p.R)) ∘ ps))
      (List.filter_sublist.nodup nd) (fun _ m => sub (List.mem_filter.mp m).1) (by
          intro i hi t l r jt
          obtain ⟨mem,hy⟩ := List.mem_filter.mp hi
          have big : y ≤ (ps i).R := of_decide_eq_true hy
          obtain ⟨⟨u,hu⟩,_,bounds,_⟩ := legal i mem
          have := bounds u hu
          exact (recs i).right.2 (by omega) t l (by omega) jt)
    omega

-- Necessity holds at every span. In particular the parity condition
-- is retained when y-x exceeds the range of the short-gap proof.
theorem profiles_of_recoverable (r : Recoverable w (k+d) M k) (len : 2*k+m < M) :
    Feasible k m d := by
  classical
  let v := smooth w M k
  let ps := fun i => Classical.choose (records_exist v k m i)
  have recs (i) : Records v k m i (ps i) :=
    Classical.choose_spec (records_exist v k m i)
  let ids := (List.range (k+d)).filter fun i => decide (Active (ps i))
  have all (i) (mem : i ∈ ids) : (ps i).Legal k m :=
    (recs i).legal len (of_decide_eq_true (List.mem_filter.mp mem).2)
  have law := rank_law (supply_of_recoverable r len)
  refine ⟨ids.map ps,?_,?_,tails law (List.filter_sublist.nodup List.nodup_range)
    List.filter_sublist.subset recs all⟩
  · intro p mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    exact all i hi
  · intro x y xy ym
    obtain ⟨i,lt,wit⟩ := separate r (k+x) (k+y) (by omega) (by omega)
    obtain ⟨act,cov⟩ := (recs i).covers len xy ym
      (smooth_witness wit (by omega) (by omega))
    have mem : i ∈ ids :=
      List.mem_filter.mpr ⟨List.mem_range.mpr lt,decide_eq_true act⟩
    exact ⟨ps i,List.mem_map.mpr ⟨i,mem,rfl⟩,cov⟩

theorem profile_upper (r : Recoverable w (k+d) M k) (no : ¬ Feasible k m d) :
    M ≤ 2*k+m :=
  Nat.le_of_not_gt fun len => no (profiles_of_recoverable r len)

end Cuts

#print axioms Cuts.records_exist
#print axioms Cuts.apart
#print axioms Cuts.Records.legal
#print axioms Cuts.no_events
#print axioms Cuts.Records.parity
#print axioms Cuts.Records.covers
#print axioms Cuts.silent_count
#print axioms Cuts.tails
#print axioms Cuts.profiles_of_recoverable
#print axioms Cuts.profile_upper
