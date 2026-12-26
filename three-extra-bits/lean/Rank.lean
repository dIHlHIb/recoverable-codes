import Bounds
namespace Cuts
open Recover

/- Count coordinates that change on the steps (l,r]. For any enclosing
   interval in the exclusion range, splitting off either side of a cut
   strictly reduces the count. -/
abbrev Count := Nat → Nat → Nat

def Split (f : Count) (B k x y t : Nat) :=
  x < t ∧ t ≤ y ∧ ∀ l r, x ≤ l+k → l < t → t ≤ r → r ≤ y+k → r ≤ B →
    f l (t-1) < f l r ∧ f t r < f l r

structure Law (f : Count) (B k d : Nat) : Prop where
  cap : ∀ l r, f l r ≤ k+d
  mono : ∀ {a b l r}, l ≤ a → b ≤ r → f a b ≤ f l r
  cut : ∀ {x y}, x < y → y ≤ B → y ≤ x + 2*k + 2 → ∃ t, Split f B k x y t

def Has (v : Words) (n l r m : Nat) :=
  ∃ bits, Used v n (l+1) r bits ∧ bits.length = m

theorem rank_exists (v : Words) (n l r : Nat) :
    ∃ m, Has v n l r m ∧ ∀ j, Has v n l r j → j ≤ m := by
  apply greatest (m:=n)
  · rintro _ ⟨bits,h,rfl⟩
    exact used_bound h
  · exact ⟨[],⟨by simp,by simp⟩,rfl⟩

noncomputable def rank (v : Words) (n : Nat) : Count :=
  fun l r => Classical.choose (rank_exists v n l r)

variable {v : Words} {B k d n : Nat}
theorem rank_spec (v : Words) (n l r : Nat) :
    Has v n l r (rank v n l r) ∧ ∀ j, Has v n l r j → j ≤ rank v n l r :=
  Classical.choose_spec (rank_exists v n l r)

theorem rank_mono {a b l r : Nat} (la : l ≤ a) (br : b ≤ r) :
    rank v n a b ≤ rank v n l r := by
  obtain ⟨bits,⟨nd,h⟩,e⟩ := (rank_spec v n a b).1
  apply (rank_spec v n l r).2
  refine ⟨bits,⟨nd,?_⟩,e⟩
  intro i mem
  obtain ⟨lt,t,x,y,j⟩ := h i mem
  exact ⟨lt,t,by omega,by omega,j⟩

theorem rank_law (s : Supply v (k+d) B k) : Law (rank v (k+d)) B k d := by
  refine ⟨?_,fun l r => rank_mono l r,?_⟩
  · intro l r
    obtain ⟨_,used,e⟩ := (rank_spec v (k+d) l r).1
    exact e ▸ used_bound used
  intro x y xy yB short
  obtain ⟨t,xt,ty,L,R⟩ := s x y xy yB short
  refine ⟨t,xt,ty,?_⟩
  intro l r xl lt tr ry rb
  constructor
  · obtain ⟨bits,used,e⟩ := (rank_spec v (k+d) l (t-1)).1
    obtain ⟨i,h⟩ := grow_right used (by omega) (by omega) (by omega) L
    have a := (rank_spec v (k+d) l t).2 _ ⟨i::bits,h,rfl⟩
    rw [List.length_cons,e] at a
    exact Nat.le_trans a (rank_mono (Nat.le_refl _) tr)
  · obtain ⟨bits,used,e⟩ := (rank_spec v (k+d) t r).1
    obtain ⟨i,h⟩ := grow_left used (by omega) ry tr rb R
    have a := (rank_spec v (k+d) (t-1) r).2 _
      ⟨i::bits,by rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]; exact h,rfl⟩
    rw [List.length_cons,e] at a
    exact Nat.le_trans a (rank_mono (by omega) (Nat.le_refl _))

def mirror (f : Count) (B : Nat) : Count := fun l r => f (B-r) (B-l)

variable {f : Count}
theorem Law.mirror_law (h : Law f B k d) : Law (mirror f B) B k d := by
  refine ⟨fun _ _ => h.cap _ _,?_,?_⟩
  · intro a b l r la br
    exact h.mono (Nat.sub_le_sub_left br _) (Nat.sub_le_sub_left la _)
  intro x y xy yB short
  obtain ⟨t,l,r,H⟩ := h.cut (x:=B-y) (y:=B-x) (by omega) (by omega) (by omega)
  refine ⟨B-t+1,by omega,by omega,?_⟩
  intro a b l' m p q u
  obtain ⟨h₁,h₂⟩ := H (B-b) (B-a) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold mirror
  rw [show B - (B-t+1-1) = t by omega, show B - (B-t+1) = t-1 by omega]
  exact ⟨h₂,h₁⟩

theorem Law.short_rank (h : Law f B k d) {l r : Nat} (rb : r ≤ B) (s : r ≤ l+k+1) :
    r ≤ l + f l r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases p : l ≤ r
    · obtain ⟨t,a,b,H⟩ := h.cut (x:=r) (y:=r+1) (by omega) rb (by omega)
      have e : t = r+1 := by omega
      subst t
      have := (H l (r+1) (by omega) (by omega) (by omega) (by omega) rb).1
      rw [Nat.add_sub_cancel] at this
      have := ih (by omega) (by omega)
      omega
    omega
end Cuts

#print axioms Cuts.rank_exists
#print axioms Cuts.rank_spec
#print axioms Cuts.rank_mono
#print axioms Cuts.rank_law
#print axioms Cuts.Law.mirror_law
#print axioms Cuts.Law.short_rank
