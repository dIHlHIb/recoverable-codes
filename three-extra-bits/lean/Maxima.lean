import Checks
import Replay
namespace Three
open Recover

def Maximum (n k B : Nat) : Prop :=
  (∃ w, Recoverable w n B k) ∧ ∀ w M, Recoverable w n M k → M ≤ B

def data5 : String := include_str "case5.cert"
theorem cert5 : Cuts.accept 8 28 5 data5 = true := by native_decide
theorem upper5 {w M} (h : Recoverable w 8 M 5) : M ≤ 28 := Cuts.upper cert5 h

def data6 : String := include_str "case6.cert"
theorem cert6 : Cuts.accept 9 29 6 data6 = true := by native_decide
theorem upper6 {w M} (h : Recoverable w 9 M 6) : M ≤ 29 := Cuts.upper cert6 h

def data7 : String := include_str "case7.cert"
theorem cert7 : Cuts.accept 10 32 7 data7 = true := by native_decide
theorem upper7 {w M} (h : Recoverable w 10 M 7) : M ≤ 32 := Cuts.upper cert7 h

def data8 : String := include_str "case8.cert"
theorem cert8 : Cuts.accept 11 34 8 data8 = true := by native_decide
theorem upper8 {w M} (h : Recoverable w 11 M 8) : M ≤ 34 := Cuts.upper cert8 h

def data9 : String := include_str "case9.cert"
theorem cert9 : Cuts.accept 12 36 9 data9 = true := by native_decide
theorem upper9 {w M} (h : Recoverable w 12 M 9) : M ≤ 36 := Cuts.upper cert9 h

def data10 : String := include_str "case10.cert"
theorem cert10 : Cuts.accept 13 38 10 data10 = true := by native_decide
theorem upper10 {w M} (h : Recoverable w 13 M 10) : M ≤ 38 := Cuts.upper cert10 h

def data11 : String := include_str "case11.cert"
theorem cert11 : Cuts.accept 14 40 11 data11 = true := by native_decide
theorem upper11 {w M} (h : Recoverable w 14 M 11) : M ≤ 40 := Cuts.upper cert11 h

def data12 : String := include_str "case12.cert"
theorem cert12 : Cuts.accept 15 43 12 data12 = true := by native_decide
theorem upper12 {w M} (h : Recoverable w 15 M 12) : M ≤ 43 := Cuts.upper cert12 h

theorem maxima :
    Maximum 8 5 28 ∧
    Maximum 9 6 29 ∧
    Maximum 10 7 32 ∧
    Maximum 11 8 34 ∧
    Maximum 12 9 36 ∧
    Maximum 13 10 38 ∧
    Maximum 14 11 40 ∧
    Maximum 15 12 43 := by
  obtain ⟨h5,h6,h7,h8,h9,h10,h11,h12⟩ := attainable
  exact ⟨⟨⟨w5,h5⟩,fun _ _ => upper5⟩,
         ⟨⟨w6,h6⟩,fun _ _ => upper6⟩,
         ⟨⟨w7,h7⟩,fun _ _ => upper7⟩,
         ⟨⟨w8,h8⟩,fun _ _ => upper8⟩,
         ⟨⟨w9,h9⟩,fun _ _ => upper9⟩,
         ⟨⟨w10,h10⟩,fun _ _ => upper10⟩,
         ⟨⟨w11,h11⟩,fun _ _ => upper11⟩,
         ⟨⟨w12,h12⟩,fun _ _ => upper12⟩⟩

#print axioms cert5
#print axioms upper5
#print axioms cert6
#print axioms upper6
#print axioms cert7
#print axioms upper7
#print axioms cert8
#print axioms upper8
#print axioms cert9
#print axioms upper9
#print axioms cert10
#print axioms upper10
#print axioms cert11
#print axioms upper11
#print axioms cert12
#print axioms upper12
#print axioms maxima
end Three
