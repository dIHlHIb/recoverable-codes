import Decoder
namespace Three
open Recover
def w5 := walk [1, 3, 5, 4, 6, 0, 1, 2, 3, 4, 5, 6, 0, 7, 1, 4, 3, 6, 5, 2, 0, 1, 4, 6, 5, 3, 0]
def w6 := walk [1, 2, 4, 5, 6, 8, 0, 1, 2, 3, 4, 5, 6, 7, 8, 2, 1, 4, 0, 6, 5, 3, 2, 8, 4, 1, 6, 5]
def w7 := walk [1, 2, 4, 5, 6, 7, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 2, 0, 4, 1, 6, 5, 3, 7, 2, 9, 4, 0, 6, 5]
def w8 := walk [1, 2, 4, 6, 5, 7, 9, 10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 2, 1, 0, 5, 4, 3, 7, 6, 9, 2, 1, 10, 5, 4]
def w9 := walk [1, 3, 5, 4, 6, 8, 10, 11, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 1, 0, 11, 4, 3, 2, 6, 5, 9, 8, 1, 0, 10, 4, 3]
def w10 := walk [1, 3, 5, 4, 6, 7, 9, 11, 12, 10, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 1, 0, 12, 4, 3, 6, 7, 5, 2, 10, 9, 1, 0, 11, 4]
def w11 := walk [1, 2, 4, 5, 6, 8, 10, 13, 9, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 2, 1, 0, 5, 6, 4, 3, 9, 8, 11, 12, 10, 2, 1]
def w12 := walk [1, 2, 4, 5, 6, 7, 9, 11, 14, 10, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 2, 1, 0, 4, 6, 7, 5, 3, 10, 9, 12, 13, 11, 2, 1]

theorem walk5_ok : check w5 8 28 5 = true := by native_decide
theorem walk6_ok : check w6 9 29 6 = true := by native_decide
theorem walk7_ok : check w7 10 32 7 = true := by native_decide
theorem walk8_ok : check w8 11 34 8 = true := by native_decide
theorem walk9_ok : check w9 12 36 9 = true := by native_decide
theorem walk10_ok : check w10 13 38 10 = true := by native_decide
theorem walk11_ok : check w11 14 40 11 = true := by native_decide
theorem walk12_ok : check w12 15 43 12 = true := by native_decide

theorem attainable :
    Recoverable w5 8 28 5 ∧
    Recoverable w6 9 29 6 ∧
    Recoverable w7 10 32 7 ∧
    Recoverable w8 11 34 8 ∧
    Recoverable w9 12 36 9 ∧
    Recoverable w10 13 38 10 ∧
    Recoverable w11 14 40 11 ∧
    Recoverable w12 15 43 12 :=
  ⟨sound (by decide) walk5_ok,
   sound (by decide) walk6_ok,
   sound (by decide) walk7_ok,
   sound (by decide) walk8_ok,
   sound (by decide) walk9_ok,
   sound (by decide) walk10_ok,
   sound (by decide) walk11_ok,
   sound (by decide) walk12_ok⟩
#print axioms walk5_ok
#print axioms walk6_ok
#print axioms walk7_ok
#print axioms walk8_ok
#print axioms walk9_ok
#print axioms walk10_ok
#print axioms walk11_ok
#print axioms walk12_ok
#print axioms attainable
end Three
