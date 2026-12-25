import Decoder
namespace Recover
def example13 := walk [
  1,2,4,6,5,7,8,10,12,15,11,13,14,
  0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,0,1,2,
  5,4,7,8,6,3,11,10,13,14,12,0,1]
theorem lower13 : Recoverable example13 16 46 13 := by
  apply sound (by decide)
  native_decide
#print axioms lower13
end Recover
