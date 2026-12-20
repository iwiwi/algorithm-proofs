module

public import Shellsort.Model

@[expose] public section
namespace Shellsort

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- One full-cost input for [26,9,7,4,1]. -/
def input1 : List Nat :=
  [46,30,9,20,27,21,39,24,41,34,12,8,5,15,13,1,
   19,29,25,4,0,2,23,32,37,44,47,45,11,26,31,22,
   40,35,42,38,43,10,7,17,14,18,28,33,36,16,3,6]

theorem attains1 : Input 48 input1 ∧ cost input1 [26,9,7,4,1] = 418 := by
  unfold Input
  decide +kernel

/-- One full-cost input for [47,26,9,7,4,1]. -/
def input2 : List Nat :=
  [14,17,32,18,37,31,41,45,22,11,9,26,13,29,24,1,
   36,8,6,4,0,2,35,47,40,44,16,20,34,25,39,33,
   42,46,43,12,10,27,21,30,28,23,38,19,7,5,3,15]

theorem attains2 : Input 48 input2 ∧ cost input2 [47,26,9,7,4,1] = 418 := by
  unfold Input
  decide +kernel

end Shellsort

