set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace TM17.Bits

def pattern (d n : Nat) := ((1 <<< (d*n))-1) / ((1<<<d)-1)
def stripe (s w d:Nat) : Nat := pattern d (w/d+2) >>> (s%d)
def joined (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => f x ||| joined f xs
def area (s pad cnt : Nat) (ds ps : List Nat) : Bool :=
 let width := 2*cnt+pad
 let clean := ((1 <<< width)-1) ^^^ joined (stripe s width) ds
 let covered := joined (fun p => clean <<< p) ps
 let target := pattern 2 cnt <<< pad
 (covered &&& target) == target

def tiny : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383]
def mini : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
def mid : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]
end TM17.Bits
