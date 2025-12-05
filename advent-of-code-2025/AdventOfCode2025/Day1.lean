import Batteries.Data.List.Basic
import AdventOfCode2025.Basic

abbrev n := 100
abbrev Dial := Fin n

def Dial.ofInt : Int → Dial
| .ofNat n => Fin.ofNat 100 n
| .negSucc k => -(Fin.ofNat 100 (k + 1))

def parseRotation (s : String) : Option Int := do
  let rot : Nat ← (s.drop 1).toNat?
  match String.ValidPos.get? s.startValidPos with
  | some 'L' => return -rot
  | some 'R' => return rot
  | _ => none

def rotations : IO (List Int) := do
  let lines ← readInputLines "Day1.txt"
  let some rotations := lines.mapM parseRotation
    | .throw "Could not parse rotations"
  return rotations

def start : Dial := 50

/-- The original method -/
def countZeros (rotations : List Int) : Nat :=
  (rotations.scanl (· + Dial.ofInt ·) start).count 0

def ans₁ : IO Nat :=
  countZeros <$> rotations

/-- Count the number of zeroes passed through adding `rot` to `current`,
  not including `current`. -/
def countZerosDuringRotation (current : Dial) (rot : Int) : Nat :=
  let extraRots := (rot.tdiv n).natAbs

  let leftoverRot := rot.tmod n
  let result := Int.add current leftoverRot
  let leftoverRotCount :=
    if current == 0 then 0
    else if result ≤ 0 || result ≥ 100 then 1 else 0

  extraRots + leftoverRotCount

/-- The method 0x434C49434B -/
def countZeros' (rotations : List Int) : Nat :=
  Prod.fst <| rotations.foldl (init := (0, start))
    fun (count, current) rot =>
      let count' := count + countZerosDuringRotation current rot
      let rot' := current + Dial.ofInt rot
      (count', rot')

def ans₂ : IO Nat :=
  countZeros' <$> rotations

#eval ans₂
