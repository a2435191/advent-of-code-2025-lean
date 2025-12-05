import AdventOfCode2025.Basic

def parseRange (s : String) : Option (Nat × Nat) := do
  let [fst, snd] := s.splitOn "-" | none
  return (←fst.toNat?, ←snd.toNat?)

def productIDRanges : IO (List (Nat × Nat)) := do
  let raw ← readInput "Day2.txt"
  let some result := (raw.splitOn ",").mapM parseRange
    | .throw "Failed to parse ID ranges"
  return result

def productIDs : IO (List Nat) :=
  productIDRanges <&> List.flatMap fun (lo, hi) =>
    List.range' lo ((hi : Int) - lo + 1).toNat

def toDigitsArray (n : Nat) (capacityGuess : Nat := 1 + n.log2 / 3) : Array (Fin 10) :=
  letI arr := Array.emptyWithCapacity (α := Fin 10) capacityGuess
  go (dbgTraceIfShared "shared (1)" arr) n
where go arr k :=
  if h : k < 10 then
    (dbgTraceIfShared "shared (2)" arr).push ⟨k, h⟩
  else
    go ((dbgTraceIfShared "shared (3)" arr).push ⟨k % 10, Nat.mod_lt _ (by decide)⟩) (k / 10)

/-- Is `arr` made up of `numReps` many repeated subarrays? -/
def isRepeated [BEq α] (arr : Array α) (numReps : Nat) : Bool :=
  let m := arr.size
  if h : m % numReps = 0 then
    have : numReps ∣ m := Nat.dvd_of_mod_eq_zero h
    let repSize := Nat.divExact m numReps this
    List.finRange numReps
      |>.tail
      |>.all fun rep =>
        List.finRange repSize|>.all fun offset =>
          have h₁ := calc
            _ < rep * repSize + repSize := Nat.add_lt_add_left offset.is_lt _
            _ = (rep + 1) * repSize := (Nat.add_one_mul ..).symm
            _ ≤ numReps * repSize := Nat.mul_le_mul_right _ rep.is_lt
            _ = m := Nat.mul_div_eq_iff_dvd.mpr this
          have h₂ := calc
            _ < repSize := offset.is_lt
            _ ≤ m := Nat.div_le_self m numReps

          arr[rep * repSize + offset]'h₁ == arr[offset]'h₂
  else false

def isInvalidID (n : Nat) : Bool :=
  inline <| isRepeated (toDigitsArray n 15) 2

def ans₁ : IO Nat := do
  let IDs ← productIDs
  return (IDs.filter isInvalidID).sum

-- #eval ans₁

def isInvalidID' (n : Nat) : Bool :=
  let digits := toDigitsArray n 15
  List.range' 2 (digits.size - 1) -- [2, 3, ..., digits.size]
    |>.any (isRepeated digits)

def ans₂ : IO Nat := do
  let IDs ← productIDs
  return (IDs.filter isInvalidID').sum

-- #eval ans₂
