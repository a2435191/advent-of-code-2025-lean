def inputPrefix : System.FilePath :=
  System.mkFilePath ["AdventOfCode2025", "Inputs"]

def readInput (fileName : String) : IO String :=
  IO.FS.readFile (inputPrefix / fileName)

def readInputLines (fileName : String) (removeTrailingWhitespace := true) : IO (List String) := do
  let raw ← readInput fileName
  let fullString :=
    if removeTrailingWhitespace then raw.trimRight
    else raw
  return fullString.crlfToLf.splitOn "\n"

def Char.toDigit? (c : Char) : Option (Fin 10) :=
  if h : '0' ≤ c ∧ c ≤ '9' then
    some <| Fin.mk (c.toNat - '0'.toNat) <| by
      rw [Nat.lt_succ_iff, Nat.sub_le_iff_le_add,
        show 9 + '0'.toNat = '9'.toNat by rfl]
      exact h.right
  else none
