import AdventOfCode2025.Basic

abbrev Joltage := Fin 10 -- could restrict to nonzero but this works fine

/-- A bank of batteries, each with some joltage. -/
abbrev Bank := Array Joltage

instance : Max Joltage :=
  maxOfLe

instance : Max (Joltage × Joltage) where
  max x y := if x.1 < y.1 then y else if x.1 > y.1 then x else (x.1, max x.2 y.2)

def Bank.maxTwoBatteriesSlow (b : Bank) (h : b.size ≥ 2) : Joltage × Joltage :=
  let n := b.size
  (List.finRange n|>.flatMap fun j =>
    List.finRange j.val|>.map fun i =>
      (b[i], b[j]))
  |>.max <| by
    simp only [ne_eq, List.flatMap_eq_nil_iff, List.mem_finRange, true_implies, List.map_eq_nil_iff]
    intro h'
    have := h' ⟨1, Nat.lt_of_lt_of_le (by decide) h⟩
    contradiction

def parseBank (s : String) : Option Bank :=
  s.toList.toArray.mapM Char.toDigit?

def banks : IO (List Bank) := do
  let lines ← readInputLines "Day3_ex1.txt"
  match lines.mapM parseBank with
  | some banks => return banks
  | none => .error "Failed to parse banks"
