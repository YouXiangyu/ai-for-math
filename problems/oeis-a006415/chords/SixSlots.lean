import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import MapCount

/-! A verified small census for the six red slots model of A006415.
    An edge is an unordered pair in increasing order. -/
namespace A006415.SixSlots

abbrev Slot := Fin 6
abbrev Edge := Slot × Slot

def slots : List Slot := List.finRange 6

def edges : List Edge :=
  slots.flatMap fun a => (slots.filter fun b => a < b).map (a, ·)

def boundary (e : Edge) : Bool :=
  e.2.val = e.1.val + 1 || (e.1.val = 0 && e.2.val = 5)

def pairings : Nat → List Slot → List (List Edge)
  | 0, xs => if xs.isEmpty then [[]] else []
  | _ + 1, [] => []
  | n + 1, a :: xs => xs.flatMap fun b =>
      (pairings n (xs.erase b)).map fun rest => (a,b) :: rest

def reds : List (List Edge) := pairings 3 slots

/-- Alternation of edges of the same color on the cycle. -/
def cross (e f : Edge) : Bool :=
  (e.1 < f.1 && f.1 < e.2 && e.2 < f.2) ||
  (f.1 < e.1 && e.1 < f.2 && f.2 < e.2)

/-- The red ends inside the blue arc from gap i to gap j are i+1,...,j. -/
def meets (r b : Edge) : Bool :=
  (b.1 < r.1 && r.1 ≤ b.2) != (b.1 < r.2 && r.2 ≤ b.2)

def pairMate (r : List Edge) (i : Slot) : Slot :=
  match r.find? (fun e => e.1 == i || e.2 == i) with
  | some e => if e.1 == i then e.2 else e.1
  | none => i

def faceNext (r : List Edge) (i : Slot) : Slot := pairMate r i + 1

/-- One least slot per cycle of the six-slot face permutation. -/
def faces (r : List Edge) : Nat :=
  (slots.filter fun i => (List.range 6).all fun j =>
    decide (i ≤ ((faceNext r)^[j]) i)).length

def torusReds : List (List Edge) := reds.filter fun r => faces r == 2

/-- A noncrossing blue chord with no red neighbor is isolated.  Otherwise
    suppress blue vertices, joining two reds when they share a blue neighbor.
    A graph on three red vertices is connected exactly when none is isolated. -/
def joined (r b : List Edge) : Bool :=
  (b.all fun f => r.any fun e => meets e f) &&
  (r.all fun e => r.any fun g =>
    e != g && (cross e g || b.any fun f => meets e f && meets g f))

def noncrossing (b : List Edge) : Bool := b.all fun e => b.all fun f => !cross e f

/-- Enumerate all noncrossing subsets by include/exclude on their first edge. -/
def supports : List Edge → List (List Edge)
  | [] => [[]]
  | e :: es =>
    let rest := supports es
    rest ++ (rest.filter fun bs => bs.all fun f => !cross e f).map (e :: ·)

def counts (ss : List (List Edge)) : List Nat :=
  let all := torusReds.flatMap fun r => ss.filter (joined r)
  (List.range 10).map fun k => all.countP fun b => b.length == k

def diagCounts : List Nat := counts (supports (edges.filter fun e => !boundary e))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem red_geometry :
    reds.length = 15 ∧ torusReds.length = 10 ∧
    (reds.all fun r => (faces r == 2) == (r.any fun e => r.any (cross e))) = true ∧
    (reds.all fun r => (edges.filter boundary).all fun e =>
      (r.filter fun f => meets f e).length == 1) = true ∧
    ((edges.filter boundary).all fun e => edges.all fun f => !cross e f) = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem diagonals_verified :
    diagCounts = [4, 54, 150, 110, 0, 0, 0, 0, 0, 0] := by decide

/-- One can choose any subset of the six sides; each is a pendant blue vertex.
    The binomial counts all such subsets of the prescribed size. -/
def sideExtension (n : Nat) : Nat :=
  ((List.range (n+1)).map fun j => diagCounts[j]! * Nat.choose 6 (n-j)).sum

theorem histogram_verified :
    (List.range 10).map sideExtension = [4,78,534,1900,4050,5484,4778,2604,810,110] := by
  unfold sideExtension
  rw [diagonals_verified]
  decide

end A006415.SixSlots
