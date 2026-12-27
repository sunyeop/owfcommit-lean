import OwfCommit.Arguments.Reduction.GridNPBase

/-! The triangular region j + t ≤ fuel contains every cell that can affect
the answer. The circuit lays this region out inside a square for simple
index arithmetic. A single final gate reads the answer in cell zero. -/
namespace OwfCommit.GridNP

open VerifierNetwork WordAlgorithmSlice
noncomputable section
set_option backward.isDefEq.respectTransparency false

inductive Direction where
  | top | left | here | right
  deriving Fintype, DecidableEq

inductive Kind (α : Type) where
  | fixed (z : α) (data : Option Bool)
  | raw (z : α)
  | advance (z : α) (first : Bool)
  | output
  deriving Fintype, DecidableEq

abbrev Port (α : Type) := Direction × α

def neighbour (j : ℕ) : Direction → ℕ
  | .top => 0
  | .left => j-1
  | .here => j
  | .right => j+1

def gridSize (k fuel : ℕ) := (fuel+1)*(fuel+1)*(k+1)

def timeAt (k fuel i : ℕ) := i / (k+1) / (fuel+1)
def columnAt (k fuel i : ℕ) := i / (k+1) % (fuel+1)
def start (x : Message) := 2*x.length+1

variable {α : Type} {k : ℕ} (e : α ≃ Fin (k+1))

def tag (i : ℕ) : α := e.symm ⟨i % (k+1),Nat.mod_lt _ (by omega)⟩

def loc (fuel t j : ℕ) (z : α) := (t*(fuel+1)+j)*(k+1)+(e z).val

def gate (x : Message) (w fuel i : ℕ) : Kind α :=
  let j := columnAt k fuel i
  let z := tag e i
  if i = gridSize k fuel then .output
  else if timeAt k fuel i = 0 then
    if j < start x then .fixed z ((joinWords x [])[j]?)
    else if j < start x + w then .raw z
    else .fixed z none
  else .advance z (j == 0)

def source (x : Message) (w fuel i : ℕ) (p : Port α) : ℕ :=
  let j := columnAt k fuel i
  let t := timeAt k fuel i
  if i = gridSize k fuel then w + loc e fuel fuel 0 p.2
  else if t = 0 then j - start x
  else w + loc e fuel (t-1) (neighbour j p.1) p.2

def net (x : Message) (w fuel : ℕ) (hw : 0 < w) : Network (Kind α) (Port α) where
  width := w
  positive := hw
  last := gridSize k fuel
  kind := gate e x w fuel
  port i p := min (source e x w fuel i p) (w+i-1)
  earlier i _ p := lt_of_le_of_lt (min_le_right _ _) (by omega)

end
end OwfCommit.GridNP
