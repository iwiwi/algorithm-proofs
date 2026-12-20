module

public import Interval.PhysHistory

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

/- The controller uses only a finite collection of record layouts.
Lengths of vectors are cached. Arrays, immutable subtrees, paths and
plans travel by reference. A Buffer in a return frame owns its list
cells. The elements other than a job or a token are fixed-size also. -/
structure Stamped (τ : Domain) (α : Type) where
  mem : Heap τ
  value : α
  bill : Nat

structure Built (τ : Domain) (α : Type) where
  mem : Heap τ
  value : α

structure Done (τ : Domain) where
  state : Phys.State τ
  dropped : Nat
  middle : Phys.Control τ
  retireHost : Bool

/-- Parameters for the two variants of the repair predicate.
Only addresses and one threshold are saved. -/
structure Test (τ : Domain) where
  u : Window τ
  v : Window τ
  prior : Option (Ptr τ × Point τ)

/-- Result codes for the return stack. -/
inductive Port where
  | first | border | rope | panel | source
  | tag | key | maybe | flag | value | choice
  | batch | median | table | jobs | halves | region | revision | stack
  | item | slots | tokens | split | tree | path | moved | routed | setup
  | operation | depth | finished | number

abbrev Payload (τ : Domain) : Port → Type
  | .first => Tag τ × Nat
  | .border => Option (Point τ) × Nat
  | .rope => Stamped τ (Ptr τ)
  | .panel => Stamped τ (Two τ)
  | .source => Stamped τ (Sources τ)
  | .tag => Tag τ
  | .key => Point τ
  | .maybe => Option (Point τ)
  | .flag => Bool
  | .value => Value τ
  | .choice => Choice τ
  | .batch => Batch τ
  | .median => Median τ
  | .table => Built τ (Packet (Two τ))
  | .jobs => Pool τ.T
  | .halves => Pool τ.T × Pool τ.T
  | .region => Built τ (Packet (Phys.Region τ))
  | .revision => Built τ (Packet (Phys.Region τ × Point τ))
  | .stack => Built τ (Packet (Ptr τ))
  | .item => Option (Job τ.T)
  | .slots => Slots τ
  | .tokens => List (Token τ)
  | .split => List (Token τ) × List (Token τ)
  | .tree => Tree τ
  | .path => Path
  | .moved => Tree τ × Path
  | .routed => Tree τ × Path × Slots τ
  | .setup => Tree τ × Slots τ
  | .operation => Built τ (Packet (Phys.Control τ))
  | .depth | .number => Nat
  | .finished => Done τ

/-- Observed live vector records of the result. Persistent arrays and
host nodes are in separate regions with their own accounting. -/
def resultCells : (k : Port) → Payload τ k → Nat
  | .jobs,v => v.length
  | .halves,v => v.1.length + v.2.length
  | .tokens,v => v.length
  | .split,v => v.1.length + v.2.length
  | .path,v => v.length
  | .moved,v => v.2.length
  | .routed,v => v.2.1.length
  | .batch,v => v.actions.length
  | .median,v => planCells v.plan + v.rest.length
  | _,_ => 0

def meter {α : Type} (a : Op τ α) : Stamped τ α := ⟨a.mem,a.value,a.code.time⟩
def erase {α : Type} (a : Op τ α) : Built τ α := ⟨a.mem,a.value⟩

abbrev Rgn := Phys.Region
abbrev Ctl := Phys.Control
abbrev J (τ : Domain) := Job τ.T
abbrev Jobs (τ : Domain) := Pool τ.T
abbrev Toks (τ : Domain) := List (Token τ)

end Engine
end Interval.Live
