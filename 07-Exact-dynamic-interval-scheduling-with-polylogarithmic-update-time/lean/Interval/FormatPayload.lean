module

public import Interval.FormatRecords

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Format

set_option maxHeartbeats 1200000

def portTable : List Port :=
  [.first,.border,.rope,.panel,.source,.tag,
   .key,.maybe,.flag,.value,.choice,.batch,
   .median,.table,.jobs,.halves,.region,.revision,
   .stack,.item,.slots,.tokens,.split,.tree,
   .path,.moved,.routed,.setup,.operation,.depth,
   .finished,.number]

theorem port_recover (i : Port) : portTable[i.ctorIdx]? = some i := by
  cases i <;> rfl

theorem port_small (i : Port) : i.ctorIdx < 256 := by
  cases i <;> decide

def portKey : Codec τ Port :=
  count.via Port.ctorIdx (by
    intro i j eq
    have h := port_recover i
    rw [eq,port_recover] at h
    exact Option.some.inj h.symm)

def portFormat (τ : Domain) : ∀ p, Codec τ (Payload τ p)
  | .first => pair tag count
  | .border => pair maybeKey count
  | .rope => stamp pointer
  | .panel => stamp two
  | .source => stamp sources
  | .tag => tag
  | .key => point
  | .maybe => maybeKey
  | .flag => flag
  | .value => value
  | .choice => decision
  | .batch => batch
  | .median => median
  | .table => built (packet two)
  | .jobs => jobs
  | .halves => pair jobs jobs
  | .region => built (packet region)
  | .revision => built (packet (pair region point))
  | .stack => built (packet pointer)
  | .item => item
  | .slots => dict
  | .tokens => tokens
  | .split => pair tokens tokens
  | .tree => tree
  | .path => path true
  | .moved => pair tree (path true)
  | .routed => pair tree (pair (path true) dict)
  | .setup => pair tree dict
  | .operation => built (packet ctl)
  | .depth => count
  | .finished => done
  | .number => count

theorem port_room (p : Port) : (portFormat τ p).size ≤ 512 := by
  cases p <;> exact of_decide_eq_true rfl

def result (τ : Domain) : Codec τ (Sigma (Payload τ)) :=
  tagged portKey (portFormat τ) 512 port_room

theorem result_bill (p : Port) (x : Payload τ p) :
    (result τ).rent ⟨p,x⟩ = resultCells p x := by
  cases p <;> first | rfl | simp only [result,tagged,portKey,portFormat,Codec.via,count,
    atom,backing,pair,resultCells,path,tree,dict,jobs,tokens,plan,median,batch,cmds,
    Nat.zero_add,Nat.add_zero]

end Format
end Engine
end Interval.Live
