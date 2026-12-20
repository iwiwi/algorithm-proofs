module

public import Interval.CensusNames

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

open Format (Field)

set_option maxHeartbeats 3000000

def resultTags : (a : Port) → Payload τ a → List (Field τ)
  | .first,_ => []
  | .border,_ => []
  | .rope,v => [.bank v.mem]
  | .panel,v => [.bank v.mem]
  | .source,v => [.bank v.mem]
  | .tag,_ => []
  | .key,_ => []
  | .maybe,_ => []
  | .flag,_ => []
  | .value,_ => []
  | .choice,_ => []
  | .batch,_ => []
  | .median,_ => []
  | .table,v => [.bank v.mem]
  | .jobs,_ => []
  | .halves,_ => []
  | .region,v => [.bank v.mem]
  | .revision,v => [.bank v.mem]
  | .stack,v => [.bank v.mem]
  | .item,_ => []
  | .slots,v => [.slots v]
  | .tokens,_ => []
  | .split,_ => []
  | .tree,v => [.spatial v]
  | .path,v => [.path true v]
  | .moved,v => [.spatial v.1,.path true v.2]
  | .routed,v => [.spatial v.1,.path true v.2.1,.slots v.2.2]
  | .setup,v => [.spatial v.1,.slots v.2]
  | .operation,v => [.bank v.mem,.spatial v.value.out.tree,.slots v.value.out.slots]
  | .depth,_ => []
  | .finished,v => [.bank v.state.mem,.spatial v.state.ctl.tree,.slots v.state.ctl.slots,.spatial v.middle.tree,.slots v.middle.slots]
  | .number,_ => []

theorem result_tags (a : Port) (v : Payload τ a) :
    (resultFields (τ:=τ) (a:=a) v).filter track = resultTags (τ:=τ) a v := by
  rw [code_result]
  cases a <;> simp only [Format.portFormat,resultTags] <;> census_reads

attribute [local simp] resultTags

end Census
end Engine
end Interval.Live
