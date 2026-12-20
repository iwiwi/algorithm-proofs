module

public import Interval.CensusCodec

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Census

open Format (Field Codec)

theorem treeRefs (x : Tree τ) : readout Format.tree x = [.spatial x] := rfl
theorem trieRefs (x : Slots τ) : readout Format.dict x = [.slots x] := rfl
theorem bankRefs (x : Heap τ) : readout Format.bank x = [.bank x] := rfl
theorem pathRefs (k : Bool) (x : Path) :
    readout (Format.path (τ:=τ) k) x = [.path k x] := rfl

theorem countRefs (x : Nat) : readout (Format.count (τ:=τ)) x = [] := rfl
theorem flagRefs (x : Bool) : readout (Format.flag (τ:=τ)) x = [] := rfl
theorem tokenRefs (x : Token τ) : readout (Format.token (τ:=τ)) x = [] := rfl
theorem jobRefs (x : J τ) : readout (Format.job (τ:=τ)) x = [] := rfl
theorem paramRefs (x : Params) : readout (Format.param (τ:=τ)) x = [] := rfl
theorem nilRefs (x : Unit) : readout (Format.nil (τ:=τ)) x = [] := rfl
theorem cmdsRefs (x : Commands τ) : readout (Format.cmds (τ:=τ)) x = [] := rfl
theorem jobsRefs (x : Jobs τ) : readout (Format.jobs (τ:=τ)) x = [] := rfl
theorem tokensRefs (x : Toks τ) : readout (Format.tokens (τ:=τ)) x = [] := rfl
theorem planRefs (x : Plan τ) : readout (Format.plan (τ:=τ)) x = [] := rfl
theorem batchRefs (x : Batch τ) : readout (Format.batch (τ:=τ)) x = [] := rfl
theorem medianRefs (x : Median τ) : readout (Format.median (τ:=τ)) x = [] := rfl
theorem itemRefs (x : Option (J τ)) : readout (Format.item (τ:=τ)) x = [] := by
  cases x <;> rfl
theorem maybeKeyRefs (x : Option (Point τ)) : readout (Format.maybeKey (τ:=τ)) x = [] := by
  cases x with
  | none => rfl
  | some p => exact point p
theorem fenceRefs (x : Fence τ) : readout (Format.fence (τ:=τ)) x = [] := by
  cases x <;> rfl
theorem editRefs (x : Edit τ.T) : readout (Format.edit (τ:=τ)) x = [] := by
  cases x <;> rfl

variable {a d : Port}

def reqFields (q : Req τ a) := (Format.request τ).put ⟨a,q⟩
def frameFields (k : Frame τ a d) := (Format.frame τ).put ⟨a,d,k⟩
def resultFields (v : Payload τ a) := (Format.result τ).put ⟨a,v⟩

theorem code_req (q : Req τ a) :
    (reqFields q).filter track =
      let z := Format.entryPack ⟨a,q⟩
      readout (Format.entryFormat τ z.1) z.2 := rfl

theorem code_frame (k : Frame τ a d) :
    (frameFields k).filter track =
      let z := Format.returnPack ⟨a,d,k⟩
      readout (Format.returnFormat τ z.1) z.2 := rfl

theorem code_result (v : Payload τ a) :
    (resultFields (τ:=τ) (a:=a) v).filter track =
      readout (Format.portFormat τ a) v := rfl

macro "census_reads" : tactic => `(tactic| (
  simp only [byPair,stamp,packet,built,point,value,tag,pointer,decision,
    pairFit,base,source,window,region,test,ctl,state,done,treeRefs,trieRefs,
    bankRefs,pathRefs,countRefs,flagRefs,tokenRefs,jobRefs,paramRefs,nilRefs,cmdsRefs,jobsRefs,tokensRefs,planRefs,batchRefs,medianRefs,itemRefs,maybeKeyRefs,fenceRefs,editRefs,
    List.nil_append,List.cons_append]
))

end Census
end Engine
end Interval.Live
