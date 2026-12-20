module

public import Interval.FormatNodes

@[expose] public section

namespace Interval.Live
open Direct
open RAM Eval Phys
open OrderedKeys (Token Tree Slots finish LegalStream)
variable {τ : Domain}

namespace Engine

set_option Elab.async false

namespace Format

/-- Uniform layouts for every record category. Empty host pointers
and list terminators are inline. Extra control and free-list links use
the fixed slack in Fits. The output is kept separately at halt. -/
structure Rooms (τ : Domain) : Prop where
  req : Fits (request τ)
  fr : Fits (frame τ)
  ret : Fits (result τ)
  array : Fits (cell (τ:=τ))
  spatialHead : Fits (spatial (τ:=τ))
  slotHead : Fits (trie (τ:=τ))
  planHead : Fits (branch (τ:=τ))
  jobCell : Fits (τ:=τ) (pair job jobs)
  tokenCell : Fits (τ:=τ) (pair token tokens)
  cmdCell : Fits (τ:=τ) (pair orders cmds)
  pathCell : Fits (τ:=τ) (pair flag (path true))
  handleCell : Fits (τ:=τ) (pair count handles)
  spanCell : Fits (τ:=τ) (pair span data)
  publicOut : Fits (τ:=τ) reply
  entryTag : ∀ i : Entry, i.ctorIdx < 256
  returnTag : ∀ i : Return, i.ctorIdx < 256
  portTag : ∀ i : Port, i.ctorIdx < 256

theorem rooms (τ : Domain) : Rooms τ := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,entry_small,return_small,port_small⟩
  · change 4*513+16 ≤ 4096; decide
  · change 4*513+16 ≤ 4096; decide
  · change 4*513+16 ≤ 4096; decide
  all_goals
    simp only [Fits,cell,head,links,spatial,trie,branch,orders,reply,server,pool,span,
      pair,count,Codec.via,point,pointer,bank,tree,dict,flag,value,maybe,either,
      ctl,state,token,job,item,tag,cmds,tokens,jobs,key,Codec.inline,atom,nil,
      path,plan,command,handles,data]
    decide

structure Lists (τ : Domain) : Prop where
  jobsOk : ∀ xs : Jobs τ, listCost (τ:=τ) job jobs xs = xs.length
  tokensOk : ∀ xs : Toks τ, listCost (τ:=τ) token tokens xs = xs.length
  cmdOk : ∀ xs : Commands τ, listCost (τ:=τ) orders cmds xs = xs.length
  pathOk : ∀ xs, listCost (τ:=τ) flag (path true) xs = xs.length
  handleOk : ∀ xs, listCost (τ:=τ) count handles xs = xs.length
  spanOk : ∀ xs, listCost (τ:=τ) span data xs = xs.length

theorem lists (τ : Domain) : Lists τ := by
  constructor <;> exact list_bill (fun _ => rfl) (fun _ => rfl)

variable {a b : Port}

def reserved : {a : Port} → Stack τ b a → Nat
  | _,.empty => 0
  | _,.more (i:=i) (j:=j) k s => 1 + external (frame τ) ⟨i,j,k⟩ + reserved s

def busy : {a : Port} → Instr τ a → Nat
  | i,.ret v => 1 + external (result τ) ⟨i,v⟩
  | i,.go q => 1 + external (request τ) ⟨i,q⟩
  | j,.push (a:=i) q k =>
    1 + external (request τ) ⟨i,q⟩ + (1 + external (frame τ) ⟨i,j,k⟩)

/-- Count typed record heads plus all their owned external cells. -/
def used : Config τ a → Nat
  | .halt v => external (result τ) ⟨a,v⟩
  | .live i s => busy i + reserved s

theorem reserved_ok (s : Stack τ b a) : reserved s = s.space := by
  induction s with
  | empty => rfl
  | more k s ih =>
    rw [reserved,external,Codec.exactRent,frame_bill,ih]
    rfl

theorem busy_ok (i : Instr τ a) : busy i = i.space := by
  cases i <;> simp only [busy,external,Codec.exactRent,frame_bill,result_bill,request_bill,
    Instr.space,Frame.charge]

theorem used_ok (x : Config τ a) : used x = scratch x := by
  cases x with
  | halt v => rw [used,external,Codec.exactRent,result_bill]; rfl
  | live i s => rw [used,busy_ok,reserved_ok]; rfl

end Format
end Engine
end Interval.Live
