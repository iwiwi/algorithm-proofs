module

public import Interval.CensusProgram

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

/-- Owned lists and plans already have charges by Format.used.
Here we retain all bank, spatial, trie and path fields, including
aliases and empty references. -/
def track : Field τ → Bool
  | .spatial _ | .slots _ | .bank _ | .path .. => true
  | _ => false

def readout {α : Type} (c : Codec τ α) (x : α) := (c.put x).filter track

variable {α β : Type} {ι : Type}

theorem byPair (c : Codec τ α) (d : Codec τ β) (x : α × β) :
    readout (Format.pair c d) x = readout c x.1 ++ readout d x.2 := List.filter_append _ _

theorem via (c : Codec τ β) (g : α → β) (h) (x : α) :
    readout (c.via g h) x = readout c (g x) := rfl

theorem inlineRead (c : Codec τ α) (h) (x : α) :
    readout (c.inline h) x = readout c x := rfl

theorem optional (c : Codec τ α) (h) (x : Option α) :
    readout (Format.maybe c h) x =
      match x with
      | none => []
      | some a => readout c a := by cases x <;> rfl

theorem stamp (c : Codec τ α) (x : Stamped τ α) :
    readout (Format.stamp c) x = .bank x.mem :: readout c x.value := by
  rw [Format.stamp,via,byPair,byPair]
  change .bank x.mem :: (readout c x.value ++ []) = _
  rw [List.append_nil]

theorem packet (c : Codec τ α) (x : Packet α) :
    readout (Format.packet c) x = readout c x.out := by
  rw [Format.packet,via,byPair]
  change readout c x.out ++ [] = _
  rw [List.append_nil]

theorem built (c : Codec τ α) (x : Built τ α) :
    readout (Format.built c) x = .bank x.mem :: readout c x.value := by
  rw [Format.built,via,byPair]
  rfl

theorem point (p : Point τ) : readout Format.point p = [] := by
  cases p <;> rfl

theorem value (v : Value τ) : readout Format.value v = [] := by
  rw [Format.value,via,byPair,point]
  rfl

theorem tag (v : Tag τ) : readout Format.tag v = [] := by
  cases v with
  | none => rfl
  | some a => exact value a

theorem pointer (p : Ptr τ) : readout Format.pointer p = [] := by
  cases p with
  | nil | addr | localJob => rfl
  | flat v => exact tag v
  | hit x y =>
    change readout (Format.pair Format.point Format.point) (x,y) = _
    rw [byPair,point,point]
    rfl

theorem command (a : Live.Action τ) : readout Format.command a = [] := by
  cases a with
  | clear | keep => rfl
  | paint v => exact value v

theorem decision (a : Choice τ) : readout Format.decision a = [] := by
  cases a with
  | cut p => exact point p
  | use v => exact command v

theorem prev (p : Option (Ptr τ × Point τ)) : readout Format.previous p = [] := by
  cases p with
  | none => rfl
  | some v => change readout (Format.pair Format.pointer Format.point) v = []; rw [byPair,pointer,point]; rfl

theorem pairFit (p : Two τ) : readout Format.two p = [] := by
  rw [Format.two,via,byPair,pointer,pointer]; rfl

theorem base (x : Base τ) : readout Format.base x = [] := by
  rw [Format.base,via,byPair,pointer,pointer]; rfl

theorem source (x : Sources τ) : readout Format.sources x = [] := by
  rw [Format.sources,via,byPair,pairFit,pointer]; rfl

theorem window (x : Window τ) : readout Format.window x = [] := by
  simp only [Format.window,via,byPair,pairFit,pointer,List.nil_append]

theorem region (x : Rgn τ) : readout Format.region x = [] := by
  simp only [Format.region,via,byPair,base,pointer,List.nil_append]

theorem test (x : Test τ) : readout Format.test x = [] := by
  simp only [Format.test,via,byPair,window,prev,List.nil_append]

theorem ctl (x : Ctl τ) : readout Format.ctl x = [.spatial x.tree,.slots x.slots] := by
  rw [Format.ctl,via,byPair,byPair,pointer]
  rfl

theorem state (x : Phys.State τ) :
    readout Format.state x = [.bank x.mem,.spatial x.ctl.tree,.slots x.ctl.slots] := by
  rw [Format.state,via,byPair,byPair,ctl]
  rfl

theorem done (x : Done τ) :
    readout Format.done x = [.bank x.state.mem,.spatial x.state.ctl.tree,.slots x.state.ctl.slots,
      .spatial x.middle.tree,.slots x.middle.slots] := by
  simp only [Format.done,via,byPair,state,ctl]
  rfl

end Census
end Engine
end Interval.Live
