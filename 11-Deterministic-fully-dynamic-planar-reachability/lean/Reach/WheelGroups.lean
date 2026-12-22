module
public import Reach.GroupedRun

@[expose] public section

/-! The records assigned to a nonempty key are precisely one component of the original loopless support. -/
namespace Reach.Wheel
open Flux Tape Alg Ports
variable {V E F : Type} {f : Frame V F E}
  {L : List E} {U : List V} {W : List F} {x y : Dart E} {i k n R : Nat}
open Wagner Model
variable {G : Rel Nat} {A : Wave.Arcs} {T : Tree DF.Call}

open Process
noncomputable section
variable {g : Source} {q : DF.Atlas} {H : Wave.Arcs}


def lines (q : DF.Atlas) (H : Wave.Arcs) :=
  (H.filter DF.proper).map fun a => (DF.owner q.1 a.1,a)

def part (q : DF.Atlas) (H : Wave.Arcs) (i : Nat) :=
  (group (lines q H)).bucket i

theorem part_mem {x y : Nat} :
    Wave.arc (part q H i) x y ↔ DF.owner q.1 x = i ∧ DF.plain H x y := by
  change (x,y) ∈ (group (lines q H)).bucket i ↔ _
  rw [bucket_mem,lines,List.mem_map]
  constructor
  · rintro ⟨a,m,h⟩
    have e : a=(x,y) := congrArg Prod.snd h
    subst a
    exact ⟨congrArg Prod.fst h,DF.proper_iff.mp m⟩
  exact fun ⟨t,h⟩ => ⟨(x,y),DF.proper_iff.mpr h,Prod.ext t rfl⟩

theorem part_exists (m : i ∈ keys (lines q H)) :
    ∃ x y, DF.owner q.1 x = i ∧ DF.plain H x y := by
  obtain ⟨⟨x,y⟩,l⟩ := mem_keys.mp m
  exact ⟨x,y,part_mem.mp (bucket_mem.mpr l)⟩

theorem part_key {x y : Nat} (a : DF.plain H x y) :
    DF.owner q.1 x ∈ keys (lines q H) :=
  mem_keys.mpr ⟨(x,y),bucket_mem.mp (part_mem.mpr ⟨rfl,a⟩)⟩

theorem part_eq {x y : Nat} (p : DF.Correct H (List.range n) q)
    (h : DF.Input H (List.range n)) (a : DF.plain H x y) :
    Wave.arc (part q H (DF.owner q.1 x)) = DF.atPart H x := by
  funext i k
  apply propext
  rw [part_mem]
  constructor
  · rintro ⟨e,m⟩
    have u := (p.part x (h _ _ a.1).1 i (h _ _ m.1).1).mp e.symm
    exact ⟨u,u.step m.1,m⟩
  rintro ⟨u,_,m⟩
  exact ⟨((p.part x (h _ _ a.1).1 i (h _ _ m.1).1).mpr u).symm,m⟩

theorem has_part (p : DF.Correct H (List.range n) q)
    (h : DF.Input H (List.range n)) (m : i ∈ keys (lines q H)) :
    Nonempty (Component (part q H i) q.2) := by
  have b : inside (Wave.arc (part q H i)) n := by
    intro x y a
    have r := (part_mem.mp a).2.1
    exact ⟨List.mem_range.mp (h _ _ r).1,List.mem_range.mp (h _ _ (h _ _ r).2).1⟩
  have l : ∃ d : Drawing (Wave.arc (part q H i)), DF.presentDrawing q.2 d := by
    obtain ⟨x,y,rfl,a⟩ := part_exists m
    rw [part_eq p h a]
    exact p.surface x y a
  obtain ⟨d,k⟩ := l
  exact realize d b k

end

end Reach.Wheel
