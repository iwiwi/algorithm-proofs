module
public import Reach.ChooseTest

@[expose] public section

/-! Signed sparse publication. The two incidence graphs represent a relation, and its closure is certified through the signed projection theorem. -/
namespace Reach.Sweeps
open Alg Contours Signs Gap Same Prune Publish Brush
variable {n i j k p x y z a b d : Nat} {A B : Wave.Arcs} {H : Rel Nat}
  {pos : Nat → Nat} {l : List Arc} {v w : List Nat} {c : Frame Nat} {T : PredV Nat}
  {E : Net Nat} {s t : Sheet Nat} {u : Bool}

abbrev Mesh := Hub.Wiring × Hub.Wiring

def channel (W : Mesh) (b : Bool) := if b then W.2 else W.1

def net (W : Mesh) : Net Nat :=
  fun p q => Hub.link (channel W (p.2 ^^ q.2)) p.1 q.1

def length (W : Mesh) := Hub.volume W.1 + Hub.volume W.2

def rect (c : Frame Nat) (l : List Arc) (z : Nat × Nat) : Rect :=
  let f := Code.field c l z.1
  (z.1,z.2,(f false false,f false true),f true false,f true true)

def pin (c : Frame Nat) (z : Nat × Nat) : Pin :=
  (z.1,z.2,c.side z.1,c.rank z.1)

def shade (c l) (W : Hub.Wiring) (b : Bool) :=
  Hub.block (bitIndex b) Prod.fst Prod.fst (W.1.map (rect c l)) (W.2.map (pin c))

def mesh (c : Frame Nat) (l : List Arc) : Mesh :=
  (shade c l (plainW c l) false,shade c l (plainW c l) true)

theorem matched_bit (c l x y i j b) :
    accepted b (rect c l (x,i)) (pin c (y,j)) ↔
      i=j ∧ label (layout c (Code.field c l)) x y = b := by
  simp only [accepted,rect,pin,label,layout]
  have both (v : Bool) : (if v then pickBit (Code.field c l x true false,Code.field c l x true true) (c.rank y) else pickBit (Code.field c l x false false,Code.field c l x false true) (c.rank y)) = choose (Code.field c l x v false) (Code.field c l x v true) (c.rank y) := by cases v <;> rfl
  exact and_congr_right (fun _ => iff_of_eq (congrArg (fun w => w = b) (both (c.side y))))

theorem shade_ok (c l W b x y) :
    Hub.link (shade c l W b) x y ↔
      Hub.link W x y ∧ label (layout c (Code.field c l)) x y = b := by
  rw [shade,Hub.link_block]
  constructor
  · rintro ⟨d,g,p,k,s,t,h⟩
    obtain ⟨⟨v,i⟩,r,rfl⟩ := List.mem_map.mp g
    obtain ⟨⟨w,j⟩,u,rfl⟩ := List.mem_map.mp k
    obtain ⟨rfl,e⟩ := (matched_bit ..).mp h
    change v=x at s
    change w=y at t
    subst v; subst w
    exact ⟨⟨_,r,u⟩,e⟩
  rintro ⟨⟨i,a,d⟩,e⟩
  exact ⟨_,List.mem_map_of_mem a,_,List.mem_map_of_mem d,rfl,rfl,
    (matched_bit ..).mpr ⟨rfl,e⟩⟩

theorem mesh_eq (c l) :
    net (mesh c l) = publish (layout c (Code.field c l)) (Hub.link (plainW c l)) := by
  funext p q
  apply propext
  have e (b : Bool) : channel (mesh c l) b = shade c l (plainW c l) b := by cases b <;> rfl
  rw [net,e,shade_ok,publish]
  apply and_congr_right
  intro _
  cases p.2 <;> cases q.2 <;> cases label (layout c (Code.field c l)) p.1 q.1 <;> decide

theorem certified (g : Drawn c T E) (h : Cert E (graph l) T) :
    Cert E (net (mesh c l)) T := by
  rw [mesh_eq]
  exact recompress h (Code.field_ok g _) (plainW_ok g h)

theorem ordinary (g : Drawn c T E) (h : Cert E (graph l) T) :
    Ordinary E T (plain (net (mesh c l))) := by
  rw [mesh_eq,projection]
  exact plainW_ok g h

end Reach.Sweeps
