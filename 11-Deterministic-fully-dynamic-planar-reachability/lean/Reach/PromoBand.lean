module
public import Reach.PromoConvex

@[expose] public section

/-! Range-indexed hub representation of all promoted-source paths to one contour. -/
namespace Reach.Promote
open Alg Gap Contours Sweeps
variable {i j k n m x y p a b d : Nat} {L B : List Nat} {E F : Wave.Arcs}
  {pos : Nat → Nat} {G : Rel Nat} {T : PredV Nat} {c : Frame Nat}
  {u : Bool} {P Q : Nat → Bool}

def matchDot (r : Band) (d : Dot) := r.2.1 = d.2.1 ∧ reads r.2.2 d.2.2

def index : Covers matchDot := by
  have l : Fast (fun r : Band => r.2.2.2.1) := fun q => q.second.second.second.first
  have h : Fast (fun r : Band => r.2.2.2.2) := fun q => q.second.second.second.second
  have j : Fast (fun d : Dot => d.2.2) := fun q => q.second.second
  have lo := cover_le (a:=fun r : Band => r.2.2.2.1) (b:=fun d : Dot => d.2.2) @l @j
  have hi := cover_le (b:=fun r : Band => r.2.2.2.2) (a:=fun d : Dot => d.2.2) @j @h
  have a := cover_lt (b:=fun r : Band => r.2.2.2.1) (a:=fun d : Dot => d.2.2) @j @l
  have b := cover_lt (a:=fun r : Band => r.2.2.2.2) (b:=fun d : Dot => d.2.2) @h @j
  have e := cover_eq (a:=fun r : Band => r.2.1) (b:=fun d : Dot => d.2.1)
    (fun q => q.second.first) (fun q => q.second.first)
  have yes := cover_true (Y:=Dot) (f:=fun r : Band => r.2.2.1) (fun q => q.second.second.first)
  have no := cover_true (Y:=Dot) (f:=fun r : Band => !r.2.2.1) (fun q => q.second.second.first.neg)
  exact (e.both ((no.both (lo.both hi.flip)).either (yes.both (a.flip.either b)))).iff
    (by intro r d; simp [matchDot,reads])

theorem indexable : Indexable matchDot :=
  ⟨index⟩


def send (E B pos n) :=
  Hub.block index Prod.fst Prod.fst (bands E B pos n) (dots E B pos n)

def onSide (pos : Nat → Nat) (n y : Nat) := ∃ i < n, pos i = y

theorem send_iff (g : Facial G pos n) (e : Faithful G E B pos n) :
    Hub.link (send E B pos n) x y ↔ x ∈ B ∧ onSide pos n y ∧ Path G x y := by
  rw [send,Hub.link_block]
  constructor
  · rintro ⟨r,l,⟨b,p,i⟩,d,rfl,rfl,t,u⟩
    obtain ⟨a,s,m⟩ := List.mem_flatMap.mp l
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    have ep : z=p := t; subst z
    obtain ⟨rfl,k⟩ := dots_iff.mp d
    have w := (group_mem.mp k).1
    refine ⟨s,⟨i,w,rfl⟩,(e _ s i w).mp ((Wave.reach_spec ..).mp ?_)⟩
    exact (exact_pattern (group_order ..) (gaps g e s p) k).mp u
  rintro ⟨s,⟨i,w,rfl⟩,l⟩
  have z := (e _ s _ w).mpr l
  obtain ⟨p,o⟩ := reached s z
  have m : i ∈ group E B pos n p := group_mem.mpr ⟨w,o⟩
  exact ⟨band E B pos n x p,
    List.mem_flatMap.mpr ⟨x,s,List.mem_map.mpr ⟨p,(selected o).1,rfl⟩⟩,
    (pos i,p,i),dots_iff.mpr ⟨rfl,m⟩,rfl,rfl,rfl,
    (exact_pattern (group_order ..) (gaps g e s p) m).mpr ((Wave.reach_spec ..).mpr z)⟩

end Reach.Promote
