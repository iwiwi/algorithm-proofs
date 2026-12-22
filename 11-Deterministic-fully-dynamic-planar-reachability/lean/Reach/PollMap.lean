module
public import Reach.PollHistory

@[expose] public section

/-! The physical name of an endpoint and the ports promoted by an arbitrary journal. These are obtained by grouping the augmented input, without scanning the wheel on updates. -/
namespace Reach.Poll
open Alg Process
noncomputable section
variable {g : Source} {A U : Arcs} {L : List Cmd} {u : Cmd} {e : DF.Call}
  {x y z i k R a b h : Nat}
open Flux Tape Thirds
variable {c : Apex.Shape g} {D : Rails.Bank} {Z : Rails.Overlay}

def lead (g : Source) (x : Nat) := ((group (Apex.augmented g)).bucket x).headD 0
def port (g : Source) (x : Nat) := DF.addr (x,lead g x)
def node (g : Source) (x : Nat) := Rails.center (port g x)
def two (g : Source) (u : Cmd) := [port g u.2.1,port g u.2.2]
def pins (g : Source) (L : List Cmd) := L.flatMap (two g)

theorem port_inj (g) : Inject (port g) :=
  fun {_ _} e => congrArg Prod.fst (Wheel.addr_inj e)

theorem node_inj (g) : Inject (node g) :=
  fun {_ _} e => port_inj g (Rails.center_eq.mp e)

theorem head_arc (h : x < g.n) : Wave.arc (Apex.augmented g) x (lead g x) := by
  obtain ⟨_,t⟩ := Apex.incident (g:=g) (x:=x) (by omega)
  exact bucket_mem.mp (headD_member (bucket_mem.mpr t) 0)

theorem aligned (c : Apex.Shape g) (h : x < g.n) :
    ∃ z, c.v (site c.f.p z) = x ∧ c.f.rank z = port g x := by
  obtain ⟨z,m⟩ := (c.proof.image _).mp (head_arc h)
  exact ⟨z,congrArg Prod.fst m,(c.proof.exact_rank _).trans (congrArg DF.addr m)⟩

theorem ready (g : Source) (p : 0 < R) :
    Rails.Ready (Apex.rows g) (Apex.marks g R) R := by
  obtain ⟨c⟩ := Apex.component g
  obtain ⟨H,t⟩ := Apex.base c p
  exact ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,t,Apex.once g,p,Apex.planted c p⟩⟩

theorem label_live (p : 0 < R) (m : e ∈ Apex.augmented g) :
    Rails.present (Apex.rows g) (Apex.marks g R) 0 (DF.addr e) := by
  obtain ⟨c⟩ := Apex.component g
  obtain ⟨_,t⟩ := Apex.base c p
  obtain ⟨z,rfl⟩ := (c.proof.image _).mp m
  exact t.key.mpr ⟨z,(Bracket.Tower.leaf z).trans (c.proof.exact_rank z)⟩

theorem pins_cons (g u L) : pins g (u::L) = two g u ++ pins g L := List.flatMap_cons

theorem pins_length (g L) : (pins g L).length = 2 * L.length := by
  induction L <;> simp_all [two,pins] <;> omega

theorem pins_cover (m : mention L x) : Rails.roots (pins g L) (node g x) := by
  obtain ⟨u,t,rfl|rfl⟩ := m <;>
    exact List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨u,t,by simp [two]⟩,rfl⟩

theorem pins_live (p : 0 < R) (t : Valid g L) :
    Rails.Legal (Apex.rows g) (Apex.marks g R) (pins g L) := by
  intro x m
  obtain ⟨u,h,s⟩ := List.mem_flatMap.mp m
  simp [two] at s
  rcases s with rfl|rfl
  · exact label_live p (head_arc (t _ h).1)
  exact label_live p (head_arc (t _ h).2)

end
end Reach.Poll
