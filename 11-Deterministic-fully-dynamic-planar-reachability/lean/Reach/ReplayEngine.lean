module
public import Reach.ReplayAnswer

@[expose] public section

/-! A closed native evaluator on raw natural-number inputs. It uses the same update clock as the theorem and starts the new phase from the duplicate-free last-write graph. -/
namespace Reach.Replay
open Alg
variable {X Y : Type} {u v x y i j n : Nat} {E F : Wave.Arcs}
open Process Poll
variable {g : Source} {A : Arcs} {u : Cmd} {L : List Cmd} {R a b h n : Nat}
  {Z : Rails.Overlay} {x y : Nat}

structure Engine where
  c : Scene
  L : List Cmd
  Z : Rails.Overlay

def init (n : Nat) (A : Arcs) : Engine :=
  let c := startScene n A
  ⟨c,[],c.initial⟩

def applyCmd (M : Engine) (u : Cmd) : Engine × Option Bool :=
  if u.1 = 3 then (M,some (M.c.query M.Z M.L u))
  else if M.L.length + 1 = period M.c.n then
    (init M.c.n (Process.replay M.c.A (u::M.L)),none)
  else (⟨M.c,u::M.L,M.c.patch M.Z M.L u⟩,none)

def runCommands (M : Engine) : List Cmd → List (Option Bool)
  | [] => []
  | u::l =>
    let a := applyCmd M u
    a.2 :: runCommands a.1 l

open Model
variable {G : Graph n} {M : Engine} {o : Op n} {L : List (Fin n × Fin n)}

def Tracks (G : Graph n) (M : Engine) :=
  ∃ (A : List (Fin n × Fin n)) (d : A.Nodup) (z : planar (inputGraph A)) (H : List (Op n)),
    let g : Source := ⟨n,A,d,z⟩
    applied A H = G ∧ H.length < period n ∧ M.c = layout g ∧ M.L = H.map showOp ∧ Holds g M.L M.Z

def reports (G : Graph n) (o : Op n) (b : Option Bool) :=
  if o.kind = .ask then ∃ t, b = some t ∧ (t = true ↔ Path G o.a o.b) else b = none

def matchesAll : Graph n → List (Op n) → List (Option Bool) → Prop
  | _,[],[] => True
  | G,o::l,b::r => reports G o b ∧ matchesAll (after G o) l r
  | _,_,_ => False

theorem tracks_init (no : L.Nodup) (h : planar (inputGraph L)) :
    Tracks (inputGraph L) (init n (Word.raw L)) := by
  let g : Source := ⟨n,L,no,h⟩
  change Tracks _ (init g.n g.raw)
  simp only [init,start_eq]
  exact ⟨L,no,h,[],rfl,period_pos _,rfl,rfl,began g⟩

theorem query_tag (o : Op n) : (showOp o).1 = 3 ↔ o.kind = .ask := by
  obtain ⟨k,x,y⟩ := o; cases k <;> simp [showOp,Word.tagOf]

theorem Tracks.read (r : Tracks G M) (k : o.kind = .ask) :
    (applyCmd M (showOp o)).1 = M ∧ reports G o (applyCmd M (showOp o)).2 := by
  obtain ⟨A,d,z,H,rfl,_,e,l,q⟩ := r
  let g : Source := ⟨n,A,d,z⟩
  have v := (query_tag o).mpr k
  rw [applyCmd,ite_eq_left v,reports,ite_eq_left k]
  refine ⟨rfl,_,rfl,?_⟩
  rw [e,l]
  rw [l] at q
  change (layout g).query _ _ _ = true ↔ _
  rw [q.answer (typed g (o::H)) v]
  exact replay_walk ..

end Reach.Replay
