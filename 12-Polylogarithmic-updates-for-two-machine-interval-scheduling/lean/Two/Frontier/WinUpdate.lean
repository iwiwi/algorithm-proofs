module
public import Two.Frontier.TriQuery

@[expose] public section

variable {δ : Nat}
namespace Two
open Keys Duo Change

namespace Window

structure Update (P : Int) (d : Change Window) (x : Change Triple) (u : Book) (k : Keys) :
    Prop where
  first : (x.map Triple.duo).Decrease P u
  last : (x.map Triple.mark).Lifted P k
  ordinary : Book.Spread P (d.map data)
  marked : (d.map other).Grows P

def price (P : Int) (d : Change Window) (x : Change Triple) (u : Book) (k : Keys) :=
  d.dst.pot P x.dst + 65*u.weight + 5*k.size - d.src.pot P x.src

def qbase (P : Int) (d : Change Window) (x : Change Triple) (u : Book) :=
  (((x.map Triple.duo).lo.inv P).flow P (d.map (fun i => i.data.base))).bill (5*u.base.size)

def qhigh (P : Int) (d : Change Window) (x : Change Triple) (u : Book) :=
  (d.map (fun i => i.data.all)).ticket P ((x.map Triple.duo).lo.inv P)
    ((x.map Triple.duo).hi.inv P) (60*u.weight)

def qmark (P : Int) (d : Change Window) (x : Change Triple) (k : Keys) :=
  (((x.map Triple.mark).inv P).flow P (d.map other)).bill (5*k.size)

variable {P : Int} {d : Change Window} {x : Change Triple} {u : Book} {k : Keys}

theorem Update.all (t : Update P d x u k) : (d.map (fun i => i.data.all)).Grows P :=
  (t.ordinary.1.union t.ordinary.2.1).union t.ordinary.2.2

theorem Update.rates (hp : 0 < P) (t : Update P d x u k) :
    price P d x u k+d.src.pot P x.src = d.dst.pot P x.dst+65*u.weight+5*k.size ∧
    qbase P d x u + qhigh P d x u + qmark P d x k ≤ price P d x u k := by
  have a := (((t.first.reverse hp).onKeys t.ordinary.1).before)
  have b := ((t.first.pairBack hp t.all).ticket hp).2
  have c := ((t.last.inverse hp).onKeys t.marked).before
  have := transmit_size P (adj P x.src.duo.f) u.base
  have := transmit_size P (adj P x.src.mark) k
  simp only [price,qbase,qhigh,qmark,pot,bill,ticket,flow,lo,hi,inv,map,zip,Book.weight] at *
  omega

end Window

namespace Machine
open Cell

variable {I : Type} {D : Context I} {P : I → Int} {m : I → Nat}
  {d : I → Change Two.Window} {x : I → Change Triple} {u : I → Book}
  {k : I → Keys}

structure RecordChange (δ : Nat) (D : Context I) (m : I → Nat) (P : I → Int)
    (d : I → Change Two.Window) where
  core : Books δ D m P (fun i => (d i).map Two.Window.data)
  all : Register δ D m P (fun i => (d i).map (fun t => t.data.all))
  other : Register δ D m P (fun i => (d i).map Two.Window.other)

def RecordChange.samples (h : RecordChange δ D m P d)
    (f : PulseFlow δ D m P (fun i => (x i).map Triple.duo) u)
    (w : Rises δ D m P (fun i => (x i).map Triple.mark) k)
    (old : Fast δ D (fun i => (d i).src.moves (P i) (x i).src))
    (cost : Budget D m (fun i => Two.Window.price (P i) (d i) (x i) (u i) (k i))) :
    Work δ D m (fun i => (d i).dst.moves (P i) (x i).dst) := by
  have r (i : I) : Two.Window.Update (P i) (d i) (x i) (u i) (k i) :=
    ⟨f.ok _,w.ok _,⟨h.core.base.grows _,h.core.mid.grows _,h.core.side.grows _⟩,
      h.other.grows _⟩
  have bound (i : I) := ((r i).rates (f.per.pos i)).2
  have z : Rises δ D m P (fun i => ((x i).map Triple.duo).lo) (fun i => (u i).base) :=
    ⟨f.per,f.read.lo,f.events.base,fun i =>
      ⟨(f.ok i).start.base,(f.ok i).stop.base,(f.ok i).safe.1,(f.ok i).cmp.fast⟩⟩
  unfold Two.Window.moves at *
  refine Work.both ((z.sample h.core.base ?_ old.left).raiseTo _ (by omega)) (Work.both
    (((f.inverse h.all).sample ?_ old.right.left).raiseTo _ (by omega))
    (w.sample h.other ?_ old.right.right))
  · exact cost.smaller (fun i => Nat.le_trans (Nat.le_add_right ..)
      (Nat.le_trans (Nat.le_add_right ..) (bound i)))
  · exact cost.smaller (fun i => Nat.le_trans (Nat.le_add_left ..)
      (Nat.le_trans (Nat.le_add_right ..) (bound i)))
  · exact cost.smaller (fun i => Nat.le_trans (Nat.le_add_left ..) (bound i))

end Machine
end Two
