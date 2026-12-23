module
public import Two.Frontier.StartTree
public import Two.Frontier.RouteRun

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Cell Orchard Agenda

def trip (a : Walk) (f : Orchard) :=
  pair (fields a.dst) (pair (f.bytes a.src a.d)
    (pair (pair (num a.d.len) (num a.k)) (pair (num a.w.addr) (bit a.w.flag))))

def news (a : Walk) (f : Orchard) := mail (a.old f) (a.new f) (a.run f).events a.k
def shipment (a : Walk) (f : Orchard) :=
  pair ((a.next f).bytes a.dst a.e) (news a f)

structure Journey (δ : Nat) (D : Context I) (a : I → Walk) (f : I → Orchard) where
  valid : ∀ i, (a i).Valid (f i)
  nav : Nav δ D (fun i => (a i).dst)
  state : Canopy δ D (fun i => (a i).src) (fun i => (a i).d) f
  len : Word δ D (fun i => (a i).d.len)
  keep : Word δ D (fun i => (a i).k)
  addr : Word δ D (fun i => (a i).w.addr)
  flag : Test δ D (fun i => (a i).w.flag=true)

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {a : I → Walk} {f : I → Orchard}

def Journey.raiseTo (v : Journey δ D a f) (j : Nat) (le : δ ≤ j := by decide) :
    Journey j D a f :=
  ⟨v.valid,v.nav.raiseTo j le,v.state.raiseTo j le,v.len.raiseTo j le,
    v.keep.raiseTo j le,v.addr.raiseTo j le,v.flag.raiseTo j le⟩

def Journey.atCtx (v : Journey δ D a f) (u : Access E D e) :
    Journey δ E (fun i => a (e i)) (fun i => f (e i)) :=
  ⟨fun _ => v.valid _,v.nav.atCtx u,v.state.atCtx u,v.len.atCtx u,
    v.keep.atCtx u,v.addr.atCtx u,v.flag.atCtx u⟩

theorem Journey.width (v : Journey δ D a f) :
    Poly D (fun i => breadth (a i)) := v.nav.width.add v.addr.small

def Journey.input (v : Journey δ D a f) :
    Fast δ D (fun i => trip (a i) (f i)) :=
  v.nav.read.both (v.state.read.both
    ((v.len.read.both v.keep.read).both (v.addr.read.both v.flag.bit)))

def Journey.ofBytes (p : ∀ i, (a i).Valid (f i))
    (q : Poly D (fun i => breadth (a i)))
    (y : Fast δ D (fun i => trip (a i) (f i))) : Journey δ D a f := by
  have u : Nav δ D (fun i => (a i).dst) :=
    ⟨fun i => (p i).ok.ready,q.mono (fun _ => Nat.le_add_right ..),y.left⟩
  have b : Poly D (fun i => (a i).d.len) := u.large.mono (fun i => (p i).tick.old.short)
  have w := y.right.right
  refine ⟨p,u,⟨fun i => (p i).good,u.per,u.small,b,y.right.left⟩,
    ⟨w.left.left,Short.nat b⟩,⟨w.left.right,Short.nat (b.mono (fun i => (p i).tick.stop))⟩,
    ⟨w.right.left,q.mono (fun _ => Nat.le_add_left ..)⟩,Fast.bitTest w.right.right⟩

def Journey.hit (v : Journey δ D a f) : Test (δ+1) D (fun i => (a i).w.hit) :=
  (v.nav.start.next.le v.addr.next).and (v.addr.next.lt v.nav.endpt)

def Journey.noChange (v : Journey δ D a f) : Test (δ+1) D (fun i => (a i).w.n=0) :=
  v.hit.neg.iff (fun _ => Motion.missed.symm)

def Journey.propagate (v : Journey δ D a f) :
    Test (δ+1) D (fun i => (a i).w.propagate=true) :=
  v.hit.iff (by simp [Motion.propagate])

def Journey.mass (v : Journey δ D a f) : Test (δ+1) D (fun i => (a i).w.mass=0) :=
  (v.hit.neg.and (v.flag.neg.raiseTo _ (Nat.le_succ _))).iff (by intro i; rw [Motion.still]; simp)

def Journey.skip (v : Journey δ D a f) :
    Test (δ+1) D (fun i => (a i).volume (f i)=0) :=
  (v.mass.and (v.state.deck.top.next.leNat v.keep.next)).iff (fun _ => (billable ..).symm)

def Journey.calm (v : Journey δ D a f) (z : ∀ i, (a i).volume (f i)=0) :
    Fast (δ+1) D (fun i => shipment (a i) (f i)) := by
  apply Work.both
  · exact (v.state.read.raiseTo _ (Nat.le_succ _)).eq (fun i => ((v.valid i).unchanged (z i)).symm)
  apply quietMail v.keep (v.state.clock.mono (fun i => (v.valid i).tick.stop))
  intro i j h
  have q := (v.valid i).finish.change.still (z i) j h
  exact ⟨q.1,q.2.2⟩

def Journey.completed (v : Journey δ D a f)
    (s : Fast δ D (fun i => shipment (a i) (f i))) :
    Canopy δ D (fun i => (a i).dst) (fun i => (a i).e) (fun i => (a i).next (f i)) :=
  ⟨fun i => (v.valid i).finish.good,v.nav.per,v.nav.small,
    v.nav.large.mono (fun i => (v.valid i).tick.live.short),s.left⟩

def Journey.connect {m : I → Nat} (v : Journey δ D a f)
    (h : ∀ i, 0<(a i).src.h) (b : Bool)
    (s : Fast δ D (fun i => shipment ((a i).kid b) ((f i).kid b)))
    (p : ∀ i, 1≤m i)
    (g : ∀ i, (((a i).kid b).run ((f i).kid b)).fee ≤ m i) :
    Connection δ 2 D m (fun i => (a i).src.P) (fun i => (a i).src.H)
      (fun i => (a i).src.depth) (fun i => (a i).src.rank)
      (fun i => (a i).d) (fun i => (a i).e) (fun i => (a i).k)
      (fun i => ((a i).kid b).old ((f i).kid b))
      (fun i => ((a i).kid b).new ((f i).kid b))
      (fun i => (((a i).kid b).run ((f i).kid b)).events) := by
  have z (i : I) := (v.valid i).kid (h i) b
  refine ⟨(v.state.child h b).below h,?_,v.keep.raiseTo _ (by omega),
    fun i => (v.valid i).tick,p,s.right.raiseTo _ (by omega),
    fun i => (z i).finish.change.sound,
    fun i => ((z i).finish.fee).mono (g i)⟩
  have out : Canopy δ D (fun i => ((a i).kid b).dst)
      (fun i => (a i).e) (fun i => ((a i).kid b).next ((f i).kid b)) :=
    ⟨fun i => (z i).finish.good,v.nav.per,v.nav.small.mono (fun _ => Nat.sub_le ..),
      v.nav.large.mono (fun i => (z i).tick.live.short),s.left.raiseTo _ (by omega)⟩
  exact out.below (c:=fun i => (a i).dst) (b:=b) h

end Two.Machine
