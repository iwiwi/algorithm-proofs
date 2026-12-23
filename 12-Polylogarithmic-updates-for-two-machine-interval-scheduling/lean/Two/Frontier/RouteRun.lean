module
public import Two.Frontier.Route

@[expose] public section
namespace Two.Machine
open Cell Orchard

def routeInput (a : Walk) (f : Orchard) :=
  pair (fields (ZoneStart a.dst)) (pair (f.bytes a.src a.d) (pair (num a.d.len) (num a.w.addr)))

def breadth (a : Walk) := dimension a.dst + bits a.w.addr

def routeList (a : Walk) (f : Orchard) := serial RoutePart.bytes (route a f)

structure Guide (D : Context I) (a : I → Walk) (f : I → Orchard) where
  valid : ∀ i, (a i).Valid (f i)
  nav : Nav 0 D (fun i => ZoneStart (a i).dst)
  old : Canopy 0 D (fun i => (a i).src) (fun i => (a i).d) f
  len : Word 0 D (fun i => (a i).d.len)
  addr : Word 0 D (fun i => (a i).w.addr)

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {a : I → Walk} {f : I → Orchard}

def Guide.read (v : ∀ i, (a i).Valid (f i)) (s : Poly D (fun i => breadth (a i)))
    (w : Fast 0 D (fun i => routeInput (a i) (f i))) : Guide D a f := by
  have u : Nav 0 D (fun i => ZoneStart (a i).dst) :=
    ⟨fun i => startOk (v i).ok.ready,s.mono (fun _ => Nat.le_add_right ..),w.left⟩
  have b : Poly D (fun i => (a i).d.len) := u.large.mono (fun i => (v i).tick.old.short)
  exact ⟨v,u,⟨fun i => (v i).good,u.per,u.small,b,w.right.left⟩,
    ⟨w.right.right.left,Short.nat b⟩,⟨w.right.right.right,s.mono (fun _ => Nat.le_add_left ..)⟩⟩

def Guide.atCtx (v : Guide D a f) (k : Access E D e) :
    Guide E (fun j => a (e j)) (fun j => f (e j)) :=
  ⟨fun _ => v.valid _,v.nav.atCtx k,v.old.atCtx k,v.len.atCtx k,v.addr.atCtx k⟩

def Guide.hit (v : Guide D a f) : Test 1 D (fun i => (a i).w.hit) :=
  (v.nav.start.next.le v.addr.next).and (v.addr.next.lt v.nav.endpt)

def Guide.done (v : Guide D a f) (h : ∀ i, ¬((a i).w.hit ∧ 0<(a i).src.h)) :
    Fast 2 D (fun i => routeList (a i) (f i)) := by
  simp only [routeList,fun i => route_stop (v.valid i) (h i),serial]
  apply Work.both _ (Fast.nil _)
  apply (v.hit.raiseTo 2).choose
  · intro J E e r m
    have z := (v.nav.atCtx r).spot (fun i => Nat.eq_zero_of_not_pos (fun u => h _ ⟨m i,u⟩))
    exact (((Fast.bitConst E true).both z.read).raiseTo 2).eq (fun i =>
      (ite_eq_left (m i)).symm)
  intro J E e r m
  exact (((Fast.bitConst E false).both
    ((v.len.read.both v.old.read).atCtx r)).raiseTo 2).eq (fun i => (ite_eq_right (m i)).symm)

def Guide.child (v : Guide D a f) (h : ∀ i, 0<(a i).src.h) (b : Bool) :
    Fast 2 D (fun i => routeInput ((a i).kid b) ((f i).kid b)) :=
  ((v.nav.raiseTo 1).blank h b).read.both
    (((v.old.child h b).read.both (v.len.read.both v.addr.read)).raiseTo 2)

def Guide.merge (v : Guide D a f) (h : ∀ i, (a i).w.hit ∧ 0<(a i).src.h)
    (r : Fast 0 D (fun i => pair (routeList ((a i).kid false) ((f i).kid false))
      (routeList ((a i).kid true) ((f i).kid true)))) :
    Fast 2 D (fun i => routeList (a i) (f i)) := by
  let m := fun i => (a i).src.h+1
  have w (b : Bool) : Stream 0 D m (fun i => route ((a i).kid b) ((f i).kid b))
      (RoutePart.rep I) := by
    refine ⟨?_,.le (fun i => Nat.le_trans (routed ((v.valid i).kid (h i).2 b)).bound
      (Nat.add_le_add_right (Nat.sub_le ..) _))⟩
    cases b
    · exact r.left.weaken (fun _ => Nat.succ_pos _)
    exact r.right.weaken (fun _ => Nat.succ_pos _)
  exact (((w true).cat (w false)).read.fast
    (v.old.height.add (.const _ 1))).raiseTo 2 |>.eq (by
      intro i; rw [routeList,route_down (v.valid i) (h i)]; rfl)

structure RouteTask where
  a : Walk
  f : Orchard
  valid : a.Valid f

namespace RouteTask

def ctx : Context RouteTask where
  input t := routeInput t.a t.f
  size t := breadth t.a
  ample t := Nat.le_trans t.valid.ok.ready.large.two (by unfold breadth dimension Walk.dst; omega)

def more (t : RouteTask) := t.a.w.hit ∧ 0<t.a.src.h
def guide : Guide ctx RouteTask.a RouteTask.f := Guide.read valid (Poly.size _) (Fast.input _)
def child (b : Bool) (t : Subtype more) : RouteTask :=
  ⟨t.val.a.kid b,t.val.f.kid b,t.val.valid.kid t.property.2 b⟩

def solve : Work 2 ctx (fun t => routeCost t.a) (fun t => routeList t.a t.f) := by
  have y : Test 1 ctx more :=
    (guide.hit.and (guide.nav.terminal.neg.raiseTo 1)).iff
      (fun _ => and_congr_right_iff.mpr (fun _ => Nat.pos_iff_ne_zero.symm))
  apply Work.fork (y.raiseTo 2) (child false) (child true) (fun _ => rfl) (fun _ => rfl)
    (fun _ => 1) (fun t => route_charge _ t.property)
  · exact ((guide.atCtx (Access.reject ctx more)).done (fun t => t.property)).weaken
      (fun _ => Nat.le_add_right ..)
  · have z := guide.atCtx (Access.keep ctx more)
    exact (z.child (fun t => t.property.2) false).both (z.child (fun t => t.property.2) true)
  have z := guide.atCtx (Access.keep ctx more)
  exact (z.atCtx (Access.plus _ _)).merge (fun i => i.property) (Fast.last _ _)

end RouteTask
end Two.Machine
