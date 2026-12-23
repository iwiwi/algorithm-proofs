module
public import Two.Frontier.Journey

@[expose] public section
namespace Two.Machine
open Cell

variable {I : Type} {D : Context I} {a : I → Walk} {f : I → Orchard}

def piecesFor (a : Walk) (f : Orchard) (b : Bool) := route (a.kid b) (f.kid b)
def requests (a : Walk) := a.src.h+1

def Journey.parts (v : Journey 0 D a f) (h : ∀ i, 0<(a i).src.h) (b : Bool) :
    Stream 2 D (fun i => requests (a i)) (fun i => piecesFor (a i) (f i) b)
      (RoutePart.rep I) := by
  have z := (v.nav.raiseTo 1).blank h b
  have w := z.read.both
    (((v.state.child h b).read.both (v.len.read.both v.addr.read)).raiseTo 2)
  have j (i : I) := (v.valid i).kid (h i) b
  have u := RouteTask.solve.fromContext (fun i => ⟨(a i).kid b,(f i).kid b,j i⟩) w v.width
  refine ⟨u.adjust (Budget.enough (Poly.fixed _ 2) ?_),Budget.le ?_⟩
  · intro i
    change routeCost ((a i).kid b)≤2*((a i).src.h+1)
    have r := Nat.mul_le_mul_right ((a i).src.h-1) (Motion.bound ((a i).w.kid b))
    simp only [routeCost,Walk.kid,Walk.src,Motion.kid,Zone.kid] at *
    omega
  intro i
  exact Nat.le_trans (routed (j i)).bound (Nat.add_le_add_right (Nat.sub_le ..) _)

def Journey.probe {s : I → List Job} {l : I → List RoutePart}
    (v : Journey 0 D a f) (r : Stream 2 D (fun i => requests (a i)) l (RoutePart.rep I))
    (eq : ∀ i, (l i).flatMap RoutePart.jobs=s i)
    (good : ∀ i, Valid (s i)) (len : ∀ i, (s i).length ≤ (a i).dst.jobs.length)
    (ok : ∀ i, ∀ x ∈ l i, x.Good (a i).src.P (a i).src.H) :
    Probe 2 D (fun i => requests (a i)) (fun i => (a i).src.P) s RoutePart := by
  refine ⟨v.nav.per.raiseTo 2,good,v.nav.jobCount.mono (fun i => by simpa using len i),
    l,fun _ => RoutePart.jobs,_,r,eq,?_⟩
  intro J E e k x m u
  exact RoutePart.Read.query (H:=fun j => (a (e j)).src.H) (r:=x)
    ⟨v.nav.per.atCtx k,v.nav.large.atCtx k,fun j => ok _ _ (m j),u⟩

def Journey.fields (v : Journey 0 D a f) (h : ∀ i, 0<(a i).src.h) :
    Fast 3 D (fun i => childFields (a i).dst) := by
  have r := v.parts h true
  have l := v.parts h false
  apply Work.fast (e:=v.nav.small.add (.const D 1))
  apply (l.read.both r.read).save 2
  intro E e t
  have s := v.atCtx e
  have y : Stream 2 E (fun i => requests (a i)) (fun i => piecesFor (a i) (f i) true)
      (RoutePart.rep I) := ⟨t.right.weaken r.read.pos,r.size.atCtx e⟩
  have x : Stream 2 E (fun i => requests (a i)) (fun i => piecesFor (a i) (f i) false)
      (RoutePart.rep I) := ⟨t.left.weaken l.read.pos,l.size.atCtx e⟩
  have j (b : Bool) (i : I) := routed ((v.valid i).kid (h i) b)
  have p := s.probe (s:=fun i => (a i).dst.jobs) (y.cat x) (by
    intro i
    rw [List.flatMap_append,piecesFor,piecesFor,(j true i).jobs,(j false i).jobs,
      Zone.split (show 0<(a i).dst.h from h i)]
    rfl) (fun i => (v.valid i).ok.ready.legal.valid) (fun _ => Nat.le_refl _) (by
      intro i u m
      rcases List.mem_append.mp m with g|g
      · exact (j true i).safe _ g
      exact (j false i).safe _ g)
  have q := s.probe (s:=fun i => ((a i).kid false).dst.jobs) x (fun i => (j false i).jobs)
    (fun i => ((v.valid i).kid (h i) false).ok.ready.legal.valid)
    (by intro i; rw [id_eq,Zone.split (show 0<(a i).dst.h from h i),List.length_append]
        exact Nat.le_add_left ..)
    (fun i => (j false i).safe)
  exact (s.nav.raiseTo 1).allocate p q

def Journey.children (v : Journey 0 D a f) (h : ∀ i, 0<(a i).src.h) :
    Fast 3 D (fun i => pair (trip ((a i).kid false) ((f i).kid false))
      (trip ((a i).kid true) ((f i).kid true))) := by
  apply Fast.freeze (v.fields h)
  intro E e z
  have common := (v.len.next.read.both v.keep.next.read).both
    (v.addr.next.read.both v.propagate.bit) |>.atCtx e
  have extra (b : Bool) := ((v.state.child h b).read.atCtx e).raiseTo 1 |>.both common
  exact (((z.left.raiseTo 1).both (extra false)).both
    ((z.right.raiseTo 1).both (extra true))).raiseTo 3

end Two.Machine
