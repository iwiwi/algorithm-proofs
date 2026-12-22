module
public import Reach.RimObstruction

@[expose] public section

/-! A cyclic partition with the two first positions left free.
Those positions will be represented on both sides of the split. -/
namespace Reach.Wagner
open Flux Tape
variable {X : Type} {f : X → X} {x y : X} {L R : PredV X} {l : List X}

def absent (A : PredV X) (l : List X) := ∀ x, x ∈ l → ¬A x

def gates (f : X → X) (L R : PredV X) (x : X) :=
  ∃ i j u v, Orbit f x i ∧ Ring f i (i::u ++ j::v) ∧ absent R u ∧ absent L v

theorem first_mark (some : ∃ x, x ∈ l ∧ L x) :
    ∃ x i j, l = i ++ x::j ∧ absent L i ∧ L x := by
  induction l with
  | nil => obtain ⟨_,h,_⟩ := some; contradiction
  | cons y l ih =>
    by_cases n : L y
    · exact ⟨y,[],l,rfl,by simp [absent],n⟩
    obtain ⟨z,p,m⟩ := some
    obtain ⟨x,i,j,rfl,q,t⟩ := ih ⟨z,(List.mem_cons.mp p).resolve_left
      (fun e => n (e ▸ m)),m⟩
    refine ⟨x,y::i,j,rfl,?_,t⟩
    intro u h
    rcases List.mem_cons.mp h with rfl|k
    · exact n
    exact q _ k

theorem exclusive_gates (r : Ring f x (x::l)) (m : L x) (n : ¬ R x)
    (q : ∃ y, y ∈ l ∧ R y) (ok : ¬ crossing f L R x) : gates f L R x := by
  obtain ⟨y,i,j,rfl,u,v⟩ := first_mark q
  by_cases t : ∃ z, z ∈ j ∧ L z
  · obtain ⟨z,k,h,rfl,w,p⟩ := first_mark t
    have e : Ring f x ((x::i ++ y::k) ++ z::h) := by
      simpa only [List.append_assoc,List.cons_append] using r
    have a : absent R h := by
      intro c mc s
      obtain ⟨l,d,rfl⟩ := List.mem_iff_append.mp mc
      apply ok
      exact ⟨y,z,c,i,k,l,d,by simpa only [List.append_assoc,List.cons_append] using e,m,v,p,s⟩
    have g : Ring f z (z::(h ++ x::i) ++ y::k) := by
      simpa only [List.append_assoc,List.cons_append] using e.recut
    refine ⟨z,y,h++x::i,k,e.mem.mp (List.mem_append_right _ (.head _)),g,?_,w⟩
    intro c l
    rcases List.mem_append.mp l with b|b
    · exact a _ b
    rcases List.mem_cons.mp b with rfl|b
    · exact n
    exact u _ b
  exact ⟨x,y,i,j,.nil,r,u,fun z h p => t ⟨z,h,p⟩⟩

theorem shared_gates (r : Ring f x (x::y::l)) (m : common L R x)
    (all : ∀ v, v ∈ y::l → R v)
    (ok : ¬ crossing f L R x) (t : ¬triad f L R x) : gates f L R x := by
  by_cases some : ∃ w, w ∈ l ∧ L w
  · obtain ⟨w,p,q⟩ := some
    obtain ⟨i,k,rfl⟩ := List.mem_iff_append.mp p
    have e : k = [] := by
      cases k with
      | nil => rfl
      | cons z k =>
        apply False.elim
        apply ok
        exact ⟨y,w,z,[],i,[],k,by simpa only [List.append_assoc,List.cons_append,List.nil_append]
          using r,m.1,all _ (.head _),q,all _ (.tail _ (List.mem_append_right _ (.tail _ (.head _))))⟩
    subst k
    have nw : R w := all _ (.tail _ (List.mem_append_right _ (.head _)))
    have a : absent L (y::i) := by
      intro z u v
      have j : R z := all _ (List.mem_append_left [w] u)
      obtain ⟨p,d,e⟩ := List.mem_iff_append.mp u
      apply t
      refine ⟨z,w,p,d,[],?_,m,⟨v,j⟩,q,nw⟩
      have v : Ring f x (x::((y::i) ++ [w])) := r
      rw [e] at v
      simpa only [List.append_assoc,List.cons_append] using v
    have u : Ring f x ((x::y::i) ++ [w]) := r
    exact ⟨w,x,[],y::i,u.mem.mp (List.mem_append_right _ (.head _)),
      u.recut,by simp [absent],a⟩
  exact ⟨x,y,[],l,.nil,r,by simp [absent],fun z j v => some ⟨z,j,v⟩⟩

theorem long_ring [Listed X] (i : Inject f) (n : f x ≠ x) :
    ∃ y l, Ring f x (x::y::l) := by
  obtain ⟨u,r⟩ := exists_ring f i _ all x
  obtain ⟨l,e⟩ : ∃ l, u = x::l := by
    have q := r.line
    cases q with
    | stop => exact (List.not_mem_nil r.start).elim
    | go => exact ⟨_,rfl⟩
  subst u
  cases l with
  | nil => exact (n (List.mem_singleton.mp (r.closed r.start))).elim
  | cons y l => exact ⟨y,l,r⟩

namespace Hub
variable {V : Type} {G : Rel V} {a b : V} (h : Hub G a b)
variable (d : Drawing (contract G a b))
include h

theorem wants_left : ∃ x, d.p x = a ∧ wants d a x := by
  obtain ⟨y,t,n⟩ := h.left
  obtain ⟨x,_,m,q⟩ := (d.joins _ _).mp (h.survives t h.ab n)
  exact ⟨x,m,by unfold wants; rw [q]; exact t⟩

theorem wants_right : ∃ x, d.p x = a ∧ wants d b x := by
  obtain ⟨y,t,n⟩ := h.right
  obtain ⟨x,_,m,q⟩ := (d.joins a y).mp
    (h.adjacent.mpr ⟨n,(end_ne h.irr t).symm,.inr t⟩)
  exact ⟨x,m,by unfold wants; rw [q]; exact t⟩

theorem gates_at (g : multiple d) :
    ∃ i j u v, d.p i = a ∧ Ring d.s.r i (i::u ++ j::v) ∧
    absent (wants d b) u ∧ absent (wants d a) v := by
  have keep (x) (m : d.p x = a) (q : gates d.s.r (wants d a) (wants d b) x) :
      ∃ i j u v, d.p i = a ∧ Ring d.s.r i (i::u ++ j::v) ∧
      absent (wants d b) u ∧ absent (wants d a) v := by
    obtain ⟨i,j,u,v,t,r,s,p⟩ := q
    exact ⟨i,j,u,v,((d.spot _ _).mp t).symm.trans m,r,s,p⟩
  by_cases ex : ∃ x, d.p x = a ∧ wants d a x ∧ ¬wants d b x
  · obtain ⟨x,m,q,n⟩ := ex
    obtain ⟨y,l,r⟩ := long_ring (f:=d.s.r) d.s.perm (g _ m)
    obtain ⟨z,p,t⟩ := h.wants_right d
    have j := r.mem.mpr ((d.spot _ _).mpr (m.trans p.symm))
    have k := (List.mem_cons.mp j).resolve_left (fun e => n (e ▸ t))
    exact keep _ m (exclusive_gates r q n ⟨z,k,t⟩ (h.no_crossing d g m))
  obtain ⟨x,m,q⟩ := h.wants_left d
  obtain ⟨y,l,r⟩ := long_ring (f:=d.s.r) d.s.perm (g _ m)
  have right (v) (t : v ∈ x::y::l) : wants d b v := by
    have j := ((d.spot _ _).mp (r.mem.mp t)).symm.trans m
    have e := d.edge v
    rw [j] at e
    exact Classical.byContradiction fun n =>
      ex ⟨v,j,(h.adjacent.mp e).2.2.resolve_right n,n⟩
  exact keep _ m (shared_gates r ⟨q,right _ (.head _)⟩
    (fun _ v => right _ (.tail _ v)) (h.no_crossing d g m) (h.no_triad d g m))

end Hub
end Reach.Wagner
