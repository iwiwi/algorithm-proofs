module
public import Two.Frontier.TrackFlow

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Change Duo

variable {I : Type} {D : Context I} {P : I → Int} {m n : I → Nat} {l : I → Book}
  {s : I → Change Keys} {a : I → Change Duo} {f : I → Line}

def PulseFlow.inverse (h : PulseFlow δ D m P a l) (r : Register δ D m P s) :
    JointRead δ D m P s (fun i => (a i).lo.inv (P i)) (fun i => (a i).hi.inv (P i))
      (fun i => transmit (P i) (adj (P i) (a i).src.f) (l i).base)
      (fun i => (l i).back (P i) (a i).src (a i).dst (s i).src (s i).dst)
      (fun i => 60*(l i).weight) := by
  have u := h.inv.both
  have v := h.read.hi.adj h.per
  have b := h.events.base.transmit h.per (f:=fun i => adj (P i) (a i).src.f)
    (fun e => u.first e)
  refine ⟨h.per,r,u,v,fun i => (h.ok i).pairBack (h.per.pos i) (r.grows i),b,?_⟩
  intro extra
  exact (((h.events.all.transmit h.per (f:=fun i => adj (P i) (a i).src.d)
    (fun e => v.first e)).union b).union (h.events.mid.transmit h.per
    (f:=fun i x => adj (P i) (a i).dst.f (x-1))
    (fun e _ x => u.last e (x.sub (Word.int _ 1))))).union extra

def PulseFlow.forward (h : PulseFlow δ D m P a l) (w : Sweep δ D m P f n)
    (r : Register δ D m P s) :
    Supply δ D m P (fun i => Parcel.paired (P i) (fun x => (a i).src.f ((f i).src x))
      (fun x => (a i).src.d ((f i).src x)) (s i).src)
      (fun i => Parcel.paired (P i) (fun x => (a i).dst.f ((f i).dst x))
      (fun x => (a i).dst.d ((f i).dst x)) (s i).dst)
      (fun i => 60*((l i).weight+n i)) := by
  obtain ⟨k,q,z⟩ := w.moving
  let t := fun i => (a i).lo.joined (P i) (k i) (l i).base
  let v := fun i => pairedKeys (P i) (l i) (a i) (f i) (s i) (k i)
  have j : JointRead δ D m P s (fun i => (f i).before (a i).lo)
      (fun i => (f i).before (a i).hi) t v (fun i => 60*((l i).weight+(k i).size)) := by
    have y := h.read.hi
    have v := w.both.old.compose h.per.pos y.old
    have g := w.both.new.compose h.per.pos y.new
    refine ⟨h.per,r,(w.before h.base).both,⟨v,g⟩,
      fun i => (h.ok i).pairFwd (h.per.pos i) (r.grows i) (z i).1,?_,?_⟩
    · exact h.events.base.union (q.transmit h.per (f:=fun i => (a i).src.f)
        (fun e => h.read.lo.first e))
    · intro extra
      exact (h.moving.union (q.transmit h.per (f:=fun i => (a i).src.d)
        (fun e => h.read.hi.first e))).union extra
  exact j.supply.up (fun i => Nat.mul_le_mul_left _ (Nat.add_le_add_left (z i).2 _))

end Two.Machine
