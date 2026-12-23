module
public import Two.Frontier.LiftedRead
public import Two.Frontier.Switched

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Duo Change Lamp

variable {I : Type} {D : Context I} {m : I → Nat}
  {P : I → Int} {x y : I → Lamp} {k : I → Keys} {l : I → Book}

def modeQuery {a : I → Duo} {s : I → Keys} (p : Period δ D P)
    (f : Query δ D (fun i => (a i).f)) (g : Query δ D (fun i => (a i).d)) (t : SetRead δ D s) :
    Query δ D (fun i => mode (P i) (a i) (s i)) := by
  intro J E e r z w
  have b := f r w
  exact ((Stored.atCtx t r).member (b.mod (p.read.atCtx r))).word (g r w) b

def modeFibre {a : I → Duo} {s : I → Keys} (p : Period δ D P)
    (c : ∀ i, (a i).Ok (P i))
    (f : Fibre δ D P (fun i => (a i).f)) (g : Fibre δ D P (fun i => (a i).d))
    (t : SetRead δ D s) : Fibre δ D P (fun i => mode (P i) (a i) (s i)) := by
  apply Fibre.fromAdj (fun i => (c i).mode _) (modeQuery (a:=a) p f.forward g.forward t)
  intro J E e r z w
  apply w.bind (Nat.le_refl _)
  intro y
  have b := r.comp (Access.plus E (fun j => Cell.num (z j)))
  apply (f.upper b y).bind (Nat.le_refl _)
  intro u
  have h := Access.plus (E.plus (fun j => Cell.num (z j))) (fun i => Cell.num (adj (P (e i)) (a (e i)).f (z i)))
  have l := b.comp h
  have k := (Stored.atCtx t l).member ((f.forward l u).mod (p.read.atCtx l))
  exact (k.word (g.upper l (y.atCtx h)) u).eq (fun i =>
    ((c _).mode_adj (p.pos _) _ _).symm)

def sidesRead
    (v : ∀ i, Raises (P i) (x i) (y i) (l i) (k i))
    (h : PulseFlow δ D m P (fun i => ⟨(x i).duo,(y i).duo⟩) l)
    (z : Register δ D m P (fun i => ⟨(x i).onSet,(y i).onSet⟩))
    (fee : Budget D m (fun i => amount (P i) (x i) (y i) (l i))) :
    Rises δ D m P (fun i => ⟨(x i).q (P i),(y i).q (P i)⟩)
      (fun i => sides (P i) (x i) (y i) (l i)) := by
  let inv := h.inv.both
  have b := h.events.base.transmit h.per
    (f:=fun i => adj (P i) (x i).duo.f) (fun e => inv.first e)
  have t := z.gain h.per inv b
    (fun i => ((h.ok i).reverse (h.per.pos i)).onKeys (z.grows i))
    (fee.smaller (fun _ => Nat.sub_le_sub_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (transmit_size ..)) _) _))
  refine ⟨h.per,⟨modeFibre h.per (a:=fun i => (x i).duo)
    (fun _ => (h.ok _).start) h.read.lo.old h.read.hi.old z.first,
    modeFibre h.per (a:=fun i => (y i).duo) (fun _ => (h.ok _).stop)
      h.read.lo.new h.read.hi.new z.last⟩,?_,fun i => (v i).q (h.per.pos i)⟩
  have c := h.events.base.transmit h.per
    (f:=fun i a => (y i).duo.f (adj (P i) (x i).duo.f a))
    (fun e _ w => h.read.lo.last e (inv.first e w))
  exact ((h.moving.union c).union z.added).union (t.transmit h.per
    (f:=fun i => (y i).duo.f) (fun e => h.read.lo.last e))

def maxRead
    (h : Rises δ D m P (fun i => ⟨(x i).raw,(y i).raw⟩) k)
    (q : Rises δ D m P (fun i => ⟨(x i).q (P i),(y i).q (P i)⟩)
      (fun i => sides (P i) (x i) (y i) (l i)))
    (a : Register δ D m P (fun i => ⟨(x i).held,(y i).held⟩))
    (b : Register δ D m P (fun i => ⟨(x i).margin,(y i).margin⟩))
    (fee : Budget D m (fun i => Lamp.cost (P i) (x i) (y i) (l i) (k i))) :
    Batch δ D m (fun i => Lamp.changes (P i) (x i) (y i) (l i) (k i)) :=
  h.wave q a b fee

end Two.Machine
