module
public import Two.Frontier.RelayDuo

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Change Duo

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {P : I → Int} {m n b : I → Nat} {l : I → Book}
  {s : I → Change Keys} {a : I → Change Duo} {f g : I → Line}

structure Sweep (δ : Nat) (D : Context I) (m : I → Nat) (P : I → Int)
    (f : I → Line) (n : I → Nat) where
  per : Period δ D P
  both : Bidirectional δ D P f
  moving : Σ' k : I → Keys, Batch δ D m k ×'
    ∀ i, (f i).Motion (P i) (k i) ∧ (k i).size ≤ n i

def Sweep.atCtx (v : Sweep δ D m P f n) (r : Access E D e) :
    Sweep δ E (fun j => m (e j)) (fun j => P (e j)) (fun j => f (e j))
      (fun j => n (e j)) := by
  obtain ⟨_,k,h⟩ := v.moving
  exact ⟨v.per.atCtx r,v.both.atCtx r,_,k.atCtx r,fun _ => h _⟩

def Sweep.adjust (v : Sweep δ D m P f n) (r : Budget D b m) :
    Sweep δ D b P f n := by
  obtain ⟨_,k,h⟩ := v.moving
  exact ⟨v.per,v.both,_,k.adjust r,h⟩

def Sweep.before (v : Sweep δ D m P f n) (w : Sweep δ D m P g b) :
    Sweep δ D m P (fun i => (f i).before (g i)) (fun i => b i+n i) := by
  obtain ⟨k,h,z⟩ := v.moving
  obtain ⟨l,t,u⟩ := w.moving
  have a := v.both.old.compose v.per.pos w.both.old
  have c := v.both.new.compose v.per.pos w.both.new
  refine ⟨v.per,⟨a,c⟩,_,
    t.union (h.transmit v.per (f:=fun i => (g i).src) (fun r => w.both.first r)),?_⟩
  intro i
  exact ⟨(z i).1.before (v.per.pos i) (u i).1,Nat.le_trans (joined_size ..)
    (Nat.add_le_add (u i).2 (z i).2)⟩

def Sweep.provide (v : Sweep δ D m P f n) (r : Register δ D m P s) :
    Supply δ D m P (fun i => Parcel.image (P i) (f i).src (s i).src)
      (fun i => Parcel.image (P i) (f i).dst (s i).dst) (fun i => 5*n i) := by
  obtain ⟨k,q,w⟩ := v.moving
  exact (r.sent v.per v.both q (fun i => (w i).1.onKeys (r.grows i))).up
    (fun i => Nat.mul_le_mul_left 5 (w i).2)

def Sweep.fixed (p : Period δ D P) (pos : ∀ i, 1 ≤ m i)
    {y : I → Int → Int} (h : Fibre δ D P y) :
    Sweep δ D m P (fun i => same (y i)) (fun _ => 0) :=
  ⟨p,⟨h,h⟩,_,(Batch.empty D).adjust (.le pos),fun i =>
    ⟨⟨h.ok i,h.ok i,fun _ r => False.elim (not_mem _ r),fun _ e => (e rfl).elim⟩,
      Nat.le_refl _⟩⟩

def Sweep.plain (p : Period δ D P) (pos : ∀ i, 1 ≤ m i) :
    Sweep δ D m P (fun _ => same id) (fun _ => 0) :=
  fixed p pos (.identity p.pos)

def Sweep.prev (p : Period δ D P) (pos : ∀ i, 1 ≤ m i) :
    Sweep δ D m P (fun _ => same (fun x => x-1)) (fun _ => 0) :=
  fixed p pos (.prev p.pos)

structure DuoRead (δ : Nat) (D : Context I) (P : I → Int) (a : I → Change Duo) where
  lo : Bidirectional δ D P (fun i => (a i).lo)
  hi : Bidirectional δ D P (fun i => (a i).hi)

structure BookBatch (δ : Nat) (D : Context I) (m : I → Nat) (l : I → Book) where
  base : Batch δ D m (fun i => (l i).base)
  mid : Batch δ D m (fun i => (l i).mid)
  side : Batch δ D m (fun i => (l i).endpts)

def BookBatch.all (h : BookBatch δ D m l) :
    Batch δ D m (fun i => (l i).all) := (h.base.union h.mid).union h.side

structure PulseFlow (δ : Nat) (D : Context I) (m : I → Nat) (P : I → Int)
    (a : I → Change Duo) (l : I → Book) where
  per : Period δ D P
  read : DuoRead δ D P a
  ok : ∀ i, (a i).Decrease (P i) (l i)
  events : BookBatch δ D m l

def PulseFlow.atCtx (h : PulseFlow δ D m P a l) (r : Access E D e) :
    PulseFlow δ E (fun j => m (e j)) (fun j => P (e j)) (fun j => a (e j))
      (fun j => l (e j)) :=
  ⟨h.per.atCtx r,⟨h.read.lo.atCtx r,h.read.hi.atCtx r⟩,fun _ => h.ok _,
    ⟨h.events.base.atCtx r,h.events.mid.atCtx r,h.events.side.atCtx r⟩⟩

def PulseFlow.base (h : PulseFlow δ D m P a l) :
    Sweep δ D m P (fun i => (a i).lo) (fun i => (l i).base.size) :=
  ⟨h.per,h.read.lo,_,h.events.base,fun _ => ⟨(h.ok _).front,Nat.le_refl _⟩⟩

def Bidirectional.adj (p : Period δ D P) (h : Bidirectional δ D P f) :
    Bidirectional δ D P (fun i => (f i).inv (P i)) :=
  ⟨h.old.inverse p.pos,h.new.inverse p.pos⟩

def PulseFlow.inv (h : PulseFlow δ D m P a l) :
    Sweep δ D m P (fun i => (a i).lo.inv (P i)) (fun i => (l i).base.size) := by
  have r := h.read.lo.adj h.per
  refine ⟨h.per,r,_,h.events.base.transmit h.per
    (f:=fun i => adj (P i) (a i).src.f) (fun e => r.first e),?_⟩
  exact fun i => ⟨(h.ok i).reverse (h.per.pos i),transmit_size ..⟩

def PulseFlow.floor (h : PulseFlow δ D m P a l) :
    Sweep δ D m P (fun i => (a i).lo.map (floorOut (P i))) (fun i => 2*(l i).base.size) := by
  simp only [Nat.two_mul]
  exact h.inv.before h.base

def PulseFlow.moving (h : PulseFlow δ D m P a l) :
    Batch δ D m (fun i => (l i).moving (P i) (a i).src) :=
  h.events.all.union (h.events.base.transmit h.per (f:=fun i => nextOut (P i) (a i).src.f)
    (fun e _ x => h.read.lo.first e ((h.inv.both.first e x).add (Word.int _ 1))))

end Two.Machine
