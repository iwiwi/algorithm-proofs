module
public import Two.Frontier.ReleaseRate

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Change

structure Rises (δ : Nat) (D : Context I) (m : I → Nat) (P : I → Int)
    (f : I → Line) (k : I → Keys) where
  per : Period δ D P
  maps : Bidirectional δ D P f
  hot : Batch δ D m k
  ok : ∀ i, (f i).Lifted (P i) (k i)

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {m n : I → Nat} {P : I → Int} {k l : I → Keys} {f g : I → Line}
  {s u : I → Change Keys}

def Rises.atCtx (x : Rises δ D m P f k) (v : Access E D e) :
    Rises δ E (fun j => m (e j)) (fun j => P (e j)) (fun j => f (e j)) (fun j => k (e j)) :=
  ⟨x.per.atCtx v,x.maps.atCtx v,x.hot.atCtx v,fun _ => x.ok _⟩

def Rises.adjust (x : Rises δ D m P f k) (b : Budget D n m) :
    Rises δ D n P f k :=
  ⟨x.per,x.maps,x.hot.adjust b,x.ok⟩

def Rises.sweep (x : Rises δ D m P f k) :
    Sweep δ D m P f (fun i => (k i).size) :=
  ⟨x.per,x.maps,_,x.hot,fun i => ⟨(x.ok i).motion,Nat.le_refl _⟩⟩

def Rises.inverse (x : Rises δ D m P f k) :
    Bidirectional δ D P (fun i => (f i).inv (P i)) :=
  x.maps.adj x.per

def Rises.sample (x : Rises δ D m P f k) (r : Register δ D m P s)
    (cost : Budget D m (fun i => ((f i).inv (P i) |>.flow (P i) (s i)).bill
      (5*(k i).size)))
    (old : Fast δ D (fun i => Two.sheet (P i) (s i).src (adj (P i) (f i).src))) :
    Work δ D m (fun i => Two.sheet (P i) (s i).dst (adj (P i) (f i).dst)) := by
  have b := x.hot.transmit x.per (f:=fun i => adj (P i) (f i).src)
    (fun e => x.inverse.first e)
  refine r.sample x.per x.inverse b (fun i => ((x.ok i).inverse
    (x.per.pos i)).onKeys (r.grows i)) (cost.smaller ?_) old
  exact fun _ => Nat.sub_le_sub_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (transmit_size ..)) _) _

def Rises.cross (x : Rises δ D m P f k) (y : Rises δ D m P g l) :
    Bidirectional δ D P (fun i => (f i).crossBoth (P i) (g i)) := by
  have a := x.sweep.both
  have b := y.sweep.both
  have u := y.inverse.old.compose x.per.pos (a.old.minimum x.per.pos b.old)
  have v := y.inverse.new.compose x.per.pos (a.new.minimum x.per.pos b.new)
  exact ⟨u,v⟩

def Rises.passing (x : Rises δ D m P f k) (y : Rises δ D m P g l)
    (r : Register δ D m P s)
    (cost : Budget D m (fun i => (s i).price (P i) ((f i).crossBoth (P i) (g i))
      (shiftCross (P i) (f i).src (g i).src (k i) (l i)))) :
    Batch δ D m (fun i => Two.passing (P i) (f i).src (f i).dst (g i).src (g i).dst
      (k i) (l i) (s i).src (s i).dst) := by
  have j := x.hot.union y.hot
  have b := j.union (y.hot.transmit x.per (f:=fun i => Two.cross (P i) (f i).src (g i).src)
    (fun e => (x.cross y).first e))
  have z := r.gain x.per (x.cross y) b (fun i => ((x.ok i).cross
    (x.per.pos i) (y.ok i)).onKeys (r.grows i)) cost
  exact (j.union (x.hot.transmit x.per
    (f:=fun i t => (g i).src (adj (P i) (f i).src t))
    (fun e _ w => y.maps.first e (x.inverse.first e w)))).union z

def Rises.wave (x : Rises δ D m P f k) (y : Rises δ D m P g l)
    (r : Register δ D m P s) (t : Register δ D m P u)
    (cost : Budget D m (fun i => fare (P i) (f i) (g i) (s i) (u i) (k i) (l i))) :
    Batch δ D m (fun i => Change.wave (P i) (f i) (g i) (s i) (u i) (k i) (l i)) := by
  have q (i : I) := ((x.ok i).rates (x.per.pos i) (y.ok i) (r.grows i) (t.grows i)).2.2
  exact (x.passing y r (cost.smaller (fun i => Nat.le_trans
    (Nat.le_add_right ..) (q i)))).union
    (y.passing x t (cost.smaller fun i => Nat.le_trans (Nat.le_add_left ..) (q i)))

end Two.Machine
