module
public import Two.Frontier.Connection

@[expose] public section
namespace Two.Machine
open Cell Agenda

/-- A temporary table of all public records in a child row. -/
def table (f : Nat → Cell) : Nat → Int → Cell
  | 0 => fun _ => nil
  | n+1 => put (table f n) n (f n)

theorem table_at (f : Nat → Cell) {i n : Nat} (h : i < n) : table f n i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [table,put]
    split
    next e => rw [show i=n by omega]
    next e => exact ih (by omega)

variable {I : Type} {D : Context I} {δ ζ : Nat}
  {P : I → Int} {m n H h j k : I → Nat} {d e : I → Agenda} {l r : I → Ribbon}
  {q : I → Nat → Notice} {f : I → Nat → Cell}

def Fetch.preload (v : Fetch δ (δ+ζ) D n f) (w : Word δ D (fun i => n i)) (p : Poly D n) :
    Fast (δ+ζ+1) D (fun i => dict (table (f i) (n i+1))) := by
  apply Work.fast (e:=(p.add (.const D 1)).add (.const D 1))
  apply forNat (w.succ.raiseTo (δ+ζ) (by omega)) (fun i j => dict (table (f i) j)) (Fast.empty D)
  intro J E a k j h y z
  apply y.read.save δ
  intro F u t
  have b := v (k.comp u) (j:=j) ⟨t,y.small.atCtx u⟩ (fun i => Nat.le_of_lt_succ (h i))
  exact Fast.set (z.atCtx u) (y.atCtx u) b

def Fetch.direct (x : Fast δ D (fun i => dict (table (f i) (n i+1)))) :
    Fetch δ (δ+0) D n f := by
  intro J E a k j y r
  exact (Fast.get (x.atCtx k) y).eq fun i => table_at _ (Nat.lt_succ_of_le (r i))

def Column.store (P : Int) (d : Agenda) (l : Ribbon) :=
  dict (table (fun k => visible P (l.face k)) (d.len+1))

def Connection.record (P : Int) (k : Nat) (d e : Agenda) (l r : Ribbon) (q : Nat → Notice) :=
  pair (num P) (pair (num k) (pair (mail l r q k)
    (pair (Column.store P d l) (Column.store P e r))))

def Connection.prepare (v : Connection δ ζ D m P H h j d e k l r q)
    (w : Word δ D (fun i => (d i).len)) :
    Fast (δ+ζ+1) D (fun i => record (P i) (k i) (d i) (e i) (l i) (r i) (q i)) := by
  have y := v.time.succ.eq (y:=fun i => (e i).len) (by intro i; rw [(v.clock i).len])
  have a := Fetch.preload (ζ:=ζ) (f:=fun i j => visible (P i) ((l i).face j)) (fun u => v.start.fetch u) w v.start.clock
  have b := Fetch.preload (ζ:=ζ) (f:=fun i j => visible (P i) ((r i).face j)) (fun u => v.stop.fetch u) y v.stop.clock
  exact (v.start.perm.read.read.raiseTo _ (by omega)).both
    ((v.time.read.raiseTo _ (by omega)).both ((v.read.raiseTo _ (by omega)).both (a.both b)))

def Connection.useTable (v : Connection δ ζ D m P H h j d e k l r q)
    (x : Fast 0 D (fun i => record (P i) (k i) (d i) (e i) (l i) (r i) (q i))) :
    Connection 0 0 D m P H h j d e k l r q := by
  unfold record Column.store at x
  have p : Period 0 D P := ⟨⟨x.left,v.start.perm.read.small⟩,v.start.perm.pos⟩
  have a := x.right.right.right
  exact ⟨⟨p,v.start.clock,v.start.depth,v.start.ok,Fetch.direct a.left⟩,
    ⟨p,v.stop.clock,v.stop.depth,v.stop.ok,Fetch.direct a.right⟩,⟨x.right.left,v.time.small⟩,
    v.clock,v.pos,x.right.right.left,v.sound,v.paid⟩

end Two.Machine
