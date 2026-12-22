module

public import RangeMode.AgArena

@[expose] public section

namespace RangeMode.AG
open Bulk Thin

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I}
  {P : I → Product} {x y c d l : I → Nat} {X Y : I → Matrix} {m : I → Mem}

theorem IndexData.size {H : I → Index} {q : I → Nat} (h : IndexData e H q) :
    Know e (fun i => indexWords (H i)) := h.C.mul h.packetWidth h.all

theorem IndexData.space {H : I → Index} {q : I → Nat} (h : IndexData e H q) (hq : Know e q) :
    Addr e (fun i => (H i).space (q i)) :=
  hq.addr.mul (h.C.addr.mul ((h.K.pow h.codes).capProduct h.stride h.room) h.room) h.room

structure ProductData (e : Env I) (P : I → Product) : Prop where
  A : IndexData e (fun i => (P i).A) (fun i => (P i).r)
  B : IndexData e (fun i => (P i).B) (fun i => (P i).c)
  r : Know e (fun i => (P i).r)
  c : Know e (fun i => (P i).c)
  z : Know e (fun i => (P i).z)
  size : Word e (fun i => leafWords (P i))

theorem ProductData.pull (h : ProductData e P) (hf : Refines e g f) :
    ProductData g (fun i => P (f i)) :=
  ⟨h.A.pull hf,h.B.pull hf,h.r.pull hf,h.c.pull hf,h.z.pull hf,h.size.pull hf⟩

theorem ProductData.words (h : ProductData e P) :
    Know e (fun i => leafWords (P i)) := h.A.size.add h.B.size h.size

theorem ProductData.second (h : ProductData e P) (hm : Reader e m) :
    Reader e (fun i => view (m i) ((P i).A.space (P i).r)) :=
  hm.move (h.A.space h.r)

theorem ProductData.table (h : ProductData e P) (hm : Reader e m) :
    Reader e (fun i => view (view (m i) ((P i).A.space (P i).r)) ((P i).B.space (P i).c)) :=
  (h.second hm).move (h.B.space h.c)

structure Factors (e : Env I) (P : I → Product) (X Y : I → Matrix) (m : I → Mem) : Prop where
  data : ProductData e P
  left : Entries e (fun i => (P i).n) (fun i => (P i).d) X
  right : Entries e (fun i => (P i).w) (fun i => (P i).d) Y
  read : Reader e m

theorem Factors.pull (h : Factors e P X Y m) (hf : Refines e g f) :
    Factors g (fun i => P (f i)) (fun i => X (f i)) (fun i => Y (f i)) (fun i => m (f i)) :=
  ⟨h.data.pull hf,h.left.pull hf,h.right.pull hf,h.read.pull hf⟩

structure Leaf (e : Env I) (P : I → Product) (c x y : I → Nat) : Prop where
  code : Know e c
  row : Know e x
  col : Know e y
  rowLt : ∀ i, x i<(P i).r
  colLt : ∀ i, y i<(P i).c

theorem Leaf.pull (h : Leaf e P c x y) (hf : Refines e g f) :
    Leaf g (fun i => P (f i)) (fun i => c (f i)) (fun i => x (f i)) (fun i => y (f i)) :=
  ⟨h.code.pull hf,h.row.pull hf,h.col.pull hf,fun _ => h.rowLt _,fun _ => h.colLt _⟩

def leftTape (w : Nat) (P : Product) (c x : Nat) (X : Matrix) (m : Mem) :=
  indexTape w P.A c x X m

def rightTape (w : Nat) (P : Product) (c y : Nat) (Y : Matrix) (m : Mem) :=
  indexTape w P.B c y Y (view m (P.A.space P.r))

def leafTape (w : Nat) (P : Product) (c x y : Nat) (X Y : Matrix) (m : Mem) :=
  beside (indexWords P.A) (leftTape w P c x X m) (rightTape w P c y Y m)

theorem Factors.write (h : Factors (e.showing l) P X Y m) (p : Leaf (e.showing l) P c x y)
    (r : Region e l d (fun i => leafWords (P i))) :
    Act e (fill e d (fun i => leafWords (P i))
      (fun i => leafTape (e.a i).w (P i) (c i) (x i) (y i) (X i) (Y i) (m i)))
      (fun i => indexTime (P i).A+indexTime (P i).B) := by
  have a := h.data.A
  have b := h.data.B
  have ra := r.left (m:=fun i => indexWords (P i).B) a.size
  let u := fun i => leftTape (e.a i).w (P i) (c i) (x i) (X i) (m i)
  have rb := r.right a.size b.size (fun _ => index_pos _) u
  have wa := a.build (h.left.cast (fun i => (P i).aDims.1) (fun i => (P i).aDims.2))
    h.read p.code p.row p.rowLt ra
  have hf := (ra.intact u).visible (n:=l) (fun _ => Nat.le_refl _)
  have wb := (b.pull hf).build ((h.right.cast (fun i => (P i).bDims.1)
    (fun i => (P i).bDims.2)).pull hf) ((h.data.second h.read).pull hf)
    (p.code.pull hf) (p.col.pull hf) p.colLt rb
  exact (wa.seq wb).equal (fun i => congrFun (fill_pair e d
    (fun i => indexWords (P i).A) (fun i => indexWords (P i).B) u
    (fun i => rightTape (e.a i).w (P i) (c i) (y i) (Y i) (m i))) i)

theorem ProductData.dot (h : ProductData e P) (hc : Know e c)
    (r : Buffer e d (fun i => leafWords (P i))
      (fun i => leafTape (e.a i).w (P i) (c i) (x i) (y i) (X i) (Y i) (m i))) (a : Nat) :
    RingEval e (fun i => ((P i).read a (X i) (Y i) (m i) (c i) (x i) (y i)).val)
      (fun i => steps (P i).z (2^(P i).k)) := by
  have ha := Buffer.left (n:=fun i => indexWords (P i).A) (m:=fun i => indexWords (P i).B)
    (u:=fun i => leftTape (e.a i).w (P i) (c i) (x i) (X i) (m i))
    (v:=fun i => rightTape (e.a i).w (P i) (c i) (y i) (Y i) (m i)) r
  have hb := Buffer.right (n:=fun i => indexWords (P i).A) (m:=fun i => indexWords (P i).B)
    (u:=fun i => leftTape (e.a i).w (P i) (c i) (x i) (X i) (m i))
    (v:=fun i => rightTape (e.a i).w (P i) (c i) (y i) (Y i) (m i)) r
    h.A.size (fun _ => index_pos _)
  have hx := ((h.A.read (X:=X) (r:=x) (m:=m) hc ha (fun _ => a)).resize
    (fun i => (P i).az.symm)).mono (y:=fun i => 2^(P i).k)
      (fun i => Nat.le_of_eq (congrArg (fun k => 2^k) (P i).ak))
  have hy := ((h.B.read (X:=Y) (r:=y) (m:=fun i => view (m i) ((P i).A.space (P i).r))
    hc hb (fun _ => a)).resize (fun i => (P i).bz.symm)).mono (y:=fun i => 2^(P i).k)
      (fun i => Nat.le_of_eq (congrArg (fun k => 2^k) (P i).bk))
  exact Values.dot hx hy h.A.room h.z

theorem Factors.leaf (h : Factors (e.showing l) P X Y m) (p : Leaf (e.showing l) P c x y)
    (s : Scratch e l (fun i => leafWords (P i))) (a : Nat) :
    RingEval e (fun i => ((P i).read a (X i) (Y i) (m i) (c i) (x i) (y i)).val)
      (fun i => leafWork (P i)) := by
  let u := fun i => leafTape (e.a i).w (P i) (c i) (x i) (y i) (X i) (Y i) (m i)
  have r := s.region h.data.words
  apply r.release (v:=u) s.zero (fun _ => leaf_charged _)
    ((h.write p r).mono (fun _ => Nat.le_add_right ..))
  have hf := r.intact u
  exact ((h.data.pull hf).dot (x:=x) (y:=y) (X:=X) (Y:=Y) (m:=m)
    (p.code.pull hf) (r.buffer u) a).mono (fun _ => Nat.le_add_left ..)

end RangeMode.AG
