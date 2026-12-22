module
public import Planar.SStorage

@[expose] public section

noncomputable section
namespace Planar.SCPU
open Cell QCircuit Credit Target
open scoped Classical
variable {D E W : Nat}

def lg (c n : Nat) := (n.log2+2)^c

theorem lg_mono {a b : Nat} (le : a ≤ b) (n) : lg a n ≤ lg b n :=
  Nat.pow_le_pow_right (by omega) le

theorem lg_add (a b n) : lg a n * lg b n = lg (a+b) n := (Nat.pow_add ..).symm

namespace Ctx
variable {I : Type} {a : I → Problem D E} {G : Ctx I} {X : I → Cell} {z : I → Nat} {k : Nat}

theorem Paid.power (p : G.Paid X (fun i => z i^k)) (q : G.UnitSize z) :
    ∃ c e, ∀ i, ∃ n, Run c (G.env i) (X i) n ∧ n ≤ G.scale e i * z i^k := by
  obtain ⟨c,e,h⟩ := p
  obtain ⟨r,t⟩ := q.trim (q.inc k)
  refine ⟨c,e+r,fun i => ?_⟩
  obtain ⟨n,u,v⟩ := h i
  refine ⟨_,u,Nat.le_trans v ?_⟩
  rw [←G.scale_add,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (t i)

theorem Resident.prepared (p : G.prepare.Resident X) :
    ∃ e, ∀ i, arena [] (X i) ((G.size i+2)^e) := by
  obtain ⟨e,t⟩ := p
  exact ⟨e,fun i => by simpa only [scale,prepare_log] using t i⟩

end Ctx

/-- Universal input families. Size is kept separate from the machine input. -/
structure Opening (D E : Nat) where
  a : Problem D E
  w : Weights a.m
  l : a.legal w

namespace Opening

def ctx (D E) : Ctx (Opening D E) := ⟨fun i => i.a.n,fun i => tape i.a.g i.w⟩

theorem given (D E) : (ctx D E).prepare.Given Opening.a Opening.w :=
  Ctx.given (a:=Opening.a) (w:=Opening.w) (ctx D E).preparing Opening.l (ctx D E).prepare.here

theorem fits (D E) : ∃ e, ∀ (a : Problem D E) (w : Weights a.m), a.legal w →
    arena [] (tape a.g w) ((a.n+2)^e) := by
  have b : (ctx D E).prepare.Modest Opening.a := (ctx D E).preparing
  obtain ⟨e,h⟩ := Ctx.Resident.prepared (G:=ctx D E)
    (b.tape (w:=Opening.w) Opening.l)
  exact ⟨e,fun a w l => h ⟨a,w,l⟩⟩

theorem start (D E) (q : 50 ≤ W) : ∃ c e, ∀ (a : Problem D E) (w : Weights a.m)
    (l : a.legal w), ∃ t,
    Run c (tape a.g w) (a.first W w l).data t ∧ t ≤ (a.n+2)^e := by
  obtain ⟨c,e,h⟩ := (given D E).start q
  refine ⟨c,e,fun a w l => ?_⟩
  obtain ⟨t,r,k⟩ := h ⟨a,w,l⟩
  rw [Nat.mul_one,Ctx.scale,Ctx.prepare_log] at k
  exact ⟨_,r,k⟩

end Opening

structure StateAt (D E W : Nat) where
  a : Problem D E
  u : Version W a

namespace StateAt

def ctx (D E W) : Ctx (StateAt D E W) := ⟨fun i => i.a.n,fun i => i.u.data⟩

theorem served (D E) (q : 50 ≤ W) :
    (ctx D E W).Serving (a:=StateAt.a) StateAt.u :=
  ⟨(ctx D E W).count_size,q,(ctx D E W).here⟩

theorem bank (D E) (q : 50 ≤ W) : ∃ e, ∀ (a : Problem D E) (u : Version W a),
    u.credit ≤ lg e a.n * a.z^24 := by
  have p := (served D E q).plan
  obtain ⟨e,h⟩ := p.size.unit.trim (p.credit StateAt.u)
  exact ⟨e,fun a u => h ⟨a,u⟩⟩

theorem store (D E) (q : 50 ≤ W) : ∃ e, ∀ (a : Problem D E) (u : Version W a),
    arena [] u.data ((a.n+2)^e) := by
  have b : (ctx D E W).prepare.Modest StateAt.a := (ctx D E W).preparing
  obtain ⟨e,h⟩ := Ctx.Resident.prepared (G:=ctx D E W) (b.version q StateAt.u)
  exact ⟨e,fun a u => h ⟨a,u⟩⟩

end StateAt

structure Visit (D E W : Nat) where
  a : Problem D E
  u : Version W a
  x : Fin a.n
  y : Fin a.n

namespace Visit

def ctx (D E W) : Ctx (Visit D E W) :=
  ⟨fun i => i.a.n,fun i => args i.u.data i.x.val i.y.val⟩

theorem read (D E) (q : 50 ≤ W) :
    ∃ c e, ∀ (a : Problem D E) (u : Version W a) (x y : Fin a.n), ∃ t,
      Run c (args u.data x.val y.val) (nat (encode (a.response u.w x y))) t ∧
      t ≤ lg e a.n * a.z^15 := by
  let G := ctx D E W
  have b : G.Serving (a:=Visit.a) Visit.u := ⟨G.count_size,q,G.here.left⟩
  have v : G.Idx (fun j => j.x.val) := ⟨G.here.right.left,G.count_size.mono (fun i => Nat.le_of_lt i.x.isLt)⟩
  have w : G.Idx (fun j => j.y.val) := ⟨G.here.right.right,G.count_size.mono (fun i => Nat.le_of_lt i.y.isLt)⟩
  obtain ⟨c,e,h⟩ := (b.ask (x:=Visit.x) (y:=Visit.y) v w).power b.size.unit
  exact ⟨c,e,fun a u x y => h ⟨a,u,x,y⟩⟩

end Visit
end Planar.SCPU
