module
public import Two.Frontier.Allocate

@[expose] public section
namespace Two.Machine
open Cell

/-- A stopped subproblem in the decomposition of a point edit. -/
structure RoutePart where
  a : Walk
  f : Orchard

namespace RoutePart

def jobs (r : RoutePart) := r.a.dst.jobs

def bytes (r : RoutePart) :=
  if r.a.w.hit then pair (bit true) (singleCell r.jobs)
  else pair (bit false) (pair (num r.a.d.len) (r.f.bytes r.a.src r.a.d))

def rep (I : Type) (_ : I) := bytes

structure Good (P : Int) (H : Nat) (r : RoutePart) : Prop where
  ok : r.a.Valid r.f
  per : r.a.src.P=P
  limit : r.a.src.H=H
  endpt : r.a.w.hit → r.a.src.h=0

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {P : I → Int} {H : I → Nat} {r : I → RoutePart}

structure Read (D : Context I) (P : I → Int) (H : I → Nat) (r : I → RoutePart) where
  per : Period 0 D P
  limit : Poly D H
  ok : ∀ i, (r i).Good (P i) (H i)
  cell : Fast 0 D (fun i => (r i).bytes)

def Read.atCtx (v : Read D P H r) (a : Access E D e) :
    Read E (fun j => P (e j)) (fun j => H (e j)) (fun j => r (e j)) :=
  ⟨v.per.atCtx a,v.limit.atCtx a,fun _ => v.ok _,v.cell.atCtx a⟩

def Read.test (v : Read D P H r) : Test 2 D (fun i => (r i).a.w.hit) :=
  (Fast.bitTest (b:=fun i => decide (r i).a.w.hit)
    ((v.cell.raiseTo 2).eq (b:=fun i => pair (bit (decide (r i).a.w.hit))
      (if (r i).a.w.hit then singleCell (r i).jobs
       else pair (num (r i).a.d.len) ((r i).f.bytes (r i).a.src (r i).a.d)))
      (by intro i; by_cases h : (r i).a.w.hit <;> simp [bytes,h])).left).iff
        (fun _ => decide_eq_true_iff)

def Read.point (v : Read D P H r) (h : ∀ i, (r i).a.w.hit) :
    Fibre 2 D P (fun i => first (P i) (r i).jobs) := by
  have y := v.cell
  simp only [bytes,ite_eq_left (h _)] at y
  have s : Spot 0 D P (fun i => (r i).jobs) :=
    ⟨fun i => (v.ok i).per ▸ (v.ok i).ok.ok.ready.legal,
      fun i => (v.ok i).ok.ok.ready.leaf ((v.ok i).endpt (h i)),y.right⟩
  exact (s.fibre v.per).raiseTo 2

def Read.row (v : Read D P H r) (h : ∀ i, ¬(r i).a.w.hit) :
    Fibre 2 D P (fun i => first (P i) (r i).jobs) := by
  have y := v.cell
  simp only [bytes,ite_eq_right (h _)] at y
  have p (i : I) := (v.ok i).per
  have l : Poly D (fun i => (r i).a.d.len) := v.limit.mono (fun i =>
    (v.ok i).limit ▸ (v.ok i).ok.tick.old.short)
  have z : Canopy 0 D (fun i => (r i).a.src) (fun i => (r i).a.d) (fun i => (r i).f) := by
    refine ⟨fun i => (v.ok i).ok.good,?_,v.limit.mono ?_,l,y.right.right⟩
    · simp only [p]; exact v.per
    intro i
    rw [←(v.ok i).limit]
    exact Nat.le_trans (Nat.le_add_right _ 2) (v.ok i).ok.ok.valid.limit
  have len : Word 0 D (fun i => (r i).a.d.len) := ⟨y.right.left,Short.nat l⟩
  have g := (z.column.view (n:=fun i => (r i).a.d.len) len (fun _ => Nat.le_refl _)).ask.first
  have a (i : I) : (((r i).f.showTo (r i).a.src).face (r i).a.d.len).value.duo.f =
      first (P i) (r i).jobs := by
    have k := (v.ok i).ok.good.crown.exact.1
    unfold jobs
    rw [←(v.ok i).ok.ok.idle (h i),←p]
    exact congrArg Duo.f k
  simp only [a,p] at g
  exact g

def Read.query (v : Read D P H r) : Fibre 2 D P (fun i => first (P i) (r i).jobs) := by
  refine ⟨?_,?_,fun i => ?_⟩
  · intro J E e k x w
    apply (v.test.atCtx k).casesWord
    · intro K F u a h; exact ((v.atCtx (k.comp a)).point h).forward (.refl _) (w.atCtx a)
    intro K F u a h; exact ((v.atCtx (k.comp a)).row h).forward (.refl _) (w.atCtx a)
  · intro J E e k x w
    apply (v.test.atCtx k).casesWord
    · intro K F u a h; exact ((v.atCtx (k.comp a)).point h).back (.refl _) (w.atCtx a)
    intro K F u a h; exact ((v.atCtx (k.comp a)).row h).back (.refl _) (w.atCtx a)
  exact (first_lift (v.per.pos i) (v.ok i).ok.ok.ready.legal.valid).circle

end RoutePart
end Two.Machine
