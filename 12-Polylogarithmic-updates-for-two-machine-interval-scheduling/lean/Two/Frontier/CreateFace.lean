module
public import Two.Frontier.RepairSite

@[expose] public section

variable {δ : Nat}
namespace Two.Machine
open Keys Duo Change Cell

variable {I J : Type} {D : Context I} {E : Context J} {e : J → I}
  {P : I → Int} {s : I → Keys} {m : I → Nat} {f : I → Int → Int}
  {w : I → Face} {a : I → Marks} {p : I → Signal} {u : I → Duo}

def Batch.sampleNew (k : Batch δ D m s) (q : Period δ D P)
    (z : ∀ i, Inside (P i) (s i)) (r : Fibre δ D P f) :
    Work δ D m (fun i => Two.sheet (P i) (s i) (adj (P i) (f i))) := by
  apply k.store.readSet
  intro E e y
  exact sheetNew (q.atCtx e) y z (fun i => (r.ok i).adjoint (q.pos i))
    ((r.inverse q.pos).atCtx e) (k.atCtx e)

def visibleNew (q : Period δ D P) (h : ∀ i, (w i).Good (P i))
    (r : Interrogate δ D P (fun i => (w i).value)) (d : BookBatch δ D m (fun i => (w i).book))
    (y : Batch δ D m (fun i => (w i).kw)) (k : Batch δ D m (fun i => (w i).sent))
    (z : BookBatch δ D m (fun i => (w i).signs.pure)) :
    Work δ D m (fun i => visible (P i) (w i)) := by
  have a := d.base.sampleNew q (f:=fun i => (w i).duo.f) (fun i => (h i).inside.1.1)
    r.first
  have b := d.all.sampleNew q (f:=fun i => (w i).duo.d) (fun i => (h i).inside.1.all)
    r.last
  have c := y.sampleNew q (f:=fun i => (w i).val) (fun i => (h i).inside.2)
    r.extra
  exact (d.store.both ((y.store.both k.store).both z.store)).both
    (d.all.store.both (a.both (b.both c)))

def signBatch (q : Period δ D P) (v : Fast δ D (fun i => signList (a i)))
    (g : ∀ i, (a i).Valid (P i)) (z : ∀ i, (a i).Tiny) (r : ∀ i, 1 ≤ m i) :
    BookBatch δ D m (fun i => (a i).pure) :=
  BookBatch.list q v g (Budget.enough (Poly.fixed _ 3) (by
    intro i; have h := z i
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (r i))
    simp only [Marks.Tiny,Book.weight,Marks.pure] at *
    omega)) r

def BookBatch.placards {x y : I → Face}
    (q : Period δ D P) (v : PublicView δ D P x) (u : PublicView δ D P y)
    (h : ∀ i, (x i).signs.Tiny) (k : ∀ i, (y i).signs.Tiny)
    (z : ∀ i, 1 ≤ m i) :
    BookBatch δ D m (fun i => ((x i).plan (P i) (y i)).keys) := by
  have l := signBatch q v.signs (fun i => (v.good i).mask) h z
  have r := signBatch q u.signs (fun i => (u.good i).mask) k z
  let g := fun i z => (y i).val (through (P i) (x i).duo (y i).duo z)
  have j : Query δ D g := fun e _ t => u.ask.mark e (v.ask.lo e (v.ask.first.upper e (u.ask.first.upper e t)))
  let f := fun (i : I) => (y i).duo.f
  let d := fun (i : I) => (y i).duo.d
  let w := fun (i : I) => (y i).val
  have h₁ := (l.base.transmit q (f:=f) u.ask.lo).union r.base
  have h₂ := (((l.mid.transmit q (f:=f) u.ask.lo).union r.mid).union
    (l.base.transmit q (f:=d) u.ask.hi)).union r.base
  have h₃ := (((l.side.transmit q (f:=w) u.ask.mark).union r.side).union
    (l.base.transmit q (f:=fun i z => g i (f i z)) (fun e _ t => j e (u.ask.lo e t)))).union
      (r.base.transmit q (f:=g) j)
  exact ⟨h₁,h₂,h₃⟩

def freshSigns (q : Period δ D P) (y : SignalRead δ D p) (a : Interrogate δ D P (fun i => (w i).value))
    (m : I → Nat) (pos : ∀ i, 1 ≤ m i) :
    BookBatch δ D m (fun i => (marksFor (P i) (w i).duo.f (w i).val (p i)).pure) :=
  let l := (y.pulse (f:=fun i => (w i).duo.f) q a.lo).adjust (Budget.le pos)
  ⟨l,l,(y.pulse (f:=fun i => (w i).val) q a.mark).adjust (Budget.le pos)⟩

end Two.Machine
