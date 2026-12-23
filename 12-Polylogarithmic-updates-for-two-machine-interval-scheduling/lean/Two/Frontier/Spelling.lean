module
public import Two.Frontier.Letters

@[expose] public section

variable {δ : Nat}

namespace Two.Label

open Machine Cell

def Ticket.cell (e : Ticket) := pair (num e.role) (rawJob e.job)

structure Seen (δ : Nat) {I : Type} (D : Context I) (a : I → Letter) where
  value : Fast δ D (fun i => sym (a i).value)
  role : Word δ D (fun i => (a i).role)
  id : Fast δ D (fun i => sym (a i).id)

variable {I J : Type} {D : Context I} {E : Context J} {f : J → I}
  {a b : I → Letter} {x y : I → Nat} {j : I → Job} {e : I → Ticket}

def symLE (u : Fast δ D (fun i => sym (x i))) (v : Fast δ D (fun i => sym (y i))) :
    Test δ D (fun i => x i ≤ y i) := by
  refine ⟨fun i => num (if x i ≤ y i then 1 else 0),
    (u.both v).unary .order (Poly.size D) (fun _ => .order),?_,?_⟩ <;>
    intro i e <;> simp [e]

def symEQ (u : Fast δ D (fun i => sym (x i))) (v : Fast δ D (fun i => sym (y i))) :
    Test δ D (fun i => x i = y i) :=
  ((symLE u v).and (symLE v u)).iff (by intro; omega)

def symLT (u : Fast δ D (fun i => sym (x i))) (v : Fast δ D (fun i => sym (y i))) :
    Test δ D (fun i => x i < y i) := (symLE v u).neg.iff (by intro; omega)

def Seen.lt (p : Seen δ D a) (q : Seen δ D b) : Test δ D (fun i => a i < b i) :=
  (symLT p.value q.value).or ((symEQ p.value q.value).and
    ((p.role.ltNat q.role).or ((p.role.eqNat q.role).and (symLT p.id q.id))))

def Seen.atCtx (p : Seen δ D a) (k : Access E D f) :
    Seen δ E (fun j => a (f j)) :=
  ⟨p.value.atCtx k,p.role.atCtx k,p.id.atCtx k⟩

def seenHandle (h : Fast δ D (fun i => sym (x i))) :
    Seen δ D (fun i => handle (x i)) := ⟨h,Word.int _ 0,h⟩

def seenStart (h : Fast δ D (fun i => rawJob (j i))) :
    Seen δ D (fun i => start (j i)) := by
  unfold rawJob at h; exact ⟨h.right.left,Word.int _ 2,h.left⟩

def seenFinish (h : Fast δ D (fun i => rawJob (j i))) :
    Seen δ D (fun i => finish (j i)) := by
  unfold rawJob at h; exact ⟨h.right.right,Word.int _ 1,h.left⟩

def seenTicket (u : Fast δ D (fun i => (e i).cell)) (b : ∀ i, (e i).role < 3) :
    Seen δ D (fun i => (e i).key) := by
  unfold Ticket.cell rawJob at u
  have r : Word δ D (fun i => (e i).role) :=
    ⟨u.left,(Short.int D 3).mono (by intro i; simp; have := b i; omega)⟩
  have y := u.right
  refine ⟨?_,r,y.left⟩
  have p := (r.eqNat (m:=fun _ => 0) (Word.int _ 0)).ite y.left
    ((r.eqNat (m:=fun _ => 1) (Word.int _ 1)).ite y.right.right y.right.left)
  exact p.eq (fun i => by by_cases a : (e i).role = 0 <;> by_cases b : (e i).role = 1 <;> simp [a,b,Ticket.key])

def isEmpty {α : Type} {l : I → List α} {rep : α → Cell}
    (u : Fast δ D (fun i => serial rep (l i))) : Test δ D (fun i => l i = []) :=
  u.isNil.iff (fun i => by cases l i <;> simp [serial])

def seeHead {α : Type} {l : I → List α} {rep : α → Cell}
    (u : Fast δ D (fun i => serial rep (l i))) (m : ∀ i, l i ≠ []) :
    Fast δ D (fun i => rep ((l i).head (m i))) ×
    Fast δ D (fun i => serial rep (l i).tail) := by
  have q : Fast δ D (fun i => pair (rep ((l i).head (m i))) (serial rep (l i).tail)) :=
    u.eq (fun i => by rw [← serial_cons, List.cons_head_tail])
  exact ⟨q.left,q.right⟩

end Two.Label
