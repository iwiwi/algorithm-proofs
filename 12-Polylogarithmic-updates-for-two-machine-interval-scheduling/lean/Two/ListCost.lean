module

public import Two.Loop

@[expose] public section

namespace Two

variable {α β : Type}

/-- Total over a finite list, counting occurrences. -/
def charge (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

@[simp] theorem charge_nil (f : α → Nat) : charge [] f = 0 := rfl

@[simp] theorem charge_cons (x : α) (l : List α) (f : α → Nat) :
    charge (x::l) f = f x + charge l f := rfl

@[simp] theorem charge_cat (x y : List α) (f : α → Nat) :
    charge (x++y) f = charge x f + charge y f := by
  induction x <;> simp [*,Nat.add_assoc]

theorem charge_congr {l : List α} {f g : α → Nat} (e : ∀ x ∈ l, f x = g x) :
    charge l f = charge l g := congrArg List.sum (List.map_congr_left e)

theorem charge_le {l : List α} {f g : α → Nat} (e : ∀ x ∈ l, f x ≤ g x) :
    charge l f ≤ charge l g := by
  induction l with
  | nil => simp
  | cons x l ih => exact Nat.add_le_add (e x (by simp)) (ih fun y hy => e y (by simp [hy]))

@[simp] theorem charge_const (l : List α) (k : Nat) :
    charge l (fun _ => k) = l.length*k := by
  induction l <;> simp [*,Nat.succ_mul,Nat.add_comm]

theorem charge_add (l : List α) (f g : α → Nat) :
    charge l (fun x => f x + g x) = charge l f + charge l g := by
  induction l <;> simp [*] <;> omega

theorem charge_mul (l : List α) (f : α → Nat) (c : Nat) :
    charge l (fun x => c * f x) = c * charge l f := by
  induction l <;> simp [*,Nat.mul_add]

theorem charge_bound {l : List α} {f : α → Nat} {k : Nat} (h : ∀ x ∈ l, f x ≤ k) :
    charge l f ≤ l.length*k := (charge_const _ _).symm ▸ charge_le h

theorem charge_flat (l : List α) (f : α → List β) (g : β → Nat) :
    charge (l.flatMap f) g = charge l (fun x => charge (f x) g) := by
  induction l <;> simp [*]

theorem charge_perm {a b : List α} (p : a.Perm b) (f : α → Nat) :
    charge a f = charge b f := by
  induction p with
  | nil => rfl
  | cons _ _ h => simp [h]
  | swap => simp; omega
  | trans _ _ h g => exact h.trans g

namespace Machine
open Cell

def serial (f : α → Cell) : List α → Cell
  | [] => .nil
  | x::xs => pair (f x) (serial f xs)

@[simp] theorem serial_nil (f : α → Cell) : serial f [] = .nil := rfl

@[simp] theorem serial_cons (f : α → Cell) (x : α) (l : List α) :
    serial f (x::l) = pair (f x) (serial f l) := rfl

@[simp] theorem serial_empty (f : α → Cell) (l : List α) : serial f l = .nil ↔ l = [] := by
  cases l <;> simp

variable {δ : Nat} {I : Type} {D : Context I} {xs : I → List α} {rep : I → α → Cell}
  {m : I → Nat} {acc : I → List α → Cell}

/-- An index records a possible cut in an input list, for a left-to-right fold. -/
structure Cut (xs : I → List α) where
  i : I
  l : List α
  r : List α
  eq : xs i = l ++ r

/-- At a proper cut the next item is also named. -/
structure Item (xs : I → List α) where
  i : I
  l : List α
  x : α
  r : List α
  eq : xs i = l ++ x::r

def Item.cut (u : Item xs) : Cut xs := ⟨u.i,u.l,u.x::u.r,u.eq⟩

theorem Item.mem (u : Item xs) : u.x ∈ xs u.i := by rw [u.eq]; simp

def foldEnv (D : Context I) (xs : I → List α) (rep : I → α → Cell)
    (acc : I → List α → Cell) : Context (Item xs) :=
  (D.pull Item.i).plus (fun u => pair (rep u.i u.x) (acc u.i u.l))

def foldEnv.base (D : Context I) (xs : I → List α) (rep : I → α → Cell)
    (acc : I → List α → Cell) :
    Fast δ (foldEnv D xs rep acc) (fun t => D.input t.i) :=
  ((Fast.input D).pull Item.i).plus _

def foldEnv.item (D : Context I) (xs : I → List α) (rep : I → α → Cell)
    (acc : I → List α → Cell) :
    Fast δ (foldEnv D xs rep acc) (fun t => rep t.i t.x) :=
  (Fast.last (D.pull Item.i) (fun u : Item xs => pair (rep u.i u.x) (acc u.i u.l))).left

def foldEnv.value (D : Context I) (xs : I → List α) (rep : I → α → Cell)
    (acc : I → List α → Cell) :
    Fast δ (foldEnv D xs rep acc) (fun t => acc t.i t.l) :=
  (Fast.last (D.pull Item.i) (fun u : Item xs => pair (rep u.i u.x) (acc u.i u.l))).right

def foldLoop (D : Context I) (xs : I → List α) (rep : I → α → Cell)
    (acc : I → List α → Cell) (cnt : I → α → Nat) : Loop D (Cut xs) where
  root u := u.i
  initial i := ⟨i,[],xs i,rfl⟩
  same _ := rfl
  state u := pair (serial (rep u.i) u.r) (acc u.i u.l)
  potential u := charge u.r (cnt u.i) + 1
  bill u := match u.r with | [] => 1 | x::_ => cnt u.i x

def foldOut (D : Context I) (xs : I → List α)
    (rep : I → α → Cell) (acc : I → List α → Cell) (u : Cut xs) : Cell :=
  match u.r with
  | [] => stop (acc u.i u.l)
  | x::r => more (D.input u.i) (pair (serial (rep u.i) r) (acc u.i (u.l ++ [x])))

def foldWork (cnt : I → α → Nat)
    (list : Work δ D m (fun i => serial (rep i) (xs i)))
    (start : Work δ D m (fun i => acc i []))
    (step : Work δ (foldEnv D xs rep acc) (fun u => cnt u.i u.x)
      (fun u => acc u.i (u.l ++ [u.x])))
    (budget : ∀ i, charge (xs i) (cnt i) + 1 ≤ m i) :
    Work δ D m (fun i => acc i (xs i)) := by
  let L := foldLoop D xs rep acc cnt
  have read : Fast δ L.ctx (fun u => pair (serial (rep u.i) u.r) (acc u.i u.l)) :=
    L.stateFast
  apply L.run (out:=foldOut D xs rep acc) (list.both start) budget
  · apply (Fast.isNil read.left).branch
    · let g := @Subtype.val (Cut xs) (fun u => serial (rep u.i) u.r = .nil)
      refine ((read.right.pull g).stop.weaken ?_).eq ?_
      · intro i
        have : (g i).r = [] := (serial_empty ..).mp i.property
        change 1 ≤ L.bill (g i)
        simp [L,foldLoop,this]
      · intro i
        have : (g i).r = [] := (serial_empty ..).mp i.property
        change stop (acc (g i).i (g i).l) = foldOut D xs rep acc (g i)
        simp [foldOut,this]
    · let K := {u : Cut xs // ¬ serial (rep u.i) u.r = .nil}
      let g : K → Cut xs := Subtype.val
      have nz (i : K) : (g i).r ≠ [] := fun e => i.property ((serial_empty ..).mpr e)
      let it : K → Item xs := fun i =>
        ⟨(g i).i,(g i).l,(g i).r.head (nz i),(g i).r.tail,
          by rw [List.cons_head_tail]; exact (g i).eq⟩
      have res : Fast δ (L.ctx.pull g) (fun i =>
          pair (rep (it i).i (it i).x) (serial (rep (it i).i) (it i).r)) := by
        apply (read.left.pull g).eq
        intro i
        change serial (rep (g i).i) (g i).r =
          pair (rep (g i).i ((g i).r.head (nz i))) (serial (rep (g i).i) (g i).r.tail)
        rw [← serial_cons, List.cons_head_tail]
      have run := step.reindex (E:=L.ctx.pull g) it
        ((L.base.pull g).both (res.left.both (read.right.pull g))) (fun _ => rfl)
      have go := L.more g ((res.right.weaken run.pos).both run)
      refine (go.weaken ?_).eq ?_
      · rintro ⟨⟨i,l,r,e⟩,hn⟩
        cases r with
        | nil => exact False.elim (hn rfl)
        | cons x r => exact Nat.le_refl _
      · rintro ⟨⟨i,l,r,e⟩,hn⟩
        cases r with
        | nil => exact False.elim (hn rfl)
        | cons x r => rfl
  · rintro ⟨i,l,r,e⟩
    cases r with
    | nil =>
      simp at e
      left
      simp [foldOut,L,foldLoop,e]
    | cons x r =>
      right
      refine ⟨⟨i,l++[x],r,by simpa using e⟩,rfl,rfl,?_⟩
      simp [L,foldLoop,Nat.add_assoc]

end Machine
end Two
