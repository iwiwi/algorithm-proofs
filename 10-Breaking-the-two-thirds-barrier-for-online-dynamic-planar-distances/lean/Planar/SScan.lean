module
public import Planar.SHub

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell Credit
variable {I : Type} {G : Ctx I} {A X : I → Type}
    {R : ∀ i, List (A i) → X i → Prop} {L : ∀ i, List (A i)}
    {code : ∀ i, A i → Cell} {store : ∀ i, X i → Cell}
    {init : ∀ i, X i} {step : ∀ i, X i → A i → X i}

namespace Scan
structure State (R : ∀ i, List (A i) → X i → Prop) where
  i : I
  xs : List (A i)
  x : X i
  good : R i xs x

def ctx (G : Ctx I) (R : ∀ i, List (A i) → X i → Prop)
    (code : ∀ i, A i → Cell) (store : ∀ i, X i → Cell) :=
  (G.use (@State.i I A X R)).extend fun v => pair (seq (code v.i) v.xs) (store v.i v.x)

def more (v : State R) := !v.xs.isEmpty
abbrev Live (R : ∀ i, List (A i) → X i → Prop) := {v : State R // more v = true}

def front (v : Live R) : A v.val.i :=
  v.val.xs.head (by have := v.property;simp [more] at this;exact this)

theorem eq (v : Live R) : v.val.xs = front v :: v.val.xs.tail :=
  by obtain ⟨⟨i,xs,x,q⟩,h⟩ := v;cases xs with
     | nil => cases h
     | cons => rfl

def Stable (R : ∀ i, List (A i) → X i → Prop) (step : ∀ i, X i → A i → X i) :=
  ∀ i y ys x, R i (y::ys) x → R i ys (step i x y)

theorem valid (v : Live R) : R v.val.i (front v::v.val.xs.tail) v.val.x := by
  rw [←eq];exact v.val.good

def next (p : Stable R step) (v : Live R) : State R :=
  ⟨v.val.i,v.val.xs.tail,step _ v.val.x (front v),p _ _ _ _ (valid v)⟩

def result (step : ∀ i, X i → A i → X i) (store : ∀ i, X i → Cell) (v : State R) :=
  store v.i (v.xs.foldl (step v.i) v.x)

theorem result_next (p : Stable R step) (v : Live R) :
    result step store v.val = result step store (next p v) := by
  change store v.val.i (v.val.xs.foldl _ _) = _
  conv => lhs;rw [eq v,List.foldl_cons]
  rfl

def cost (w : ∀ i, A i → Nat) (v : State R) :=
  1+v.xs.length+total (w v.i) v.xs
def charge (w : ∀ i, A i → Nat) (v : State R) :=
  if p : more v = true then w v.i (front ⟨v,p⟩) else 0

theorem payment (p : Stable R step) (w : ∀ i, A i → Nat) (v : Live R) :
    charge w v.val+1+cost w (next p v) ≤ cost w v.val := by
  rw [charge,dite_eq_left v.property]
  conv => rhs;rw [cost,eq v,List.length_cons,total]
  simp only [cost,next]
  change w v.val.i (front v) + 1 + _ ≤ _
  omega

theorem run (p : Stable R step) (w : ∀ i, A i → Nat)
    (act : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄
      ⦃y : ∀ j, A (f j)⦄ ⦃ys : ∀ j, List (A (f j))⦄ ⦃x : ∀ j, X (f j)⦄,
      Access G H f → H.Fast (fun j => code (f j) (y j)) →
      H.Fast (fun j => store (f j) (x j)) → (∀ j, R (f j) (y j::ys j) (x j)) →
      H.Paid (fun j => store (f j) (step (f j) (x j) (y j))) (fun j => w (f j) (y j))) :
    (ctx G R code store).Paid (result step store) (cost w) := by
  let K := ctx G R code store
  have t : K.Test more := K.here.right.left.empty.neg.same (by
    rintro ⟨i,xs,x,h⟩;cases xs <;> rfl)
  apply iterate (s:=charge w) t (next p) _ _ (result_next p) (fun _ => rfl) (payment p w)
  · intro i h;simp [charge,h,cost];omega
  · let H := K.use (Subtype.val : Live R → _)
    have a : Access G H (fun v => v.val.i) := ⟨fun _ => rfl,H.here.left⟩
    have y : H.Fast (fun v => code v.val.i (front v)) := by
      apply Fast.same H.here.right.left.left
      intro v
      change (seq _ v.val.xs).head = _
      conv => lhs;rw [eq v,cons,hd]
    have z : H.Fast (fun v => seq (code v.val.i) v.val.xs.tail) := by
      apply Fast.same H.here.right.left.right
      intro v
      change (seq _ v.val.xs).tail = _
      conv => lhs;rw [eq v,cons,tl]
    have u := act (x:=fun v => v.val.x) (ys:=fun v => v.val.xs.tail)
      (y:=front) a y H.here.right.right valid
    exact (a.env.paid _).pair ((z.paid _).pair (u.le (by intro v;simp [charge,v.property])))
  · let H := K.on (fun v => more v = false)
    apply Fast.paid
    apply Fast.same H.here.right.right
    rintro ⟨⟨i,xs,x,h⟩,q⟩
    cases xs with
    | nil => rfl
    | cons => cases q

end Scan

theorem scan (l : G.Fast (fun i => seq (code i) (L i)))
    (x₁ : G.Fast (fun i => store i (init i)))
    (start : ∀ i, R i (L i) (init i)) (p : Scan.Stable R step) (w : ∀ i, A i → Nat)
    (act : ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄
      ⦃y : ∀ j, A (f j)⦄ ⦃ys : ∀ j, List (A (f j))⦄ ⦃x : ∀ j, X (f j)⦄,
      Access G H f → H.Fast (fun j => code (f j) (y j)) →
      H.Fast (fun j => store (f j) (x j)) → (∀ j, R (f j) (y j::ys j) (x j)) →
      H.Paid (fun j => store (f j) (step (f j) (x j) (y j))) (fun j => w (f j) (y j))) :
    G.Paid (fun i => store i ((L i).foldl (step i) (init i)))
      (fun i => (L i).length+total (w i) (L i)) := by
  have t := (Scan.run (store:=store) (code:=code) p w act).pull
    (r:=fun i => (⟨i,L i,init i,start i⟩ : Scan.State R)) (H:=G)
    ⟨fun _ => rfl,(l.pair x₁).add⟩
  exact t.weaken ⟨0,by simp [Scan.cost,scale];intro;omega⟩

end Planar.SCPU.Ctx
