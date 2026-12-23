module

public import Convolution.Vector
public import Convolution.Indicator

@[expose] public section
set_option autoImplicit false

/-! An address names a flip. A flip exchanges the left and outside states
where the right state is absent. Addresses compose by xor even when the
linear map has a kernel. -/

namespace MSSC

abbrev Code := List Mask
def dot (v u : Mask) := decide (pop (meet v u) % 2 = 1)
def shift (c : Code) (v : Mask) := c.map (dot v)
def flip (d : Mask) (p : Pair) : Pair := (bxor p.1 (diff d p.2),p.2)
def move (c : Code) (v : Mask) (p : Pair) := flip (shift c v) p

@[simp] theorem shift_length (c : Code) (v : Mask) : (shift c v).length = c.length :=
  List.length_map _
@[simp] theorem flip_snd (d : Mask) (p : Pair) : (flip d p).2 = p.2 := rfl
@[simp] theorem move_snd (c : Code) (v : Mask) (p : Pair) : (move c v p).2 = p.2 := rfl
theorem flip_fst (d : Mask) (p : Pair) : (flip d p).1 = bxor p.1 (diff d p.2) := rfl
theorem flip_cons (z x y : Bool) (a b d : Mask) :
    flip (z::d) (x::a,y::b) =
      color (x ^^ (z && !y)) y (flip d (a,b)) := rfl

variable {A I : Type} [Model A] {m t : Nat} {c : Code} {v w d : Mask} {p : Pair}
theorem bxor_mem (hv : v ∈ cube t) (hw : w ∈ cube t) : bxor v w ∈ cube t := by
  simp [mem_cube.mp hv,mem_cube.mp hw]

theorem bxor_cancel (h : v.length = w.length) : bxor v (bxor v w) = w := by
  induction v generalizing w with
  | nil => cases w <;> simp_all [bxor]
  | cons x v ih =>
    cases w with
    | nil => simp at h
    | cons y w => simp only [List.length_cons,Nat.succ.injEq] at h; simp [ih h]

@[simp] theorem dot_cons (x y : Bool) (v u : Mask) :
    dot (x::v) (y::u) = ((x && y) ^^ dot v u) := by
  cases x <;> cases y <;> simp [dot]
  have := Nat.mod_lt (pop (meet v u)) (by decide : 0 < 2)
  apply Bool.eq_iff_iff.mpr
  simp; omega

theorem dot_zero (t : Nat) (u : Mask) : dot (zeros t) u = false := by
  induction t generalizing u with
  | zero => cases u <;> rfl
  | succ t ih =>
    cases u with
    | nil => rfl
    | cons _ _ => simp [ih]

theorem dot_xor (v w u : Mask) (h : v.length = w.length) :
    dot (bxor v w) u = (dot v u ^^ dot w u) := by
  induction v generalizing w u with
  | nil => cases w <;> cases u <;> first | rfl | simp at h
  | cons x v ih =>
    cases w with
    | nil => simp at h
    | cons y w =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      cases u with
      | nil => rfl
      | cons z u =>
        rw [bxor_cons,dot_cons,dot_cons,dot_cons,ih w u h]
        cases x <;> cases y <;> cases z <;> simp

theorem shift_zero (c : Code) (t : Nat) : shift c (zeros t) = zeros c.length := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    change dot (zeros t) a :: shift c (zeros t) = zeros (c.length+1)
    rw [ih,zeros_succ,dot_zero]

theorem shift_xor (c : Code) (h : v.length = w.length) :
    shift c (bxor v w) = bxor (shift c v) (shift c w) := by
  induction c with
  | nil => rfl
  | cons u c ih =>
    change dot (bxor v w) u :: shift c (bxor v w) = _
    rw [dot_xor _ _ _ h,ih]
    rfl

theorem Cut.flip {a b s : Mask} (h : Cut a b s) (hd : d.length = s.length) :
    Cut (MSSC.flip d (a,b)).1 b (cup (MSSC.flip d (a,b)).1 b) := by
  induction h generalizing d with
  | nil => cases d <;> first | exact .nil | simp at hd
  | outside h ih =>
    cases d with
    | nil => simp at hd
    | cons z d =>
      simp only [List.length_cons,Nat.succ.injEq] at hd
      cases z
      · exact .outside (ih hd)
      · exact .left (ih hd)
  | left h ih =>
    cases d with
    | nil => simp at hd
    | cons z d =>
      simp only [List.length_cons,Nat.succ.injEq] at hd
      cases z
      · exact .left (ih hd)
      · exact .outside (ih hd)
  | right h ih =>
    cases d with
    | nil => simp at hd
    | cons z d =>
      simp only [List.length_cons,Nat.succ.injEq] at hd
      cases z <;> exact .right (ih hd)

theorem flip_mem (hd : d.length = m) (hp : p ∈ rows m) : flip d p ∈ rows m := by
  obtain ⟨h₁,h₂⟩ := mem_rows.mp hp
  have h := h₂.flip (hd.trans h₁.symm)
  exact mem_rows.mpr ⟨h.len.2.symm.trans (row_lengths hp).2,h⟩

theorem move_mem (hc : c.length = m) (hp : p ∈ rows m) (v : Mask) : move c v p ∈ rows m :=
  flip_mem ((shift_length c v).trans hc) hp

theorem flip_zero (hp : p ∈ rows m) : flip (zeros m) p = p := by
  have h := row_lengths hp
  clear hp
  rcases p with ⟨a,b⟩
  induction m generalizing a b with
  | zero => cases a <;> cases b <;> first | rfl | simp at h
  | succ m ih =>
    cases a <;> cases b <;> simp at h
    rw [zeros_succ,flip_cons,ih _ _ h]
    simp [color]

theorem move_zero (hc : c.length = m) (hp : p ∈ rows m) (t : Nat) :
    move c (zeros t) p = p := by
  rw [move,shift_zero,hc,flip_zero hp]

theorem flip_mul (v w : Mask) (p : Pair) (h : v.length = w.length) :
    flip v (flip w p) = flip (bxor v w) p := by
  rcases p with ⟨a,b⟩
  induction v generalizing w a b with
  | nil => cases w <;> cases a <;> first | rfl | simp at h
  | cons x v ih =>
    cases w with
    | nil => simp at h
    | cons y w =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      cases a with
      | nil => rfl
      | cons z a =>
        cases b with
        | nil => rfl
        | cons u b =>
          have e := congrArg Prod.fst (ih w h a b)
          simp only [flip_fst,flip_snd] at e
          simp only [flip,diff_cons,bxor_cons,e,Prod.mk.injEq,and_true,List.cons.injEq]
          cases x <;> cases y <;> cases z <;> cases u <;> simp

theorem bxor_self (v : Mask) : bxor v v = zeros v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => simp [ih]

theorem flip_twice (hd : d.length = m) (hp : p ∈ rows m) : flip d (flip d p) = p := by
  rw [flip_mul _ _ _ rfl,bxor_self,hd,flip_zero hp]

theorem move_mul (c : Code) (p : Pair) (h : v.length = w.length) :
    move c v (move c w p) = move c (bxor v w) p := by
  unfold move
  rw [shift_xor _ h,flip_mul _ _ _ (by simp)]

theorem move_twice (hc : c.length = m) (hp : p ∈ rows m) (v : Mask) :
    move c v (move c v p) = p := flip_twice ((shift_length ..).trans hc) hp

omit [Model A] in
theorem perm_invol {l : List A} {f : A → A} (hl : l.Nodup)
    (closed : ∀ a ∈ l, f a ∈ l) (inv : ∀ a ∈ l, f (f a) = a) : (l.map f).Perm l := by
  have hi : (l.map f).Nodup :=
    nodup_image hl fun a ha b hb e => by rw [← inv a ha,← inv b hb,e]
  apply (List.perm_ext_iff_of_nodup hi hl).mpr
  intro a
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact closed _ hz
  · intro ha
    exact List.mem_map.mpr ⟨f a,closed _ ha,inv _ ha⟩

theorem bxor_perm (hv : v ∈ cube t) : ((cube t).map (bxor v)).Perm (cube t) :=
  perm_invol (nodup_cube _) (fun _ hw => bxor_mem hv hw)
    (fun _ hw => bxor_cancel ((mem_cube.mp hv).trans (mem_cube.mp hw).symm))

theorem flip_perm (hd : d.length = m) : ((rows m).map (flip d)).Perm (rows m) :=
  perm_invol (nodup_rows _) (fun _ hp => flip_mem hd hp) (fun _ hp => flip_twice hd hp)

theorem move_perm (hc : c.length = m) (v : Mask) : ((rows m).map (move c v)).Perm (rows m) :=
  flip_perm ((shift_length ..).trans hc)

variable {n : I → Nat} {x : I → A} {C : I → Code} {V W : I → Mask} {P : I → Pair}

def Known.dot (hv : Known n x V) (hw : Known n x W) :
    Fast n x (fun i => MSSC.dot (V i) (W i)) :=
  ((hv.meet hw).pop.mod (.nat _ 2) (fun _ => by decide)).eq (.nat _ 1)

def Known.shift (hc : Known n x C) (hv : Known n x V) :
    Known n x (fun i => MSSC.shift (C i) (V i)) :=
  hc.map (f := fun i => MSSC.dot (V i))
    ((hv.member C).dot (ShortRows.arg hc.small.items x)).bool

def Known.flip (hd : Known n x V) (hp : Known n x P) :
    Known n x (fun i => MSSC.flip (V i) (P i)) :=
  (hp.fst.bxor (hd.diff hp.snd)).pair hp.snd

def Known.move (hc : Known n x C) (hv : Known n x V) (hp : Known n x P) :
    Known n x (fun i => MSSC.move (C i) (V i) (P i)) :=
  (hc.shift hv).flip hp

end MSSC
