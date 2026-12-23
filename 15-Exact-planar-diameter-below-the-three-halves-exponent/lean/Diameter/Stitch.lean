module

public import Diameter.StringTree

@[expose] public section

/-!
# Constructing and sharing canonical roots

All counters refer to the two root records and the dictionary operation.
Address lengths are bounded using the number of names and an absolute
bound on entries of the newly formed string.
-/

namespace Diameter.Rope

/-- Join two strings of equal height, retaining their old roots as well. -/
def stitch (b : Book) (x y : Rope) : Meter (Book × Rope) :=
  let id := b.intern (tuple x.tag y.tag (y.first-x.first))
  ⟨(id.out.1,.fork x.first id.out.2 (x.shift (-x.first)) (y.shift (-x.first))),id.work+1⟩

variable {h a i m cap : Nat} {x y : Rope} {b c : Book}

structure Version (b : Book) (h : Nat) (z : Book × Rope) : Prop where
  sound : z.1.Sound
  extendsBook : b.Extends z.1
  good : Ok z.1 h z.2

theorem Version.before {z : Book × Rope} (p : Version c h z) (e : b.Extends c) :
    Version b h z := ⟨p.sound,e.trans p.extendsBook,p.good⟩

theorem stitch_ok (snd : b.Sound) (l : Ok b h x) (r : Ok b h y) :
    Version b (h+1) (stitch b x y).out ∧ (stitch b x y).out.1.size ≤ b.size+1 := by
  have t := Book.intern_ok snd (tuple x.tag y.tag (y.first-x.first))
  refine ⟨⟨t.sound,t.extendsBook,?_⟩,t.limit⟩
  apply Ok.fork ((l.extend t.extendsBook).shifted _) ((r.extend t.extendsBook).shifted _)
    (by rw [first_shift]; omega) t.positive
  simpa only [tag_shift,first_shift,Int.sub_eq_add_neg] using t.names

theorem stitch_val (b : Book) (x y : Rope) (h a i : Nat) :
    (stitch b x y).out.2.val a (h+1) i =
      if i < a+2^h then x.val a h i else y.val (a+2^h) h i := by
  simp only [stitch,val_fork,val_shift]
  split <;> omega

def Small (x : Rope) (a h m : Nat) :=
  ∀ i, a ≤ i → i < a+2^h → (x.val a h i).natAbs ≤ m

theorem child_bounds (b : Book) (x y : Rope) (a h m : Nat)
    (small : Small (stitch b x y).out.2 a (h+1) m) :
    Small x a h m ∧ Small y (a+2^h) h m := by
  have p := Nat.two_pow_pos h
  constructor
  · intro i l u
    have := small i l (by rw [Nat.pow_succ]; omega)
    rw [stitch_val] at this
    simpa only [u,ite_true] using this
  · intro i l u
    have := small i (by omega) (by rw [Nat.pow_succ]; omega)
    rw [stitch_val] at this
    simpa only [Nat.not_lt.mpr l,ite_false] using this

theorem Ok.head_small (ok : Ok b h x) (p : x.Small a h m) : x.first.natAbs ≤ m := by
  rw [←ok.head a]
  exact p a (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))

def joinCost (cap m : Nat) := 2*depth (maxTuple cap (2*m))+4

theorem stitch_work (snd : b.Sound) (l : Ok b h x) (r : Ok b h y)
    (names : b.size ≤ cap) (small : Small (stitch b x y).out.2 a (h+1) m) :
    (stitch b x y).work ≤ joinCost cap m := by
  obtain ⟨s,t⟩ := child_bounds b x y _ _ _ small
  have xi := Nat.le_trans (l.limit snd) names
  have yi := Nat.le_trans (r.limit snd) names
  have xd := l.head_small s
  have yd := r.head_small t
  have delta : (y.first-x.first).natAbs ≤ 2*m := by omega
  have addr := Nat.lt_of_le_of_lt (tuple_le xi yi delta) (depth_lt _)
  exact Nat.succ_le_succ (b.intern_work addr)

/-- Zero initialization reuses both copies of the same child. -/
def zero (b : Book) : Nat → Meter (Book × Rope)
  | 0 => ⟨(b, .leaf 0),1⟩
  | h+1 =>
    let z := zero b h
    (stitch z.out.1 z.out.2 z.out.2).add (z.work+1)

theorem zero_ok (snd : b.Sound) (h : Nat) :
    Version b h (zero b h).out ∧ (zero b h).out.1.size ≤ b.size+h := by
  induction h with
  | zero => exact ⟨⟨snd,.refl _,.leaf _⟩,Nat.le_refl _⟩
  | succ h ih =>
    obtain ⟨p,le⟩ := ih
    obtain ⟨t,w⟩ := stitch_ok p.sound p.good p.good
    exact ⟨t.before p.extendsBook,Nat.le_trans w (Nat.succ_le_succ le)⟩

theorem zero_val (b : Book) (h a i : Nat) : (zero b h).out.2.val a h i = 0 := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih =>
    rw [zero,Meter.add_out,stitch_val]
    split <;> exact ih _

theorem zero_work (snd : b.Sound) (sz : b.size+h ≤ cap) (m : Nat) :
    (zero b h).work ≤ 1+(joinCost cap m + 1)*h := by
  induction h with
  | zero => simp [zero]
  | succ h ih =>
    obtain ⟨p,le⟩ := zero_ok snd h
    have small : Small (zero b (h+1)).out.2 0 (h+1) m := by
      intro i _ _
      rw [zero_val]
      exact Nat.zero_le _
    rw [zero,Meter.add_out] at small
    have cost := stitch_work p.sound p.good p.good (cap:=cap) (by omega) small
    have := ih (by omega)
    rw [zero,Meter.add_work,Nat.mul_succ]
    omega

end Diameter.Rope
