module

public import RangeMode.AgRapid

@[expose] public section

namespace RangeMode.AG
open Thin Digits Probe Packed Deep Fringe Ladder

/-- The scalar fields supplied by the linear schedule. -/
structure Scalars {I : Type} (e : Env I) (a : I → Band.Params) : Prop where
  room : Room e
  width : ∀ i, (e.a i).w = bits (a i)
  q : Know e (fun i => (a i).q)
  b : Know e (fun i => (a i).b)
  r : Know e (fun i => (a i).r)
  v : Know e (fun i => (a i).v)

variable {I J : Type} {e : Env I} {g : Env J} {f : J → I} {a : I → Band.Params}
  {x y : I → Nat}

theorem Scalars.pull (s : Scalars e a) (h : Refines e g f) :
    Scalars g (fun j => a (f j)) :=
  ⟨s.room.pull h,fun j => by rw [h.same]; exact s.width _,s.q.pull h,s.b.pull h,
    s.r.pull h,s.v.pull h⟩

theorem Scalars.word (s : Scalars e a) (h : ∀ i, x i < lim (a i)) : Word e x := by
  intro i; rw [s.width]; exact h _

theorem Scalars.nat (s : Scalars e a) (h : ∀ i, x i ≤ (a i).N) : Word e x :=
  s.word fun i => Nat.lt_of_le_of_lt (h i) (withinN _)

theorem Scalars.lit (s : Scalars e a) (n : Nat) (hn : n≤8191) : Know e (fun _ => n) :=
  Know.lit n (s.word fun i => by
    have hp : 0 < (a i).N := Nat.pow_pos (by decide)
    have := headroom (a i); omega)

theorem Scalars.pow (s : Scalars e a) (hx : Know e x) (h : ∀ i, x i ≤ 19*(a i).L) :
    Know e (fun i => 2^x i) := hx.pow (s.word (fun i => within (h i)))

theorem Scalars.B (s : Scalars e a) : Know e (fun i => (a i).B) :=
  s.pow s.b (by intro i; unfold Band.Params.L; omega)

theorem Scalars.Q (s : Scalars e a) : Know e (fun i => (a i).Q) :=
  s.pow s.q (by intro i; unfold Band.Params.L; omega)

theorem Scalars.t (s : Scalars e a) : Know e (fun i => (a i).t) :=
  (s.pow s.r (by intro i; have := (a i).ord; unfold Band.Params.L; omega)).congr
    (fun i => (a i).eq.symm)

theorem Scalars.w (s : Scalars e a) : Know e (fun i => (a i).w) :=
  s.pow s.v (by intro i; have := (a i).ord; unfold Band.Params.L; omega)

theorem Scalars.Z (s : Scalars e a) : Know e (fun i => (a i).Z) :=
  s.t.pow (s.word fun _ => z_small _)

theorem Scalars.L (s : Scalars e a) : Know e (fun i => (a i).L) :=
  s.q.add s.b (s.nat (fun _ => Nat.le_of_lt Nat.lt_two_pow_self))

theorem Scalars.inner (s : Scalars e a) :
    Know e (fun i => (a i).b+(a i).r+((a i).v+2*(a i).r)) := by
  have h := (s.b.addr.add s.r.addr s.room).add
    (s.v.addr.add (s.room.two.addr.mul s.r.addr s.room) s.room) s.room
  exact h.know (s.nat fun i => Nat.le_trans (a i).ord (Nat.le_trans
    (Nat.le_add_right _ (a i).b) (Nat.le_of_lt Nat.lt_two_pow_self)))

theorem Scalars.d (s : Scalars e a) : Know e (fun i => (a i).d) :=
  (s.pow s.inner (by intro i; have := (a i).ord; unfold Band.Params.L; omega)).congr
    (fun i => (a i).d_eq)

theorem Scalars.pages (s : Scalars e a) : Know e (fun i => (a i).pages) := by
  have hw : Word e (fun i => (a i).q+((a i).b+(a i).r+((a i).v+2*(a i).r))) :=
    s.word (fun i => by
      have := (a i).ord
      have := headroom (a i)
      have hh : (a i).q+(a i).b < (a i).N := Nat.lt_two_pow_self
      omega)
  have hr : Word e (fun i => 4*(a i).r) :=
    s.word (fun i => by
      have := (a i).ord
      have := headroom (a i)
      have hh : (a i).q+(a i).b < (a i).N := Nat.lt_two_pow_self
      omega)
  apply s.pow ((s.q.add s.inner hw).sub ((s.lit 4 (by decide)).mul s.r hr))
  intro i; have := (a i).ord; unfold Band.Params.L; omega

theorem Scalars.Mexp (s : Scalars e a) : Know e (fun i => 64*(a i).t) := by
  apply (s.lit 64 (by decide)).mul s.t
  apply s.nat
  intro i
  have := (a i).ample
  have hh : (a i).q+(a i).b < (a i).N := Nat.lt_two_pow_self
  omega

theorem Scalars.M (s : Scalars e a) : Know e (fun i => (a i).M) :=
  s.pow s.Mexp (by intro i; have := (a i).ample; unfold Band.Params.L; omega)

theorem Scalars.G (s : Scalars e a) : Know e (fun i => (a i).G) :=
  s.pow (s.q.sub s.Mexp) (by intro i; unfold Band.Params.L; omega)

theorem Scalars.ex3 (s : Scalars e a) : Know e (fun i => 64*(a i).t*3) := by
  apply s.Mexp.mul s.room.three
  apply s.nat
  intro i
  have := (a i).ample
  have hh : (a i).q+(a i).b < (a i).N := Nat.lt_two_pow_self
  omega

theorem Scalars.groups (s : Scalars e a) : Know e (fun i => (a i).groups) :=
  (s.pow s.ex3 (by intro i; have := (a i).ample; unfold Band.Params.L; omega)).congr
    (fun _ => Nat.pow_mul ..)

theorem Scalars.E (s : Scalars e a) : Know e (fun i => (a i).E) :=
  s.pow (s.inner.sub s.ex3) (by intro i; have := (a i).ord; unfold Band.Params.L; omega)

theorem Scalars.R (s : Scalars e a) : Know e (fun i => (a i).core.b.R) := by
  apply s.room.two.mul s.M
  apply s.word
  intro i
  have hm : (a i).M ≤ (a i).Q := by
    rw [←(a i).GQ]; exact Nat.le_mul_of_pos_left _ (a i).gp
  have := (a i).QN; have := headroom (a i); omega

theorem Scalars.classes (s : Scalars e a) :
    Know e (fun i => Dense.classes (a i).core) := by
  have h := ((s.Z.addr.mul (s.lit 4 (by decide)).addr s.room).mul s.R.addr s.room).mul
    s.R.addr s.room
  exact h.know (s.word fun i => Nat.lt_of_le_of_lt (a i).classes (small_z (by decide)))

theorem Scalars.indexing (s : Scalars e a) {A : I → List Nat}
    (ha : ∀ i, (A i).length < (a i).N)
    (hm : Reader e (fun i => Fine.read (Fine.data (a i).board (A i)))) : Indexing e a A :=
  ⟨s.room,s.width,ha,hm,s.d,s.Q,s.t,s.pages⟩

end RangeMode.AG
