module
public import Planar.SRadix

@[expose] public section

namespace Planar.SCPU.Ctx.Binary
open Cell QOrder
open scoped Classical
variable {I : Type} {G : Ctx I} {A : I → Type} {L : ∀ i, List (A i)}
    {a : ∀ i, A i → Nat} {code : ∀ i, A i → Cell} {h : I → Nat}

structure State (L : ∀ i, List (A i)) (h : I → Nat) where
  i : I
  xs : List (A i)
  k : Nat
  sub : xs ⊆ L i
  le : k ≤ h i

def more (v : State L h) := decide (0 < v.k) && !v.xs.isEmpty
abbrev Live (L : ∀ i, List (A i)) (h : I → Nat) := {v : State L h // more v = true}
noncomputable def left (a : ∀ i, A i → Nat) (v : State L h) : State L h :=
  ⟨v.i,Radix.first (a v.i) v.xs (v.k-1),v.k-1,
    List.Subset.trans (part_sub _) v.sub,Nat.le_trans (Nat.sub_le ..) v.le⟩
noncomputable def right (a : ∀ i, A i → Nat) (v : State L h) : State L h :=
  ⟨v.i,Radix.last (a v.i) v.xs (v.k-1),v.k-1,
    List.Subset.trans (part_sub _) v.sub,Nat.le_trans (Nat.sub_le ..) v.le⟩

def charge (v : State L h) := v.xs.length
def cost (v : State L h) := 1+(3*v.k+1)*v.xs.length

theorem active (v : Live L h) : 0 < v.val.k ∧ v.val.xs ≠ [] := by
  simpa [more] using v.property

theorem pay (a : ∀ i, A i → Nat) (v : Live L h) :
    charge v.val+1+cost (left a v.val)+cost (right a v.val) ≤ cost v.val := by
  obtain ⟨k,x⟩ := active v
  have m := List.length_pos_iff.mpr x
  have sum : (left a v.val).xs.length+(right a v.val).xs.length = v.val.xs.length :=
    part_len ..
  have z := congrArg (fun q => (3*(v.val.k-1)+1)*q) sum

  rw [Nat.mul_add,show 3*(v.val.k-1)+1 = 3*v.val.k-2 by omega] at z
  have p : (3*v.val.k+1)*v.val.xs.length =
      (3*v.val.k-2)*v.val.xs.length+3*v.val.xs.length := by
    rw [←Nat.add_mul,show 3*v.val.k-2+3=3*v.val.k+1 by omega]
  simp only [cost,charge,show (left a v.val).k = v.val.k-1 from rfl,
    show (right a v.val).k = v.val.k-1 from rfl]
  rw [show 3*(v.val.k-1)+1 = 3*v.val.k-2 by omega];omega

theorem base (v : State L h) : charge v+1 ≤ cost v := by
  simp only [charge,cost,Nat.add_mul,Nat.one_mul];omega

def ctx (G : Ctx I) (L : ∀ i, List (A i)) (code : ∀ i, A i → Cell) (h : I → Nat) :=
  (G.use (State.i (L:=L) (h:=h))).extend fun v => pair (nat v.k) (seq (code v.i) v.xs)

theorem access (G : Ctx I) (L : ∀ i, List (A i)) (code : ∀ i, A i → Cell) (h : I → Nat) :
    Access G (ctx G L code h) State.i := extend_access ..

theorem depth (G : Ctx I) (L : ∀ i, List (A i)) (code : ∀ i, A i → Cell) (u : G.Small h) :
    (ctx G L code h).Small State.k := (u.pull (access ..)).le State.le
theorem idx (G : Ctx I) (L : ∀ i, List (A i)) (code : ∀ i, A i → Cell) (u : G.Small h) :
    (ctx G L code h).Idx State.k :=
  ⟨(ctx G L code h).here.right.left,(depth G L code u).count⟩

theorem test (G : Ctx I) (L : ∀ i, List (A i)) (code : ∀ i, A i → Cell) (u : G.Small h) :
    (ctx G L code h).Test more := by
  apply Test.same (((Idx.const _ 0).lt (idx G L code u)).and
    (ctx G L code h).here.right.right.empty.neg)
  rintro ⟨i,xs,k,s,l⟩;cases xs <;> rfl

theorem move (keys : G.Keys L code a) (u : G.Small h) :
    (ctx G L code h).Paid (fun v => pair ((ctx G L code h).env (left a v))
        ((ctx G L code h).env (right a v))) charge := by
  let K := ctx G L code h
  have q := keys.pull (access G L code h) (Y:=State.xs) State.sub
  have k := (idx G L code u).sub (Idx.const _ 1)
  obtain ⟨l,r⟩ := q.halves k ((depth G L code u).le (fun _ => Nat.sub_le ..))
    K.here.right.right
  exact ((K.here.left.paid _).pair ((k.1.paid _).pair l)).pair
    ((K.here.left.paid _).pair ((k.1.paid _).pair r))

def init (L : ∀ i, List (A i)) (h : I → Nat) (i : I) : State L h :=
  ⟨i,L i,h i,List.Subset.refl _,Nat.le_refl _⟩

noncomputable def ret (G : Ctx I) (L : ∀ i, List (A i)) (code : ∀ i, A i → Cell)
    (a : ∀ i, A i → Nat) (h : I → Nat) (X : State L h → Cell) :=
  ((ctx G L code h).use (Subtype.val : Live L h → _)).extend
    (fun v => pair (X (left a v.val)) (X (right a v.val)))

theorem run (keys : G.Keys L code a) (u : G.Small h) (k : G.Idx h)
    (xs : G.Fast (fun i => seq (code i) (L i))) (X : State L h → Cell)
    (leaf : ((ctx G L code h).on (fun v => more v = false)).Fast (fun v => X v))
    (join : (ret G L code a h X).Paid (fun v => X v.val) (fun v => charge v.val)) :
    G.Paid (fun i => X (init L h i)) (fun i => (L i).length) := by
  have m := move keys u
  have y := fork (P:=more) (t:=cost) (X:=X) (s:=charge) (G:=ctx G L code h)
    (Fast.paid (test G L code u) _) (fun v => left a v.val) (fun v => right a v.val)
    (m.use Subtype.val) (leaf.paid _) join (fun _ => ⟨rfl,rfl⟩) (pay a) base
  have p := ((Small.const G 3).mul u).add (Small.const _ 1)
  apply (y.pull (r:=init L h) (H:=G) ⟨fun _ => rfl,(k.1.pair xs).add⟩).product p
  intro i; simp only [cost,init,Nat.mul_add,Nat.mul_one];omega

end Planar.SCPU.Ctx.Binary
