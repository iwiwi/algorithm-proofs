module
public import Planar.SChannel

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QPiece RExtension
variable {I : Type} {G : Ctx I} {p h i z : I → Nat}

theorem Idx.radix (u : G.Idx p) (v : G.Idx h) :
    G.Idx (fun l => RExtension.radix (p l) (h l)) :=
  (u.mul (((Idx.const _ 2).mul v).increment)).increment

theorem Idx.enlarge (u : G.Idx p) (v : G.Idx h) (n : Nat) :
    G.Idx (fun l => RExtension.enlarge (p l) (h l) n) := by
  induction n with
  | zero => exact u
  | succ n ih => exact ih.mul (ih.radix v)

theorem Idx.selectSize (u : G.Idx p) (v : G.Idx h) (k : G.Idx i)
    (n : Nat) (w : ∀ l, i l ≤ n) :
    G.Idx (fun l => RExtension.enlarge (p l) (h l) (i l)) := by
  have aux (n) : G.Idx (fun l => RExtension.enlarge (p l) (h l) (Min.min (i l) n)) := by
    induction n with
    | zero => simpa using u.enlarge v 0
    | succ n ih =>
      apply (Idx.choose (k.le (Idx.const _ n)) ih (u.enlarge v (n+1))).same
      intro l;simp only [decide_eq_true_eq]
      split <;> congr 1 <;> omega
  exact (aux n).same (fun l => by simp [Nat.min_eq_left (w l)])

theorem Idx.rewind (u : G.Idx p) (v : G.Idx h) (k : G.Idx i) (n : Nat) (t : G.Idx z) :
    G.Idx (fun l => RExtension.rewind (p l) (h l) n (i l) (z l)) := by
  induction n generalizing z with
  | zero => exact t
  | succ n ih =>
    have a := u.enlarge v n
    have b := (t.add (a.mul v)).div (a.radix v)
    have f := Idx.choose ((Idx.const _ n).lt k) t (ih b)
    apply f.same;intro l;rw [RExtension.rewind];simp [RExtension.remove]

variable {b : I → Pane} {j k : ∀ i, (b i).p.F} {x y : ∀ i, (b i).p.V}

theorem unpack (pad : G.Idx (fun i => (b i).pad)) (u : G.Idx (fun i => (b i).p.h))
    (W : Nat) (t : G.Idx (fun i => ((b i).packed W).cost (x i) (y i))) :
    G.Idx (fun i => (b i).cost (x i) (y i)) :=
  (pad.rewind u (Idx.const _ 0) (W*W) t).same (fun i => (b i).base ..)

theorem extractCopy (s : G.Survey (p:=fun i => (b i).p) (fun i => (b i).a))
    (pad : G.Idx (fun i => (b i).pad)) (W : Nat)
    (w : ∀ i, (b i).a.holes.length ≤ W)
    (a : ∀ i, j i ∈ (b i).a.holes) (m : G.Idx (fun i => (b i).a.f (j i)))
    (c : ∀ i, k i ∈ (b i).a.holes) (n : G.Idx (fun i => (b i).a.f (k i)))
    (t : G.Idx (fun i => ((b i).packed W).cost (x i) (y i))) :
    G.Idx (fun i => (b i).raised (j i) (k i) (x i) (y i)) := by
  have r : G.Roster (A:=fun i => (b i).p.F) (fun i => (b i).a.f)
      (fun i => (b i).a.holes) := ⟨s.face,s.holes⟩
  have g : G.Idx (fun i => (b i).a.slot W (j i) (k i)) :=
    ((r.rank (x:=j) s.small m).mul (Idx.const _ W)).add (r.rank (x:=k) s.small n)
  have p := pad.selectSize s.h g (W*W) (fun i => Nat.le_of_lt
    (((b i).a.find W (j i) (k i) (w i) (a i) (c i)).1))
  have u := pad.rewind s.h (Idx.const _ 0) (W*W) t
  have v := pad.rewind s.h g (W*W) t
  have z := pad.rewind s.h g.increment (W*W) t
  have h := (z.int.sub ((p.radix s.h).int.mul v.int)).div p.int
  have d := (((pad.radix s.h).int.mul u.int).add (pad.int.mul h)).natural
  exact d.same (fun i => (b i).recover W _ _ _ _ (w i) (a i) (c i))

def Lookup (G : Ctx I) (b : I → Pane) :=
  ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃f : J → I⦄ ⦃x y : ∀ l, (b (f l)).p.V⦄,
    Access G H f → (∀ l, (b (f l)).p.active (x l)) → (∀ l, (b (f l)).p.active (y l)) →
    H.Idx (fun l => (b (f l)).a.v (x l)) → H.Idx (fun l => (b (f l)).a.v (y l)) →
    H.Idx (fun l => (b (f l)).cost (x l) (y l))

theorem Lookup.pull {J : Type} {H : Ctx J} {f : J → I}
    (p : G.Lookup b) (a : Access G H f) : H.Lookup (fun j => b (f j)) :=
  fun ⦃_ _ _ _ _⦄ q => p (a.comp q)

theorem packedWindow (s : G.Survey (p:=fun i => (b i).p) (fun i => (b i).a))
    (pad : G.Idx (fun i => (b i).pad)) (W : Nat)
    (w : ∀ i, (b i).a.holes.length ≤ W) (p : G.Lookup (fun i => (b i).packed W)) :
    G.Window b := by
  refine ⟨s,pad,?_,?_⟩
  · intro J H f x y q a c m n
    exact unpack (b:=fun j => b (f j)) (x:=x) (y:=y) (pad.pull q) (s.h.pull q) W
      (p (x:=x) (y:=y) q a c m n)
  · intro J H f j k x y q a m c n _ u v r t
    exact extractCopy (b:=fun j => b (f j)) (x:=x) (y:=y) (j:=j) (k:=k)
      (s.pull q) (pad.pull q) W (fun _ => w _) a m c n (p (x:=x) (y:=y) q u v r t)

end Planar.SCPU.Ctx
