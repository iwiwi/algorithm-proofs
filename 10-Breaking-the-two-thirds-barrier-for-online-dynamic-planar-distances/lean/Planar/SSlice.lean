module
public import Planar.SCohort

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QCircuit QQuota
open scoped Classical

variable {I J : Type} {G : Ctx I} {H : Ctx J} {r : J → I} {A : I → Type}
   {e f : ∀ i, A i → Nat} {L : ∀ i, List (A i)} {n : I → Nat}
   {d : ∀ i, Dict (A i)} {x : ∀ i, A i} {p : ∀ i, A i → Prop}

theorem Roster.taken (a : G.Roster e L) (u : G.Idx (fun i => (L i).length)) (k : G.Idx n) :
    G.Paid (fun i => seq (fun x => nat (e i x)) ((L i).take (n i))) (fun i => (L i).length) := by
  let b i := (L i).length
  let c i x := nat (e i x)
  let q i (l : List (A i)) := seq (c i) (l.take (n i+l.length-b i))
  let v i (l : List (A i)) := pair (nat l.length) (q i l)
  have z : G.Paid (fun i => v i (L i)) b := by
    refine foldLinear a.list v (((Idx.const G 0).1.pair G.null).same ?_) ?_
    · intro i;simp [v,q]
    let K := G.withTail L c v
    have y := G.tail_code L c v
    have h := G.tail_access L c v
    have t := a.access.comp h
    have size : K.Idx (fun j => j.xs.length) :=
      ⟨y.left,(u.2.pull t).mono (fun j => j.tail.length_le)⟩
    have g := (u.pull t).lt ((k.pull t).add size.increment)
    refine size.increment.1.pair ((cond g ((a.code.pull h).1.pair y.right) y.right).same ?_)
    intro j
    dsimp only [v,q,c,tl,b,id]
    simp only [List.length_cons,decide_eq_true_eq]
    split
    · rename_i h
      rw [List.take_cons (by omega),show n j.i+(j.xs.length+1)-(L j.i).length-1 =
        n j.i+j.xs.length-(L j.i).length by omega]
      rfl
    · rename_i h
      rw [show n j.i+(j.xs.length+1)-(L j.i).length=0 by omega,
        show n j.i+j.xs.length-(L j.i).length=0 by omega]
      simp
  exact z.right.same (by simp [v,q,b,c])

def Values (G : Ctx I) {A : I → Type} (d : ∀ i, Dict (A i)) (f : ∀ i, A i → Nat) :=
  ∀ ⦃J : Type⦄ ⦃H : Ctx J⦄ ⦃r : J → I⦄ ⦃x : ∀ j, A (r j)⦄,
    Access G H r → H.Idx (fun j => (d (r j)).key (x j)) → H.Idx (fun j => f (r j) (x j))

theorem Values.pull (u : G.Values d f) (h : Access G H r) :
    H.Values (A:=fun j => A (r j)) (fun j => d (r j)) (fun j => f (r j)) :=
  fun ⦃_ _ _ _⦄ g => u (h.comp g)

theorem Values.read (u : G.Values d f) (m : G.Idx (fun i => (d i).key (x i))) :
    G.Idx (fun i => f i (x i)) := u (Access.refl _) m

abbrev Domain (G : Ctx I) {A : I → Type} (d : ∀ i, Dict (A i)) :=
  G.Roster (fun i => (d i).key) (fun i => (d i).xs)

theorem Domain.pull (a : G.Domain d) (h : Access G H r) :
    H.Domain (A:=fun j => A (r j)) (fun j => d (r j)) := Roster.pull a h

theorem Domain.collect (a : G.Domain d) (u : G.Values d f) :
    G.Paid (fun i => (d i).grouped (f i)) (fun i => (d i).size) :=
  buildGroups (A:=A) (L:=fun i => (d i).xs) (code:=fun i x => nat ((d i).key x))
    (f:=f) a.list (u a.access a.code)

theorem Domain.delegate (a : G.Domain d) (u : G.Values d f)
    (v : G.Fast (fun i => (d i).grouped (f i))) (m : G.Idx (fun i => (d i).key (x i))) :
    G.Idx (fun i => (d i).key ((d i).delegate (f i) (x i))) :=
  ⟨(v.get (u.read m)).left.same (fun _ => Dict.top ..),a.name.count _⟩

theorem Domain.samples (a : G.Domain d) (u : G.Values d f)
    (v : G.Fast (fun i => (d i).grouped (f i))) :
    G.Paid (fun i => seq (fun x => nat ((d i).key x)) ((d i).samples (f i)))
      (fun i => (d i).size) := by
  have t := (a.pull a.access).delegate (u.pull a.access) (v.pull a.access) a.code
  exact a.keep _ (Check.ident (fun j : Item (fun i => (d i).xs) => (d j.i).inj) t a.code).bool

theorem Domain.slice (a : G.Domain d) (u : G.Values d f)
    (v : G.Fast (fun i => (d i).grouped (f i))) (m : G.Idx (fun i => (d i).key (x i)))
    (w : G.Inspect d p) :
    G.Paid (fun i => seq (fun y => nat ((d i).key y))
      ((d i).index.select (fun y => p i y ∧ f i y = f i (x i))))
      (fun i => (d i).load (f i) (x i)) := by
  have l : G.Roster (fun i => (d i).key) (fun i => (d i).bin (f i) (f i (x i))) :=
    ⟨a.name,(v.get (u.read m)).same (fun _ => Dict.retrieve ..)⟩
  exact ((l.keep (fun i y => decide (p i y)) (w l.access l.code).bool).same
    (fun i => by rw [Dict.slice])).le (fun i => Nat.le_of_eq (Dict.bin_length ..))

end Planar.SCPU.Ctx
