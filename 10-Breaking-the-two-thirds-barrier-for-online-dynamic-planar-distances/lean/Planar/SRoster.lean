module
public import Planar.SRows

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell Credit
variable {I J : Type} {G : Ctx I} {H : Ctx J} {r : J → I} {A B : I → Type}
  {e : ∀ i, A i → Nat} {L Y : ∀ i, List (A i)} {f : ∀ i, A i → Cell}
  {t : I → Nat} {x : ∀ i, A i}

abbrev atKey (G : Ctx I) {A : I → Type} (e : ∀ i, A i → Nat) (L : ∀ i, List (A i)) :=
  G.atItem L (fun i x => nat (e i x))

structure Roster (G : Ctx I) {A : I → Type} (e : ∀ i, A i → Nat) (L : ∀ i, List (A i)) : Prop where
  name : G.Codes e
  list : G.Fast (fun i => seq (fun x => nat (e i x)) (L i))

theorem Roster.pull (a : G.Roster e L) (h : Access G H r) :
    H.Roster (A:=fun i => A (r i)) (fun i => e (r i)) (fun i => L (r i)) :=
  ⟨a.name.pull h,a.list.pull h⟩

theorem Roster.empty (a : G.Codes e) : G.Roster e (fun _ => []) := ⟨a,G.null⟩

theorem Roster.single (a : G.Codes e) (h : G.Idx (fun i => e i (x i))) :
    G.Roster e (fun i => [x i]) := ⟨a,h.1.pair G.null⟩

theorem Roster.access (_ : G.Roster e L) : Access G (G.atKey e L) Item.i := item_access ..
theorem Roster.code (a : G.Roster e L) : (G.atKey e L).Idx (fun j => e j.i j.x) :=
  ⟨(G.atKey e L).here.right,(a.name.pull a.access).count (fun j => j.x)⟩

theorem Roster.items (a : G.Roster e L) (f : ∀ i, A i → Cell)
    (h : (G.atKey e L).Fast (fun j => f j.i j.x)) :
    G.Paid (fun i => seq (f i) (L i)) (fun i => (L i).length) :=
  mapLinear (A:=A) (L:=L) (code:=fun i x => nat (e i x)) a.list f h

theorem Roster.map (a : G.Roster e L) (k : ∀ i, B i → Nat) (p : ∀ i, A i → B i)
    (h : (G.atKey e L).Idx (fun j => k j.i (p j.i j.x))) :
    G.Paid (fun i => seq (fun x => nat (k i x)) ((L i).map (p i))) (fun i => (L i).length) :=
  (a.items (fun i x => nat (k i (p i x))) h.1).same (by intro i;rw [seq_map])

theorem Roster.keep (a : G.Roster e L) (p : ∀ i, A i → Bool)
    (h : (G.atKey e L).Test (fun j => p j.i j.x)) :
    G.Paid (fun i => seq (fun x => nat (e i x)) ((L i).filter (p i))) (fun i => (L i).length) :=
  keepList (A:=A) (L:=L) (code:=fun i x => nat (e i x)) a.list p h

theorem Roster.size (a : G.Roster e L) (v : G.Count (fun i => (L i).length)) :
    G.Paid (fun i => nat (L i).length) (fun i => (L i).length) :=
  length (A:=A) (L:=L) (code:=fun i x => nat (e i x)) a.list v

theorem Roster.join (a : G.Roster e L) (b : G.Roster e Y) :
    G.Paid (fun i => seq (fun x => nat (e i x)) (L i ++ Y i)) (fun i => (L i).length) :=
  append (A:=A) (L:=L) (R:=Y) (code:=fun i x => nat (e i x)) a.list b.list

theorem Roster.build (a : G.Roster e L) (f : ∀ i, A i → Cell) (w : ∀ i, A i → Nat)
    (h : (G.atKey e L).Paid (fun j => f j.i j.x) (fun j => w j.i j.x)) :
    G.Paid (fun i => sparse (e i) (f i) (L i))
      (fun i => (L i).length+total (w i) (L i)) := by
  let v := fun i => sparse (e i) (f i)
  let c := fun i x => nat (e i x)
  apply foldSum (A:=A) (code:=c) (L:=L) a.list v G.null w
  have u := G.tail_access L c v
  apply (h.pull u).finish
  exact ((G.tail_code L c v).ext _).put ((a.code.pull u).ext _) (localVal ..)

theorem Roster.tabulate (a : G.Roster e L) (f : ∀ i, A i → Cell)
    (h : (G.atKey e L).Fast (fun j => f j.i j.x)) :
    G.Paid (fun i => sparse (e i) (f i) (L i)) (fun i => (L i).length) :=
  (a.build f (fun _ _ => 0) h).le (by simp [total_const])

theorem Roster.repeat (a : G.Roster e L) (f : ∀ i, A i → Cell)
    (h : (G.atKey e L).Paid (fun j => f j.i j.x) (fun j => t j.i)) :
    G.Paid (fun i => sparse (e i) (f i) (L i)) (fun i => (t i+1)*(L i).length) :=
  (a.build f (fun i _ => t i) h).le (by intro i;rw [total_const,Nat.add_mul,Nat.one_mul,Nat.add_comm];exact Nat.le_refl _)

theorem Roster.few (a : G.Roster e L) (f : ∀ i, A i → Cell)
    (h : (G.atKey e L).Paid (fun j => f j.i j.x) (fun j => t j.i))
    (s : G.Small (fun i => (L i).length)) :
    G.Paid (fun i => sparse (e i) (f i) (L i)) t :=
  (a.build f (fun i _ => t i) h).weaken (Bound.repeated s t)

theorem Fast.entry (a : G.Fast (fun i => sparse (e i) (f i) (L i)))
    (inj : ∀ i x y, e i x = e i y → x = y) (m : ∀ i, x i ∈ L i)
    (u : G.Idx (fun i => e i (x i))) : G.Fast (fun i => f i (x i)) :=
  (a.get u).same (fun i => sparse.entry (inj i) (m i) _)

theorem Fast.edit (a : G.Fast (fun i => sparse (e i) (f i) (L i)))
    (inj : ∀ i x y, e i x = e i y → x = y) (q : ∀ i, (L i).Nodup)
    (m : ∀ i, x i ∈ L i) (u : G.Idx (fun i => e i (x i))) (g : ∀ i, A i → Cell)
    (h : ∀ i y, y ∈ L i → y ≠ x i → f i y = g i y) (b : G.Fast (fun i => g i (x i))) :
    G.Fast (fun i => sparse (e i) (g i) (L i)) :=
  (a.put u b).same (fun i => sparse.edit (inj i) (q i) (m i) (h i))

end Planar.SCPU.Ctx
