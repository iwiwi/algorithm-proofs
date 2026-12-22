module
public import Planar.SMenu

@[expose] public section

namespace Planar.SCPU
open QCircuit Cell
open scoped Classical

structure Dict (A : Type) where
  key : A → Nat
  inj : ∀ x y, key x = key y → x = y
  xs : List A
  full : ∀ x, x ∈ xs
  uniq : xs.Nodup

namespace Dict
variable {A : Type} {n : Nat}

def menu (d : Dict A) : Menu A := ⟨fun x => nat (d.key x),d.xs,d.full⟩
def size (d : Dict A) := d.xs.length

def record (d : Dict A) (v : A → Cell) := sparse d.key v d.xs

theorem read (d : Dict A) (v : A → Cell) (x) :
    Trie.get (d.record v) (d.key x) = v x := sparse.entry d.inj (d.full x) v

theorem perm (d : Dict A) (u : Index A n) : d.xs.Perm u.list :=
  perm_of_unique d.uniq u.unique (fun x => ⟨fun _ => u.all x,fun _ => d.full x⟩)

theorem card (d : Dict A) (u : Index A n) : d.size = n := (d.perm u).length_eq.trans u.length

theorem kept (d : Dict A) (u : Index A n) (p : A → Prop) :
    (d.menu.kept p).length = u.count p :=
  ((d.perm u).filter (fun x => decide (p x))).length_eq.trans (u.len p)

def fin (n : Nat) : Dict (Fin n) :=
  ⟨Fin.val,fun _ _ => Fin.ext,(Index.fin n).list,(Index.fin n).all,(Index.fin n).unique⟩

end Dict

namespace Ctx
variable {I J : Type} {G : Ctx I} {H : Ctx J} {f : J → I} {A : I → Type}
  {d : ∀ i, Dict (A i)} {x y : ∀ i, A i} {p : ∀ i, A i → Prop} {n : I → Nat}

structure Enum (G : Ctx I) {A : I → Type} (d : ∀ i, Dict (A i)) : Prop where
  ro : G.Roster (fun i => (d i).key) (fun i => (d i).xs)
  few : G.Small (fun i => (d i).size)

abbrev each (G : Ctx I) {A : I → Type} (d : ∀ i, Dict (A i)) :=
  G.atKey (fun i => (d i).key) (fun i => (d i).xs)

theorem Enum.pull (a : G.Enum d) (h : Access G H f) :
    H.Enum (A:=fun i => A (f i)) (fun i => d (f i)) := ⟨a.ro.pull h,a.few.pull h⟩

theorem Enum.menu (a : G.Enum d) : G.Browse (fun i => (d i).menu) := ⟨a.ro.list,a.few⟩

theorem Enum.access (a : G.Enum d) : Access G (G.each d) Item.i := a.ro.access
theorem Enum.idx (a : G.Enum d) : (G.each d).Idx (fun j => (d j.i).key j.x) := a.ro.code

theorem Enum.size (a : G.Enum d) : G.Idx (fun i => (d i).size) :=
  ⟨(a.ro.size a.few.count).quick a.few,a.few.count⟩

theorem Enum.codes (a : G.Enum d) : G.Codes (fun i => (d i).key) := a.ro.name

theorem Enum.card (a : G.Enum d) (u : ∀ i, Index (A i) (n i)) : G.Idx n :=
  a.size.same (fun i => (d i).card (u i))

theorem Enum.fin (v : G.Idx n) (k : G.Small n) : G.Enum (fun i => Dict.fin (n i)) :=
  ⟨⟨⟨_,v.2,fun _ x => Nat.le_of_lt x.isLt⟩,(Browse.fin v k).list⟩,(Browse.fin v k).few⟩

theorem Enum.eq (_ : G.Enum d) (a : G.Idx (fun i => (d i).key (x i)))
    (b : G.Idx (fun i => (d i).key (y i))) : G.Check (fun i => x i = y i) :=
  Check.ident (fun i => (d i).inj) a b

theorem Enum.find (a : G.Enum d) (p : ∀ i, A i → Prop) (ex : ∀ i, ∃ x, p i x)
    (h : (G.each d).Check (fun j => p j.i j.x)) :
    G.Idx (fun i => (d i).key ((d i).menu.find (p i) (ex i))) :=
  ⟨a.menu.find p ex h,a.codes.count _⟩

theorem Enum.one (a : G.Enum d) (p : ∀ i, A i → Prop) (x : ∀ i, A i)
    (ok : ∀ i, p i (x i)) (only : ∀ i y, p i y → y = x i)
    (h : (G.each d).Check (fun j => p j.i j.x)) :
    G.Idx (fun i => (d i).key (x i)) :=
  (a.find p (fun i => ⟨_,ok i⟩) h).same (fun i => congrArg _ (only i _ (Menu.ok ..)))

theorem Enum.search (a : G.Enum d) (p : ∀ i, A i → Prop)
    (h : (G.each d).Check (fun j => p j.i j.x)) : G.Check (fun i => ∃ x, p i x) :=
  a.menu.search p h

theorem Enum.all (a : G.Enum d) (p : ∀ i, A i → Prop)
    (h : (G.each d).Check (fun j => p j.i j.x)) : G.Check (fun i => ∀ x, p i x) :=
  a.menu.all p h

theorem Enum.count (a : G.Enum d) (u : ∀ i, Index (A i) (n i)) (p : ∀ i, A i → Prop)
    (h : (G.each d).Check (fun j => p j.i j.x)) : G.Idx (fun i => (u i).count (p i)) := by
  let L i := (d i).menu.kept (p i)
  have r : G.Roster (fun i => (d i).key) L := ⟨a.codes,a.menu.keep p h⟩
  have k : G.Small (fun i => (L i).length) := a.few.le (fun i => List.length_filter_le ..)
  exact Idx.same (x:=fun i => (L i).length) ⟨(r.size k.count).quick k,k.count⟩
    (fun i => (d i).kept (u i) (p i))

theorem Enum.tab (a : G.Enum d) (g : ∀ i, A i → Cell)
    (h : (G.each d).Fast (fun j => g j.i j.x)) :
    G.Fast (fun i => (d i).record (g i)) :=
  (a.ro.tabulate g h).quick a.few

theorem Fast.digit {u : ∀ i, A i → Cell}
    (s : G.Fast (fun i => (d i).record (u i)))
    (y : G.Idx (fun i => (d i).key (x i))) : G.Fast (fun i => u i (x i)) :=
  (s.get y).same (fun i => (d i).read (u i) (x i))

end Ctx
end Planar.SCPU
