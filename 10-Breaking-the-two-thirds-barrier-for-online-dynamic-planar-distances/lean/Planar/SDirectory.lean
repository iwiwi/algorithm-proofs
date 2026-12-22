module
public import Planar.SList

@[expose] public section

namespace Planar.SCPU
open Cell QFast
variable {V : Type}

def directory (e : V → Nat) (b : Book V) := gather key (fun k => e (b.atKey k)) b.keys

theorem find_directory [DecidableEq V] {e : V → Nat} (b : Book V) (v : V)
    (inj : ∀ x y, e x = e y → x = y) :
    Trie.get (directory e b) (e v) = seq key (b.index v) := by
  rw [directory,get_gather,Book.index,Book.reg_eq]
  have h : (fun k => decide (e (b.atKey k) = e v)) = (fun k => decide (b.atKey k = v)) := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq];exact ⟨inj _ _,congrArg _⟩
  rw [h]

namespace Ctx
variable {I : Type} {G : Ctx I} {A : I → Type} {e : (i : I) → A i → Nat}
   {b : (i : I) → Book (A i)}

theorem Catalog.keys (u : G.Catalog e b) :
    G.Paid (fun i => seq key (b i).keys) (fun i => build (b i)) := by
  have c := u.count
  let n := fun i => (b i).count
  let p := fun i => (b i).slots
  let K := atPlace G n
  have j := atPlace_idx c.2
  have w := u.get (atPlace_access ..) j (fun v => v.below)
  have y : K.Paid (fun v => seq key (p v.i v.j)) (fun v => (p v.i v.j).length) := by
    have L := w.size
    have z := atPlace_access K (fun v => ((b v.i).get v.j).size)
    have e₁ := (j.pull z).1.pair (atPlace_idx L.2).1
    refine Paid.same ((L.collect (v:=fun v k => key (v.j,k)) e₁).le ?_) ?_
    · intro i;simp [p,Book.slots]
    · intro i;simp only [p,Book.slots,seq_map]
  exact (c.flatRange (B:=fun _ => Key) (fun _ => key) p y).le
    (by intro i;simp [p,Book.slots,build,Book.volume])

theorem Catalog.dir (u : G.Catalog e b) :
    G.Paid (fun i => directory (e i) (b i)) (fun i => build (b i)) := by
  apply u.keys.bind
  let L := fun i => (b i).keys
  let H := G.extend (fun i => seq key (L i))
  let V := H.atItem (A:=fun _ => Key) L (fun _ => key)
  have a : Access G V Item.i := ⟨fun _ => rfl,V.here.left.left⟩
  have y : ∀ j : Item (A:=fun _ => Key) L, (b j.i).has j.x :=
    fun j => ((b j.i).all _).mp j.mem
  have k : V.Idx (fun j => j.x.1) :=
    ⟨V.here.right.left,(u.count.2.pull a).mono (fun j => Nat.le_of_lt (y j).1)⟩
  have l : V.Idx (fun j => j.x.2) :=
    ⟨V.here.right.right,(u.volume.pull a).mono (fun j => key_bound (y j))⟩
  have v := (u.get a k (fun j => (y j).1)).vertex (Access.refl V) l
  exact (buildGroups (A:=fun _ => Key) (code:=fun _ => key) (L:=L)
      (f:=fun i j => e i ((b i).atKey j)) H.here.right v).le
    (by intro i;rw [show L i = (b i).keys from rfl,Book.count_keys];exact Nat.le_add_left ..)

end Ctx
end Planar.SCPU
