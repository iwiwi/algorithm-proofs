module
public import Planar.SSlice

@[expose] public section

namespace Planar.SCPU.Ctx
open Cell QCircuit QQuota Credit
open scoped Classical

variable {I J : Type} {G : Ctx I} {H : Ctx J} {r : J → I} {A : I → Type}
   {e f : ∀ i, A i → Nat} {L : ∀ i, List (A i)} {n : I → Nat}
   {d : ∀ i, Dict (A i)} {x : ∀ i, A i} {p : ∀ i, A i → Prop}

theorem Domain.queue (a : G.Domain d) (u : G.Values d f)
    (v : G.Fast (fun i => (d i).grouped (f i))) (m : G.Idx (fun i => (d i).key (x i)))
    (w : G.Inspect d p) :
    G.Paid (fun i => seq (fun y => nat ((d i).key y))
      (list (d i).index (f i) (p i) (f i (x i))))
      (fun i => (d i).load (f i) (x i)) := by
  apply ((a.slice u v m w).pair (a.slice u v m w.neg)).bind
  refine (append (A:=A) (code:=fun i x => nat ((d i).key x))
    (L:=fun i => (d i).index.select (fun y => p i y ∧ f i y = f i (x i)))
    (R:=fun i => (d i).index.select (fun y => ¬p i y ∧ f i y = f i (x i)))
    (localVal ..).left (localVal ..).right).le ?_
  intro i
  rw [Index.len]
  exact (d i).index.count_le (fun _ h => h.2)

theorem Roster.chop (a : G.Roster e L) (k : G.Idx n) (b : G.Count (fun i => (L i).length)) :
    G.Paid (fun i => pair (nat (L i).length)
      (sparse (e i) (fun _ => bit true) ((L i).take (n i)))) (fun i => (L i).length) := by
  apply (a.size b).bind
  let K := G.extend (fun i => nat (L i).length)
  have h : Access G K id := (Access.refl _).ext
  have g : K.Idx (fun i => (L i).length) := ⟨K.here.right,b⟩
  refine (g.1.paid _).pair ?_
  apply ((a.pull h).taken g (k.pull h)).bind
  let U := K.extend (fun i => seq (fun x => nat (e i x)) ((L i).take (n i)))
  have y : U.Roster e (fun i => (L i).take (n i)) := ⟨a.name,U.here.right⟩
  exact (y.tabulate (fun _ _ => bit true) (Test.const _ true)).le (by simp [Nat.min_le_right])

theorem Domain.box (a : G.Domain d) (u : G.Values d f)
    (v : G.Fast (fun i => (d i).grouped (f i))) (m : G.Idx (fun i => (d i).key (x i)))
    (w : G.Inspect d p) (k : G.Idx n) (b : G.Count (fun i => (d i).size)) :
    G.Paid (fun i => (d i).box (f i) (p i) (n i) (x i))
      (fun i => (d i).load (f i) (x i)) := by
  apply (a.queue u v m w).bind
  let l i := list (d i).index (f i) (p i) (f i (x i))
  let K := G.extend (fun i => seq (fun y => nat ((d i).key y)) (l i))
  have h : Access G K id := (Access.refl _).ext
  have z : K.Roster (fun i => (d i).key) l := ⟨a.name,K.here.right⟩
  have eq (i) : (l i).length = (d i).load (f i) (x i) := list_len ..
  exact ((z.chop (k.pull h) ((b.pull h).mono (fun i => by
    rw [eq];exact Dict.load_le ..))).le (fun i => Nat.le_of_eq (eq i))).same (fun i => by
      rw [eq];rfl)

structure Alloc (G : Ctx I) {A : I → Type} (d : ∀ i, Dict (A i))
    (f : ∀ i, A i → Nat) (p : ∀ i, A i → Prop) (n : I → Nat) : Prop where
  keys : G.Domain d
  read : G.Values d f
  size : G.Count (fun i => (d i).size)
  cap : G.Idx n
  data : G.Fast (fun i => (d i).division (f i) (p i) (n i))

theorem Alloc.pull (a : G.Alloc d f p n) (h : Access G H r) :
    H.Alloc (A:=fun j => A (r j)) (fun j => d (r j)) (fun j => f (r j)) (fun j => p (r j))
      (fun j => n (r j)) :=
  ⟨a.keys.pull h,a.read.pull h,a.size.pull h,a.cap.pull h,a.data.pull h⟩

theorem Alloc.delegate (a : G.Alloc d f p n) (m : G.Idx (fun i => (d i).key (x i))) :
    G.Idx (fun i => (d i).key ((d i).delegate (f i) (x i))) :=
  a.keys.delegate a.read a.data.left m

theorem Alloc.box (a : G.Alloc d f p n) (m : G.Idx (fun i => (d i).key (x i))) :
    G.Fast (fun i => (d i).box (f i) (p i) (n i) (x i)) :=
  (a.data.right.get (a.delegate m)).same (fun i => (d i).read_bin ..)

theorem Alloc.heavy (a : G.Alloc d f p n) :
    G.Inspect d (fun i x => n i < (d i).load (f i) x) := by
  intro J H r x h m
  have z := a.pull h
  exact Check.lt z.cap ⟨(z.box m).left,z.size.mono (fun _ => Dict.load_le ..)⟩

theorem Alloc.direct (a : G.Alloc d f p n) :
    G.Inspect d (fun i => fill (d i).index (f i) (p i) (n i)) := by
  intro J H r x h m
  exact (((a.pull h).box m).right.get m).same (fun j => (d (r j)).test_bin ..)

theorem Domain.bins (a : G.Domain d) (u : G.Values d f)
    (v : G.Fast (fun i => (d i).grouped (f i))) (w : G.Inspect d p)
    (k : G.Idx n) (b : G.Count (fun i => (d i).size)) :
    G.Paid (fun i => (d i).bins (f i) (p i) (n i)) (fun i => (d i).size) := by
  apply (a.samples u v).bind
  let K := G.extend (fun i => seq (fun x => nat ((d i).key x)) ((d i).samples (f i)))
  have h : Access G K id := (Access.refl _).ext
  have z : K.Roster (fun i => (d i).key) (fun i => (d i).samples (f i)) := ⟨a.name,K.here.right⟩
  have t := h.comp z.access
  refine (z.build (fun i => (d i).box (f i) (p i) (n i)) (fun i => (d i).load (f i))
    ((a.pull t).box (u.pull t) (v.pull t) z.code (w.pull t) (k.pull t) (b.pull t))).double ?_
  intro i;rw [Dict.total_load];have := (d i).samples_le (f i);omega

theorem Domain.divide (a : G.Domain d) (u : G.Values d f) (w : G.Inspect d p)
    (k : G.Idx n) (b : G.Count (fun i => (d i).size)) :
    G.Paid (fun i => (d i).division (f i) (p i) (n i)) (fun i => (d i).size) := by
  apply (a.collect u).bind
  let K := G.extend (fun i => (d i).grouped (f i))
  have h : Access G K id := (Access.refl _).ext
  exact (K.here.right.paid _).pair ((a.pull h).bins (u.pull h) K.here.right (w.pull h) (k.pull h) b)

theorem Alloc.large (a : G.Alloc d f p n) :
    G.Paid (fun i => seq (fun x => nat ((d i).key x)) ((d i).large (f i) (n i)))
      (fun i => (d i).size) := by
  apply (a.keys.samples a.read a.data.left).bind
  let K := G.extend (fun i => seq (fun x => nat ((d i).key x)) ((d i).samples (f i)))
  have h : Access G K id := (Access.refl _).ext
  have z : K.Roster (fun i => (d i).key) (fun i => (d i).samples (f i)) := ⟨a.keys.name,K.here.right⟩
  exact (z.keep _ (a.heavy (h.comp z.access) z.code).bool).le (fun _ => Dict.samples_le ..)

theorem Domain.allot (a : G.Domain d) (u : G.Values d f) (w : G.Inspect d p)
    (k : G.Idx n) (b : G.Count (fun i => (d i).size)) :
    G.Paid (fun i => (d i).allot (f i) (p i) (n i)) (fun i => (d i).size) := by
  apply (a.divide u w k b).bind
  let K := G.extend (fun i => (d i).division (f i) (p i) (n i))
  have h : Access G K id := (Access.refl _).ext
  have l : K.Alloc d f p n := ⟨a.pull h,u.pull h,b,k.pull h,K.here.right⟩
  exact (K.here.right.paid _).pair l.large

end Planar.SCPU.Ctx
