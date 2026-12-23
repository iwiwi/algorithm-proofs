module

public import Diameter.Chunks

@[expose] public section

/-!
# Combining group discovery with the rightmost scan
-/

namespace Diameter.Envelope.Choice

variable {s : Shared} {B : Book} {D : Array Dictionary} {p : Patterns}
  {r : SheetRows} {v : Nat → Nat → Int} {g : Nat → Int} {c G k n : Nat}
  {sel : Select} {qs : List Question}

def invoke (s : Shared) (r : SheetRows) (sel : Select) (G want : Nat)
    (t : Int) (qs : List Question) : Meter Bool :=
  let z := chunks r.bonus.scale want r.bonus.penalty sel G r.count
  let y := call s (t+r.pad) r.count z.out qs
  ⟨decide (y.out ≠ 0),z.work+y.work+3⟩

def bill (s : Shared) (z c k G q : Nat) := 1+rate c k*G+charge s z G q+3

theorem invoke_spec (data : Shared.Tables s B D p n)
    (a : SheetRows.Base s B D p r v) (q : Valid s B D p r v g sel G c)
    (cap : r.count < 2^k) (want : Nat) (t : Int)
    (allowed : ∀ q ∈ qs, p.valid q) (ord : (r.trial v g want t).Ordered s.width)
    (seq : qs.Pairwise Trial.precedes) :
    let z := invoke s r sel G want t qs
    (z.out = true ↔ ∃ j, (r.trial v g want t).Good p qs j) ∧
      z.work ≤ bill s r.count c k G qs.length := by
  obtain ⟨ss,len,work⟩ := spec a q cap want t
  obtain ⟨ans,callCost⟩ := call_spec data ss allowed ord seq
  refine ⟨decide_eq_true_iff.trans ans.found,Nat.add_le_add_right
    (Nat.add_le_add work (Nat.le_trans callCost ?_)) _⟩
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left len _) _)
      (Nat.mul_le_mul_left _ len)) _

end Diameter.Envelope.Choice

namespace Diameter.Cuts.Frame

open Planar.QCircuit Meter Envelope Names

variable {X U : Type} {b m n L R k G cost : Nat} {d : Cuts b n} {c : Cuts b m}
  {w : U → Fin b → Int} {l : Sheets X n} {t : Sheets U n} {f : X → Fin b → Int}
  {B : Book} {v : X → Rope} {r : Deck X} (a : Frame c d) (i : Fin m)

structure Targets (X : Type) where
  size : Nat
  get : Nat → X

def targets [Inhabited X] (xs : List X) : Meter (Targets X) :=
  ⟨⟨xs.length,fun j => (read xs.toArray j).out⟩,2+2*xs.length⟩

variable {y : Targets X}

structure Listed (c : Cuts b m) (i : Fin m) (f : X → Fin b → Int)
    (xs : List X) (y : Targets X) : Prop where
  count : y.size = xs.length
  eq : ∀ j (h : j < xs.length), y.get j = xs[j]
  sorted : ∀ j k, j < k → k < y.size → c.order i f (y.get j) (y.get k)

theorem targets_spec [Inhabited X] {xs : List X} (ok : xs.Pairwise (c.order i f)) :
    Listed c i f xs (targets xs).out := by
  have eq (j) (h : j < xs.length) : (targets xs).out.get j = xs[j] := by
    simp [targets,Meter.read,h]
  refine ⟨rfl,eq,?_⟩
  intro j k lt endp
  change k < xs.length at endp
  rw [eq _ (by omega),eq _ endp]
  exact List.pairwise_iff_getElem.mp ok _ _ _ _ lt

theorem Listed.mem {xs : List X} (q : Listed c i f xs y) {x : X} :
    x ∈ xs ↔ ∃ j, j < y.size ∧ y.get j = x := by
  simp only [q.count]
  constructor
  · intro m
    obtain ⟨j,h,rfl⟩ := List.getElem_of_mem m
    exact ⟨j,h,q.eq j h⟩
  rintro ⟨j,h,rfl⟩
  rw [q.eq j h]
  exact List.getElem_mem _

def input (v : X → Rope) (r : Deck X) (y : Targets X) (bon : Reward X) (pad : Int) :
    SheetRows :=
  ⟨y.size,v ∘ y.get,r.names ∘ y.get,bon.along y.get,pad⟩

def complement (c : Cuts b m) (i : Fin m) (f : X → Fin b → Int) (y : Targets X) (j q : Nat) :=
  f (y.get j) (c.after i q)

theorem base (st : Stored B k v f) (left : Full d f L l) (q : Ready d l t r)
    (cap : y.size ≤ 2^k) (bon : Reward X) (pad : Int) :
    SheetRows.Base (a.shared i t r k).out B (vectors d l t).out (a.admissible i t)
      (input v r y bon pad) (complement c i f y) :=
  ⟨cap,fun _ _ => st.ok _,fun _ _ _ h => encoded st left q _ h,
    fun _ _ _ h => column_value i st _ _ h⟩

def Scores (c : Cuts b m) (i : Fin m) (y : Targets X) (f : X → Fin b → Int)
    (w : Fin b → Int) (g : Nat → Int) :=
  ∀ j, j < y.size → BestIn c i (fun x => w x + f (y.get j) x) (g j)

variable {a i} {es : Pairs} {zs : List (Item m n)} {g : Nat → Int} {sel : Choice.Select}
  {bon : Reward X} {pad : Int} {xs : List X}

def Hit (c : Cuts b m) (i : Fin m) (xs : List X) (f : X → Fin b → Int)
    (w : Fin b → Int) (bon : Reward X) (es : Pairs) (z : Int) :=
  ∃ x ∈ xs, ∃ h, BestIn c i (fun j => w j+f x j) h ∧ z ≤ bon.value x h ∧
    NeighborTests c es (fun j => w j+f x j) i h

theorem trial (st : Stored B k v f) (left : Full d f L l) (q : Ready d l t r)
    (right : Full d w R t) (cap : y.size < 2^k) (u : U)
    (geo : Angular f) (listOk : Listed c i f xs y) (score : Scores c i y f (w u) g)
    (choices : Choice.Valid (a.shared i t r k).out B (vectors d l t).out
      (a.admissible i t) (input v r y bon pad) (complement c i f y) g sel G cost)
    (o : Sorted a es i zs) (simple : ¬ Adj es i.val i.val) (want : Nat) (z : Int) :
    let s := (a.shared i t r k).out
    let out := Choice.invoke s (input v r y bon pad) sel G want z (a.list i t u zs)
    (out.out = true ↔ Hit c i xs f (w u) (bon.atLabel want) es z) ∧
      out.work ≤ Choice.bill s y.size cost k G zs.length := by
  have env := a.shared_spec i st.sound st.room right q
  have index := a.base i st left q (Nat.le_of_lt cap) bon pad
  obtain ⟨ans,fee⟩ := Choice.invoke_spec env index choices cap want z (o.valid u right)
    (fun j l jl top _ _ m n => ordered_best geo (listOk.sorted j l jl top)
      (score j (Nat.lt_trans jl top)) (score l top) m n) (o.seq t u)
  rw [list,List.length_map] at fee
  refine ⟨ans.trans ?_,fee⟩
  constructor
  · rintro ⟨j,h,v,tests⟩
    change z ≤ g j + ((bon.atLabel want).value (y.get j) (g j) - g j) at v
    exact ⟨_,listOk.mem.mpr ⟨j,h,rfl⟩,_,score j h,by omega,(o.pass simple right u _ _).mp tests⟩
  rintro ⟨x,h,b,good,wins,tests⟩
  obtain ⟨j,hj,rfl⟩ := listOk.mem.mp h
  obtain rfl := good.unique (score j hj)
  have zval : z ≤ g j + ((bon.atLabel want).value (y.get j) (g j) - g j) := by omega
  exact ⟨j,hj,zval,(o.pass simple right u _ _).mpr tests⟩

end Diameter.Cuts.Frame
