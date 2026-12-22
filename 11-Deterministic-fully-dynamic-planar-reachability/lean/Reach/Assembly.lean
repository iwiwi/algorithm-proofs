module
public import Reach.Bands

@[expose] public section

/-! Join, gauge normalization, sign extraction and re-encoding in a graph
of segment trees. The remaining inputs are specified as local mathematical
conditions on physical child covers, contours, extrema and ordinary rows. -/
namespace Reach.Assembly
open Signs Segments _root_.Reach.Dyadic Bands

structure Blocks (V B : Type) where
  len : B → Nat
  height : B → Nat
  addr : B → Cell → V
  point : B → Nat → V
  raw : V → B → Nat → Nat → Prop

variable {V B I : Type} {T U : PredV V} {d : Publish.Layout V} {w : Blocks V B}

def rank (w : Blocks V B) (d : Publish.Layout V) (a : B) (i : Nat) :=
    d.rank (w.point a i)

def parts (w : Blocks V B) (d : Publish.Layout V) (x : V) (a : B) (l r : Nat) :=
  Bands.cut (rank w d a) (w.height a+1) l r
    (d.box x (w.point a 0) false) (d.box x (w.point a 0) true)

def tagged (w : Blocks V B) (d : Publish.Layout V) : Data V B :=
  ⟨w.len,w.height,w.addr,w.point,fun x a s t j =>
    ∃ l r, w.raw x a l r ∧ (s,t,j) ∈ parts w d x a l r⟩

def ordinary (w : Blocks V B) : Rel V :=
  fun x y => ∃ a l r i, w.raw x a l r ∧ i < w.len a ∧ l ≤ i ∧ i < r ∧ w.point a i = y

structure Indexed (w : Blocks V B) (d : Publish.Layout V) (T : PredV V) : Prop where
  cover : ∀ a, w.len a ≤ 2^(w.height a)
  unique : ∀ a b c e, c ∈ all (w.height a) 0 → e ∈ all (w.height b) 0 →
    w.addr a c = w.addr b e → a = b ∧ c = e
  priv : ∀ a c, c ∈ all (w.height a) 0 → ¬T (w.addr a c)
  dst : ∀ a i, i < w.len a → T (w.point a i)
  src : ∀ x a l r, w.raw x a l r → T x ∧ l ≤ r ∧ r ≤ w.len a
  order : ∀ a, Ordered (rank w d a) (w.len a)
  same : ∀ a i x j, i < w.len a → T x →
    d.box x (w.point a 0) j = d.box x (w.point a i) j

theorem correct_addresses (h : Indexed w d T) : Good (tagged w d) T := by
  refine ⟨h.cover,h.unique,h.priv,h.dst,?_⟩
  rintro x a s t j ⟨l,r,req,_⟩
  exact (h.src _ _ _ _ req).1

theorem each (h : Indexed w d T) {x : V} {a : B} {l r i : Nat}
    (raw : w.raw x a l r) (il : i < w.len a) (j : Bool) :
    emits (parts w d x a l r) i j ↔
      l ≤ i ∧ i < r ∧ j = Publish.label d x (w.point a i) := by
  obtain ⟨tx,lr,rb⟩ := h.src _ _ _ _ raw
  have wide : r < l+2^(w.height a+1) := by
    have lim := h.cover a
    have p : 0 < 2^(w.height a) := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega
  unfold parts
  rw [cut_correct (h.order a) lr rb wide,h.same a i x _ il tx,h.same a i x _ il tx]
  rfl

theorem ranges (h : Indexed w d T) (x y : V) (bit : Bool) :
    decodes (tagged w d) x y bit ↔ ordinary w x y ∧ bit = Publish.label d x y := by
  constructor
  · rintro ⟨a,s,t,i,⟨l,r,raw,m⟩,il,si,it,rfl⟩
    obtain ⟨l1,l2,j⟩ := (each h raw il bit).mp ⟨s,t,m,si,it⟩
    exact ⟨⟨a,l,r,i,raw,il,l1,l2,rfl⟩,j⟩
  · rintro ⟨⟨a,l,r,i,raw,il,li,ir,rfl⟩,eq⟩
    obtain ⟨s,t,m,si,it⟩ := (each h raw il bit).mpr ⟨li,ir,eq⟩
    exact ⟨a,s,t,i,⟨l,r,raw,m⟩,il,si,it,rfl⟩

def emulator (w : Blocks V B) (d : Publish.Layout V) : Net V :=
  Gadget.edges (program (tagged w d))

theorem encode {E H : Net V} (h : Indexed w d T) (cert : Cert E H T)
    (layout : Publish.Valid d E H T) (rows : Publish.Ordinary E T (ordinary w)) :
    Cert E (emulator w d) T :=
  Segments.compile (correct_addresses h) cert layout rows (ranges h)

theorem merge {P Q : I → Net V} {A C : I → PredV V}
    (physical : Cover P (fun i => liftSet (A i)) (liftSet T))
    (privateNodes : Cover Q (fun i => liftSet (C i)) (liftSet T))
    (pieces : ∀ i, Cert (P i) (Q i) T) (keep : ∀ x, U x → T x)
    (f : V → Bool)
    (layout : Publish.Valid d (gauge f (join P)) (gauge f (join Q)) U)
    (h : Indexed w d U) (rows : Publish.Ordinary (gauge f (join P)) U (ordinary w)) :
    Cert (gauge f (join P)) (emulator w d) U :=
  encode h (((glue physical privateNodes pieces).restrict keep).rebase f) layout rows

end Reach.Assembly
