module
public import Reach.Allocate

@[expose] public section

/-! Connect the range tables derived from the two boundary lists to the
segment-network compiler with an explicit allocation. -/
namespace Reach.Contours
open Same Linear Signs

variable {c : Frame Nat} {T : PredV Nat} {L : List (Slice Nat)}
    {field : Nat → Bool → Bool → Publish.Range} {x y base : Nat}
    {a b : Nat} {R : Rel Nat} {E H : Net Nat}

def blocks (c : Frame Nat) (L : List (Slice Nat)) (base : Nat) :
    Assembly.Blocks Nat (Fin L.length) where
  len i := (L.get i).cells.length
  height i := depth (L.get i)
  addr := reserve base L
  point i := target c (L.get i)
  raw x i l r := (l,r) ∈ (L.get i).bands x

theorem fin_get {A : Type} {z : A} {l : List A} (m : z ∈ l) :
    ∃ i, l.get i = z := by
  obtain ⟨i,h,e⟩ := List.mem_iff_getElem.mp m
  exact ⟨⟨i,h⟩,e⟩

theorem wired (c : Frame Nat) (L : List (Slice Nat)) (base : Nat) :
    Assembly.ordinary (blocks c L base) x y ↔ read c L x y := by
  constructor
  · rintro ⟨i,l,r,j,m,il,l1,l2,e⟩
    exact ⟨_,L.get_mem i,j,il,⟨l,r,m,l1,l2⟩,e⟩
  · rintro ⟨z,m,j,il,⟨l,r,u,l1,l2⟩,e⟩
    obtain ⟨i,rfl⟩ := fin_get m
    exact ⟨i,l,r,j,u,il,l1,l2,e⟩

theorem indexing (f : Fitted c T) (p : Plan c T L a b R) (free : ∀ x, T x → x < base)
    (field : Nat → Bool → Bool → Publish.Range) :
    Assembly.Indexed (blocks c L base) (layout c field) T := by
  have order (i) := (p.slices _ (L.get_mem i)).sorted
  have correct (i j) (m : j < (L.get i).cells.length) :=
    f.inside _ _ ((order i).valid _ (point_mem m))
  refine ⟨fun _ => Nat.le_of_lt Nat.lt_log2_self,
     fun _ _ _ _ m k eq => reserve_unique m k eq,?_,?_,?_,?_,?_⟩
  · intro i e m t
    exact Nat.not_lt.mpr (reserve_limit base m).1 (free _ t)
  · intro i j h
    exact (correct i j h).1
  · intro x i l r m
    have good := p.slices _ (L.get_mem i)
    exact ⟨good.valid x _ _ m,good.bounds x _ _ m⟩
  · intro i u v h g
    have lt : v < (L.get i).cells.length := g
    change c.rank (target c (L.get i) u) ≤ c.rank (target c (L.get i) v)
    unfold target
    rw [(correct i u (Nat.lt_of_le_of_lt h lt)).2.2,(correct i v lt).2.2]
    exact monotone (order i) u v h lt
  · intro i j x d v _
    have lt : j < (L.get i).cells.length := v
    change field x (c.side (target c (L.get i) 0)) d =
      field x (c.side (target c (L.get i) j)) d
    unfold target
    rw [(correct i j lt).2.1,(correct i 0 (by omega)).2.1]

def installed (c : Frame Nat) (L : List (Slice Nat)) (base : Nat)
    (field : Nat → Bool → Bool → Publish.Range) : Net Nat :=
  Assembly.emulator (blocks c L base) (layout c field)

structure Packed (c : Frame Nat) (T : PredV Nat) (E : Net Nat) (base : Nat)
    (L : List (Slice Nat)) (field : Nat → Bool → Bool → Publish.Range) : Prop where
  live : ∀ z, z ∈ L → 0 < z.cells.length
  table : Plan c T L (3*total c) (64*(total c).log2+136)
    (fun x y => T x ∧ T y ∧ Path (plain E) x y)
  space : (stock L).length ≤ 12*total c
  cert : Cert E (installed c L base field) T

theorem repack (g : Drawn c T E) (h : Cert E H T) (free : ∀ x, T x → x < base) :
    ∃ L field, Packed c T E base L field := by
  obtain ⟨M,m⟩ := complete_rows g h
  have p := filter_plan m
  obtain ⟨field,v⟩ := make_layout g H
  refine ⟨clean M,field,nonempty_cells M,p,?_,
    Assembly.encode (indexing g.toFitted p free field) h v ?_⟩
  · have := p.targets
    have := stock_size (nonempty_cells M)
    omega
  · intro x y
    exact (wired _ _ _).trans (p.exact x y)

theorem merge {I : Type} {P Q : I → Net Nat} {A B : I → PredV Nat} {U : PredV Nat}
    (physical : Cover P (fun i => liftSet (A i)) (liftSet U))
    (privateNodes : Cover Q (fun i => liftSet (B i)) (liftSet U))
    (pieces : ∀ i, Cert (P i) (Q i) U) (keep : ∀ x, T x → U x)
    (f : Nat → Bool) (g : Drawn c T (gauge f (join P))) (free : ∀ x, T x → x < base) :
    ∃ L field, Packed c T (gauge f (join P)) base L field :=
  repack g (((glue physical privateNodes pieces).restrict keep).rebase f) free

end Reach.Contours
