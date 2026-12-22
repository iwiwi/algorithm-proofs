module

public import RangeMode.ContourRow

@[expose] public section

/-! Encoding the contours of the capped peak matrix, one per threshold.
The same finite-memory query and both witness scans apply unchanged. -/
namespace RangeMode.Contour
open Thin Packed Probe Fringe

theorem peak_left (A : List Nat) {i j : Nat} (h : i ≤ j) (r : Nat) :
    peak A j r ≤ peak A i r := by
  by_cases hr : j ≤ r
  · let x := topKey A j r
    have he := upper A i r x
    rw [freq_add A x h hr] at he
    exact Nat.le_trans (Nat.le_add_left _ _) he
  · rw [empty_peak A (by omega)]; exact Nat.zero_le _

def path (z : Packed.Plan) (A : List Nat) (x : Nat) : Values := fun i => z.first A i (x+1)

theorem path_ok (z : Packed.Plan) (A : List Nat) (x : Nat) : Row z.Q (path z A x) := by
  constructor
  · intro i j hij
    apply count_le
    intro b _ hb
    have hu := peak_left A (Nat.mul_le_mul_right (2^z.b) hij) (b*2^z.b)
    replace hb := of_decide_eq_true hb
    apply decide_eq_true
    simp only [Interior.raw] at *
    omega
  · exact fun _ => threshold_le _ _ _

def words (z : Packed.Plan) := selWords z.W + z.F*rowWords z.G

def emit (z : Packed.Plan) (A : List Nat) : Mem :=
  append (selWords z.W) (selTable z.W)
    (pack (rowWords z.G) (fun x => rowMem z.G z.W (path z A x)))

def read (z : Packed.Plan) (m : Mem) (i f : Nat) :=
  let rows := view m (selWords z.W)
  atRow z.G z.W m (view rows ((f-1)*rowWords z.G)) i

theorem read_ok {z : Packed.Plan} {A : List Nat} {m : Mem} (hm : Agrees (words z) m (emit z A))
    {i f : Nat} (hi : i < z.Q) (hp : 0 < f) (hf : f ≤ z.F) :
    read z m i f = z.first A i f := by
  have hx : f-1 < z.F := by omega
  have he := atRow_ok (path_ok z A (f-1)) z.wp z.grid (left_part hm) (pack_at (right_part hm) hx) hi
  simp only [path,Nat.sub_add_cancel hp] at he
  exact he

def shelf (z : Packed.Plan) : Packed.Plan.Shelf z := ⟨words z,emit z, read z,read_ok⟩

theorem tab (z : Packed.Plan) : selWords z.W ≤ z.F := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt
    (Nat.lt_two_pow_self : z.W < 2^z.W)))
  have := z.head
  rw [← Nat.pow_add,z.f_pow]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem size (z : Packed.Plan) : (shelf z).cells ≤ 7*z.core := by
  have hv := tab z
  have hu : z.F ≤ z.core := Nat.le_mul_of_pos_right _ z.gp
  have he : rowWords z.G = 6*z.G := by unfold rowWords; omega
  change words z ≤ _
  rw [words,he,Nat.mul_left_comm z.F 6,← Packed.Plan.core]
  omega

theorem fields {z : Packed.Plan} {M : Nat} (h : z.Room M) (hp : 2^(4*z.a) ≤ M)
    (A : List Nat) : Unsigned ((shelf z).emit A) (shelf z).cells M := by
  have hn := z.fn
  have hw := z.head
  have hw' := z.wp
  have ht : z.a < z.F := by rw [z.f_pow]; exact Nat.lt_two_pow_self
  have hg := z.gf
  have hh : z.Q ≤ 2^(2*z.a) := by rw [← z.nb]; exact z.qw
  unfold Packed.Plan.Room at h
  apply unsigned_append (select_fields (by omega))
  apply unsigned_pack; intro x _
  exact row_fields (path_ok _ _ _) z.wp z.grid hh (by omega)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hp)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hp)

def algorithm (n : Nat) (z : Packed.Plan) : Index where
  cells := z.bodyWith (shelf z) n
  words := 64+z.bodyWith (shelf z) n
  prep := z.prepare n
  scratch := z.scratch
  build := z.imageWith (shelf z)
  ask := fun img => z.queryWith (shelf z) n (Linear.access img)

theorem retained {z : Packed.Plan} (hd : z.D ≤ z.G) (n : Nat) :
    (algorithm n z).words ≤ 64+5*n+69*z.core := by
  have hx := Packed.Plan.high_compact hd
  have hu := size z
  have hf : z.D ≤ z.core := Nat.le_trans z.df (Nat.le_mul_of_pos_right _ z.gp)
  dsimp only [algorithm,Packed.Plan.bodyWith,Positions.words]
  omega

theorem retained_old (z : Packed.Plan) (n : Nat) :
    (algorithm n z).words ≤ z.words n + 7*z.core := by
  have hl := size z
  dsimp only [algorithm,Packed.Plan.bodyWith,Packed.Plan.words,Packed.Plan.body]
  omega

theorem query_spec {A : List Nat} {z : Packed.Plan} {M : Nat} (h : z.Room M)
    (hp : 2^(4*z.a) ≤ M) (hn : A.length < z.Q*z.B) (keys : ∀ x ∈ A, x < M) :
    let ds := algorithm A.length z
    let img := ds.build A
    (∀ i, img i < M) ∧ (∀ i, ds.cells ≤ i → img i = 0) ∧
    ∀ l r, l < r → r ≤ A.length →
      let out := ds.ask img l r
      Exact A l r out.val ∧ out.time ≤ 8000*z.B := by
  obtain ⟨hi,hz,hm⟩ := Packed.Plan.imageWith_spec (shelf := shelf z) h hn keys (fields h hp A)
  exact ⟨hi,hz,fun _ _ hl hr => Packed.Plan.queryWith_spec hn hm hl hr⟩

end RangeMode.Contour
