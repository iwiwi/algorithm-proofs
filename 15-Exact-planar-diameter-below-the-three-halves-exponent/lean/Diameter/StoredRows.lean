module

public import Diameter.StringHistory
public import Diameter.PairTable

@[expose] public section

/-!
# Implementing the local services

Each record holds the rank, trial key and normalizing scalar for this
particular option. The root and code array are immutable and shared
by all options and nodes. In particular new normalizations do not copy
all small-block codes.
-/

namespace Diameter.Envelope

open Meter

structure Row where
  rank : Nat
  key : Nat
  label : Nat
  root : Rope
  norm : Int
  names : Array Code
  deriving Inhabited

namespace Row

def view (x : Row) := x.root.shift (-x.norm)
def scaled (base h : Nat) (x : Row) (i : Nat) := x.root.val 0 h (base+i)-x.norm

def code (x : Row) (b : Block) : Meter Code :=
  let z := read x.names b.id
  ⟨⟨z.out.tag,z.out.initial-x.norm⟩,z.work+1⟩

def compare (base h n : Nat) (x y : Row) (i : Nat) : Meter Bool :=
  (Strings.earlier (Strings.ropes base h) n x.view y.view i).add 2

def cmpFee (h n : Nat) := Strings.compareFee n (Strings.ropeFee h)+2

variable {x y : Row} {a h n i : Nat} {book : Book}

@[simp] theorem view_val (x : Row) (a h i : Nat) :
    x.view.val 0 h (a+i) = scaled a h x i := by
  simp only [view,scaled,Rope.val_shift,Int.sub_eq_add_neg]

theorem compare_spec (snd : book.Sound) (valid : a+n ≤ 2^h)
    (u : Rope.Ok book h x.root) (v : Rope.Ok book h y.root) (hi : i < n) :
    ((compare a h n x y i).out = true ↔ ¬ Lex (scaled a h) n i x y) ∧
    (compare a h n x y i).work ≤ cmpFee h n := by
  obtain ⟨eq,c⟩ := Strings.earlier_spec (Strings.ropes_ok snd
    (u.shifted (-x.norm)) (v.shifted (-y.norm)) valid) (Nat.le_of_lt hi)
  refine ⟨?_,Nat.le_trans (Nat.add_le_add_left c 2) (Nat.le_of_eq (Nat.add_comm ..))⟩
  simp only [compare,Meter.add_out,view,eq,Lex,Rope.val_shift,scaled,Int.sub_eq_add_neg]

theorem code_spec {p : Patterns} {dict : Array Dictionary} {b : Block}
    (enc : Coded dict b p (read x.names b.id).out (fun i => x.root.val 0 h (a+i))) :
    Coded dict b p (code x b).out (scaled a h x) where
  present := enc.present
  width := enc.width
  arity := enc.arity
  row := enc.row
  col := enc.col
  values j l u := by
    have e := enc.values j l u
    simp only [scaled,code]
    omega
  weights := enc.weights

end Row

structure Shared where
  base : Nat
  height : Nat
  width : Nat
  rankBits : Nat
  keyBits : Nat
  catalogue : Array (Block × Nat)
  tables : Array Vectors

namespace Shared

def menu (s : Shared) : Menu Row :=
  ⟨s.catalogue,Row.compare s.base s.height s.width,pairScore s.tables Row.code⟩

def r (s : Shared) : Range.Axis Row := ⟨Row.rank,s.rankBits⟩
def t (s : Shared) : Range.Axis Row := ⟨Row.key,s.keyBits⟩
def f (s : Shared) := Row.scaled s.base s.height
def limit (s : Shared) := Row.cmpFee s.height s.width + 7

structure Tables (s : Shared) (book : Book) (dict : Array Dictionary) (p : Patterns)
    (maxNames : Nat) : Prop where
  sound : book.Sound
  positions : s.base+s.width ≤ 2^s.height
  tables : s.tables = (pairTables dict).out
  width : ∀ b, p.allowed b → b.lo ≤ b.hi ∧ b.hi < s.width
  cut : ∀ b, p.allowed b → ∀ k, b.lo < k → k ≤ b.hi →
    (read s.catalogue k).out = (b,p.count b)
  bound : ∀ k, k ≤ s.width → (read s.catalogue k).out.2 ≤ maxNames
  listed : ∀ k, k ≤ s.width → ∀ j, j < (read s.catalogue k).out.2 →
    p.allowed (read s.catalogue k).out.1 ∧ j < p.count (read s.catalogue k).out.1

/-- Row information independent of the chosen set of query weights. -/
structure Layout (s : Shared) (book : Book) (dict : Array Dictionary)
    (p : Patterns) (rows : List Row) : Prop where
  size : rows.length ≤ 2^s.rankBits
  rank : s.r.valid rows
  key : s.t.valid rows
  label : ∀ x ∈ rows, x.label < 2^s.keyBits
  ord : rows.Pairwise (Step s.f s.width)
  root : ∀ x ∈ rows, Rope.Ok book s.height x.root
  codes : ∀ x ∈ rows, ∀ b, p.allowed b →
    Coded dict b p (read x.names b.id).out (fun i => x.root.val 0 s.height (s.base+i))

variable {s : Shared} {book : Book} {p : Patterns} {dict : Array Dictionary}
    {names : Nat} {rows : List Row}

theorem indexed (data : Tables s book dict p names) (row : Layout s book dict p rows) :
    Menu.Indexed s.menu p s.f s.width rows names s.limit where
  compare x hx y hy i hi := by
    obtain ⟨a,c⟩ := Row.compare_spec data.sound data.positions (row.root x hx) (row.root y hy) hi
    exact ⟨a,Nat.le_trans c (Nat.le_add_right _ _)⟩
  width := data.width
  cut := data.cut
  bound := data.bound
  listed := data.listed
  score x hx q v := by
    have z := pairScore_spec (code:=Row.code) (d:=2) (f:=s.f) v
      (Row.code_spec (row.codes x hx q.block v.1)) (Nat.le_refl _)
    dsimp only at z
    rw [←data.tables] at z
    exact ⟨z.1,Nat.le_trans z.2 (Nat.le_add_left _ _)⟩

/-- Two stable indices. In the second the high part of the key is
a target label. An ordinary query covers every row at a higher cutoff. -/
abbrev Store := Index Row (Array Int) × Index Row (Array Int)

def labeled (s : Shared) : Range.Axis Row :=
  ⟨fun x => x.label * 2^s.keyBits + x.key,s.keyBits+s.keyBits⟩

theorem block {i j M k : Nat} (h : k < M) (o : i < j) : i*M + k < j*M := by
  have l := Nat.mul_le_mul_right M (show i+1 ≤ j from o)
  rw [Nat.succ_mul] at l
  omega

theorem packed (row : Layout s book dict p rows) : s.labeled.valid rows := by
  intro x m
  refine ⟨Nat.zero_le _,?_⟩
  have h : x.key < 2^s.keyBits := by simpa [t] using (row.key x m).2
  change x.label * 2^s.keyBits + x.key < 0 + 2^(s.keyBits+s.keyBits)
  rw [Nat.zero_add,Nat.pow_add]
  exact block h (row.label x m)

theorem packed_iff (row : Layout s book dict p rows) {x : Row} (m : x ∈ rows) (a j : Nat) :
    j*2^s.keyBits+a ≤ s.labeled.coord x ∧ s.labeled.coord x < (j+1)*2^s.keyBits ↔
      x.label = j ∧ a ≤ x.key := by
  have h : x.key < 2^s.keyBits := by simpa [t] using (row.key x m).2
  simp only [labeled]
  rcases Nat.lt_trichotomy x.label j with b|b|b
  · have := block h b
    omega
  · rw [b,Nat.succ_mul]
    omega
  have := Nat.mul_le_mul_right (2^s.keyBits) (show j+1 ≤ x.label from b)
  omega

def prepare (s : Shared) (rows : List Row) : Meter Store :=
  let a := index s.r s.t s.menu.service s.width s.rankBits rows
  let b := index s.r s.labeled s.menu.service s.width s.rankBits rows
  ⟨(a.out,b.out),a.work+b.work⟩

def buildRate (s : Shared) (names : Nat) :=
  let d := s.limit+2
  let c := Menu.rowRate names s.limit
  let v := rate s.width s.rankBits c d
  (Range.line v s.keyBits+4)*(s.rankBits+1) +
    (Range.line v (s.keyBits+s.keyBits)+4)*(s.rankBits+1)

theorem prepare_cost (data : Tables s book dict p names) (row : Layout s book dict p rows) :
    (prepare s rows).work ≤ 2 + s.buildRate names * rows.length := by
  have h := Menu.local_spec (indexed data row)
  have a := index_work s.r s.t h row.ord row.size
  have b := index_work s.r s.labeled h row.ord row.size
  dsimp only [prepare,buildRate]
  rw [Nat.add_mul]
  exact Nat.le_trans (Nat.add_le_add a b) (by simp only [t,labeled,r]; omega)

/-- With no test, a canonical subset only has to be nonempty. -/
def query (s : Shared) (q : Option Question) (b : Tree Row (Array Int)) : Meter Bool :=
  match q with
  | none => ⟨true,1⟩
  | some x => test s.menu.service x b

def existsIn (s : Shared) (z : Store) (q : Option Question)
    (cut alt want k i : Nat) : Meter Bool :=
  let a := Range.test s.r s.t (s.query q) i k alt (2^s.keyBits) z.1
  let b := Range.test s.r s.labeled (s.query q) i k
    (want*2^s.keyBits+cut) ((want+1)*2^s.keyBits) z.2
  ⟨a.out || b.out,a.work+b.work+1⟩

def ask (s : Shared) (z : Store) (q : Option Question) (cut alt want l k : Nat) : Meter Nat :=
  selectLast (s.existsIn z q cut alt want k) l k

def accepts (p : Patterns) (q : Option Question) :=
  match q with
  | none => True
  | some z => p.valid z

def passing (s : Shared) (p : Patterns) (q : Option Question) (x : Row) :=
  match q with
  | none => True
  | some z => p.pass s.f z x

def matchRow (s : Shared) (p : Patterns) (rows : List Row) (q : Option Question)
    (cut alt want j : Nat) :=
  ∃ x ∈ rows, x.rank = j ∧ (alt ≤ x.key ∨ x.label = want ∧ cut ≤ x.key) ∧ s.passing p q x

def cost (s : Shared) (width : Nat) :=
  let d := s.limit+2+1+s.rankBits
  2+(Range.fee (Range.fee d s.keyBits) s.rankBits+
    Range.fee (Range.fee d (s.keyBits+s.keyBits)) s.rankBits+1+1)*depth width

theorem ready (data : Tables s book dict p names) (row : Layout s book dict p rows)
    {q : Option Question} (v : accepts p q) :
    let pack := build s.menu.service s.width s.rankBits
    Range.Answers pack rows (s.query q) (s.passing p q) ∧
    Range.Uniform pack rows (s.query q) (s.limit+2+1+s.rankBits) := by
  cases q with
  | none =>
    refine ⟨?_,?_⟩
    · intro ys _ ne
      cases ys with
      | nil => contradiction
      | cons y ys => simp [query,passing]
    intro ys _ _
    change 1 ≤ _
    omega
  | some q =>
    have h := Menu.local_spec (indexed data row)
    exact ⟨range_answers h row.ord row.size (q:=q) v,range_uniform h row.ord row.size (q:=q) v⟩

theorem ask_spec (data : Tables s book dict p names) (row : Layout s book dict p rows)
    {q : Option Question} (v : accepts p q) {l k cut alt want : Nat} (le : l ≤ k)
    {pass : Nat → Bool} (eq : ∀ j, l ≤ j → j < k →
      (pass j = true ↔ s.matchRow p rows q cut alt want j)) :
    let ans := s.ask (s.prepare rows).out q cut alt want l k
    Rightmost pass l k ans.out ∧ ans.work ≤ s.cost (k-l) := by
  obtain ⟨ok,fee⟩ := ready data row v
  have col := packed row
  apply selectLast_spec le
  intro i li ik
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add (Range.work_two s.r s.t i k alt _ fee)
    (Range.work_two s.r s.labeled i k _ _ fee)) _⟩
  simp only [existsIn,prepare,index,Bool.or_eq_true,Range.spec_two row.rank row.key _ _ _ _ ok,
    Range.spec_two row.rank col _ _ _ _ ok]
  constructor
  · rintro (⟨x,m,ji,jk,h,_,a⟩|⟨x,m,ji,jk,h,u,a⟩)
    · exact ⟨x.rank,ji,jk,(eq _ (Nat.le_trans li ji) jk).mpr ⟨x,m,rfl,.inl h,a⟩⟩
    exact ⟨x.rank,ji,jk,(eq _ (Nat.le_trans li ji) jk).mpr
      ⟨x,m,rfl,.inr ((packed_iff row m cut want).mp ⟨h,u⟩),a⟩⟩
  rintro ⟨j,ji,jk,a⟩
  obtain ⟨x,m,rfl,t,h⟩ := (eq j (by omega) jk).mp a
  rcases t with t|t
  · exact .inl ⟨x,m,ji,jk,t,by simpa [Shared.t] using (row.key x m).2,h⟩
  obtain ⟨h₁,h₂⟩ := (packed_iff row m cut want).mpr t
  exact .inr ⟨x,m,ji,jk,h₁,h₂,h⟩

end Shared
end Diameter.Envelope
