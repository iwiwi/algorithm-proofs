module

public import RangeLIS.Slabs

@[expose] public section

/-!
The deterministic offline controller and its cost semantics.
-/

namespace RangeLIS.CPU

/-- Cut one buffer into consecutive chunks of length at most D. The
fuel is the input size, so with D positive this reaches the end. -/
def chunks (D : Nat) : Nat → List (Rect × Nat) → List (List (Rect × Nat))
  | 0, _ => []
  | _+1, [] => []
  | k+1, x::xs => (x::xs).take D :: chunks D k ((x::xs).drop D)

/-- Number each question by its input position, starting at zero.
Scan the input once per slab number and split accepted questions
in order. Each pair carries the destination slot for one answer. -/
def jobs (n D : Nat) (Q : List Rect) :=
  (List.range (n/D+1)).flatMap fun i =>
    chunks D n (Q.zipIdx.filter fun u => (u.1.l-1)/D == i)

/-- One cold call to the worker, on a fresh tape. The program
must halt, and every run must produce the specified output and
satisfy the bounds. The extra 256(n+1) covers the controller,
the original input, copies, output slots and all dispatch work
of this call. The workspace can be released in full on return. -/
def Call (w : Nat) (p : Expr) (n : Nat) (A : List Nat) (Q : List Rect)
    (ys : List Nat) (paid : Nat) :=
  let s := CPU.start (tape n A Q)
  (∃ z r j, Halts w p s z r j) ∧
  ∀ z r j, Halts w p s z r j →
    let bill := cost p.mass n r.b.base j
    z = 0 ∧ r.tape = [] ∧ r.out = ys.reverse ∧ Safe w p.mass p s j bill ∧
    bill + 256*(n+1) = paid ∧ paid < 2^w

/-- A trace records the outputs and charges of the successive calls.
Only one job runs at a time. Store each returned word in the slot
from its input pair. Slots are direct word addresses. -/
def stores (J : List (List (Rect × Nat))) (R : List (List Nat × Nat)) :=
  (J.zip R).flatMap fun u => (u.1.map Prod.snd).zip u.2.1

/-- The output array, initially zero. One assignment per pair. -/
def scatter (m : Nat) (edits : List (Nat × Nat)) :=
  let out := edits.foldl (fun (a : Nat → Nat) z j => if j = z.1 then z.2 else a j) (fun _ => 0)
  (List.range m).map out

/-- Charge 256(n+1) per full input scan in addition to all cold
calls, including the initial call with no questions to compute D.
The input positions must be covered exactly once. Reuse the
same working memory across calls and count the largest charge. -/
def SweepLaw (w : Nat) (p : Expr) (n : Nat) (A : List Nat) (Q : List Rect)
    (timeCap spaceCap d powerCap : Nat) :=
  ∃ (D first : Nat) (R : List (List Nat × Nat)),
    0 < D ∧ D < 2^w ∧ Call w p n A [] [D] first ∧
    let J := jobs n D Q
    J.flatten.Perm Q.zipIdx ∧ J.length = R.length ∧
    (∀ z ∈ J.zip R, z.1 ≠ [] ∧ z.1.length ≤ D ∧ z.2.1.length = z.1.length ∧
      Call w p n A (z.1.map Prod.fst) z.2.1 z.2.2) ∧
    let bills := R.map Prod.snd
    let time := 256*(n+1)*(n/D+1) + first + bills.sum
    let space := bills.foldl max first
    time ≤ timeCap ∧ time ^ d ≤ powerCap ∧ space ≤ spaceCap ∧ space < 2^w ∧
    let ys := scatter Q.length (stores J R)
    ys.length = Q.length ∧ ∀ (i : Nat) (q : Rect), Q[i]? = some q →
      ∃ a, ys[i]? = some a ∧ Exact (points A) q a

end RangeLIS.CPU

/-!
One cold pass, including the outer buffers and transient word addresses.
-/

namespace RangeLIS.Slab
open Code

open CPU

def binary := CPU.batch worker
def wordBase := CPU.offset (RAM.listing worker) binary.mass (priceConstant worker.nodes)
variable {n k t i j w M : Nat} {A : List Nat} {Q : List Rect}

/-- The slack in the charge on an ordinary-size cold call covers
the permanent arrays of the dispatcher even when n is zero. -/
theorem buffers (short : j ≤ gas w (40*(n+1)+t)) :
    cost M n (fanout .batch n) (2*j-1) + 256*(n+1) ≤
      cost M n (fanout .batch n) (2*gas w (64*(n+1)+t)) := by
  have a : j+8*(n+1) ≤ gas w (64*(n+1)+t) := by
    have h := Nat.le_mul_of_pos_left (1024*(24*(n+1))) (Nat.succ_pos w)
    rw [← gas_eq] at h
    rw [show 64*(n+1)+t=40*(n+1)+t+24*(n+1) by omega,gas_add]
    apply Nat.add_le_add short
    exact Nat.le_trans (Nat.mul_le_mul (by decide : 8 ≤ 1024)
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 24))) h
  have t : 2*j-1+8*(n+1) ≤ 2*gas w (64*(n+1)+t) := by omega
  apply Nat.le_trans _ (cost_mono M n (fanout .batch n) t)
  unfold cost
  rw [←Nat.add_assoc (n+1), Nat.mul_add 32 _ (8*(n+1)), Nat.mul_add (fanout .batch n) _ (8*(n+1)),
    ←Nat.mul_assoc 32 8,show 32*8 = 256 by decide]
  rw [←Nat.add_assoc M _ (256*(n+1)),←Nat.add_assoc _ (fanout .batch n * _),
      Nat.add_right_comm _ (256*(n+1))]
  exact Nat.le_add_right ..

theorem payCPU {c : Nat} (work : charge n t * fanout .batch n ≤ c * (n+1)*shortFactor n)
    (steps : j ≤ gas (bits k n) (40*(n+1)+t)) :
    cost M n (fanout .batch n) (2*j-1) + 256*(n+1) ≤ (CPU.overhead M k*c + 256)*(n+1)*shortFactor n := by
  have b := cost_bound .batch M (bits_bound k n)
    (Nat.le_trans steps (gas_mono _ (show 40*(n+1)+t ≤ 64*(n+1)+t by omega)))
  have a := Nat.le_trans b (Nat.mul_le_mul_left _ work)
  rw [Nat.add_mul, Nat.add_mul]
  simp only [Nat.mul_assoc] at a
  simp only [Nat.mul_assoc]
  exact Nat.add_le_add a (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (cube_pos _)))

theorem execute {p : Code} {Y : List Nat} {m : Cache} {C : Nat}
    (perm : Permutation n A) (len : Q.length ≤ n) (leg : ∀ q ∈ Q, Legal n q)
    (y : Y.length ≤ n+1) (run : Run (limit n) p p (input n A Q) blank (pack Y) m t)
    (work : charge n t * fanout .batch n ≤ C * (n+1)*shortFactor n) :
    let bin := CPU.batch p
    let k := CPU.offset (RAM.listing p) bin.mass C
    ∃ bill, Call (bits k n) bin n A Q Y bill ∧
      bill ≤ (CPU.overhead bin.mass k * C + 256)*(n+1)*shortFactor n := by
  intro bin k
  have bound := Nat.le_trans work (Nat.mul_le_mul_left _ (cube_low n))
  obtain ⟨fit,space⟩ := CPU.sized bound (RAM.listing p) bin.mass
  obtain ⟨r,base,empty,out,j,done,low⟩ := cold_bound perm len leg fit y run bin
  have short : j ≤ gas (bits k n) (40*(n+1)+t) :=
    Nat.le_trans low (gas_depth fit.fmt.short _)
  have addr := Nat.lt_of_le_of_lt (buffers short) space
  let bill := cost bin.mass n (fanout .batch n) (2*j-1)+256*(n+1)
  refine ⟨bill,⟨⟨_,_,_,done.halts⟩,?_⟩,payCPU work short⟩
  intro z s g other
  obtain ⟨rfl,rfl,rfl⟩ := done.halts.unique other
  refine ⟨rfl,empty,out,done.halts.cold_safe perm len leg ?_,?_,addr⟩
  · rw [base]; exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) addr
  · rw [base]

/-- Uniform price for the control request and every nonempty chunk. -/
def Capable (p : Expr) (k c : Nat) :=
  ∀ {n i : Nat} {A : List Nat} {Q : List Rect}, Permutation n A → Q.length ≤ n →
    (∀ q ∈ Q, Legal n q) → Q.length ≤ size (logN n) →
    (∀ q ∈ Q, tile (size (logN n)) q = i) →
    ∃ bill, Call (bits k n) p n A Q (answers n A Q) bill ∧ bill ≤ c*(n+1)*shortFactor n

theorem phases (src : Code)
    (valid : ∀ {n i : Nat} {A : List Nat} {Q : List Rect}, Permutation n A →
      (∀ q ∈ Q, Legal n q) → (∀ q ∈ Q, tile (size (logN n)) q = i) →
      ∃ m t, Run (limit n) src src (input n A Q) blank (pack (answers n A Q)) m t ∧
        t ≤ (allocation n Q.length+1)*src.nodes) :
    ∃ (p : Expr) (k c : Nat), Capable p k c := by
  let p := CPU.batch src
  let C := priceConstant src.nodes
  let k := CPU.offset (RAM.listing src) p.mass C
  refine ⟨p,k,CPU.overhead p.mass k * C + 256,?_⟩
  intro n i A Q perm len leg small bin
  obtain ⟨m,t,run,steps⟩ := valid perm leg bin
  have y : (answers n A Q).length ≤ n+1 := by
    cases Q with
    | nil => simp [answers]
    | cons a l => simpa [answers] using Nat.le_trans len (Nat.le_succ n)
  exact execute perm len leg y run (pay small steps)

theorem machine : ∃ (p : Expr) (k c : Nat), Capable p k c :=
  phases worker (fun a b c => workerExecution a b c)

end RangeLIS.Slab

/-!
Every input position is routed once, with at most twice the slab count in jobs.
-/

namespace RangeLIS.Slab
open Code

open CPU

abbrev Entries := List (Rect × Nat)
variable {n k d i : Nat} {Q : List Rect} {g v : Entries}

theorem flatten_chunks (pos : 0 < d) (enough : v.length ≤ k) : (chunks d k v).flatten = v := by
  induction k generalizing v with
  | zero =>
    cases v with
    | nil => rfl
    | cons => simp at enough
  | succ k ih =>
    cases v with
    | nil => rfl
    | cons x xs =>
      have len : ((x::xs).drop d).length ≤ k := by rw [List.length_drop]; omega
      rw [chunks,List.flatten_cons,ih len,List.take_append_drop]

theorem chunk_count (d k : Nat) (v : Entries) :
    (chunks d k v).length*d ≤ v.length+d := by
  induction k generalizing v with
  | zero => simp [chunks]
  | succ k ih =>
    cases v with
    | nil => simp [chunks]
    | cons x xs =>
      rw [chunks,List.length_cons,Nat.succ_mul]
      by_cases long : d ≤ (x::xs).length
      · have recur := ih ((x::xs).drop d)
        rw [List.length_drop] at recur
        omega
      · rw [List.drop_eq_nil_of_le (by omega)]
        cases k <;> simp [chunks]

theorem chunk_len (pos : 0 < d) (hit : g ∈ chunks d k v) :
    g ≠ [] ∧ g.length ≤ d := by
  induction k generalizing v with
  | zero => simp [chunks] at hit
  | succ k ih =>
    cases v with
    | nil => simp [chunks] at hit
    | cons x xs =>
      rw [chunks,List.mem_cons] at hit
      rcases hit with eq|hit
      · have n : 0 < g.length := by rw [eq,List.length_take,List.length_cons]; omega
        exact ⟨List.ne_nil_of_length_pos n,by rw [eq,List.length_take]; omega⟩
      · exact ih hit

def selected (d i : Nat) (v : Entries) := v.filter fun x => tile d x.1 == i
def passed (d i : Nat) (v : Entries) := v.filter fun x => decide (tile d x.1 < i)

theorem next_pass (d i : Nat) (v : Entries) :
    (passed d i v ++ selected d i v).Perm (passed d (i+1) v) := by
  have p := List.filter_append_perm (fun x : Rect × Nat => decide (tile d x.1 < i))
    (passed d (i+1) v)
  unfold passed at p
  rw [List.filter_filter,List.filter_filter] at p
  have l : (fun x : Rect × Nat => decide (tile d x.1 < i) && decide (tile d x.1 < i+1)) =
      (fun x : Rect × Nat => decide (tile d x.1 < i)) := by
    funext x; apply Bool.eq_iff_iff.mpr; simp; omega
  have r : (fun x : Rect × Nat => !decide (tile d x.1 < i) && decide (tile d x.1 < i+1)) =
      (fun x : Rect × Nat => tile d x.1 == i) := by
    funext x; apply Bool.eq_iff_iff.mpr; simp; omega
  rw [l,r] at p
  exact p

def sections (n d k : Nat) (v : Entries) :=
  (List.range k).flatMap fun i => chunks d n (selected d i v)

theorem gather_pass (pos : 0 < d) (enough : v.length ≤ n) (k : Nat) :
    (sections n d k v).flatten.Perm (passed d k v) ∧
    (sections n d k v).length*d ≤ (passed d k v).length + k*d := by
  induction k with
  | zero => simp [sections,passed]
  | succ k ih =>
    have eq : sections n d (k+1) v = sections n d k v ++ chunks d n (selected d k v) := by
      rw [sections,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rfl
    have small : (selected d k v).length ≤ n := Nat.le_trans (List.length_filter_le ..) enough
    have a := next_pass d k v
    have b := a.length_eq
    rw [List.length_append] at b
    rw [eq,List.flatten_append,flatten_chunks pos small]
    refine ⟨(ih.1.append (List.Perm.refl _)).trans a,?_⟩
    have c := chunk_count d n (selected d k v)
    rw [List.length_append,Nat.add_mul,Nat.succ_mul k]
    omega

theorem positions (h : v ∈ jobs n d Q) (pos : 0 < d)
    (short : Q.length ≤ n) (leg : ∀ q ∈ Q, Legal n q) :
    v ≠ [] ∧ v.length ≤ d ∧ v.length ≤ n ∧
    ∃ i, ∀ q ∈ v.map Prod.fst, Legal n q ∧ tile d q = i := by
  obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp h
  have sm : (selected d i Q.zipIdx).length ≤ n := Nat.le_trans (List.length_filter_le ..)
    (by rw [List.length_zipIdx]; exact short)
  have good := flatten_chunks pos sm
  have within : v.Sublist (selected d i Q.zipIdx) := by
    rw [←good]
    exact List.sublist_flatten_of_mem hit
  obtain ⟨ne,le⟩ := chunk_len pos hit
  refine ⟨ne,le,Nat.le_trans within.length_le sm,i,?_⟩
  intro q member
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp member
  obtain ⟨atQ,which⟩ := List.mem_filter.mp (within.subset hz)
  have atQ' := List.mem_map_of_mem (f := Prod.fst) atQ
  rw [List.zipIdx_map_fst] at atQ'
  exact ⟨leg _ atQ',beq_iff_eq.mp which⟩

theorem passes (n : Nat) : n / size (logN n) + 1 ≤ count (logN n) := by
  apply Nat.succ_le_of_lt
  rw [Nat.div_lt_iff_lt_mul (show 0 < size (logN n) from width_pos _),sized]
  exact Nat.lt_trans (Nat.lt_succ_self n) (log_cover n)

theorem coverage (short : Q.length ≤ n) (leg : ∀ q ∈ Q, Legal n q) :
    let D := size (logN n)
    let J := jobs n D Q
    J.flatten.Perm Q.zipIdx ∧ J.length ≤ 2*count (logN n) := by
  intro D J
  have pos : 0 < D := width_pos _
  have a : Q.zipIdx.length ≤ n := by rw [List.length_zipIdx]; exact short
  have finish : passed D (n/D+1) Q.zipIdx = Q.zipIdx := by
    apply List.filter_eq_self.mpr
    intro z hit
    have b := List.mem_map_of_mem (f := Prod.fst) hit
    rw [List.zipIdx_map_fst] at b
    have u := leg _ b
    exact decide_eq_true (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.le_trans (Nat.sub_le ..) (Nat.le_trans u.2.1 u.2.2.1))))
  obtain ⟨perm,small⟩ := gather_pass pos a (n/D+1)
  rw [finish] at perm small
  refine ⟨perm,Nat.le_of_mul_le_mul_right (Nat.le_trans small ?_) pos⟩
  rw [Nat.mul_assoc,Nat.two_mul]
  refine Nat.add_le_add (Nat.le_trans a ?_) (Nat.mul_le_mul_right _ (passes n))
  rw [show count (logN n)*D = width (logN n) from sized _]
  exact Nat.le_trans (Nat.le_succ n) (Nat.le_of_lt (log_cover n))

end RangeLIS.Slab

/-!
Cold calls and restoration of the original question order.
-/

namespace RangeLIS.Slab
open Code

open CPU

abbrev Records := List (List Nat × Nat)

variable {n i w k c f : Nat} {p : Expr} {A : List Nat} {Q : List Rect}
  {J : List Entries} {R : Records} {q : Rect}

def edit (A : List Nat) (z : Rect × Nat) := (z.2,lenFor A z.1)

theorem paired (g : Entries) :
    (g.map Prod.snd).zip ((g.map Prod.fst).map (lenFor A)) = g.map (edit A) := by
  induction g with
  | nil => rfl
  | cons z l ih => rw [List.map_cons,List.map_cons,List.map_cons,List.map_cons,List.zip_cons_cons,ih]; rfl

theorem call_lt {Y : List Nat} (run : Call w p n A Q Y f) : f < 2^w := by
  obtain ⟨z,r,j,h⟩ := run.1
  exact (run.2 z r j h).2.2.2.2.2

def Recorded (p : Expr) (k c n : Nat) (A : List Nat) (J : List Entries) (R : Records) :=
  J.length = R.length ∧
  (∀ z ∈ J.zip R, z.1 ≠ [] ∧ z.1.length ≤ size (logN n) ∧ z.2.1.length = z.1.length ∧
    Call (bits k n) p n A (z.1.map Prod.fst) z.2.1 z.2.2) ∧
  (∀ b ∈ R.map Prod.snd, b ≤ c*(n+1)*shortFactor n ∧ b < 2^(bits k n)) ∧
  stores J R = J.flatten.map (edit A)

theorem record (use : Capable p k c) (perm : Permutation n A)
    (short : Q.length ≤ n) (leg : ∀ q ∈ Q, Legal n q)
    (sub : J ⊆ jobs n (size (logN n)) Q) :
    ∃ R, Recorded p k c n A J R := by
  induction J with
  | nil => exact ⟨[],by simp [Recorded,stores]⟩
  | cons g l ih =>
    obtain ⟨ne,small,fit,i,same⟩ := positions (sub (List.mem_cons_self ..)) (width_pos _) short leg
    obtain ⟨bill,run,time⟩ := use perm (Q := g.map Prod.fst) (i := i)
      (by rwa [List.length_map]) (fun q h => (same q h).1)
      (by rwa [List.length_map]) (fun q h => (same q h).2)
    have eq : answers n A (g.map Prod.fst) = (g.map Prod.fst).map (lenFor A) := by
      cases g with
      | nil => contradiction
      | cons => rfl
    rw [eq] at run
    obtain ⟨R,len,rec,paid,edits⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    refine ⟨((g.map Prod.fst).map (lenFor A),bill)::R,?_,?_,?_,?_⟩
    · simp only [List.length_cons,len]
    · intro z hz
      rcases List.mem_cons.mp hz with h|h
      · subst z
        exact ⟨ne,small,by simp,run⟩
      · exact rec z h
    · intro b hb
      rcases List.mem_cons.mp hb with h|h
      · subst b
        exact ⟨time,call_lt run⟩
      · exact paid b h
    · unfold stores at edits ⊢
      simp only [List.zip_cons_cons,List.flatMap_cons,List.flatten_cons,List.map_append,paired,edits]

def write (a : Nat → Nat) (z : Nat × Nat) (i : Nat) := if i = z.1 then z.2 else a i

theorem placed {edits : List (Nat × Nat)} {a : Nat → Nat} {v : Nat}
    (hit : (i,v) ∈ edits ∨ a i = v) (all : ∀ y, (i,y) ∈ edits → y = v) :
    edits.foldl write a i = v := by
  induction edits generalizing a with
  | nil => simpa using hit
  | cons z l ih =>
    rw [List.foldl_cons]
    refine ih ?_ (fun _ h => all _ (List.mem_cons_of_mem _ h))
    by_cases u : i = z.1
    · right
      rw [write,ite_eq_left u]
      exact all _ (by rw [u]; exact List.mem_cons_self ..)
    · rw [write,ite_eq_right u]
      simpa [List.mem_cons,show (i,v) ≠ z from fun e => u (congrArg Prod.fst e)] using hit

theorem restored {edits : List (Nat × Nat)}
    (cert : edits.Perm (Q.zipIdx.map (edit A))) (h : Q[i]? = some q) :
    (scatter Q.length edits)[i]? = some (lenFor A q) := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  have mem : (q,i) ∈ Q.zipIdx := List.mem_iff_getElem?.mpr
    ⟨i,by rw [List.getElem?_zipIdx,h]; simp⟩
  unfold scatter
  dsimp only
  rw [List.getElem?_map,List.getElem?_range lt,Option.map_some]
  apply congrArg some
  apply placed
  · exact .inl (cert.mem_iff.mpr (List.mem_map_of_mem (f := edit A) mem))
  · intro y hy
    obtain ⟨⟨z,j⟩,hz,eq⟩ := List.mem_map.mp (cert.mem_iff.mp hy)
    simp only [edit,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    rw [(List.mem_zipIdx hz).2.2,(List.mem_zipIdx mem).2.2]

end RangeLIS.Slab

/-!
Total charges, maximum simultaneous storage, and the ordered offline answer.
-/

namespace RangeLIS.Slab
open Code

open CPU

variable {n k w c first r t : Nat} {bills : List Nat}
  {p : Expr} {A : List Nat} {Q : List Rect}

theorem accounting (start : first ≤ r) (fits : first < 2^w)
    (ok : ∀ b ∈ bills, b ≤ r ∧ b < 2^w) :
    bills.sum ≤ bills.length*r ∧ bills.foldl max first ≤ r ∧ bills.foldl max first < 2^w := by
  induction bills generalizing first with
  | nil => exact ⟨by simp,start,fits⟩
  | cons b l ih =>
    have a := ok _ (List.mem_cons_self ..)
    have h := ih (first := max first b) (by omega) (by omega)
      (fun _ h => ok _ (List.mem_cons_of_mem _ h))
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,List.foldl_cons]
    exact ⟨by omega,h.2⟩

def constant (c : Nat) := (256+3*c)*64

theorem positive (c : Nat) : 0 < constant c := by unfold constant; omega
theorem larger (c : Nat) : c ≤ constant c := by unfold constant; omega

theorem total (start : first ≤ c*(n+1)*shortFactor n)
    (many : t ≤ 2*count (logN n)) (add : r ≤ t*(c*(n+1)*shortFactor n)) :
    256*(n+1)*(n/size (logN n)+1) + first + r ≤ constant c*(n+1)*setupFactor .batch n := by
  let B := count (logN n)
  let V := (n+1)*shortFactor n
  let X := B*V
  have u : 0 < B := width_pos _
  have v : n+1 ≤ V := Nat.le_mul_of_pos_right _ (cube_pos n)
  have scan : 256*(n+1)*(n/size (logN n)+1) ≤ 256*X := by
    have a := Nat.mul_le_mul (Nat.mul_le_mul_left 256 v) (passes n)
    rw [Nat.mul_right_comm 256 V,Nat.mul_assoc 256 (count (logN n))] at a
    exact a
  have one : first ≤ c*X := by
    rw [Nat.mul_assoc] at start
    exact Nat.le_trans start (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ u))
  have more : r ≤ 2*(c*X) := by
    have a := Nat.le_trans add (Nat.mul_le_mul_right _ many)
    rw [Nat.mul_assoc c,Nat.mul_assoc 2,Nat.mul_left_comm (count (logN n)) c] at a
    exact a
  have all : 256*(n+1)*(n/size (logN n)+1)+first+r ≤ (256+3*c)*X := by
    rw [Nat.add_mul,Nat.mul_assoc 3]
    omega
  apply Nat.le_trans all
  unfold constant X B V
  rw [Nat.mul_left_comm (count (logN n)),Nat.mul_assoc ((256+3*c)*64),
    Nat.mul_assoc (256+3*c),Nat.mul_left_comm 64]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (count_price n))

theorem sweep (ready : Capable p k c) (d : Nat) (perm : Permutation n A)
    (short : Q.length ≤ n) (leg : ∀ q ∈ Q, Legal n q) :
    SweepLaw (bits k n) p n A Q
      (constant c*(n+1)*setupFactor .batch n) (constant c*(n+1)*(logN n+2)^3)
      d ((constant c^d*penalty d+1)*(n+1)^(d+1)) := by
  let D := size (logN n)
  let J := jobs n D Q
  obtain ⟨first,widthCall,start⟩ := ready (i := 0) (Q := []) perm
    (Nat.zero_le _) (by simp) (Nat.zero_le _) (by simp)
  obtain ⟨cover,many⟩ := coverage short leg
  obtain ⟨R,len,runs,paid,storesEq⟩ := record (J := J) ready perm short leg (fun _ h => h)
  obtain ⟨sum,peak,lt⟩ := accounting start (call_lt widthCall) paid
  rw [List.length_map,←len] at sum
  have time := total start many sum
  have fits : D < 2^bits k n := Nat.lt_of_le_of_lt (size_le _)
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by unfold bits; omega))
  have cap := Nat.le_trans peak (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (larger c)))
  refine ⟨D,first,R,width_pos _,fits,widthCall,cover,len,runs,time,?_,cap,lt,?_,?_⟩
  · exact Nat.le_trans (total_subpower time d (fun _ e => by cases e))
      (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · simp [scatter]
  · intro i q hit
    have ordered : (stores J R).Perm (Q.zipIdx.map (edit A)) := by
      rw [storesEq]
      exact cover.map _
    exact ⟨_,restored ordered hit,exact_box (leg _ (List.mem_of_getElem? hit)) A⟩

end RangeLIS.Slab
