module

public import RangeLIS.Algorithms
public import RangeLIS.Translation

@[expose] public section

/-!
Stream conversion, dictionary tuning, and complete word executions.
-/

/-!
The external tape consists of n, the query count, the n permutation
values, then four words per query in left, right, bottom, top order.
-/

namespace RangeLIS.CPU

/-- The four input words of a single closed rectangle in l, r, a, b order. -/
def rectWords (q : Rect) := [q.l,q.r,q.a,q.b]

/-- Read the size and query count, then the permutation and rectangles. -/
def tape (n : Nat) (A : List Nat) (Q : List Rect) :=
  n :: Q.length :: (A ++ Q.flatMap rectWords)

def rectValue (q : Rect) :=
  V.pair (.pair (.num q.l) (.num q.r)) (.pair (.num q.a) (.num q.b))

def readRect := joinWords (joinWords readWord readWord) (joinWords readWord readWord)
def moreItems := Expr.bind (.two .sub (.slot 1) (.val 1)) .again
def readMany (item : Expr) := Expr.test (.slot 0) (joinWords item moreItems) (.val 0)
def asList (item : Expr) (i : Nat) :=
  Expr.bind (.slot i) (.scope (readMany item) .again)

def collect := joinWords (numeric (.slot 2)) (joinWords (asList readWord 3) (asList readRect 2))

def linked {α : Type} (v : α → V) : List α → V
  | [] => .num 0
  | a::A => .pair (v a) (linked v A)

variable {w n cap i d : Nat} {q : Rect} {l : List Nat} {A : List Nat} {Q : List Rect}
  {f p : Expr} {α : Type} {items : List α} {raw : α → List Nat} {v : α → V}

theorem read_rect (w : Nat) (ok : Legal n q) (f : Expr) (l : List Nat) :
    Receive w (limit n) f readRect l (rectWords q) (rectValue q) 7 := by
  have a : ∀ x, x ≤ n → x ≤ limit n := by unfold limit; intro; omega
  unfold Legal at ok
  exact ((receive_word w (a q.l (by omega)) f l).join
    (fun _ => receive_word w (a q.r (by omega)) f _)).join fun _ =>
      (receive_word w (a q.a (by omega)) f _).join (fun _ => receive_word w (a q.b (by omega)) f _)

theorem read_many
    (each : ∀ a ∈ items, ∀ l, Receive w cap (readMany p) p l (raw a) (v a) d)
    (fit : items.length < 2^w) (l : List Nat) :
    Receive w cap (readMany p) (readMany p) (items.length::l)
      (items.flatMap raw) (linked v items) (items.length*(d+3)+2) := by
  induction items generalizing l with
  | nil =>
    rw [List.length_nil,Nat.zero_mul,List.flatMap_nil,linked]
    apply (receive_zero w cap (readMany p) (0::l)).wrap
    intro s t z _ h
    exact ((Pay.slot (l := 0::l) 0).no h).weaken (by omega)
  | cons a A ih =>
    rw [List.length_cons] at fit ⊢
    rw [List.flatMap_cons,linked,Nat.succ_mul]
    let l₀ := (A.length+1)::l
    have h := each a (List.mem_cons_self ..) l₀
    have rest : ∀ u, Receive w cap (readMany p) moreItems (u::l₀)
        (A.flatMap raw) (linked v A) (A.length*(d+3)+2+1) := by
      intro u
      have b := ih (fun j hj => each j (List.mem_cons_of_mem _ hj)) (by omega) (u::l₀)
      apply b.wrap
      intro s t z _ k
      have f : Pay w (readMany p) (.two .sub (.slot 1) (.val 1)) (u::l₀) s A.length s 3 :=
        (Pay.slot 1).two (Pay.val (by omega : 1 < 2^w)) .sub (show A.length < 2^w by omega)
      exact (f.bind k.again).weaken (by omega)
    have pair := h.join rest
    rw [show A.length*(d+3)+(d+3)+2 = d+(A.length*(d+3)+2+1)+1+1 by omega]
    apply pair.wrap
    intro s t z _ r
    exact ((Pay.slot (l := l₀) 0).yes (Nat.succ_ne_zero _) r).weaken (by omega)

theorem read_list
    (each : ∀ a ∈ items, ∀ l, Receive w cap (readMany p) p l (raw a) (v a) d)
    (fit : items.length < 2^w) (e : l[i]?.getD 0 = items.length) (f : Expr) :
    Receive w cap f (asList p i) l (items.flatMap raw) (linked v items)
      (items.length*(d+3)+3) := by
  apply (read_many each fit l).wrap
  intro s t z _ r
  exact (((Pay.slot i).out e).bind r.again.scope).weaken (by omega)

theorem packed_list (A : List Nat) :
    A.flatMap (fun a => [a]) = A ∧ linked V.num A = pack A := by
  induction A <;> simp [linked,pack, *]

theorem packed_queries (Q : List Rect) : linked rectValue Q = packQ Q := by
  induction Q <;> simp [linked,packQ,rectValue, *]

def collectUnits (n m : Nat) := 1+((n*4+3)+(m*10+3)+1)+1

theorem collect_read (hp : 4 ≤ w) (a : Permutation n A) (b : ∀ q ∈ Q, Legal n q)
    (nfit : 2*n < 2^w) (mfit : Q.length < 2^w) (f : Expr) (l : List Nat) :
    Receive w (limit n) f collect (Q.length::limit n::n::l) (A++Q.flatMap rectWords)
      (input n A Q) (collectUnits n Q.length) := by
  let args := Q.length::limit n::n::l
  have first : Receive w (limit n) f (numeric (.slot 2)) args [] (.num n) 1 := by
    apply Receive.literal (by unfold limit; omega)
    intro s
    exact ((Pay.slot (l := args) (w := w) (f := f) (s := s) 2).numeric hp nfit).weaken (by decide)
  have word : ∀ u, Receive w (limit n) f (asList readWord 3) (u::args) A (pack A) (n*4+3) := by
    intro u
    have all : ∀ z ∈ A, ∀ l, Receive w (limit n) (readMany readWord) readWord l [z] (.num z) 1 :=
      fun z hz l => receive_word w (by have := (a.bounded _ hz).2; unfold limit; omega) _ l
    have k := read_list (v := V.num) (raw := fun z => [z]) (l := u::args) (i := 3) all
      (by rw [a.size]; omega) (by rw [a.size]; rfl) f
    rw [(packed_list A).1,(packed_list A).2,a.size] at k
    exact k
  have qs : ∀ u v, Receive w (limit n) f (asList readRect 2) (v::u::args)
      (Q.flatMap rectWords) (packQ Q) (Q.length*10+3) := by
    intro u v
    have k := read_list (v := rectValue) (raw := rectWords) (l := v::u::args)
      (p := readRect) (i := 2) (d := 7) (fun a h l => read_rect w (b a h) _ l) mfit rfl f
    rw [packed_queries] at k
    exact k
  exact first.join (fun u => (word u).join (qs u))

end RangeLIS.CPU

/-! Compute the radix from the input size in the program itself. Use
one bit except in the wide index, where half the main branching
exponent is available for dictionary fanout. -/

namespace RangeLIS

def radixBits (mode : Setting) (H : Nat) :=
  match mode with
  | .wide s => H/wideLimit s H/2+1
  | _ => 1

def fanout (mode : Setting) (n : Nat) := width (radixBits mode (logN n))

theorem fanout_pos (mode : Setting) (n : Nat) : 0 < fanout mode n := Nat.pow_pos (by decide)

namespace CPU

def levels (w e : Nat) := (w-1)/e+1
def plan (mode : Setting) (w n : Nat) : Radix :=
  ⟨fanout mode n,levels w (radixBits mode (logN n))⟩

variable {n H w e : Nat} {s : State} {p f : Expr} {l : List Nat} {mode : Setting}

theorem radixBits_bounds (mode : Setting) (H : Nat) : 0 < radixBits mode H ∧ radixBits mode H ≤ H+1 := by
  cases mode with
  | wide s =>
    have := Nat.div_le_self H (wideLimit s H)
    exact ⟨Nat.succ_pos _,by simp only [radixBits]; omega⟩
  | _ => exact ⟨Nat.succ_pos _,by simp only [radixBits]; omega⟩

theorem levels_short (pos : 0 < w) (e : Nat) : levels w e ≤ w := by
  have := Nat.div_le_self (w-1) e
  unfold levels
  omega

theorem plan_ok (mode : Setting) (hi : logN n+1 < w) : Format w (plan mode w n) := by
  obtain ⟨a,b⟩ := radixBits_bounds mode (logN n)
  have c := Nat.lt_mul_div_succ (w-1) a
  refine ⟨fanout_pos .., Nat.pow_lt_pow_right (by decide : 1 < 2)
    (by omega : radixBits mode (logN n) < w), ?_, levels_short (by omega) _⟩
  change 2^w ≤ (2^radixBits mode (logN n))^levels w (radixBits mode (logN n))
  rw [←Nat.pow_mul,levels]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Compute the least exponent whose power of two exceeds the given
threshold, doubling from 1. -/
def heightBody : Expr :=
  .test (.two .lt (.slot 1) (.slot 0)) (.val 0)
    (.two .add (.val 1) (.bind (.slot 1) (.bind (.two .add (.slot 1) (.slot 1)) .again)))

def heightCode (p : Expr) : Expr :=
  .bind (.two .add p (.val 1)) (.bind (.val 1) (.scope heightBody .again))

theorem height_loop {h : Nat} (sz : 2*(n+1) < 2^w) (le : h ≤ logN n) (s : State) (l : List Nat) :
    Pay w heightBody heightBody (width h::(n+1)::l) s (logN n-h) s (16*(logN n-h)+5) := by
  let L := width h::(n+1)::l
  have one : 1 < 2^w := by omega
  have cmp : Pay w heightBody (.two .lt (.slot 1) (.slot 0)) L s
      (if n+1 < width h then 1 else 0) s 3 :=
    (Pay.slot 1).two (Pay.slot 0) .lt
      (show (if n+1 < width h then 1 else 0) < 2^w by split <;> omega)
  rcases Nat.lt_or_eq_of_le le with lt|eq
  · have lo : width h ≤ n+1 := by
      exact Nat.le_trans (width_mono (by unfold logN at lt; omega : h ≤ (n+1).log2))
        (Nat.log2_self_le (by omega))
    have dbl : Pay w heightBody (.two .add (.slot 1) (.slot 1)) ((n+1)::L)
        s (width (h+1)) s 3 := by
      rw [width_next]
      exact (Pay.slot 1).two (Pay.slot 1) .add (show width h + width h < 2^w by omega)
    have prev := height_loop sz (show h+1 ≤ logN n from lt) s L
    have step := (Pay.slot (l := L) 1).bind (dbl.bind prev.again)
    have cnt := log_below n
    have a := (Pay.val one).two step .add (show 1+(logN n-(h+1)) < 2^w by omega)
    exact ((cmp.out (show (if n+1 < width h then 1 else 0) = 0 by split <;> omega)).no
      (a.out (show 1+(logN n-(h+1)) = logN n-h by omega))).weaken (by omega)
  · subst h
    rw [Nat.sub_self]
    exact (cmp.out (show (if n+1 < width (logN n) then 1 else 0) = 1 by have := log_cover n; split <;> omega)).yes (by decide) Pay.zero
termination_by logN n-h

theorem height_code {i : Nat} (a : Pay w f p l s n s i) (sz : 2*(n+1) < 2^w) :
    Pay w f (heightCode p) l s (logN n) s (i+16*logN n+16) := by
  have one : 1 < 2^w := by omega
  have next := a.two (Pay.val one) .add (show n+1 < 2^w by omega)
  have u := height_loop sz (Nat.zero_le _) s l
  rw [Nat.sub_zero] at u
  exact (next.bind ((Pay.val one).bind u.again.scope)).weaken (by omega)

end CPU
end RangeLIS

namespace RangeLIS.CPU

variable {n H w e : Nat} {s : State} {p f : Expr} {l : List Nat} {mode : Setting}

def iterBody : Expr :=
  .test (.two .lt (.slot 0) (.val 4)) (.val 0)
    (.two .add (.val 1) (.bind (heightCode (.slot 0)) .again))

theorem iter_loop {H : Nat} (sz : 2*(H+1) < 2^w) (four : 4 < 2^w) (s : State) (l : List Nat) :
    Pay w iterBody iterBody (H::l) s (logStar H) s (80*H+5) := by
  have cmp : Pay w iterBody (.two .lt (.slot 0) (.val 4)) (H::l) s
      (if H < 4 then 1 else 0) s 3 :=
    (Pay.slot 0).two (Pay.val four) .lt (show (if H < 4 then 1 else 0) < 2^w by split <;> omega)
  by_cases h : H < 4
  · rw [star_low h]
    exact ((cmp.out (ite_eq_left h)).yes (by decide) Pay.zero).weaken (by omega)
  · have := log_half (by omega : 4 ≤ H)
    have ok := star_small (logN H)
    have step := height_code (Pay.slot (w := w) (l := H::l) (s := s) (f := iterBody) 0) sz
    have sub := iter_loop (H := logN H) (by omega) four s (H::l)
    have add := (Pay.val (by omega : 1 < 2^w)).two (step.bind sub.again) .add
      (show 1+logStar (logN H) < 2^w by omega)
    rw [star_high (by omega)]
    exact ((cmp.out (ite_eq_right h)).no (add.out (Nat.add_comm 1 _))).weaken (by simp only [List.getElem?_cons_zero,Option.getD_some]; omega)
termination_by H

/-- Use one level per cap bit. Stop on a zero or a one, so even
a large fixed cap has small execution cost on tiny inputs. -/
def clipExpr : Nat → Expr
  | 0 => .two .min (.slot 0) (.val 1)
  | r+1 => .test (.two .lt (.slot 0) (.val 2)) (.slot 0)
      (.two .min (.slot 0)
        (.two .mul (.val 2)
          (.bind (.two .div (.two .add (.slot 0) (.val 1)) (.val 2)) (clipExpr r))))

theorem clip_expr (r J : Nat) (sz : 2*(J+1) < 2^w) (f : Expr) (s : State) (l : List Nat) :
    Pay w f (clipExpr r) (J::l) s (min J (2^r)) s (20*J+5) := by
  have t : Pay w f (.slot 0) (J::l) s J s 1 := Pay.slot 0
  have one : 1 < 2^w := by omega
  have two : 2 < 2^w := by omega
  induction r generalizing J l with
  | zero => exact (t.two (Pay.val one) .min (show min J 1 < 2^w by omega)).weaken (by omega)
  | succ r ih =>
    have cmp := t.two (Pay.val two) .lt (show (if J < 2 then 1 else 0) < 2^w by split <;> omega)
    by_cases h : J < 2
    · have := Nat.pow_pos (n := r+1) (by decide : 0 < 2)
      exact ((cmp.out (ite_eq_left h)).yes (by decide) (t.out (by omega))).weaken (by omega)
    · have add := t.two (Pay.val one) .add (show J+1 < 2^w by omega)
      have q := add.two (Pay.val two) .div (show (J+1)/2 < 2^w by omega)
      have v := ih ((J+1)/2) (by omega) (J::l) (Pay.slot 0)
      have a := (Pay.val two).two (q.bind v) .mul (show 2*min ((J+1)/2) (2^r) < 2^w by omega)
      have b := t.two a .min (show min J (2*min ((J+1)/2) (2^r)) < 2^w by omega)
      exact ((cmp.out (ite_eq_right h)).no (b.out
        (show min J (2*min ((J+1)/2) (2^r)) = min J (2^(r+1)) by rw [Nat.pow_succ]; omega))).weaken (by omega)

def limitCode (s : Schedule) : Expr :=
  let j := heightCode (heightCode (.slot 0))
  match s with
  | .regular => j
  | .limited r => .bind j (clipExpr (r+2))
  | .star => .two .min j
      (.two .max (.val 4) (.two .div (heightCode (.scope iterBody .again)) (.val 5)))

theorem limit_code (sched : Schedule) (sz : 8*(H+1) < 2^w) (f : Expr) (s : State) (l : List Nat) :
    Pay w f (limitCode sched) (H::l) s (wideLimit sched H) s (128*H+135) := by
  have b := log_below H
  have c := log_below (logN H)
  have z := star_small H
  have d := log_below (logStar H)
  have t : Pay w f (.slot 0) (H::l) s H s 1 := Pay.slot 0
  have second := height_code t (show 2*(H+1) < 2^w by omega)
  have third := height_code second (show 2*(logN H+1) < 2^w by omega)
  cases sched with
  | limited r =>
    have clipped := clip_expr (r+2) (logN (logN H)) (w := w) (by omega) f s (H::l)
    exact (third.bind clipped).weaken (by omega)
  | regular => exact third.weaken (by omega)
  | star =>
    have part := iter_loop (w := w) (H := H) (by omega) (by omega) s l
    have rank := height_code (part.again.scope (f := f)) (by omega)
    have piece := rank.two (Pay.val (by omega : 5 < 2^w)) .div
      (show logN (logStar H)/5 < 2^w by omega)
    have term := (Pay.val (by omega : 4 < 2^w)).two piece .max
      (show max 4 (logN (logStar H)/5) < 2^w by omega)
    have ans := third.two term .min (show min (logN (logN H)) (max 4 (logN (logStar H)/5)) < 2^w by omega)
    exact ans.weaken (by omega)

def radixCode (mode : Setting) : Expr :=
  match mode with
  | .wide sched =>
    .bind (heightCode (.slot 0))
      (.two .add (.two .div (.two .div (.slot 0) (limitCode sched)) (.val 2)) (.val 1))
  | _ => .val 1

theorem radix_code (mode : Setting) (sz : 16*(n+1) < 2^w) (f : Expr) (s : State) (l : List Nat) :
    Pay w f (radixCode mode) (n::l) s (radixBits mode (logN n)) s (310*(n+1)) := by
  have one : 1 < 2^w := by omega
  have a := log_below n
  cases mode with
  | wide sched =>
    let H := logN n
    let L := H::n::l
    have first := height_code (Pay.slot (w := w) (l := n::l) (s := s) (f := f) 0)
      (show 2*(n+1) < 2^w by omega)
    have hi : H ≤ n+1 := a
    have t := Pay.slot (w := w) (l := L) (s := s) (f := f) 0
    have m := limit_code sched (w := w) (H := H) (by omega) f s (n::l)
    have d := Nat.div_le_self H (wideLimit sched H)
    have part := t.two m .div (show H/wideLimit sched H < 2^w by omega)
    have gap := part.two (Pay.val (by omega : 2 < 2^w)) .div
      (show H/wideLimit sched H/2 < 2^w by omega)
    have done := gap.two (Pay.val one) .add (show H/wideLimit sched H/2+1 < 2^w by omega)
    exact (first.bind done).weaken (by simp only [H,List.getElem?_cons_zero,Option.getD_some]; omega)
  | _ => exact (Pay.val one).weaken (by omega)

def powerBody : Expr :=
  .test (.slot 0) (.two .mul (.val 2) (.bind (.two .sub (.slot 0) (.val 1)) .again)) (.val 1)

theorem power_loop (hp : 4 ≤ w) (fit : width e < 2^w) (s : State) (l : List Nat) :
    Pay w powerBody powerBody (e::l) s (width e) s (10*e+3) := by
  have two := (words hp).1
  have one : 1 < 2^w := by omega
  induction e generalizing l with
  | zero => exact (Pay.slot 0).no (Pay.val one)
  | succ e ih =>
    have step : Pay w powerBody (.two .sub (.slot 0) (.val 1)) ((e+1)::l) s e s 3 :=
      (Pay.slot 0).two (Pay.val one) .sub
        (show e+1-1 < 2^w by have : e+1 < width (e+1) := Nat.lt_two_pow_self; omega)
    have z := ih (Nat.lt_of_le_of_lt (width_mono (Nat.le_succ _)) fit) ((e+1)::l)
    have v : 2*width e = width (e+1) := by rw [Nat.two_mul,width_next]
    have a := (Pay.val two).two (step.bind z.again) .mul
      (show 2*width e < 2^w by rwa [v])
    exact ((Pay.slot (l := (e+1)::l) 0).yes (Nat.succ_ne_zero e) (a.out v)).weaken (by omega)

def roundCode : Expr :=
  .two .mul (.val 2) (.two .add (.two .div (.two .sub .width (.val 1)) (.slot 0)) (.val 1))

theorem round_code (hp : 4 ≤ w) (e : Nat) (s : State) (f : Expr) (l : List Nat) :
    Pay w f roundCode (e::l) s (2*levels w e) s 9 := by
  have ht := words hp
  have a := levels_short (by omega : 0 < w) e
  have one := Pay.val (w := w) (l := e::l) (s := s) (f := f) (by omega : 1 < 2^w)
  have u := Pay.width.two one .sub (show w-1 < 2^w by omega)
  have v := u.two (Pay.slot 0) .div (show (w-1)/e < 2^w by have := Nat.div_le_self (w-1) e; omega)
  have z := v.two one .add (show levels w e < 2^w by omega)
  exact (Pay.val ht.1).two z .mul (show 2*levels w e < 2^w by omega)

def configure (mode : Setting) : Expr :=
  .bind (radixCode mode) (.two .configure (.scope powerBody .again) roundCode)

def configured (R : Radix) (s : State) := {s with b := s.b.setup R.base (2*R.depth)}

theorem configure_run (mode : Setting) (hp : 4 ≤ w) (sz : 16*(n+1) < 2^w)
    (fmt : Format w (plan mode w n)) (f : Expr) (s : State) (l : List Nat) :
    Pay w f (configure mode) (n::l) s 0 (configured (plan mode w n) s) (360*(n+1)) := by
  let e := radixBits mode (logN n)
  have code := radix_code mode sz f s l
  have nxt := power_loop (e := e) hp fmt.small s (n::l)
  have part := nxt.again.scope (f := f)
  have run := part.two (round_code hp e s f (n::l)) .configure (show 0 < 2^w by omega)
  have := (radixBits_bounds mode (logN n)).2
  have := log_below n
  exact (code.bind run).weaken (by unfold e; omega)

end RangeLIS.CPU

/-! A cold run starts with empty arrays, zero registers and the displayed
raw tape. Load both size words before decoding the two lists. -/

namespace RangeLIS.CPU
open RAM RAM.Store Expr

def setNumber := one (.put .r3) .take
def setLimit := one (.put .r2) (two .mul (val 1024) (two .add (slot 0) (val 1)))
def getSize (mode : Setting) := bind setNumber (bind (configure mode) (.slot 1))
def intake (mode : Setting) := bind (getSize mode) (bind setLimit (bind .take collect))

variable {w n i : Nat} {L : List Code} {A : List Nat} {Q : List Rect}

theorem intake_run {mode : Setting} (fmt : Format w (plan mode w n)) (cfg : Config w (limit n) L) (perm : Permutation n A) (size : Q.length ≤ n)
    (legal : ∀ q ∈ Q, Legal n q) (room : Room w (limit n) (20*(n+1)))
    (space : gas (plan mode w n).depth (20*(n+1)) < 2^w) (f : Expr) :
    ∃ S s a, Agrees w (limit n) L S blank ∧ Ref w (limit n) S (input n A Q) a ∧
      S.size ≤ 20*(n+1) ∧ Image w (plan mode w n) S s ∧ extra s = (limit n,n,0,[],[]) ∧
      Pay w f (intake mode) [] (start (tape n A Q)) a.key s (gas (plan mode w n).depth (20*(n+1))) := by
  let data := A++Q.flatMap rectWords
  let s := start (tape n A Q)
  let r := ({s with tape := Q.length::data} : State).set .r3 n
  let t := configured (plan mode w n) r
  let u := t.set .r2 (limit n)
  let z := {u with tape := data}
  have wide := room
  unfold Room limit at wide
  have takeN : Pay w f setNumber [] s n r 2 :=
    (Pay.take (s := s) (x := n) (xs := Q.length::data) (l := []) (f := f) rfl
      (by omega : n < 2^w)).one (.put .r3)
  have setup := configure_run mode cfg.four (by omega) fmt f r []
  have initN : Pay w f (getSize mode) [] s n t (360*(n+1)+5) :=
    (takeN.bind (setup.bind (Pay.slot 1))).weaken (by omega)
  have next : Pay w f (two .add (slot 0) (val 1)) [n] t (n+1) t 3 :=
    (Pay.slot 0).two (Pay.val (by omega : 1 < 2^w)) .add (show n+1 < 2^w by omega)
  have upper : Pay w f (two .mul (val 1024) (two .add (slot 0) (val 1))) [n] t (limit n) t 5 :=
    (Pay.val (by omega : 1024 < 2^w)).two next .mul (show 1024*(n+1) < 2^w by omega)
  have lim : Pay w f setLimit [n] t (limit n) u 6 := upper.one (.put .r2)
  have takeM : Pay w f .take [limit n,n] u Q.length z 1 :=
    Pay.take (xs := data) rfl (by omega)
  have ind := image_start fmt (tape n A Q)
  have IZ : Image w (plan mode w n) init z := ind.move rfl rfl rfl rfl
  have small : collectUnits n Q.length+(n+1) ≤ 20*(n+1) := by unfold collectUnits; omega
  have credit := gas_mono (plan mode w n).depth small
  rw [gas_add] at credit
  have first := collect_read cfg.four perm legal (by omega) (by omega) f []
  have r : z.tape = (A++Q.flatMap rectWords)++[] := by rw [List.append_nil]
  obtain ⟨S,o,a,d,_,ref,le,img,e,y⟩ := first cfg (Agrees.init ..) IZ r
    (room.more (by change 0+_ ≤ _; omega)) (by change 0+_ < _; omega)
  have overhead : (n+1)*500 ≤ gas (plan mode w n).depth (n+1) :=
    Nat.mul_le_mul_left _ (by have := tick_low (plan mode w n).depth; omega)
  change S.size ≤ 0+_ at le
  exact ⟨S,o,a,d,ref,by omega,img,e,(initN.bind (lim.bind (takeM.bind y))).weaken (by omega)⟩

def drainBody :=
  test (oddAt 0)
    (bind (one .emit (two .div (leftAt 0) (val 2))) (bind (rightAt 1) .again)) (val 0)

def drain := scope drainBody .again

variable {D : Radix} {S : Store} {s : State} {a : Handle} {cap : Nat}

theorem drain_run (hp : 4 ≤ w) (ok : Links w cap S) (room : Room w cap S.size)
    (im : Image w D S s) (ref : Ref w cap S (pack A) a) (l : List Nat) :
    Pay w drainBody drainBody (a.key::l) s 0 {s with out := A.reverse++s.out}
      (40*(A.length+1)) := by
  induction A generalizing a s l with
  | nil =>
    rw [pack] at ref
    cases ref
    have t := tag_run (l := 0::l) (a := .num 0) (i := 0) hp rfl s drainBody
    exact Pay.weaken (t.no Pay.zero) (by simp)
  | cons x A ih =>
    rw [pack] at ref
    cases ref with
    | @pair _ _ h b i left right atIndex =>
      cases left with
      | num hx =>
        let p := Handle.ptr i
        let u := {s with out := x::s.out}
        obtain ⟨hi,v,w'⟩ := ok.fields _ _ _ atIndex
        have read := fields_run (l := p.key::l) (i := 0) (a := p) hp im room hi rfl drainBody
        have read' := fields_run (l := x::p.key::l) (i := 1) (a := p)
          hp (im.move (t := u) rfl rfl rfl rfl) room hi rfl drainBody
        have first := read.1
        have last := read'.2
        simp only [p,deref,v,w',Handle.key] at first last
        have fits : x < 2^w := by unfold Room at room; omega
        have num := (first.two (Pay.val (words hp).1) .div (show 2*x/2 < 2^w by omega)).out
          (show 2*x/2=x by omega)
        have emit : Pay w drainBody (one .emit (two .div (leftAt 0) (val 2))) (p.key::l) s x u 13 :=
          num.one .emit
        have tail := ih (im.move (t := u) rfl rfl rfl rfl) right (x::p.key::l)
        have tag := tag_run (l := p.key::l) (i := 0) (a := p) hp rfl s drainBody
        rw [List.reverse_cons,List.append_assoc,List.singleton_append]
        exact Pay.weaken (tag.yes (Nat.succ_ne_zero 0) (emit.bind (last.bind tail.again)))
          (by rw [List.length_cons]; omega)

end RangeLIS.CPU

/-! Assemble both cold programs, including ordered output for a batch
and retention of the permutation handle for the static index. -/

namespace RangeLIS.CPU
open RAM RAM.Store Expr

structure Allows (mode : Setting) (w n : Nat) (L : List Code) (i : Nat) : Prop where
  fmt : Format w (plan mode w n)
  cfg : Config w (limit n) L
  room : Room w (limit n) (64*(n+1)+i)
  bank : gas (plan mode w n).depth (64*(n+1)+i) < 2^w

def batch (p : Code) :=
  bind (intake .batch) (bind (entry (listing p) p) drain)

def retain := one (.put .r4) (bind (rightAt 0) (leftAt 0))
def prepare (mode : Setting) (p q : Code) :=
  bind (intake mode) (bind retain (bind (slot 1) (entry (listing (.fork p q)) p)))

variable {mode : Setting} {w n i : Nat} {p q : Code} {A Y : List Nat} {Q : List Rect} {m : Cache} {L : List Code}

theorem cold_bound (perm : Permutation n A) (size : Q.length ≤ n) (legal : ∀ q ∈ Q, Legal n q)
    (fit : Allows .batch w n (listing p) i) (len : Y.length ≤ n+1)
    (run : Run (limit n) p p (input n A Q) blank (pack Y) m i) (f : Expr) :
    ∃ t, t.b.base = fanout .batch n ∧ t.tape = [] ∧ t.out = Y.reverse ∧
      Pay w f (batch p) [] (start (tape n A Q)) 0 t (gas (plan .batch w n).depth (40*(n+1)+i)) := by
  have reserve := Nat.lt_of_le_of_lt
    (gas_mono (plan .batch w n).depth (show 20*(n+1)+i ≤ 64*(n+1)+i by omega)) fit.bank
  rw [gas_add] at reserve
  obtain ⟨S,s,a,v,r,ls,im,e,load⟩ := intake_run fit.fmt fit.cfg perm size legal
    (fit.room.more (by omega)) (by omega) f
  have := load.usage
  change s.b.size ≤ 0+_ at this
  have book : InBook (listing p) p := List.Subset.refl _
  obtain ⟨b,T,u,h,_,ref,lt,img,same,call⟩ := translate run fit.cfg book book v
    (fit.room.more (by omega)) r im (congrArg Prod.fst e) (by omega) []
  have io := same.trans e
  simp only [extra,Prod.mk.injEq] at io
  have out := drain_run fit.cfg.four h.ok (fit.room.more (by omega)) img ref [a.key]
  refine ⟨{u with out := Y.reverse++u.out},img.geom.base,io.2.2.2.1,by simp [io.2.2.2.2],?_⟩
  have middle : Pay w f (entry (listing p) p) [a.key] s b.key u (gas (plan .batch w n).depth i+1) := call.scope
  have final : Pay w f drain [b.key,a.key] u 0 {u with out := Y.reverse++u.out}
      (40*(Y.length+1)+2) := out.again.scope
  refine (load.bind (middle.bind final)).weaken ?_
  rw [gas_add,show 40*(n+1)=20*(n+1)+20*(n+1) by omega,gas_add]
  have upper : 100*(20*(n+1)) ≤ gas (plan .batch w n).depth (20*(n+1)) := by
    rw [gas,Nat.mul_comm 100]
    exact Nat.mul_le_mul_left _ (by have := tick_low (plan .batch w n).depth; omega)
  omega

theorem cold (perm : Permutation n A) (size : Q.length ≤ n) (legal : ∀ q ∈ Q, Legal n q)
    (fit : Allows .batch w n (listing p) i) (len : Y.length = Q.length)
    (run : Run (limit n) p p (input n A Q) blank (pack Y) m i) (f : Expr) :
    ∃ t, t.b.base = fanout .batch n ∧ t.tape = [] ∧ t.out = Y.reverse ∧
      Pay w f (batch p) [] (start (tape n A Q)) 0 t (gas (plan .batch w n).depth (40*(n+1)+i)) :=
  cold_bound perm size legal fit (by omega) run f

def Ready (mode : Setting) (w n : Nat) (L : List Code) (A : List Nat) (m : Cache) (i : Nat) (s : State) :=
  ∃ S a, Agrees w (limit n) L S m ∧ Image w (plan mode w n) S s ∧ Ref w (limit n) S (pack A) a ∧
    extra s = (limit n,n,a.key,[],[]) ∧
    S.size ≤ 20*(n+1)+i ∧ s.b.size ≤ gas (plan mode w n).depth (20*(n+1)+i+1)

theorem prepare_run (perm : Permutation n A) (fit : Allows mode w n (listing (.fork p q)) i)
    (run : Run (limit n) p p (input n A []) blank (.num 0) m i) (f : Expr) :
    ∃ t, Ready mode w n (listing (.fork p q)) A m i t ∧
      Pay w f (prepare mode p q) [] (start (tape n A [])) 0 t (gas (plan mode w n).depth (20*(n+1)+i+1)) := by
  let L := listing (.fork p q)
  have reserve := Nat.lt_of_le_of_lt
    (gas_mono (plan mode w n).depth (show 20*(n+1)+i ≤ 64*(n+1)+i by omega)) fit.bank
  rw [gas_add] at reserve
  obtain ⟨S,s,a,v,r,ls,im,e,load⟩ := intake_run (Q := []) fit.fmt fit.cfg perm (by simp) (by simp)
    (fit.room.more (by omega)) (by omega) f
  have := load.usage
  change s.b.size ≤ 0+_ at this
  have book : InBook L (.fork p q) := List.Subset.refl _
  have inputPair := (r.deref v.ok).2
  have array := (inputPair.deref v.ok).1
  let k := (deref w S (deref w S a).b).a
  let y := s.set .r4 k.key
  have r₁ := (fields_run (l := [a.key]) (i := 0) fit.cfg.four im
    (fit.room.more (by omega)) (r.fits v.ok) rfl f).2
  have r₂ := (fields_run (l := [(deref w S a).b.key,a.key]) (i := 0) fit.cfg.four im
    (fit.room.more (by omega)) (inputPair.fits v.ok) rfl f).1
  have hold : Pay w f retain [a.key] s k.key y 22 := (r₁.bind r₂).one (.put .r4)
  have saved : Image w (plan mode w n) S y := im.move rfl rfl rfl rfl
  have io : extra y = (limit n,n,k.key,[],[]) := by simp [extra] at e; simp [y,State.set,extra,e]
  obtain ⟨b,T,u,h,keep,ref,lt,img,same,call⟩ := translate run fit.cfg book.fork.1 book.fork.1 v
    (fit.room.more (by omega)) r saved (congrArg Prod.fst io) (by change s.b.size+_ < _; omega) [k.key,a.key]
  cases ref
  have body : Pay w f (entry L p) [a.key,k.key,a.key] y 0 u (gas (plan mode w n).depth i+1) := call.scope
  have step := load.bind (hold.bind ((Pay.slot (l := [k.key,a.key]) 1).bind body))
  have final := step.weaken (show _ ≤ gas (plan mode w n).depth (20*(n+1)+i+1) by
    rw [gas_step,gas_add]
    have := tick_low (plan mode w n).depth
    omega)
  have used := final.usage
  exact ⟨u,⟨T,k,h,img,keep _ _ array,same.trans io,by omega,
    by change u.b.size ≤ 0+_ at used; omega⟩,final⟩

end RangeLIS.CPU

/-! Each query supplies just four words. Both the static array and all
prepared data are reachable from the retained state. The query returns
a numeric word, so the scratch arrays may be discarded immediately. -/

namespace RangeLIS.CPU
open RAM RAM.Store Expr

def single := joinWords readRect (val 0)
def attach :=
  bind single (bind (bind (get .r4) pairCode) (bind (numeric (get .r3)) pairCode))

def ask (p q : Code) :=
  bind attach (bind (entry (listing (.fork p q)) q) (number 0))

variable {mode : Setting} {w n i j z : Nat} {p q : Code} {A : List Nat} {a : Rect}
  {m m' : Cache} {L : List Code} {s : State}

theorem attach_run (fit : Allows mode w n L (i+j)) (h : Ready mode w n L A m i s)
    (legal : Legal n a) (f : Expr) :
    ∃ S t x, Agrees w (limit n) L S m ∧ Ref w (limit n) S (input n A [a]) x ∧
      S.size ≤ 20*(n+1)+i+11 ∧ Image w (plan mode w n) S t ∧ t.reg .r2 = limit n ∧ t.tape = [] ∧ t.out = [] ∧
      Pay w f attach [] {s with tape := rectWords a} x.key t (gas (plan mode w n).depth 12) := by
  obtain ⟨S,b,ok,img,ref,e,size,used⟩ := h
  let u := {s with tape := rectWords a}
  have new : Image w (plan mode w n) S u := img.move rfl rfl rfl rfl
  have reserve := Nat.lt_of_le_of_lt (gas_mono (plan mode w n).depth (show 20*(n+1)+i+1+12 ≤ 64*(n+1)+(i+j) by omega))
    fit.bank
  rw [gas_add (plan mode w n).depth _ 12] at reserve
  have spare : gas (plan mode w n).depth 12 = gas (plan mode w n).depth 9 + 24*tick (plan mode w n).depth := by simp only [gas]; omega
  have := tick_low (plan mode w n).depth
  have r : Receive w (limit n) f single [] (rectWords a) (packQ [a]) 9 := (read_rect w legal f []).join (fun _ => receive_zero w (limit n) f _)
  obtain ⟨T,t,g,v,d,y,sz,it,et,first⟩ := r (R := []) fit.cfg ok new
    (by simp [u,rectWords]) (fit.room.more (by omega))
    (by change s.b.size+_ < _; omega)
  have keep : extra t = (limit n,n,b.key,[],[]) := by
    rw [et]
    simp only [extra,Prod.mk.injEq] at e ⊢
    exact ⟨e.1,e.2.1,e.2.2.1,True.intro,e.2.2.2.2⟩
  have cost : t.b.size ≤ s.b.size+gas (plan mode w n).depth 9 := first.usage
  obtain ⟨U,c,hc⟩ : ∃ U c, intern w T b g = (U,c) := ⟨_,_,rfl⟩
  have rb := d _ _ ref
  obtain ⟨o,io,eo,record₁⟩ := pair_run fit.cfg.four it v.ok (fit.room.more (by omega))
    (rb.fits v.ok) (y.fits v.ok) (by omega) hc [] f
  have := record₁.usage
  obtain ⟨uok,uinc,um,lu,ru⟩ := intern_correct v.ok (fit.room.more (by omega)) rb y hc
  have vu := v.extend uok uinc um
  have rn : Ref w (limit n) U (.num n) (.num n) := .num (by unfold limit; omega)
  obtain ⟨V,hv,eq⟩ : ∃ V hv, intern w U (.num n) c = (V,hv) := ⟨_,_,rfl⟩
  obtain ⟨l,il,el,record₂⟩ := pair_run fit.cfg.four io uok (fit.room.more (by omega))
    (rn.fits uok) (ru.fits uok) (by omega) eq [g.key] f
  obtain ⟨vok,vinc,vm,lv,rv⟩ := intern_correct uok (fit.room.more (by omega)) rn ru eq
  have io₁ := eo.trans keep
  have io₂ := el.trans io₁
  simp only [extra,Prod.mk.injEq] at keep io₁ io₂
  have nfit := fit.room
  unfold Room limit at nfit
  have pair₁ := ((Pay.get (f := f) (w := w) (l := [g.key]) (s := t) .r4).out keep.2.2.1).bind record₁
  have nn := ((Pay.get (f := f) (w := w) (l := [c.key,g.key]) (s := o) .r3).out
    io₁.2.1).numeric fit.cfg.four (by omega)
  exact ⟨V,l,hv,vu.extend vok vinc vm,rv,by omega,il,io₂.1,io₂.2.2.2.1,io₂.2.2.2.2,
    (first.bind (pair₁.bind (nn.bind record₂))).weaken (by omega)⟩

theorem ask_run (fit : Allows mode w n (listing (.fork p q)) (i+j))
    (h : Ready mode w n (listing (.fork p q)) A m i s) (legal : Legal n a)
    (run : Run (limit n) q q (input n A [a]) m (.num z) m' j) (f : Expr) :
    ∃ t, t.b.base = fanout mode n ∧ t.tape = [] ∧ t.out = [] ∧
      Pay w f (ask p q) [] {s with tape := rectWords a} z t (gas (plan mode w n).depth (20+j)) := by
  let L := listing (.fork p q)
  obtain ⟨S,t,x,v,r,sz,it,cap,used,empty,first⟩ := attach_run fit h legal f
  obtain ⟨_,_,_,_,_,_,_,old⟩ := h
  have cost : t.b.size ≤ s.b.size+gas (plan mode w n).depth 12 := first.usage
  have reserve := Nat.lt_of_le_of_lt
    (gas_mono (plan mode w n).depth (show 20*(n+1)+i+1+12+j ≤ 64*(n+1)+(i+j) by omega)) fit.bank
  rw [gas_add (plan mode w n).depth _ j,gas_add (plan mode w n).depth _ 12] at reserve
  have book : InBook L (.fork p q) := List.Subset.refl _
  obtain ⟨b,T,u,ok,_,result,len,im,e,call⟩ := translate run fit.cfg book.fork.2 book.fork.2 v
    (fit.room.more (by omega)) r it cap (by omega) []
  have hd := number_run (l := [b.key,x.key]) (i := 0) fit.cfg.four
    ((result.fits ok.ok).key_bound (fit.room.more (by omega))) rfl u f
  have value := hd.out result.number
  have mid : Pay w f (entry L q) [x.key] t b.key u (gas (plan mode w n).depth j+1) := call.scope
  simp only [extra,Prod.mk.injEq] at e
  refine ⟨u,im.geom.base,e.2.2.2.1.trans used,e.2.2.2.2.trans empty,?_⟩
  apply (first.bind (mid.bind value)).weaken
  rw [gas_add]
  have := tick_low (plan mode w n).depth
  unfold gas
  omega

end RangeLIS.CPU
