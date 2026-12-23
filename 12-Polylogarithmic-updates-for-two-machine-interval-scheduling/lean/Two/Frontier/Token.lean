module
public import Two.Frontier.Genesis

@[expose] public section
namespace Two
open Keys Change Duo Agenda

/-- At a leaf a virtual left factor represents at most one job. The
right factor is permanently empty. -/
structure Token where
  job : Nat → List Job
  key : Nat → Keys
  width : Sizes

namespace Token

def peg (P : Int) : List Job → Keys
  | [] => Keys.empty
  | x::_ => Keys.one ((x.r-P)%P)

def stamp (k : Keys) : Book := ⟨k,empty,empty⟩
def record (P : Int) (s : List Job) (k : Keys) : Face :=
  ⟨⟨⟨first P s,id⟩,first P s⟩,Marks.blank,⟨stamp k,k⟩,k⟩

def flag (P : Int) (s : List Job) := Notice.mk (stamp (peg P s)) (peg P s)
def tape (P : Int) (d : Agenda) (t : Token) : Ribbon :=
  ⟨fun i => record P (t.job i) (t.key i),t.width,d.after t.width,fun i => (t.key i).size⟩

variable {P : Int} {s t : List Job} {k w : Keys}

theorem peg_ok (hp : 0<P) (s : List Job) : Inside P (peg P s) := by
  cases s with
  | nil => exact fun _ m => (not_mem _ m).elim
  | cons => exact Inside.one hp _

theorem size (P : Int) (s : List Job) : (peg P s).size ≤ 1 := by
  cases s <;> simp [peg,Keys.empty,Keys.one,Keys.size]

theorem safe {k : Keys} (a : Inside P k) : (stamp k).Valid P :=
  ⟨a,fun _ m => (not_mem _ m).elim,fun _ m => (not_mem _ m).elim⟩

theorem one (hp : 0<P) (h : Valid s) (n : s.length ≤ 1) :
    capped P s=id := by
  funext x
  cases s with
  | nil => exact capped_empty hp x
  | cons j s =>
    have u := (valid_cons h).1
    have z := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at n; omega :
      s.length = 0)
    subst s
    rw [capped_cons hp h,capped_empty hp]
    exact Int.max_eq_left ((single_lift hp u).down x)

theorem nice (hp : 0<P) (v : Valid s) (n : s.length ≤ 1) (a : Inside P k) :
    (record P s k).Good P ∧ (record P s k).value.Range (radius P 1) := by
  have q := jobs_ok hp v
  unfold ofJobs at q
  rw [one hp v n] at q
  have c := first_lift hp v
  have blank := (Face.pure P).mask
  refine ⟨⟨⟨q,c.circle,fun _ => Int.le_refl _,fun _ => Int.le_refl _,c.down⟩,
    ⟨fun _ => Int.le_refl _,?_,?_,?_⟩,blank,⟨safe a,a⟩,a⟩,?_⟩
  · intro x u; exact (Int.lt_irrefl _) u |>.elim
  · intro x u; exact (Int.not_lt.mpr (c.down x)) u |>.elim
  · intro x u _; exact (Int.lt_irrefl _) u |>.elim
  intro x
  change x-radius P 1 ≤ first P s x
  simp only [radius,Int.pow_one]
  cases s with
  | nil => rw [first]; omega
  | cons j s =>
    have u := (valid_cons v).1
    have z := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at n; omega :
      s.length = 0)
    subst s
    have := gate_turn_up hp (by omega : (j.l:Int)-P<j.r-P) x
    rw [first,first,Job.single]
    omega

theorem changes (hp : 0<P) (v : Valid s) (n : s.length ≤ 1) :
    Release P (peg P s) (first P s) id := by
  refine ⟨(first_lift hp v).down,?_⟩
  intro x e
  cases s with
  | nil => exact (e rfl).elim
  | cons j s =>
    have z := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at n; omega :
      s.length = 0)
    subst s
    exact (mem_one ..).mpr ((gate_or P (j.r-P) j.l x).resolve_left e)

theorem openPeg (hp : 0<P) (v : Valid s) (n : s.length ≤ 1)
    (u : Inside P k) (m : ∀ z ∈ peg P s, z ∈ k) :
    (record P s k).Peer P (record P [] w) := by
  have b := (changes hp v n).enlarge m
  refine ⟨⟨⟨safe u,u⟩,⟨b.le,fun _ => Int.le_refl _,fun x e => b.whereAt x (Int.ne_of_lt e),
    ?_,?_,?_⟩,b⟩,b⟩
  · intro x z; exact (Int.lt_irrefl x z).elim
  · intro x _ z; exact (Int.lt_irrefl x z).elim
  · intro x z _; exact (Int.lt_irrefl x z).elim

theorem linkSame (s : List Job) (u : Inside P k) (w : Keys) :
    (record P s k).Peer P (record P s w) := by
  refine ⟨⟨⟨safe u,u⟩,⟨fun _ => Int.le_refl _,fun _ => Int.le_refl _,?_,?_,?_,?_⟩,
    fun _ => Int.le_refl _,fun _ e => (e rfl).elim⟩,fun _ => Int.le_refl _,fun _ e => (e rfl).elim⟩
  all_goals intro x z; exact (Int.lt_irrefl _ z).elim

theorem gone (hp : 0<P) (v : Valid s) (n : s.length ≤ 1) (a : Inside P k) :
    Notice.Sound P ⟨record P s k,record P [] k⟩ (flag P s) := by
  have j := (nice hp v n a).1
  have r := (nice (s:=[]) hp (by simp [Two.Valid]) (by decide) a).1
  have b := changes hp v n
  have g := peg_ok hp s
  have u := (openPeg (k:=peg P s) (w:=k) hp v n g (fun _ => id)).ordinary
  exact ⟨j,r,⟨j.ok.core,r.ok.core,u,safe g⟩,⟨j.ok.residual,r.ok.residual,g,b⟩,
    (Notice.still j).signs,(Notice.still j).book,.same a,fun _ h => (not_mem _ h).elim,.same a⟩

end Token
end Two
