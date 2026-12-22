module
public import Planar.SProfile

@[expose] public section

noncomputable section
namespace Planar.SCPU.Profile
open Cell QCircuit Reporting Credit
open scoped Classical

variable (a : Profile) (t : a.Offset) (x y : a.A) (l r k : Nat)

def loss (l r : Nat) :=
  ∃ i j, l ≤ i ∧ i < j ∧ j < r ∧ a.cost t i x ≤ a.cost t i y ∧ a.cost t j y < a.cost t j x

theorem no_repeat (mx : x ∈ a.L) (my : y ∈ a.L) (b : r ≤ a.n) (q : Nat)
    (h : a.loss t x y l q) (e : a.loss t x y q r) : False := by
  obtain ⟨i,j,_,ij,jq,f,g⟩ := h
  obtain ⟨m,n,qm,mn,nr,u,v⟩ := e
  have bad := a.shape x y mx my ((t y : Int)-t x) i j m n ij (by omega) mn (by omega)
  unfold cost at f g u v
  dsimp only at bad
  omega

def mark (l r : Nat) := if a.loss t x y l r then 1 else 0
def tally (l r : Nat) := total (fun x => total (fun y => a.mark t x y l r) a.L) a.L

theorem subrange (mx : x ∈ a.L) (my : y ∈ a.L) (b : r ≤ a.n)
    (q : Nat) (s : l ≤ q) (z : q ≤ r) :
    a.mark t x y l q + a.mark t x y q r ≤ a.mark t x y l r := by
  have v := a.no_repeat t x y l r mx my b q
  have left : a.loss t x y l q → a.loss t x y l r := by
    rintro ⟨i,j,u,h,k,w⟩;exact ⟨i,j,u,h,Nat.lt_of_lt_of_le k z,w⟩
  have right : a.loss t x y q r → a.loss t x y l r := by
    rintro ⟨i,j,u,h,k,w⟩;exact ⟨i,j,Nat.le_trans s u,h,k,w⟩
  unfold mark
  split <;> split <;> split <;> first | omega | contradiction | grind

theorem budget_split (b : r ≤ a.n) (q : Nat) (s : l ≤ q) (z : q ≤ r) :
    a.tally t l q + a.tally t q r ≤ a.tally t l r := by
  unfold tally;rw [←total_add]
  apply total_le
  intro x m
  rw [←total_add];apply total_le
  exact fun y n => a.subrange t x y l r m n b q s z

theorem paid : a.tally t l r ≤ a.b*a.b :=
  total_bound _ (fun x _ => by
    have h := total_bound (a.L) (w:=fun y => a.mark t x y l r) (c:=1)
      (by intro y _;dsimp only [mark];split <;> omega)
    rwa [Nat.one_mul] at h)

theorem pos_total {A : Type} (w : A → Nat) (L : List A) (u : A) (m : u ∈ L) (h : 0 < w u) :
    0 < total w L := by
  induction L with
  | nil => cases m
  | cons x xs ih =>
    rw [total]
    rcases List.mem_cons.mp m with rfl|m
    · omega
    have := ih m;omega

theorem incurred (h : a.L ≠ []) (fit : a.fits t)
    (s : l < r) (z : r ≤ a.n) (g : ¬a.whole t h l r) : 0 < a.tally t l r := by
  apply Classical.byContradiction
  intro empty
  apply g
  rw [a.whole_iff t l r h s z]
  intro y m j k u
  apply Nat.le_of_not_lt
  intro bad
  have good := a.best_le y l t h fit m
  have e : l < j := Nat.lt_of_le_of_ne k (by intro eq;subst j;omega)
  have w : a.loss t (a.best t h l) y l r := ⟨_,_,Nat.le_refl _,e,u,good,bad⟩
  exact empty (pos_total _ _ _ (a.best_mem l t h)
    (pos_total _ _ _ m (by rw [mark,ite_eq_left w];decide)))

def split (h : a.L ≠ []) (l r k : Nat) := decide (0 < k ∧ l+1 < r ∧ ¬a.whole t h l r)

def bill (l r k : Nat) := (1+2*k*a.tally t l r)*(a.b+1)

theorem room : a.b+1 ≤ a.bill t l r k :=
  Nat.le_mul_of_pos_left _ (by omega)

theorem step_bound (h : a.L ≠ []) (fit : a.fits t)
    (b : r ≤ a.n) (g : a.split t h l r k = true) :
    a.b+1 + a.bill t l ((l+r)/2) (k-1) + a.bill t ((l+r)/2) r (k-1) ≤ a.bill t l r k := by
  obtain ⟨w,s,y⟩ := of_decide_eq_true g
  have m := a.incurred t l r h fit (by omega) b y
  have d := a.budget_split t l r b ((l+r)/2) (by omega) (by omega)
  have j := Nat.mul_le_mul_left (2*(k-1)) d
  have p : 2*k*a.tally t l r = 2*(k-1)*a.tally t l r+2*a.tally t l r := by
    rw [←Nat.add_mul,show 2*(k-1)+2 = 2*k by omega]
  rw [Nat.mul_add] at j
  unfold bill
  rw [show a.b+1 + (1 + 2*(k-1)*a.tally t l ((l+r)/2))*(a.b+1) =
      (1 + (1 + 2*(k-1)*a.tally t l ((l+r)/2)))*(a.b+1) from by
    conv => rhs;rw [Nat.add_mul, Nat.one_mul],←Nat.add_mul]
  apply Nat.mul_le_mul_right
  omega

end Planar.SCPU.Profile
