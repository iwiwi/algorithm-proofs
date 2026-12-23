module

public import Diameter.Machine.Costed

@[expose] public section

namespace Diameter.Machine.Paid

variable {k l q r : Nat} {d e : Bill} {p u : Code} {s : Word}

theorem number (s : Word) (i : Nat) :
    Paid Shape.nat i 0 (.lit i) s 0 0 := atom _ _ _ _ rfl

theorem integer (s : Word) (i : Int) :
    Paid Shape.int i 0 (.lit i) s 0 0 := atom _ _ _ _ rfl

theorem bit (s : Word) (i : Bool) :
    Paid Shape.bool i 0 (.lit (if i then 1 else 0)) s 0 0 := atom _ _ _ _ rfl

local macro "binary" : tactic => `(tactic| (
  simp only [Shape.int,Shape.nat,Shape.bool,Shape.byValue,Shape.base,Shape.decision] at *
  subst_vars))

section

variable {x y : Nat}

theorem nadd (a : Paid Shape.nat x k p s q d) (b : Paid Shape.nat y l u s r e) :
    Paid Shape.nat (x + y) (plus k l) (.op .add p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by binary; simp [Op.act,Word.number,Word.num])

theorem nmul (a : Paid Shape.nat x k p s q d) (b : Paid Shape.nat y l u s r e) :
    Paid Shape.nat (x * y) (plus k l) (.op .mul p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by binary; simp [Op.act,Word.number,Word.num])

theorem ndiv (a : Paid Shape.nat x k p s q d) (b : Paid Shape.nat y l u s r e) :
    Paid Shape.nat (x / y) (plus k l) (.op .div p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by binary; simp [Op.act,Word.number,Word.num])

theorem nrem (a : Paid Shape.nat x k p s q d) (b : Paid Shape.nat y l u s r e) :
    Paid Shape.nat (x % y) (plus k l) (.op .rem p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by binary; simp [Op.act,Word.number,Word.num])

theorem nmax (a : Paid Shape.nat x k p s q d) (b : Paid Shape.nat y l u s r e) :
    Paid Shape.nat (max x y) (plus k l) (.op .max p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by binary; simp [Op.act,Word.number,Word.num]; omega)

theorem nmin (a : Paid Shape.nat x k p s q d) (b : Paid Shape.nat y l u s r e) :
    Paid Shape.nat (min x y) (plus k l) (.op .min p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by binary; simp [Op.act,Word.number,Word.num]; omega)

/-- Fixed powers compile to straight line programs. The base is
already on top of the environment. Each frame binds one square root
power and uses its value twice. -/
def powerCode (i : Nat) : Code :=
  if h : i = 0 then .lit 1
  else
    let sq := Code.op .mul (.slot 0) (.slot 0)
    .bind (powerCode (i/2)) (if i%2 = 0 then sq else .op .mul sq (.slot 1))
termination_by i
decreasing_by omega

theorem powerRun (x : Nat) (s : Word) (i : Nat) :
    Runs (powerCode i) (.pair (.number x) s) (.number (x^i)) (7*i+1) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [powerCode]
    split
    · rename_i h
      subst i
      rw [Nat.pow_zero]
      exact .lit
    dsimp only
    let m := i/2
    let r := Word.pair (.number (x^m)) (.pair (.number x) s)
    have sq : Runs (.op .mul (.slot 0) (.slot 0)) r (.number (x^(m+m))) 3 := by
      rw [Nat.pow_add]
      have e := Runs.op (o:=.mul) (s:=r) (Runs.slot (i:=0)) (Runs.slot (i:=0))
      simpa [Op.act,r,Word.atPos,Word.left,Word.number,Word.num] using e
    have pre := ih m (by unfold m;omega)
    split
    · have eq : i = m+m := by unfold m;omega
      have t := Runs.bind pre sq
      have eq' := congrArg (fun y => Word.number (x^y)) eq.symm
      rw [eq'] at t
      exact t.more (by unfold m;omega)
    have odd : Runs (.op .mul (.op .mul (.slot 0) (.slot 0)) (.slot 1)) r
        (.number (x^(m+m+1))) 6 := by
      rw [Nat.pow_succ]
      have h := Runs.op (o:=.mul) sq (Runs.slot (i:=1))
      simpa [Op.act,r,Word.atPos,Word.left,Word.right,Word.number,Word.num] using h
    have eq : i = m+m+1 := by unfold m;omega
    have t := Runs.bind pre odd
    have eq' := congrArg (fun y => Word.number (x^y)) eq.symm
    rw [eq'] at t
    exact t.more (by unfold m;omega)

theorem fixedPower (i : Nat) (a : Paid Shape.nat x k p s q d) :
    Paid Shape.nat (x^i) (k+7*i+2) (.bind p (powerCode i)) s q d := by
  intro h
  obtain ⟨v,t,z⟩ := a h
  change v = .number x at z
  subst v
  refine ⟨_,(Runs.bind t (powerRun x s i)).more ?_,rfl⟩
  simp only [time,allow,Nat.add_mul,Nat.mul_add]
  omega

theorem oneBit (a : Paid Shape.nat x k p s q d) :
    Paid Shape.nat (2^x) (k+2) (.op .bit p (.lit 0)) s q d :=
  un _ a _ _ (fun _ h => by binary; simp [Op.act,Word.number,Word.nat,Word.num,Nat.one_shiftLeft])

theorem nsub (a : Paid Shape.nat x k p s q d) (b : Paid Shape.nat y l u s r e) :
    Paid Shape.nat (x-y) (plus k l+2) (.op .cut (.op .sub p u) (.lit 0)) s (max q r) (d+e) := by
  have t : Paid Shape.int ((x : Int) - y) (plus k l) (.op .sub p u) s (max q r) (d+e) :=
    op _ a b _ _ (fun v w h g => by binary; rfl)
  apply un _ t
  intro v h
  change v = .int _ at h
  subst v
  change Word.number (((x : Int)-y).toNat) = .number (x-y)
  congr 1
  omega

theorem logarithm (a : Paid Shape.nat x k p s q d) :
    Paid Shape.nat x.log2 (k+2) (.op .log p (.lit 0)) s q d :=
  un _ a _ _ (fun _ h => by binary; simp [Op.act,Word.number,Word.nat,Word.num])

theorem cast (a : Paid Shape.nat x k p s q d) :
    Paid Shape.int x k p s q d := retag a _ _ (fun _ h => h)

theorem succ (a : Paid Shape.nat x k p s q d) :
    Paid Shape.nat (x+1) (plus k 0) (.op .add p (.lit 1)) s (max q 0) (d+0) :=
  nadd a (number s 1)

end

section

variable {x y : Int}

theorem iadd (a : Paid Shape.int x k p s q d) (b : Paid Shape.int y l u s r e) :
    Paid Shape.int (x + y) (plus k l) (.op .add p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by binary; rfl)

theorem imul (a : Paid Shape.int x k p s q d) (b : Paid Shape.int y l u s r e) :
    Paid Shape.int (x * y) (plus k l) (.op .mul p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by binary; rfl)

theorem idiv (a : Paid Shape.int x k p s q d) (b : Paid Shape.int y l u s r e) :
    Paid Shape.int (x / y) (plus k l) (.op .div p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by binary; rfl)

theorem irem (a : Paid Shape.int x k p s q d) (b : Paid Shape.int y l u s r e) :
    Paid Shape.int (x % y) (plus k l) (.op .rem p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by binary; rfl)

theorem imax (a : Paid Shape.int x k p s q d) (b : Paid Shape.int y l u s r e) :
    Paid Shape.int (max x y) (plus k l) (.op .max p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by binary; rfl)

theorem imin (a : Paid Shape.int x k p s q d) (b : Paid Shape.int y l u s r e) :
    Paid Shape.int (min x y) (plus k l) (.op .min p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by binary; rfl)

theorem isub (a : Paid Shape.int x k p s q d) (b : Paid Shape.int y l u s r e) :
    Paid Shape.int (x - y) (plus k l) (.op .sub p u) s (max q r) (d+e) :=
  op _ a b _ _ (fun v w h g => by binary; rfl)

theorem ineg (a : Paid Shape.int x k p s q d) :
    Paid Shape.int (-x) (plus 0 k) (.op .sub (.lit 0) p) s (max 0 q) (0+d) := by
  simpa only [Int.zero_sub] using isub (integer s 0) a

theorem toNat (a : Paid Shape.int x k p s q d) :
    Paid Shape.nat x.toNat (k+2) (.op .cut p (.lit 0)) s q d :=
  un _ a _ _ (fun _ h => by binary; rfl)

end

end Diameter.Machine.Paid
