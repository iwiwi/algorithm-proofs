module

public import Fast.VSweep

@[expose] public section
namespace Fast.Vec
open Inv Inv.RAM Fast.Tab

def remSlot : E := E.reg 34%E.reg 23
def slotAddr : E := E.reg 33/E.reg 23*E.reg 23 + remSlot
def rotate : Code :=
  .branch (less remSlot (E.reg 33%E.reg 23))
    (.store 4 slotAddr (E.read 4 slotAddr+E.reg 23)) .skip

def update (z : E) : Code :=
  .store 9 (.reg 27) (E.read 9 (.reg 27)+z) ▷
  rotate ▷ .store 2 (.reg 33) (E.reg 34+1)

variable {a : Inv.Scale} {m v : Heap} {r : Tape} {i b d : ℕ} {xs : List ℕ} {z : E}

theorem rotate_run (g : Context a xs b d) (f : Regs a b d r) (p : Point xs b i r)
    (hi : i < a.N) (h : ∀ j, j < a.N → Accurate (xs.take i) b d j (v 4 j)) :
    Run a.w a.s rotate r v (cycle (xs.take i) b d (value xs i) v) 60 := by
  let x := value xs i
  let u := x/b
  let t := target (xs.take i) b d x
  have hu : u < a.N := g.key hi
  have eu : Eval a.w a.s r v (.reg 33) u := .regEq p.key (a.small hu.le)
  have ed : Eval a.w a.s r v (.reg 23) d := .regEq f.size (a.small g.dn)
  have el : Eval a.w a.s r v (.reg 34) (seen (xs.take i) b u) :=
    .regEq p.ordinal (a.small ((seen_le _ _ _ _).trans hi.le))
  have es := el.rem ed g.dp
  have er := eu.rem ed g.dp
  change Run _ _ _ _ _ (if slot (xs.take i) b d x < u%d then wr v 4 t (v 4 t+d) else v) _
  by_cases e : slot (xs.take i) b d x < u%d
  · rw [ite_eq_left e]
    have ht : t < a.N := target_lt g hi e
    have et : Eval a.w a.s r v slotAddr t :=
      ((eu.div ed g.dp).mul ed (a.small ((Nat.div_mul_le_self _ _).trans hu.le))).add es
        (a.small ht.le)
    have hx := (h _ ht).bound g.dp
    have hl : (xs.take i).length ≤ i := List.length_take_le _ _
    have hb : v 4 t + d < 2^a.w := by
      apply a.quadratic
      have hd := g.dn
      have hn := Nat.le_mul_of_pos_right a.N a.npos
      have he := Nat.mul_le_mul hd hd
      rw [mul_assoc]
      omega
    have ep := et.load (b:=4) (Fits.place ht.le) rfl (show v 4 t < 2^a.w by omega)
    exact (Run.yes (es.lt er e) (by decide)
      (.store et (Fits.place ht.le) (ep.add ed hb))).more (by decide)
  rw [ite_eq_right e]
  exact (Run.no (es.ge er (Nat.le_of_not_gt e)) .skip).more (by decide)

theorem update_run (g : Context a xs b d) (f : Regs a b d r) (p : Point xs b i r)
    (hi : i < a.N) (s : Scan a xs b d m v i)
    (ez : Eval a.w a.s r v z (piece (xs.take i) b d (value xs i/b))) (ht : z.cost ≤ 100) :
    Run a.w a.s (update z) r v (afterPoint xs b d i v) 190 := by
  have h := add_eq s hi
  have hn := atScale_le xs 1 i
  have ei : Eval a.w a.s r v (.reg 27) i := .regEq p.index (a.small hi.le)
  have em := ei.load (b:=9) (Fits.place hi.le) rfl (a.small (by omega))
  have ea := em.add ez (a.small (by omega))
  have r1 := Run.store (b:=9) ei (Fits.place hi.le) ea
  have r2 := rotate_run (v:=plus xs b d i v) g f p hi
    (fun j hj => by simp +decide [plus]; exact s.estimate _ hj)
  let w := cycle (xs.take i) b d (value xs i) (plus xs b d i v)
  have eu : Eval a.w a.s r w (.reg 33) (value xs i/b) :=
    .regEq p.key (a.small (g.key hi).le)
  have el : Eval a.w a.s r w (.reg 34) (seen (xs.take i) b (value xs i/b)) :=
    .regEq p.ordinal (a.small ((seen_le _ _ _ _).trans hi.le))
  have r3 := Run.store (b:=2) eu (Fits.place (g.key hi).le)
    (el.add .one (a.small (by have := seen_le xs i b (value xs i/b); omega)))
  exact (r1.seq (r2.seq r3)).more (by change 1+(2+z.cost+1)+1+(60+(1+3+1)+1)+1 ≤ _; omega)

end Fast.Vec
