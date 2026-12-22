module

public import RangeMode.MeetCollide

@[expose] public section

namespace RangeMode.Meet
open Probe Packed Thin Digits Deep Fringe Ladder

namespace Shape

def width (p : Shape) (i : Nat) := p.n i * (p.shape i).size
def part (p : Shape) (i : Nat) :=
  (p.stage i).cells + (p.width i + (p.width i + (p.shape i).size*p.codes i))

def content (p : Shape) (l : Items) (s i : Nat) : Mem :=
  let z := p.stage i
  append z.cells z.table (append (p.width i) (z.answers (fun _ => 1))
    (append (p.width i) (pack (p.shape i).size fun g c => p.request s l.token i g c)
      (pack (p.codes i) fun c u => p.reply (fun x => bit (l.find p s i x)) i c u)))

def requestAt (p : Shape) (a : Mem) (i : Nat) :=
  view (view a (p.stage i).cells) (p.width i)
def replyAt (p : Shape) (a : Mem) (i : Nat) := view (p.requestAt a i) (p.width i)

/-- Viewed as one logical cell by the packed pass. It uses the left
code to index the right projection table. -/
def joint (p : Shape) (a b : Mem) (i : Nat) : Mem :=
  pack (p.shape i).size fun g c =>
    let u := (view (p.requestAt a i) (g*(p.shape i).size) c).toNat
    view (p.replyAt b i) (c*p.codes i) u

theorem joint_ok {p : Shape} {l r : Items} {s i : Nat} {a b : Mem} (hi : i < p.depth)
    (ha : Agrees (p.part i) a (p.content l s i))
    (hb : Agrees (p.part i) b (p.content r s i)) :
    Agrees (p.width i) (p.joint a b i) ((p.stage i).answers ((l.input r p s).Y i)) := by
  have hx := left_part (right_part (right_part ha))
  have hy := right_part (right_part (right_part hb))
  intro j hj
  let d := (p.shape i).size
  have hg : j/d < p.n i := (Nat.div_lt_iff_lt_mul (p.shape i).sp).mpr hj
  have hc : j%d < d := Nat.mod_lt _ (p.shape i).sp
  have h₁ : (view (p.requestAt a i) (j/d*d) (j%d)).toNat =
      p.request s l.token i (j/d) (j%d) := by rw [requestAt,pack_at hx hg _ hc,Int.toNat_natCast]
  have h₂ := pack_at hy hc _ (req_lt s l.token hi (j/d) (j%d))
  change view (p.replyAt b i) (j%d*p.codes i)
    (view (p.requestAt a i) (j/d*d) (j%d)).toNat =
    ((p.stage i).reply ((l.input r p s).Y i) (j/d) (j%d) : Int)
  rw [h₁,replyAt,requestAt,h₂]; dsimp only; rw [p.reply_eq _ _ _ _ _ _ hc]
  rfl

theorem ready {p : Shape} {l r : Items} {s i : Nat} {a b : Mem} (hi : i < p.depth)
    (ha : Agrees (p.part i) a (p.content l s i))
    (hb : Agrees (p.part i) b (p.content r s i)) :
    (p.stage i).Ready (p.n i) ((l.input r p s).X i) ((l.input r p s).Y i)
      a (view a (p.stage i).cells) (p.joint a b i) :=
  ⟨left_part ha,left_part (right_part ha),joint_ok hi ha hb,fun _ => by exact Nat.lt_succ_self _,
    fun _ => Nat.lt_succ_of_le (bit_le _)⟩

end Shape

end RangeMode.Meet
