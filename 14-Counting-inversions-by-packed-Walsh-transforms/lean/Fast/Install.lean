module

public import Fast.Init

@[expose] public section
namespace Fast.Tab
open Inv Inv.RAM

def invoke : Code := prepare books ▷ countCode
def boot := install invoke slots

variable {a : Inv.Scale} {q : Slice} {r : Tape} {m u v : Heap} {p : Code}
  {ys : List ℕ} {t : ℕ}

theorem Preset.set (hr : Preset a q r) (j x : ℕ) (hj : 7 < j) :
    Preset a q (put r j x) := by
  constructor <;> simp only [put_ne (show 1≠j by omega),put_ne (show 3≠j by omega),
    put_ne (show 4≠j by omega),put_ne (show 5≠j by omega),put_ne (show 6≠j by omega),
    put_ne (show 7≠j by omega),hr.k,hr.n,hr.size,hr.cap,hr.height,hr.chunk]

theorem slot_run (h : Fits a q.field) (hr : Preset a q r) (z : Slot)
    (hz : z.form.term.depth ≤ 512)
    (he : ∀ s, r (seedReg z.i s)=seedVal z.i q s) :
    Run a.w a.s (z.form.term.compile 22 (seedReg z.i)) r m (ws m (z.spec q)) a.N := by
  have h' : Ready q.D 22 r (seedReg z.i) (seedVal z.i q) := by
    refine ⟨by decide,hr.size,hr.cap,?_,he,(seed z.i).small q⟩
    intro i
    cases i <;> simp [seedReg] <;> split <;> decide
  have run := z.form.term.compiled (m:=m) h.room h'
  have eq : z.form.term.eval q.D (seedVal z.i q) = z.spec q := z.form.ok q
  erw [eq] at run
  exact run.more (h.power (hz.trans (by decide)))

theorem install_run {post : Heap → Prop} (h : Fits a q.field) (l : List Slot)
    (hr : Preset a q r) (good : Valid l) (ready : Provided q r l)
    (tail : ∀ v, v 0=m 0 → ∃ u, Run a.w a.s p (assigned q r l) v u t ∧ post u) :
    ∃ u, Run a.w a.s (install p l) r m u (l.length*(a.N+4)+t) ∧ post u := by
  induction l generalizing r m with
  | nil => simpa [install,assigned] using tail m rfl
  | cons z l ih =>
    obtain ⟨hj,hz⟩ := good z List.mem_cons_self
    have hs := slot_run (m:=m) h hr z hz ready.1
    have e := h.room.tmp (r:=r) (m:=m) (z.form.lt q)
    obtain ⟨v,hv,ev⟩ := ih (m:=ws m (z.spec q)) (hr.set _ _ hj)
      (fun v he => good _ (List.mem_cons_of_mem _ he)) ready.2
      (fun v he => tail v (by simpa +decide [ws] using he))
    exact ⟨v,(hs.seq (.bind e hv)).more (by
      simp only [tmp,E.cost,List.length_cons,Nat.succ_mul]; omega),ev⟩

theorem assigned_first (q : Slice) (r : Tape) (l : List Slot) (g : Valid l) :
    assigned q r l 0=r 0 := by
  induction l generalizing r with
  | nil => rfl
  | cons z l ih =>
    have h := (g z List.mem_cons_self).1
    rw [assigned,ih _ (fun v e => g _ (List.mem_cons_of_mem _ e)),put_ne (by omega)]

theorem invoke_run {q : Modulus} (h : Fits a q) (f : Setup a q r) (hy : Input a r m ys) :
    ∃ v, Run a.w a.s invoke r m v (1100*a.N+countTime a q) ∧
      v 1 0=count (padded ys a.N) := by
  obtain ⟨u,hu,tu,iu,_⟩ := prepare_run h f.toFixed books_good m
  obtain ⟨v,hv,av⟩ := count_run h f (hy.keep iu) (loaded tu)
  exact ⟨v,(hu.seq hv).more (by
    change 1053*a.N+countTime a q+1 ≤ _; have := a.npos; omega),av⟩

theorem boot_run (h : Fits a q.field) (hr : Preset a q r) (hy : Input a r m ys) :
    ∃ v, Run a.w a.s boot r m v (1200*a.N+countTime a q.field) ∧
      v 1 0=count (padded ys a.N) := by
  obtain ⟨v,hv,av⟩ := install_run (post:=fun v => v 1 0=count (padded ys a.N))
    (p:=invoke) (m:=m) h slots hr slots_good hr.provides
    (fun u e => invoke_run (m:=u) h hr.setup (ys:=ys)
      ⟨(assigned_first q r slots slots_good).trans hy.n,hy.enough,hy.perm,e.trans hy.data⟩)
  exact ⟨v,hv.more (by
    change 14*(a.N+4)+(1100*a.N+countTime a q.field) ≤ _; have := a.npos; omega),av⟩

end Fast.Tab
