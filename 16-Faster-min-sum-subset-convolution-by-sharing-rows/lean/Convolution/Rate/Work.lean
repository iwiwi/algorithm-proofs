module

public import Convolution.Rate.Certificate

@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 70000

namespace MSSC

theorem cube_le_rate (d : Nat) : 2^d ≤ rate d := by
  unfold rate
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

section
variable {I J A B : Type} [Model A] [Model B] {n d b k : I → Nat} {x : I → A}

theorem rate_small (h : Poly n d) : Small n (fun i => rate (d i)) :=
  ((Small.const 280873497).pow h).le fun _ => Nat.div_le_self _ _

def Param.span (h : Param n x k) : Param n x (fun i => MSSC.span (k i)) :=
  ⟨(h.known.div (.nat _ steps)).fast, h.poly.mono (fun _ => span_le _)⟩

def Param.div (h : Param n x d) (k : Nat) : Param n x (fun i => d i / k) :=
  ⟨(h.known.div (.nat _ k)).fast, h.poly.mono (fun _ => Nat.div_le_self _ _)⟩
def Param.mul (h : Param n x d) (g : Param n x b) : Param n x (fun i => d i * b i) :=
  ⟨(h.known.mul g.known).fast,h.poly.mul g.poly⟩
def Param.sub (h : Param n x d) (g : Param n x b) : Param n x (fun i => d i - b i) :=
  ⟨(h.known.sub g.known).fast,h.poly.mono fun _ => Nat.sub_le _ _⟩
def Param.branch {p : I → Bool} (hp : Fast n x p) (h : Param n x d) (g : Param n x b) :
    Param n x (fun i => if p i then d i else b i) :=
  ⟨hp.choose h.fast g.fast,(h.poly.add g.poly).mono fun i => by
    split
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _⟩

def Param.mode (h : Param n x d) (u : Param n x b) (v : Param n x k) :
    Param n x (fun i => MSSC.mode (d i) (b i) (k i)) :=
  let z := v.mul (h.add (.const _ 1))
  ⟨(z.known.div (u.add v).known).fast,z.poly.mono fun _ => Nat.div_le_self _ _⟩

def Param.cube (h : Param n x d) :
    Batch n x (fun i => MSSC.cube (d i)) (fun i => rate (d i)) :=
  (h.fast.cube h.poly).grow (.by_le fun _ => cube_le_rate _)

def Known.bitSize (h : Known n x d) : Param n x (fun z => bits (d z)) :=
  ⟨h.fast.feed ((Work.bitSize _).fast h.small), h.small.bits_nat⟩

def Param.power (h : Param n x d) (a : Nat) : Known n x (fun i => a^d i) :=
  (Known.nat _ a).pow h.fast h.poly

end

section
variable {A I : Type} [Model A] {n i j : I → Nat} {x : I → A} {D s : I → Mask} {t : I → Profile}

theorem fac_bound (n : Nat) : fac n ≤ (n+1)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [fac_succ,Nat.pow_succ]
    exact Nat.mul_le_mul (Nat.le_trans ih (Nat.pow_le_pow_left (Nat.le_succ _) _)) (Nat.le_succ _)

theorem Poly.fac (h : Poly n i) : Small n (fun z => MSSC.fac (i z)) :=
  (((h.add (.const 1)).small).pow h).le fun _ => fac_bound _

def Param.fac (h : Param n x i) : Known n x (fun z => MSSC.fac (i z)) := by
  have hs : Poly (fun z : Tick i => n z.1) (fun z => z.2.val) := h.poly.tick
  apply Fast.see _ h.poly.fac
  apply Fast.iterate (fun _ j => MSSC.fac j) h.fast h.poly (Known.nat _ 1).fast
  have he := (Fast.id (n := fun z : Tick i => n z.1)
    (fun z => (x z.1,z.2.val,MSSC.fac z.2.val))).snd
  exact ((he.snd.see hs.fac).mul ((he.fst.nat hs).add (.nat _ 1))).fast.change
    (fun _ => (fac_succ _).symm)

def Param.binom (h : Param n x i) (g : Param n x j) :
    Known n x (fun z => MSSC.binom (i z) (j z)) := by
  have he := h.fac.div (g.fac.mul (h.sub g).fac)
  apply (Known.choose (g.known.le h.known) he (.nat _ 0)).change
  intro z
  by_cases hh : j z ≤ i z
  · simp only [decide_eq_true_eq,ite_eq_left hh]
    rw [← binom_fac hh,Nat.mul_div_cancel _ (Nat.mul_pos (fac_pos _) (fac_pos _))]
  · simp [hh,binom_empty (Nat.lt_of_not_ge hh)]

def Known.maskLen (h : Known n x D) : Param n x (fun z => (D z).length) :=
  ⟨h.length.fast,h.small.length⟩

def Known.rank (h : Known n x D) : Param n x (fun z => MSSC.pop (D z)) :=
  ⟨h.pop.fast,h.small.length.mono fun _ => pop_le _⟩

end

variable {I J A B : Type} [Model A] [Model B] {n : I → Nat} {x : I → A}

structure Planned (n : I → Nat) (x : I → A) (t : I → Profile) where
  a : Param n x (fun i => (t i).a)
  b : Param n x (fun i => (t i).b)
  c : Param n x (fun i => (t i).c)

namespace Planned
variable {t : I → Profile}

def pull (h : Planned n x t) (f : J → I) :
    Planned (fun i => n (f i)) (fun i => x (f i)) (fun i => t (f i)) :=
  ⟨h.a.pull f,h.b.pull f,h.c.pull f⟩

def attach (h : Planned n x t) (v : I → B) : Planned n (fun i => (x i,v i)) t :=
  ⟨h.a.attach v,h.b.attach v,h.c.attach v⟩

def member (h : Planned n x t) (v : I → List B) :
    Planned (fun u : AtList v => n u.1) (fun u => (x u.1,u.2.val)) (fun u => t u.1) :=
  (h.pull Sigma.fst).attach _

def N (h : Planned n x t) : Param n x (fun i => (t i).n) := (h.a.add h.b).add h.c
def parameter (h : Planned n x t) (g : Band → Nat) :
    Param n x (fun i => g (t i).band) := by
  have cmp (u v : Nat) := ((Known.nat _ u).mul (h.a.add h.b).known).le
    ((Known.nat _ v).mul h.N.known)
  have he := Param.branch (cmp 2424 1613)
    (.branch (cmp 1517 1009)
      (.branch (cmp 2675 1778)
        (.branch (cmp 3777 2507)
          (.branch (cmp 2863 1896)
            (.branch (cmp 1181 777)
              (.const _ (g .b001))
              (.branch (cmp 2147 1419)
                (.const _ (g .b002))
                (.const _ (g .b003))))
            (.branch (cmp 2887 1914)
              (.const _ (g .b004))
              (.branch (cmp 1857 1232)
                (.const _ (g .b005))
                (.const _ (g .b006)))))
          (.branch (cmp 3399 2258)
            (.branch (cmp 1619 1075)
              (.const _ (g .b007))
              (.branch (cmp 2537 1685)
                (.const _ (g .b008))
                (.const _ (g .b009))))
            (.branch (cmp 2644 1757)
              (.branch (cmp 3871 2572)
                (.const _ (g .b010))
                (.const _ (g .b011)))
              (.branch (cmp 808 537)
                (.const _ (g .b012))
                (.const _ (g .b013))))))
        (.branch (cmp 3543 2356)
          (.branch (cmp 1453 966)
            (.branch (cmp 3275 2177)
              (.const _ (g .b014))
              (.branch (cmp 2303 1531)
                (.const _ (g .b015))
                (.const _ (g .b016))))
            (.branch (cmp 1707 1135)
              (.branch (cmp 3530 2347)
                (.const _ (g .b017))
                (.const _ (g .b018)))
              (.branch (cmp 2707 1800)
                (.const _ (g .b019))
                (.const _ (g .b020)))))
          (.branch (cmp 206 137)
            (.branch (cmp 200 133)
              (.const _ (g .b021))
              (.branch (cmp 3860 2567)
                (.const _ (g .b022))
                (.const _ (g .b023))))
            (.branch (cmp 2750 1829)
              (.branch (cmp 3759 2500)
                (.const _ (g .b024))
                (.const _ (g .b025)))
              (.branch (cmp 3855 2564)
                (.const _ (g .b026))
                (.const _ (g .b027)))))))
      (.branch (cmp 3917 2606)
        (.branch (cmp 696 463)
          (.branch (cmp 2685 1786)
            (.branch (cmp 1753 1166)
              (.const _ (g .b028))
              (.branch (cmp 1550 1031)
                (.const _ (g .b029))
                (.const _ (g .b030))))
            (.branch (cmp 684 455)
              (.branch (cmp 2485 1653)
                (.const _ (g .b031))
                (.const _ (g .b032)))
              (.branch (cmp 230 153)
                (.const _ (g .b033))
                (.const _ (g .b034)))))
          (.branch (cmp 3803 2530)
            (.branch (cmp 3743 2490)
              (.const _ (g .b035))
              (.branch (cmp 3773 2510)
                (.const _ (g .b036))
                (.const _ (g .b037))))
            (.branch (cmp 3137 2087)
              (.branch (cmp 1437 956)
                (.const _ (g .b038))
                (.const _ (g .b039)))
              (.branch (cmp 3403 2264)
                (.const _ (g .b040))
                (.const _ (g .b041))))))
        (.branch (cmp 2830 1883)
          (.branch (cmp 3753 2497)
            (.branch (cmp 2713 1805)
              (.const _ (g .b042))
              (.branch (cmp 1739 1157)
                (.const _ (g .b043))
                (.const _ (g .b044))))
            (.branch (cmp 2791 1857)
              (.branch (cmp 3275 2179)
                (.const _ (g .b045))
                (.const _ (g .b046)))
              (.branch (cmp 511 340)
                (.const _ (g .b047))
                (.const _ (g .b048)))))
          (.branch (cmp 1312 873)
            (.branch (cmp 777 517)
              (.const _ (g .b049))
              (.branch (cmp 3389 2255)
                (.const _ (g .b050))
                (.const _ (g .b051))))
            (.branch (cmp 3721 2476)
              (.branch (cmp 3697 2460)
                (.const _ (g .b052))
                (.const _ (g .b053)))
              (.branch (cmp 535 356)
                (.const _ (g .b054))
                (.const _ (g .b055))))))))
    (.branch (cmp 1717 1143)
      (.branch (cmp 3845 2559)
        (.branch (cmp 2245 1494)
          (.branch (cmp 3847 2560)
            (.branch (cmp 2983 1985)
              (.const _ (g .b056))
              (.branch (cmp 3548 2361)
                (.const _ (g .b057))
                (.const _ (g .b058))))
            (.branch (cmp 1937 1289)
              (.const _ (g .b059))
              (.branch (cmp 3901 2596)
                (.const _ (g .b060))
                (.const _ (g .b061)))))
          (.branch (cmp 3728 2481)
            (.branch (cmp 3109 2069)
              (.const _ (g .b062))
              (.branch (cmp 2562 1705)
                (.const _ (g .b063))
                (.const _ (g .b064))))
            (.branch (cmp 3495 2326)
              (.branch (cmp 867 577)
                (.const _ (g .b065))
                (.const _ (g .b066)))
              (.branch (cmp 3229 2149)
                (.const _ (g .b067))
                (.const _ (g .b068))))))
        (.branch (cmp 1576 1049)
          (.branch (cmp 607 404)
            (.branch (cmp 1193 794)
              (.const _ (g .b069))
              (.branch (cmp 1504 1001)
                (.const _ (g .b070))
                (.const _ (g .b071))))
            (.branch (cmp 2473 1646)
              (.branch (cmp 3675 2446)
                (.const _ (g .b072))
                (.const _ (g .b073)))
              (.branch (cmp 2497 1662)
                (.const _ (g .b074))
                (.const _ (g .b075)))))
          (.branch (cmp 3257 2168)
            (.branch (cmp 3502 2331)
              (.const _ (g .b076))
              (.branch (cmp 3541 2357)
                (.const _ (g .b077))
                (.const _ (g .b078))))
            (.branch (cmp 3673 2445)
              (.branch (cmp 2967 1975)
                (.const _ (g .b079))
                (.const _ (g .b080)))
              (.branch (cmp 2031 1352)
                (.const _ (g .b081))
                (.const _ (g .b082)))))))
      (.branch (cmp 3674 2447)
        (.branch (cmp 787 524)
          (.branch (cmp 2525 1681)
            (.branch (cmp 697 464)
              (.const _ (g .b083))
              (.branch (cmp 2480 1651)
                (.const _ (g .b084))
                (.const _ (g .b085))))
            (.branch (cmp 3378 2249)
              (.branch (cmp 3309 2203)
                (.const _ (g .b086))
                (.const _ (g .b087)))
              (.branch (cmp 3839 2556)
                (.const _ (g .b088))
                (.const _ (g .b089)))))
          (.branch (cmp 3451 2298)
            (.branch (cmp 3235 2154)
              (.const _ (g .b090))
              (.branch (cmp 1667 1110)
                (.const _ (g .b091))
                (.const _ (g .b092))))
            (.branch (cmp 3751 2498)
              (.branch (cmp 2242 1493)
                (.const _ (g .b093))
                (.const _ (g .b094)))
              (.branch (cmp 494 329)
                (.const _ (g .b095))
                (.const _ (g .b096))))))
        (.branch (cmp 2774 1849)
          (.branch (cmp 3469 2311)
            (.branch (cmp 1695 1129)
              (.const _ (g .b097))
              (.branch (cmp 1237 824)
                (.const _ (g .b098))
                (.const _ (g .b099))))
            (.branch (cmp 1001 667)
              (.branch (cmp 1615 1076)
                (.const _ (g .b100))
                (.const _ (g .b101)))
              (.branch (cmp 2809 1872)
                (.const _ (g .b102))
                (.const _ (g .b103)))))
          (.branch (cmp 2331 1555)
            (.branch (cmp 3 2)
              (.const _ (g .b104))
              (.branch (cmp 3653 2436)
                (.const _ (g .b105))
                (.const _ (g .b106))))
            (.branch (cmp 2467 1648)
              (.branch (cmp 1275 851)
                (.const _ (g .b107))
                (.const _ (g .b108)))
              (.branch (cmp 2587 1731)
                (.const _ (g .b109))
                (.const _ (g .b110))))))))
  simpa only [Profile.band,decide_eq_true_eq,apply_ite g] using he

def xRank (h : Planned n x t) : Param n x (fun i => (t i).x) :=
  h.a.mode (h.parameter (fun j => j.bias.a₀)) (h.parameter (fun j => j.bias.a₁))
def y (h : Planned n x t) : Param n x (fun i => (t i).y) :=
  h.b.mode (h.parameter (fun j => j.bias.b₀)) (h.parameter (fun j => j.bias.b₁))
def z (h : Planned n x t) : Param n x (fun i => (t i).z) :=
  h.c.mode (h.parameter (fun j => j.bias.c₀)) (h.parameter (fun j => j.bias.c₁))
def left (h : Planned n x t) : Param n x (fun i => (t i).A) := h.a.sub h.xRank
def right (h : Planned n x t) : Param n x (fun i => (t i).B) := h.b.sub h.y
def rest (h : Planned n x t) : Param n x (fun i => (t i).C) := h.c.sub h.z
def p (h : Planned n x t) : Param n x (fun i => (t i).p) := h.left.add h.right
def k (h : Planned n x t) : Param n x (fun i => (t i).k) := h.xRank.add h.y
def m (h : Planned n x t) : Param n x (fun i => (t i).m) := h.p.add h.rest
def d (h : Planned n x t) : Param n x (fun i => (t i).d) := h.k.add h.z
def count (h : Planned n x t) : Known n x (fun z => (t z).count) := h.N.binom h.d
def freq (h : Planned n x t) : Known n x (fun z => (t z).freq) :=
  ((h.a.binom h.xRank).mul (h.b.binom h.y)).mul (h.c.binom h.z)

def capacity (h : Planned n x t) : Param n x (fun i => (t i).capacity) := by
  have e := (h.k.binom h.xRank).bitSize.sub (.const _ 2)
  simp only [bits,Nat.add_sub_cancel] at e
  exact e

def cushion (h : Planned n x t) : Param n x (fun i => (t i).cushion) :=
  let v := h.N.add (.const _ 1)
  (v.mul v).mul v

def base (h : Planned n x t) : Known n x (fun i => baseRate (t i)) := by
  have ht := (((Known.nat _ 4096).mul h.cushion.known).mul h.freq).mul (h.N.power 280873494)
  exact (ht.div (h.count.mul (h.N.power 100000000))).add (.nat _ 1)

def s (h : Planned n x t) : Param n x (fun i => (t i).s) := by
  have hr := (h.m.binom h.right).mul ((h.m.sub h.right).power 2)
  have hd := hr.mul h.d.pow2
  have e := (h.base.div hd).bitSize.sub (.const _ 2)
  simp only [bits,Nat.add_sub_cancel] at e
  exact e

theorem baseSize (h : Planned n x t) : Small n (fun i => baseRate (t i)) := h.base.small

theorem midSize (h : Planned n x t) : Small n (fun i => middle (t i)) :=
  h.capacity.span.pow2.small.mul h.baseSize

theorem rateSize (h : Planned n x t) : Small n (fun i => chartRate (t i)) :=
  h.capacity.span.pow2.small.mul h.midSize

def cubeBase (h : Planned n x t) :
    Batch n x (fun i => cube (t i).n) (fun i => baseRate (t i)) :=
  (h.N.fast.cube h.N.poly).grow (.by_le fun _ => Profile.cube_base _)

def chartCube (h : Planned n x t) :
    Batch n x (fun i => cube (t i).n) (fun i => chartRate (t i)) :=
  h.cubeBase.grow (.by_le fun _ => baseRate_le _)

def cellsBase {k : I → Nat} (h : Planned n x t) (g : Known n x k) :
    Batch n x (fun i => cells (t i).m (t i).d (k i)) (fun i => baseRate (t i)) :=
  (cells_work h.m h.d g).grow (.by_le fun _ => Profile.front_le _)

end Planned
end MSSC
