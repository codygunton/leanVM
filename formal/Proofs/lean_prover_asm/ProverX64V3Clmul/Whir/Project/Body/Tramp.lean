module

public import ProverX64V3Clmul.Whir.Project.Body.TrampChecks
public import ProverX64V3Clmul.Whir.Project.Body.Close

/-!
# The job of `Terms::project`: the trampoline's run

- `Jb`: what the trampoline finds, as facts about the claim's memory. `Inv`: the rows of the tasks that are done.
- `turn`: one task: the closure's run, and the row's `Vec` moved to its place in the output. `claims_of`: **`ProjectClaims`**, from the two passes of a sweep and the finish.
-/

namespace ProverX64V3Clmul.Whir.Project.Tramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.BasisTermsClosure0
open ProverX64V3Clmul.Whir.Project.Body (Tk Patterns Rings Finish Done close_run objIn objW)

@[expose] public section

/-- **The parts of the closure's run** that other files prove. -/
def Parts [Host] : Prop := ∀ x k kf ka kd y t o, Tk x k kf ka kd y t o → Patterns x k y t o ∧ Rings x k y t o ∧ Finish x k y t o

section
variable [Host]

/-- **What the trampoline finds**, for the claim of the tasks `a` to `b`. -/
structure Jb (x : Fx) (k kf ka kd : Nat) (y : Project.Lay) (a b : Nat) : Prop where
  ok : Ok x
  F : x.F = 80
  room : x.c.rt.budget + 1904 + 11984 + 80 ≤ x.S1
  rd : ∀ q, y.Rd q → x.Rd q
  inm : y.In x.m0.dmem
  sh : ∃ nL, Shape y nL
  ab : a < b
  bn : b ≤ y.n
  nlt : b < 2 ^ 64
  got : ∀ l ∈ ["malloc", "memset", "memcpy", "free"], In x.Rd (gotAddr l) 8 ∧ W8 x.m0.dmem (gotAddr l) (Kraken.label! l).toBitVec
  pc : Placed ProjectClosure0.code k
  pf : Placed BasisFlush.code kf
  pa : Placed Isa.RustcRustAlloc.code ka
  pd : Placed BasisProjectionProjection.code kd
  stp : ∀ s, ClaimNull (projCalls k) s → x.c.stp s
  out : ∀ t, a ≤ t → t < b → In x.Wr (y.outA t) 24
  outNw : NoWrap y.buf (24 * y.n)
  wr : ∀ q, x.Wr q → ∃ t, a ≤ t ∧ t < b ∧ InRange (y.outA t) 24 q

/-- The job's ghosts. -/
def G (y : Project.Lay) (a b : Nat) : Nat → BitVec 64
  | 18 => y.e
  | 19 => y.clo
  | 20 => y.bp
  | 21 => y.f
  | 22 => y.buf
  | 23 => BitVec.ofNat 64 a
  | 24 => BitVec.ofNat 64 b
  | _ => 0

def Gh (y : Project.Lay) (a b : Nat) (g : Nat → BitVec 64) : Prop := ∀ j, 18 ≤ j → j < 25 → g j = G y a b j

/-- **The first `i` tasks are done**, with the rows' blocks at `pn`. -/
structure Inv (y : Project.Lay) (a : Nat) (pn : Nat → BitVec 64) (i : Nat) (d : DataMem) : Prop where
  rows : ∀ u < i, RowAt d (y.outA (a + u)) (pn (a + u)) (y.row (a + u))

/-- At task `a + i`. -/
structure AtT (y : Project.Lay) (a b : Nat) (pn : Nat → BitVec 64) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  gh : Gh y a b g
  v25 : g 25 = BitVec.ofNat 64 (a + i)
  v26 : g 26 = BitVec.ofNat 64 (24 * (a + i))
  inv : Inv y a pn i d.dmem

end

end

public section

variable [Host] {x : Fx} {kt k kf ka kd : Nat} {y : Project.Lay} {a b : Nat}

/-- The regions of a cut of the trampoline. -/
theorem Jb.regs (J : Jb x k kf ka kd y a b) {B : Cut2} {W : List Write} {ow : List (Nat × Nat)} (hs : Walk.Shape { Lt with words := W } [] [] ow B) {g : Nat → BitVec 64} (hg : Gh y a b g)
    {new : List (BitVec 64 × Nat)} {d : MachineData} (hp : Hp x new d) (h3 : ∀ p ∈ ow, In x.Wr (g p.1) p.2) (h4 : ow.Pairwise fun p p' ↦ Apart (g p.1) p.2 (g p'.1) p'.2) : Regs x B new g := by
  refine hs.regs J.F.symm (by show ∀ o ∈ [], _; simp) (by show ∀ o ∈ [], _; simp) J.ok hp (fun p hp ↦ ?_) (by simp) (fun p hp ↦ .inl (h3 p hp)) h4 (by simp)
  have hp : p ∈ [(18, 8), (19, 16), (20, 8)] := by simpa [Lt] using hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · show In x.Rd (g 18) 8; rw [hg 18 (by decide) (by decide)]
    exact objIn J.inm J.rd (o := (y.e, [y.clo.toNat])) (by simp [Lay.objs]) (by show 0 < 1; decide)
  · show In x.Rd (g 19) 16; rw [hg 19 (by decide) (by decide)]
    exact objIn J.inm J.rd (o := (y.clo, [y.bp.toNat, y.f.toNat])) (by simp [Lay.objs]) (by show 0 < 2; decide)
  · show In x.Rd (g 20) 8; rw [hg 20 (by decide) (by decide)]
    exact objIn J.inm J.rd (o := (y.bp, [y.buf.toNat])) (by simp [Lay.objs]) (by show 0 < 1; decide)

/-- The regions' places, which the code loads. -/
theorem ali {B : Cut2} {rest : List (Nat × Nat)} (hB : B.rs = (17, 88) :: ([(18, 8), (19, 16), (20, 8)] ++ rest)) {g : Nat → BitVec 64} {d : MachineData} {al : List (Sym × Nat × Int)}
    (ha : B.aliases = alT ++ al) (h : ∀ q ∈ al, q.1.eval (B.envAt kt g d) = (B.envAt kt g d).base q.2.1 + BitVec.ofInt 64 q.2.2) : AliasOk kt B g d := by
  intro q hq
  rw [ha] at hq
  rcases List.mem_append.mp hq with hq | hq
  · simp only [alT, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [show (B.envAt kt g d).base 2 = g 19 from rs_base (p := (19, 16)) (by rw [hB]; rfl)]; exact (BitVec.add_zero _).symm
    · rw [show (B.envAt kt g d).base 3 = g 20 from rs_base (p := (20, 8)) (by rw [hB]; rfl)]; exact (BitVec.add_zero _).symm
  · exact h q hq

/-- **The job's memory**, where the bytes that it reads are the same. -/
theorem In_same {d d' : DataMem} (h : y.In d) (hs : ∀ q, y.Rd q → d'.get? q = d.get? q) : y.In d' where
  objs := fun o ho ↦ ⟨(h.objs o ho).1, fun i hi ↦ ((h.objs o ho).2 i hi).of_agree fun u hu ↦ hs _ (.inl ⟨o, ho, by
    rw [shift_add]; exact sub_range (h.objs o ho).1 (by omega)⟩)⟩
  regs := fun o ho ↦ ⟨(h.regs o ho).1, fun i hi ↦ (hs _ (.inr ⟨o, ho, sub_range (h.regs o ho).1 hi⟩)).trans ((h.regs o ho).2 i hi)⟩
  aligned := h.aligned

/-- **The closure is called** for task `t`. -/
theorem Jb.tk (J : Jb x k kf ka kd y a b) {new : List (BitVec 64 × Nat)} {m : MachineData} (hp : Hp x new m) (hr : rspOf m = rspOf x.m0 - BitVec.ofNat 64 x.F) {W : BitVec 64 → Prop}
    (hW : ∀ q, W q → x.Bd q) {t : Nat} (ht : t < b) {o : BitVec 64} : Tk (x.own new m 11984 W) k kf ka kd y t o where
  ok := J.ok.own hp hr (by rw [J.F]; have := J.room; omega) (by decide) hW
  F := rfl
  room := by show x.c.rt.budget + 1904 + 11984 ≤ x.S1 - x.F; rw [J.F]; have := J.room; omega
  rd := J.rd
  inm := In_same J.inm fun q hq ↦ hp.read J.ok (J.rd q hq)
  sh := J.sh
  ht := Nat.lt_of_lt_of_le ht J.bn
  got := fun l hl ↦ ⟨(J.got l hl).1, (J.got l hl).2.same fun u hu ↦ hp.read J.ok ((J.got l hl).1.2.2 u hu)⟩
  pc := J.pc
  pf := J.pf
  pa := J.pa
  pd := J.pd
  stp := J.stp

/-! ## The rows -/

omit [Host] in
/-- Where the row's `Vec` and its bytes are the same. -/
theorem RowAt.same {d d' : DataMem} {p q : BitVec 64} {r : Array E} (h : RowAt d p q r) (h1 : ∀ i < 24, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i))
    (h2 : ∀ i < 24 * r.size, d'.get? (q + BitVec.ofNat 64 i) = d.get? (q + BitVec.ofNat 64 i)) : RowAt d' p q r :=
  ⟨h.1.of_agree fun u hu ↦ by rw [shift_add]; exact h1 _ (by omega), h.2.1.of_agree fun u hu ↦ by rw [shift_add]; exact h1 _ (by omega),
    h.2.2.1.of_agree fun u hu ↦ by rw [shift_add]; exact h1 _ (by omega), fun i hi ↦ (h2 i hi).trans (h.2.2.2 i hi)⟩

omit [Host] in
theorem blocks_congr {pn pn' : Nat → BitVec 64} {a : Nat} : ∀ i, (∀ u < i, pn' (a + u) = pn (a + u)) → y.blocks pn' a i = y.blocks pn a i
  | 0, _ => rfl
  | i + 1, h => by rw [Lay.blocks, Lay.blocks, h i (by omega), blocks_congr i fun u hu ↦ h u (by omega)]

omit [Host] in
theorem blocks_mem {pn : Nat → BitVec 64} {a : Nat} : ∀ {i u : Nat}, u < i → (pn (a + u), 24 * y.nT) ∈ y.blocks pn a i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | i + 1, u, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    exacts [List.mem_cons_of_mem _ (blocks_mem h), List.mem_cons_self ..]

omit [Host] in
/-- The places of two tasks. -/
theorem out_apart (hw : NoWrap y.buf (24 * y.n)) {t u : Nat} (ht : t < y.n) (hu : u < y.n) (hne : t ≠ u) {q : BitVec 64} (h : InRange (y.outA t) 24 q) : ¬ InRange (y.outA u) 24 q := by
  have e : ∀ {t}, t < y.n → (y.outA t).toNat = y.buf.toNat + 24 * t := fun ht ↦ ChunkWalk.toNat_off hw (by omega)
  have w : ∀ {t}, t < y.n → NoWrap (y.outA t) 24 := fun ht ↦ by unfold NoWrap at hw ⊢; rw [e ht]; omega
  rw [inRange_iff (w ht), e ht] at h
  rw [inRange_iff (w hu), e hu]
  omega

/-- At the closure's return: the row's `Vec` in the frame. -/
structure AtB (y : Project.Lay) (a b : Nat) (pn : Nat → BitVec 64) (i : Nat) (p : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  gh : Gh y a b g
  v27 : g 27 = BitVec.ofNat 64 (a + i + 1)
  v26 : g 26 = BitVec.ofNat 64 (24 * (a + i))
  v31 : g 31 = y.outA (a + i)
  inv : Inv y a pn i d.dmem
  row : RowAt d.dmem (g 17 + BitVec.ofNat 64 8) p (y.row (a + i))

/-- The rows that are done stay. -/
theorem Inv.same (J : Jb x k kf ka kd y a b) (hsz : ∀ t, (y.row t).size = y.nT) {pn : Nat → BitVec 64} {i : Nat} (hi : a + i ≤ b) {d d' : DataMem} (h : Inv y a pn i d)
    (hs : ∀ q, (∃ u < i, InRange (y.outA (a + u)) 24 q) ∨ (∃ c ∈ y.blocks pn a i, InRange c.1 c.2 q) → d'.get? q = d.get? q) (hw : ∀ c ∈ y.blocks pn a i, NoWrap c.1 c.2) : Inv y a pn i d' :=
  ⟨fun u hu ↦ RowAt.same (h.rows u hu) (fun j hj ↦ hs _ (.inl ⟨u, hu, sub_range (J.out (a + u) (by omega) (by omega)).1 hj⟩)) fun j hj ↦ hs _ (.inr ⟨_, blocks_mem hu, sub_range (hw _ (blocks_mem hu)) (by
    rw [hsz] at hj; exact hj)⟩)⟩

/-- **One task**, up to the closure's return. -/
theorem turn (J : Jb x k kf ka kd y a b) (hP : Parts) (hk : Placed code kt) (hsz : ∀ t, (y.row t).size = y.nT) {pn : Nat → BitVec 64} {i N : Nat} (hi : a + i < b) {g : Nat → BitVec 64} {st : MachineState}
    (h : HAt x kt tT (y.blocks pn a i) (AtT y a b pn i) g st)
    (hnext : ∀ p g' st', HAt x kt tB ((p, 24 * y.nT) :: y.blocks pn a i) (AtB y a b pn i p) g' st' → x.c.Go N ((p, 24 * y.nT) :: y.blocks pn a i ++ x.old) st') :
    x.c.Go (N + 11) (y.blocks pn a i ++ x.old) st := by
  have hx := J.ok
  have hroom := J.room
  have hnlt := J.nlt
  have hrsp := hx.rsp
  refine go_run (h.walk hx hk wT ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inr ?_), trivial⟩)
  obtain ⟨hm, -, hpc, hra⟩ := hl
  have hr := h.rsp hm eT.2.1
  obtain ⟨hw1, hl1⟩ := Body.callC_leaf eT.1
  obtain ⟨hp1, hs1⟩ := h.leaf hx hm (by rw [J.F]; exact hw1) hl1
  have hfb := hx.fb h.at2.fixed
  rw [J.F] at hfb
  have hr' : (rspOf st1.data).toNat = (rspOf x.m0).toNat - 80 := by rw [hr, J.F, ChunkWalk.toNat_sub (by omega)]
  have eg : rspOf st1.data = g 17 := BitVec.eq_of_toNat_eq (by omega)
  have eo : (g 17 + BitVec.ofNat 64 8).toNat = (rspOf x.m0).toNat - 80 + 8 := by rw [toNat_add_ofNat _ _ (by omega)]; omega
  have ho : NoWrap (g 17 + BitVec.ofNat 64 8) 24 := by unfold NoWrap; omega
  have hoB : ∀ q, InRange (g 17 + BitVec.ofNat 64 8) 24 q → x.Bd q := fun q hq ↦ by rw [inRange_iff ho, eo] at hq; unfold Fx.Bd; rw [J.F]; omega
  have he : Kraken.Labels.label! "_RNCNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open5basisNtB6_5Terms7project0Ba_" = Host.addrOf k := J.pc.label (j := 0) rfl
  have e1 : st1 = ⟨st1.data, Host.addrOf k⟩ := by obtain ⟨m, pc⟩ := st1; simp only at hpc; rw [hpc, he]
  have T := J.tk hp1 hr hoB hi (o := g 17 + BitVec.ofNat 64 8)
  obtain ⟨p1, p2, p3⟩ := hP _ _ _ _ _ _ _ _ T
  have hE0 := T.enter (Hp.own hx hp1 hr hoB) ((hm.regs .rdi _ eT.2.2.1).trans (by
      show Env.base _ 0 + _ = _
      rw [rs_base (p := (17, 88)) rfl]; rfl)) ((hm.regs .rsi _ eT.2.2.2.1).trans (h.p.gh 21 (by decide) (by decide))) ((hm.regs .rdx _ eT.2.2.2.2).trans h.p.v25)
  rw [e1]
  refine close_run T p1 p2 p3 ⟨ho, by decide, fun i hi ↦ inRange_lt hi⟩ hE0 fun p st2 D ↦ ?_
  have hE := Eff.own hx hp1 hr hoB D.hp D.saved
  have hfr : ∀ q, InRange (rspOf st1.data) 8 q ∨ InRange (g 17 + BitVec.ofNat 64 8) 24 q → scratchRet x.m0 x.S1 q := fun q hq ↦ by
    rcases hq with hq | hq
    · rw [inRange_iff (by omega)] at hq; exact (hx.scrR q).2 (by omega)
    · have := hoB q hq; unfold Fx.Bd at this; rw [J.F] at this; exact (hx.scrR q).2 (by omega)
  have keep : ∀ q, Live x (y.blocks pn a i) q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    (hE.same q (.inr hq) fun h' ↦ hx.live_off hp1 hq (hfr q h')).trans (hs1 q hq (by rintro ⟨_, h, _⟩; cases h))
  have hR := h.retAt (B := tR) (σ := [(27, .bin .add .W64 (.var 25) (.lit 1)), (31, .bin .add .W64 (.var 22) (.var 26))]) (res := []) (lim := []) (clim := [(0, 0, 32)])
    (P' := fun g d ↦ AtB y a b pn i p g d) hx hm hra rfl (by rw [J.F]; exact eT.1) (fun _ h ↦ h) h.regs (W := fun q ↦ InRange (rspOf st1.data) 8 q ∨ InRange (g 17 + BitVec.ofNat 64 8) 24 q)
    (fun q hq ↦ .inl ⟨_, List.mem_singleton_self _, _, _, show (tT.envAt kt g st.data).regions[0]? = some (g 17, 88) from by show (tT.regions g)[0]? = _; rw [Cut.regions_get]; rfl, by
      have := hfr q hq
      rcases hq with hq | hq
      · rw [inRange_iff (by omega)] at hq; simp only; omega
      · rw [inRange_iff ho, eo] at hq; simp only; omega, by
      rcases hq with hq | hq
      · rw [inRange_iff (by omega)] at hq; simp only; omega
      · rw [inRange_iff ho, eo] at hq; simp only; omega⟩) (show Back x _ _ st1 st2 _ from ⟨D.pc, D.rsp, hE⟩)
    (fun g d hQ hp ↦ ⟨J.regs (B := tR) (ow := []) ⟨rfl, rfl, rfl, rfl, rfl⟩ hQ.gh hp (by simp) List.Pairwise.nil, ali (rest := []) (al := []) rfl rfl (by simp)⟩) fun hp2 _ _ ↦ ?_
  · have v31 := hR.p.v31
    refine hnext p _ st2 (hR.recut hx [] [] rB (J.regs (B := tB) (ow := [(31, 24)]) ⟨rfl, rfl, rfl, rfl, rfl⟩ hR.p.gh hR.hp (fun q hq ↦ ?_) (List.pairwise_singleton _ _))
      (ali (rest := [(31, 24)]) (al := [(.bin .add .W64 (.var 22) (.var 26), 4, 0)]) rfl rfl fun q hq ↦ ?_) (fun _ _ h ↦ absurd h List.not_mem_nil) (fun _ _ h ↦ absurd h List.not_mem_nil) hR.p)
    · obtain rfl := List.mem_singleton.mp hq
      rw [v31]; exact J.out _ (by omega) hi
    · obtain rfl := List.mem_singleton.mp hq
      rw [show (Cut.envAt tB.toCut kt _ st2.data).base 4 = _ from rs_base (A := tB) (p := (31, 24)) rfl, v31]
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      show BinOp.apply .add .W64 (g 22) (g 26) = _
      rw [ChunkWalk.add64, h.p.gh 22 (by decide) (by decide), h.p.v26]; rfl
  · refine ⟨fun j h1 h2 ↦ ?_, ?_, h.p.v26, ?_, h.p.inv.same J hsz (by omega) (fun q hq ↦ ?_) (fun c hc ↦ h.hp.noWrap hc), D.row⟩
    · rcases (by omega : j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h.p.gh _ h1 h2
    · show BinOp.apply .add .W64 (g 25) (BitVec.ofNat 64 1) = _
      rw [ChunkWalk.add64, h.p.v25, ← BitVec.ofNat_add]
    · show BinOp.apply .add .W64 (g 22) (g 26) = _
      rw [ChunkWalk.add64, h.p.gh 22 (by decide) (by decide), h.p.v26]; rfl
    · rcases hq with ⟨u, hu, hq⟩ | hq
      · refine keep q (.inr (.inl ?_))
        have hI := J.out (a + u) (by omega) (by omega)
        obtain ⟨j, hj, rfl⟩ := addr_of_range ((inRange_iff hI.1).1 hq).1 ((inRange_iff hI.1).1 hq).2
        exact hI.2.2 j hj
      · exact keep q (.inr (.inr hq))

/-- The ghosts' blocks with one more task. -/
def ins (pn : Nat → BitVec 64) (t : Nat) (p : BitVec 64) (u : Nat) : BitVec 64 := if u = t then p else pn u

omit [Host] in
theorem blocks_ins {pn : Nat → BitVec 64} {a i : Nat} {p : BitVec 64} : y.blocks (ins pn (a + i) p) a (i + 1) = (p, 24 * y.nT) :: y.blocks pn a i := by
  rw [Lay.blocks, blocks_congr (pn := pn) i fun u hu ↦ ite_eq_right (by omega), ins, ite_eq_left rfl]

/-- **The row's `Vec` goes to its place**: the walk from the closure's return, at either of its leaves. -/
theorem stored (J : Jb x k kf ka kd y a b) (hsz : ∀ t, (y.row t).size = y.nT) {pn : Nat → BitVec 64} {i : Nat} (hi : a + i < b) {p : BitVec 64} {g : Nat → BitVec 64} {st st' : MachineState}
    (h : HAt x kt tB ((p, 24 * y.nT) :: y.blocks pn a i) (AtB y a b pn i p) g st) {S : SState} (hS : S ∈ [wB.S0, wB.S1]) (hm : Match (tB.envAt kt g st.data) S st'.data)
    (hs : Same x ((p, 24 * y.nT) :: y.blocks pn a i) st.data.dmem st'.data.dmem (InLim (tB.envAt kt g st.data) [(4, 0, 24)])) : Inv y a (ins pn (a + i) p) (i + 1) st'.data.dmem := by
  have hx := J.ok
  have hb := J.bn
  have hI := J.out (a + i) (by omega) hi
  have e31 := h.p.v31
  have b4 : (tB.envAt kt g st.data).regions[4]? = some (g 31, 24) := by show (tB.regions g)[4]? = _; rw [Cut.regions_get]; rfl
  have lim : ∀ q, InLim (tB.envAt kt g st.data) [(4, 0, 24)] q → InRange (y.outA (a + i)) 24 q := fun q hq ↦ by
    obtain ⟨t', ht, bb, sz, hh, e1, e2⟩ := hq
    obtain rfl := List.mem_singleton.mp ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (b4.symm.trans hh))
    rw [e31] at e1 e2
    exact (inRange_iff hI.1).2 ⟨by simpa only [Nat.add_zero] using e1, e2⟩
  have blk : ∀ c ∈ (p, 24 * y.nT) :: y.blocks pn a i, ∀ q, InRange c.1 c.2 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun c hc q hq ↦ by
    refine hs q (.inr (.inr ⟨c, hc, hq⟩)) fun h' ↦ (hx.blk_off (h.hp.byte hc hq).2).2.1 ?_
    obtain ⟨j, hj, rfl⟩ := addr_of_range ((inRange_iff hI.1).1 (lim q h')).1 ((inRange_iff hI.1).1 (lim q h')).2
    exact hI.2.2 j hj
  have old : Inv y a pn i st'.data.dmem := h.p.inv.same J hsz (by omega) (fun q hq ↦ by
    rcases hq with ⟨u, hu, hq⟩ | ⟨c, hc, hq⟩
    · have hIu := J.out (a + u) (by omega) (by omega)
      refine hs q (.inr (.inl ?_)) fun h' ↦ out_apart J.outNw (by omega) (by omega) (by omega) hq (lim q h')
      obtain ⟨j, hj, rfl⟩ := addr_of_range ((inRange_iff hIu.1).1 hq).1 ((inRange_iff hIu.1).1 hq).2
      exact hIu.2.2 j hj
    · exact blk c (List.mem_cons_of_mem _ hc) q hq) fun c hc ↦ h.hp.noWrap (List.mem_cons_of_mem _ hc)
  refine ⟨fun u hu ↦ ?_⟩
  by_cases e : u = i
  · subst e
    rw [show ins pn (a + u) p (a + u) = p from ite_eq_left rfl]
    obtain ⟨z1, z2⟩ := zB S hS
    obtain ⟨r1, r2, r3, r4⟩ := h.p.row
    have w : ∀ i < 3, ∀ {v : Nat}, WordAt st.data.dmem (g 17 + BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * i)) 8 v → W8 st'.data.dmem (y.outA (a + u) + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 v) :=
      fun i hi v hv ↦ by
        have := wrote8 hm b4 (o := 8 * i) (by omega) (by omega) z1 (z2 i hi).1
        rw [(z2 i hi).2, load8 (b := g 17) (v := BitVec.ofNat 64 v) (rs_base (p := (17, 88)) rfl) (by rw [← shift_add]; exact W8.of_wordAt hv), e31] at this
        exact this
    have hlt : (y.row (a + u)).size < 2 ^ 64 := by
      have := (h.hp.blk _ (List.mem_cons_self ..)).lt
      rw [hsz]; simp only at this; omega
    have cv : ∀ {d : DataMem} {q : BitVec 64} {v : Nat}, v < 2 ^ 64 → W8 d q (BitVec.ofNat 64 v) → WordAt d q 8 v := fun hv h ↦ by
      have := h.wordAt; rwa [ChunkWalk.toNat_ofNat_of hv] at this
    exact ⟨cv hlt (w 0 (by decide) r1), cv p.isLt (w 1 (by decide) r2), cv hlt (w 2 (by decide) r3), fun j hj ↦ (blk _ (List.mem_cons_self ..) _ (sub_range (h.hp.noWrap (List.mem_cons_self ..)) (by
      rw [hsz] at hj; exact hj))).trans (r4 j hj)⟩
  · rw [show ins pn (a + i) p (a + u) = pn (a + u) from ite_eq_right (by omega)]
    exact old.rows u (by omega)

/-- An edge that sets later ghosts only. -/
theorem Gh.next {g : Nat → BitVec 64} (h : Gh y a b g) {E : Env} (hE : E.vars = g) {σ : List (Nat × Sym)} (hσ : ∀ p ∈ σ, 25 ≤ p.1) : Gh y a b (gOf σ E) := fun j h1 h2 ↦ by
  have : σ.lookup j = none := by
    induction σ with
    | nil => rfl
    | cons p σ ih =>
      rw [List.lookup_cons, show (j == p.1) = false from by have := hσ p (List.mem_cons_self ..); simpa using (by omega : j ≠ p.1)]
      exact ih fun p hp ↦ hσ p (List.mem_cons_of_mem _ hp)
  show (sv σ j).eval E = _
  unfold sv
  rw [this]
  show E.vars j = _
  rw [hE]; exact h j h1 h2

omit [Host] in
theorem shT : Walk.Shape { Lt with words := pushT ++ Lt.words } [] [] [] tT := ⟨rfl, rfl, rfl, rfl, rfl⟩
omit [Host] in
theorem sh0 : Walk.Shape { Lt with words := Lt.words } [] [] [] t0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem goodT (J : Jb x k kf ka kd y a b) {new : List (BitVec 64 × Nat)} {pn : Nat → BitVec 64} {i : Nat} : Good x kt tT new (AtT y a b pn i) := fun _ _ hQ hp ↦
  ⟨J.regs shT hQ.gh hp (by simp) List.Pairwise.nil, ali (rest := []) (al := []) rfl rfl (by simp)⟩

/-- **The next task.** -/
theorem next (J : Jb x k kf ka kd y a b) (hsz : ∀ t, (y.row t).size = y.nT) {pn : Nat → BitVec 64} {i : Nat} (hi : a + i < b) {p : BitVec 64} {g : Nat → BitVec 64} {st st' : MachineState}
    (h : HAt x kt tB ((p, 24 * y.nT) :: y.blocks pn a i) (AtB y a b pn i p) g st) {cs : List (SBool × Bool)} (hl : (⟨cs, wB.S0, .at tT.i⟩ : Leaf).Holds (tB.envAt kt g st.data) kt st') :
    HAt x kt tT ((p, 24 * y.nT) :: y.blocks pn a i) (AtT y a b (ins pn (a + i) p) (i + 1)) (gOf [(25, .var 27), (26, .bin .add .W64 (.lit 24) (.var 26))] (tB.envAt kt g st.data)) st' :=
  h.to J.ok (goodT J) J.F hl eB fun _ hsm ↦ ⟨h.p.gh.next rfl (by simp), h.p.v27, by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 26) = _
    rw [ChunkWalk.add64, h.p.v26, ← BitVec.ofNat_add]; congr 1; omega, stored J hsz hi h (by simp) hl.1 hsm⟩

/-- **All tasks of the claim.** -/
theorem loop (J : Jb x k kf ka kd y a b) (hP : Parts) (hk : Placed code kt) (hsz : ∀ t, (y.row t).size = y.nT)
    (hend : ∀ pn st', st'.pc = retOf x.m0 → rspOf st'.data = rspOf x.m0 + 8#64 → (∀ r, calleeSaved r = true → st'.data.regs.get64 r = x.m0.regs.get64 r) → Hp x (y.blocks pn a (b - a)) st'.data →
      Inv y a pn (b - a) st'.data.dmem → x.c.End (y.blocks pn a (b - a) ++ x.old) st') :
    ∀ r i pn g st, a + i + r + 1 = b → HAt x kt tT (y.blocks pn a i) (AtT y a b pn i) g st → x.c.Go (11 * r + 11) (y.blocks pn a i ++ x.old) st := by
  have hx := J.ok
  have hnlt := J.nlt
  intro r
  induction r with
  | zero =>
    intro i pn g st hr h
    refine turn J hP hk hsz (N := 0) (by omega) h fun p g1 st1 h1 ↦ go_end (h1.walk hx hk wB ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ .done _ (.inr ?_), trivial⟩)
    · have hc := hl.2.1.1
      exact absurd (show ((!(SBool.cmp .eq .W64 (.var 24) (.var 27)).eval (tB.envAt kt g1 st1.data)) = true) from hc) (by
        rw [ChunkWalk.ev_eq, decide_eq_true (show Sym.eval (tB.envAt kt g1 st1.data) (.var 24) = Sym.eval (tB.envAt kt g1 st1.data) (.var 27) by
          show g1 24 = g1 27
          rw [h1.p.gh 24 (by decide) (by decide), h1.p.v27, hr.symm]; rfl)]; decide)
    · obtain ⟨q1, q2, q3, q4, q5⟩ := h1.leave (lim := [(4, 0, 24)]) hx hl.1 hl.2.2 (by rw [J.F]; exact xB) (by decide)
      have hv := stored J hsz (by omega) h1 (by simp) hl.1 q5
      have e : b - a = i + 1 := by omega
      have := hend (ins pn (a + i) p) st' q1 q2 q3 (by rw [e, blocks_ins]; exact q4) (by rw [e]; exact hv)
      rwa [e, blocks_ins] at this
  | succ r ih =>
    intro i pn g st hr h
    rw [show 11 * (r + 1) + 11 = (11 * r + 11) + 11 by omega]
    refine turn J hP hk hsz (by omega) h fun p g1 st1 h1 ↦ go_run (h1.walk hx hk wB ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ (.inr ?_), fun st' hl ↦ ?_, trivial⟩)
    · rw [← blocks_ins]
      refine ih (i + 1) (ins pn (a + i) p) (gOf [(25, .var 27), (26, .bin .add .W64 (.lit 24) (.var 26))] (tB.envAt kt g1 st1.data)) st' (by omega) ?_
      rw [blocks_ins]
      exact next J hsz (by omega) h1 hl
    · have hc := hl.2.1.1
      refine absurd (show ((!(SBool.cmp .eq .W64 (.var 24) (.var 27)).eval (tB.envAt kt g1 st1.data)) = false) from hc) ?_
      rw [ChunkWalk.ev_eq, decide_eq_false (show ¬ Sym.eval (tB.envAt kt g1 st1.data) (.var 24) = Sym.eval (tB.envAt kt g1 st1.data) (.var 27) from fun e ↦ by
        have e : g1 24 = g1 27 := e
        rw [h1.p.gh 24 (by decide) (by decide), h1.p.v27] at e
        have := congrArg BitVec.toNat e
        rw [ChunkWalk.toNat_ofNat_of (by omega)] at this
        rw [show (G y a b 24).toNat = b from ChunkWalk.toNat_ofNat_of hnlt] at this
        omega)]
      decide

omit [Host] in
theorem row_size (t : Nat) : (y.row t).size = y.nT := by
  show (ProverAsm.Model.Whir.StackOpen.Projection.finish _ _ _).size = _
  rw [(ProverAsm.Model.Whir.StackOpen.finish_row _ _ _).1, Array.size_replicate]; rfl

omit [Host] in
theorem gh0 [Kraken.Labels] : Gh y a b (g0 x (G y a b)) := fun _ h1 _ ↦ ite_eq_right (by omega)

/-- **The trampoline's entry.** -/
theorem enter0 (J : Jb x k kf ka kd y a b) (hp : Hp x [] x.m0) (h1 : NativeRustcX64.reg x.m0 .rdi = y.e) (h2 : (NativeRustcX64.reg x.m0 .rsi).toNat = a)
    (h3 : (NativeRustcX64.reg x.m0 .rdx).toNat = b) : HAt x kt t0 [] (fun g _ ↦ Gh y a b g) (g0 x (G y a b)) ⟨x.m0, Host.addrOf kt⟩ := by
  have hg : Gh y a b (g0 x (G y a b)) := gh0
  have hnlt := J.nlt
  have hab := J.ab
  have hrs : t0.rs = (17, 88) :: ([(18, 8), (19, 16), (20, 8)] ++ []) := rfl
  have b1 : (t0.envAt kt (g0 x (G y a b)) x.m0).base 1 = y.e := rs_base (p := (18, 8)) rfl
  have b2 : (t0.envAt kt (g0 x (G y a b)) x.m0).base 2 = y.clo := rs_base (p := (19, 16)) rfl
  have b3 : (t0.envAt kt (g0 x (G y a b)) x.m0).base 3 = y.bp := rs_base (p := (20, 8)) rfl
  have W : ∀ {o : BitVec 64 × List Nat} {i : Nat} {v : BitVec 64}, o ∈ y.objs → o.2[i]? = some v.toNat → W8 x.m0.dmem (o.1 + BitVec.ofNat 64 (8 * i)) v := fun ho hi ↦ by
    have := objW J.inm ho hi; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · refine .enter J.ok hp (J.regs sh0 hg hp (by simp) List.Pairwise.nil) rfl rfl (fun p hp ↦ ?_) (fun w hw ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) (ali (rest := []) (al := []) rfl rfl (by simp)) hg
    · rw [J.F]
      simp only [t0, Lay.cut, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · refine .inr (.inr (h1.trans ?_))
        show _ = (t0.envAt kt _ x.m0).base 1 + BitVec.ofInt 64 0
        rw [b1]; exact (BitVec.add_zero _).symm
      · exact .inr (.inr (BitVec.eq_of_toNat_eq (h2.trans (ChunkWalk.toNat_ofNat_of (by omega)).symm)))
      · exact .inr (.inr (BitVec.eq_of_toNat_eq (h3.trans (ChunkWalk.toNat_ofNat_of hnlt).symm)))
      all_goals exact .inr (.inl rfl)
    · rw [J.F]
      simp only [t0, Lay.cut, Lt, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · refine .inr fun i hi ↦ ?_
        show x.m0.dmem.get? ((t0.envAt kt _ x.m0).base 1 + _) = _
        rw [b1]; exact (W (o := (y.e, [y.clo.toNat])) (i := 0) (by simp [Lay.objs]) rfl).get hi
      · refine .inr fun i hi ↦ ?_
        show x.m0.dmem.get? ((t0.envAt kt _ x.m0).base 2 + _) = _
        rw [b2]; exact (W (o := (y.clo, [y.bp.toNat, y.f.toNat])) (i := 0) (by simp [Lay.objs]) rfl).get hi
      · refine .inr fun i hi ↦ ?_
        show x.m0.dmem.get? ((t0.envAt kt _ x.m0).base 2 + _) = _
        rw [b2]; exact (W (o := (y.clo, [y.bp.toNat, y.f.toNat])) (i := 1) (by simp [Lay.objs]) rfl).get hi
      · refine .inr fun i hi ↦ ?_
        show x.m0.dmem.get? ((t0.envAt kt _ x.m0).base 3 + _) = _
        rw [b3]; exact (W (o := (y.bp, [y.buf.toNat])) (i := 0) (by simp [Lay.objs]) rfl).get hi

/-- **To the first task.** -/
theorem enter (J : Jb x k kf ka kd y a b) (hp : Hp x [] x.m0) (hk : Placed code kt) (h1 : NativeRustcX64.reg x.m0 .rdi = y.e) (h2 : (NativeRustcX64.reg x.m0 .rsi).toNat = a)
    (h3 : (NativeRustcX64.reg x.m0 .rdx).toNat = b) : Eventually (x.c.tr ([] ++ x.old)) (fun st ↦ ∃ g, HAt x kt tT [] (AtT y a b (fun _ ↦ 0) 0) g st) ⟨x.m0, Host.addrOf kt⟩ := by
  have h0 := enter0 (kt := kt) J hp h1 h2 h3
  have hnlt := J.nlt
  have hab := J.ab
  generalize g0 x (G y a b) = g at h0
  have e23 : (g 23).toNat = a := (congrArg BitVec.toNat (h0.p 23 (by decide) (by decide))).trans (ChunkWalk.toNat_ofNat_of (by omega))
  have e24 : (g 24).toNat = b := (congrArg BitVec.toNat (h0.p 24 (by decide) (by decide))).trans (ChunkWalk.toNat_ofNat_of hnlt)
  have hult : (SBool.cmp .ult .W64 (.var 23) (.var 24)).eval (t0.envAt kt g x.m0) = true := by
    rw [ChunkWalk.ev_ult]
    exact decide_eq_true (show (g 23).toNat < (g 24).toNat by omega)
  refine h0.walk J.ok hk w0 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ .done _ ⟨_, h0.to J.ok (goodT J) J.F hl e0 fun _ _ ↦ ⟨h0.p.next rfl (by simp), ?_, ?_, ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩⟩⟩, trivial⟩
  · refine absurd (show (!(SBool.cmp .ult .W64 (.var 23) (.var 24)).eval (t0.envAt kt g x.m0)) = true from hl.2.1.1) ?_
    rw [hult]; decide
  · exact BitVec.eq_of_toNat_eq (e23.trans (ChunkWalk.toNat_ofNat_of (by omega)).symm)
  · have hn : 24 * a < 2 ^ 64 := by have := J.outNw; have := J.bn; unfold NoWrap at *; omega
    show (Body.sz24 23).eval (t0.envAt kt g x.m0) = _
    exact BitVec.eq_of_toNat_eq ((Body.sz24_eval (N := a) e23 hn).trans (ChunkWalk.toNat_ofNat_of (by omega)).symm)

/-- **The job's claims**, from the parts of the closure's run. -/
theorem claims_of (hP : Parts) : ProjectClaims := by
  intro kt k kf kd ka ht hk hf hd ha stp hstp y rt S T tbs job cell J e hJ c hc m ks hpre hgot _ hB _ he _ _
  obtain ⟨p1, p2, p3, p4, p5, p6, -, -, -, p10⟩ := hpre
  rw [Slots.wr_none]
  rw [show SlotMid Slots.none c.worker (Slots.none.H c.worker m.dmem) = fun _ _ ↦ True from by
    funext bs d; exact propext ⟨fun _ ↦ trivial, fun _ ↦ ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩⟩]
  have hab : c.start < c.stop := hc.1
  have hbn : c.stop ≤ y.n := by have := hc.2.1; rwa [hJ.tasks] at this
  have hmJ : ∀ q, y.Rd q → m.dmem.get? q = e.get? q := fun q hq ↦ he q ⟨.inl hq, id⟩
  have hWJ : ∀ q, outW y c q → J q ∧ ¬ HeapGot q := fun q ⟨t, _, h2, h3⟩ ↦ hJ.out t (by omega) q h3
  have hroom := hJ.room
  unfold frames at hroom
  have hgA : ∀ q, HeapGot q → ¬ scratchRet m S q := fun q ⟨l, hl, _, hq⟩ hs ↦ by
    have hw := (hgot.1 l hl).2
    obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_iff hw).1 hq).1 ((inRange_iff hw).1 hq).2
    exact hgot.2 _ hs l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide)
  have hgM : ∀ q, HeapGot q → (m.dmem.get? q).isSome := fun q ⟨l, hl, _, hq⟩ ↦ by
    have hw := (hgot.1 l hl).2
    obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_iff hw).1 hq).1 ((inRange_iff hw).1 hq).2
    exact (hgot.1 l hl).1.1 i hi
  let x : Fx := ⟨⟨rt, S, tbs c.worker, RdNum False (tbs c.worker) y.Rd, outW y c, m, stp, SlotEnd Slots.none (rowsQ y) c m⟩, [], m, S, 80, outW y c⟩
  have hrd : ∀ q, x.Rd q → y.Rd q ∨ HeapGot q := fun q hq ↦ hq.imp_left fun h ↦ h.elim id fun h ↦ h.1.elim
  have hx : Ok x :=
    { stk := p4, room := by show 80 ≤ S; omega, al := p5, fal := by show 80 % 16 = 0; decide, sub := fun _ h ↦ h, wr := fun _ h ↦ .inl h, wrS := fun q h hs ↦ p6 q hs (hWJ q h).1
      rd := fun q hq ↦ by
        rcases hrd q hq with h | h
        · exact ⟨fun ⟨t, _, h2, h3⟩ ↦ (hJ.read q h).2 t (by omega) h3, fun hs ↦ p6 q hs (hJ.read q h).1⟩
        · exact ⟨fun h' ↦ (hWJ q h').2 h, hgA q h⟩
      rdMap := fun q hq ↦ (hrd q hq).elim (fun h ↦ hB q (hJ.read q h).1) (hgM q) }
  have hp : Hp x [] m := Hp.start hx p10 (fun q hq ↦ hB q (hWJ q hq).1) (by simp) List.Pairwise.nil
  have hj : Jb x k kf ka kd y c.start c.stop :=
    { ok := hx, F := rfl, room := by show rt.budget + 1904 + 11984 + 80 ≤ S; omega
      rd := fun q hq ↦ .inl (.inl hq), inm := In_same hJ.lay hmJ, sh := hJ.shape, ab := hab, bn := hbn
      nlt := by rw [← p3]; exact BitVec.isLt _
      got := fun l hl ↦ by
        have hl' : l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" := by revert l; decide
        have hg := hgot.1 l hl'.1
        refine ⟨Body.in_of hg.2 (by decide) fun q hq ↦ .inr ⟨l, hl'.1, hl'.2, hq⟩, ?_⟩
        have := W8.of_wordAt hg.1; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      pc := hk, pf := hf, pa := ha, pd := hd, stp := hstp
      out := fun t h1 h2 ↦ Body.in_of (by
        have hw := hJ.outNw
        have e : (y.outA t).toNat = y.buf.toNat + 24 * t := ChunkWalk.toNat_off hw (by omega)
        unfold NoWrap at hw ⊢; rw [e]; omega) (by decide) fun q hq ↦ ⟨t, h1, h2, hq⟩
      outNw := hJ.outNw, wr := fun q hq ↦ hq }
  have hent := enter hj hp ht (p1.trans hJ.data) p2 p3
  rw [show ends c = 11 * (c.stop - c.start - 1) + 11 by unfold ends; omega, hJ.entry]
  show x.c.Go _ ([] ++ x.old) _
  refine go_run (hent.monoR fun st ⟨g, h⟩ ↦ .inr (loop hj hP ht row_size (fun pn st' q1 q2 q3 q4 q5 ↦ ?_) (c.stop - c.start - 1) 0 _ g st (by omega) h))
  show SlotEnd Slots.none (rowsQ y) c m _ st'
  rw [show x.old = [] from rfl, List.append_nil]
  refine ⟨q1, q2, q3, q4.df, ?_, fun _ h ↦ absurd h List.not_mem_nil⟩
  rw [Slots.done_none]
  exact ⟨pn, rfl, q5.rows, fun b hb ↦ ⟨(q4.blk b hb).ne, q4.noWrap hb⟩⟩

end

end ProverX64V3Clmul.Whir.Project.Tramp

#guard_axioms ProverX64V3Clmul.Whir.Project.Tramp.claims_of
