module

public import ProverAsm.Bus.X64.Table.Small.Inputs
public import ProverAsm.Bus.X64.Table.Small.SegChk
public import ProverAsm.Bus.X64.Table.Jobs.Head
public import Bridge.ProverAsm.Statement.Runtime.SetupEnds
public import ProverAsm.Runtime.X64.AllocStop
import ProverAsm.Heavy

/-!
# `message_small`: to its second block

`st_copy`: from the entry through the first allocation and the loop that copies each vector of the state to eight scalars, to the call for the second block. `st_block`: that call, and `err_run`: the end at a refused
allocation.
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den limb limbN)
open ProverAsm.Bus.X64.Table.Fold
open ProverX64V3Clmul.Bus.TableSumcheckMessageSmall (code)

@[expose] public section

/-- **The call, its callees and the placed code.** -/
structure Ctx [Host] (rt : Runtime) (S Sr : Nat) (σ0 : RtState) (m0 : MachineData) (Q : BitVec 64) (y : Dt) (k kf ka kb kc : Nat) : Prop where
  E : Entry rt S σ0 m0 Q
  I : Inp S σ0 m0 Q y
  hSr : Sr + 1440 ≤ S
  hS : 1728 ≤ S
  malloc : MallocSpec rt Sr
  memalign : PosixMemalignSpec rt Sr
  free : FreeSpec rt Sr
  hp : Placed code k
  hf : Placed fnCode kf
  ha : Placed loCode ka
  hb : Placed hiCode kb
  hc : Placed eqCode kc

/-- The caller's registers, saved. -/
def svd (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(1392, reg m0 .rbx), (1400, reg m0 .r12), (1408, reg m0 .r13), (1416, reg m0 .r14), (1424, reg m0 .r15), (1432, reg m0 .rbp)]

/-- The frame's words from the entry on. -/
def ws0 (m0 : MachineData) (Q : BitVec 64) (y : Dt) : List (Nat × BitVec 64) :=
  (88, BitVec.ofNat 64 (192 * y.w)) :: (152, Q) :: (184, BitVec.ofNat 64 y.nE) :: (936, y.EQ) :: (768, y.F) :: svd m0

/-- The frame's words once the first block `q1` is there. -/
def ws1 (m0 : MachineData) (Q : BitVec 64) (y : Dt) (q1 : BitVec 64) : List (Nat × BitVec 64) := (8, q1) :: (120, BitVec.ofNat 64 y.w) :: ws0 m0 Q y

/-- The offsets of `ws0` and `ws1`. -/
def os0 : List Nat := [88, 152, 184, 936, 768, 1392, 1400, 1408, 1416, 1424, 1432]
def os1 : List Nat := 8 :: 120 :: os0

/-- The rows below `n` are copied to the block at `q1`. -/
def Rows (y : Dt) (q1 : BitVec 64) (d : DataMem) (n : Nat) : Prop := ∀ c < n, Scs d (off q1 (192 * c)) 8 (y.sF c)

end

public section

/-! ## Values of conditions -/

section
variable [Kraken.Labels] {env : Env} {c : SBool} {b : Bool} {m0 d : MachineData}

theorem isZ_ev (s : Sym) : (isZ s).eval env = (s.eval env == 0#64) := by
  simp only [isZ, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self]

theorem failB_ev : failB.eval env = !((env.regs .rax).setWidth 32 == 0#32) := by
  simp only [failB, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.and_self, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide)]
  rfl

theorem moreB_ev {r : Reg64} {n : Nat} (h : env.regs r = BitVec.ofNat 64 n) (h0 : 0 < n) (hn : n < 2 ^ 64) : (moreB r).eval env = decide (1 < n) := by
  have e : (decS r).eval env = BitVec.ofNat 64 (n - 1) := ev_sub (s := .reg r) (t := .lit 1) h rfl h0
  show (!((decS r).eval env == 0#64)) = _
  rw [e]
  by_cases h1 : 1 < n
  · simp only [h1, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact absurd this (show ¬ n - 1 = 0 by omega)
  · obtain rfl : n = 1 := by omega
    simp

/-- The one bad condition does not hold. -/
theorem bad1 (h : c.eval env = !b) : ∀ q ∈ [(c, b)], q.1.eval env ≠ q.2 := fun q hq ↦ by
  rw [List.mem_singleton.1 hq]
  show c.eval env ≠ b
  rw [h]
  cases b <;> decide

theorem no_bad : ∀ q ∈ ([] : List (SBool × Bool)), q.1.eval env ≠ q.2 := fun _ h ↦ by cases h

omit [Kraken.Labels] in
theorem ofNat_ne {n : Nat} (h0 : 0 < n) (h : n < 2 ^ 64) : (BitVec.ofNat 64 n == 0#64) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro he
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  exact absurd this (show ¬ n = 0 by omega)

theorem sizeS_ev {w : Nat} (h : env.regs .rcx = BitVec.ofNat 64 w) : sizeS.eval env = BitVec.ofNat 64 (192 * w) := by
  have h1 : shl6.eval env = BitVec.ofNat 64 (w * 2 ^ 6) := ev_shl (s := .reg .rcx) h (by decide)
  have := ev_add h1 (ev_mul h1 (ev_lit (env := env) 2))
  rw [show 192 * w = w * 2 ^ 6 + w * 2 ^ 6 * 2 by omega]
  exact this

theorem incS_ev {r : Reg64} {n : Nat} (h : env.regs r = BitVec.ofNat 64 n) : (incS r).eval env = BitVec.ofNat 64 (n + 192) := by
  rw [Nat.add_comm]
  exact ev_add (s := .lit 192) (t := .reg r) rfl h

theorem decS_ev {r : Reg64} {n : Nat} (h : env.regs r = BitVec.ofNat 64 n) (h0 : 0 < n) : (decS r).eval env = BitVec.ofNat 64 (n - 1) := ev_sub (s := .reg r) (t := .lit 1) h rfl h0

end

theorem ok0 {m0 : MachineData} {Q : BitVec 64} {y : Dt} {L : List (Nat × Nat)} (h : offsOk L os0 = true) : offsOk L ((ws0 m0 Q y).map (·.1)) = true := h
theorem ok1 {m0 : MachineData} {Q : BitVec 64} {y : Dt} {q1 : BitVec 64} {L : List (Nat × Nat)} (h : offsOk L os1 = true) : offsOk L ((ws1 m0 Q y q1).map (·.1)) = true := h
theorem in88 {m0 : MachineData} {Q : BitVec 64} {y : Dt} {q1 : BitVec 64} : (88, BitVec.ofNat 64 (192 * y.w)) ∈ ws1 m0 Q y q1 := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-! ## Bytes of a block -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {m0 : MachineData} {Q : BitVec 64} {bs : List (BitVec 64 × Nat)} {d : MachineData}

theorem Run.nw (h : Run rt S σ0 m0 Q σ bs d) {b : BitVec 64 × Nat} (hb : b ∈ bs) : NoWrap b.1 b.2 := (h.rt.rtAt.2.1.2.2 b (h.block hb)).2.1

/-- A live block is the stretch's own. -/
theorem Run.wobj (h : Run rt S σ0 m0 Q σ bs d) {q : BitVec 64} {n : Nat} (hb : (q, n) ∈ bs) (h0 : 0 < n) {dm : DataMem} : WObj (cx S σ0 m0 Q bs dm) q n :=
  ⟨h.nw hb, h0, fun _ hi ↦ .inr ⟨_, hb, ProverAsm.Runtime.inRange_add hi⟩⟩

end

/-- The bytes of row `c` are not those of another row. -/
theorem scs_far {d d' : DataMem} {q : BitVec 64} {w c n : Nat} {f : Nat → F192} (hw : NoWrap q (192 * w)) (hn : n < w) (hc : c < w) (hne : n ≠ c)
    (hd : ∀ a, InRange q (192 * w) a → ¬ InRange (off q (192 * n)) 192 a → d'.get? a = d.get? a) (h : Scs d (off q (192 * c)) 8 f) : Scs d' (off q (192 * c)) 8 f := fun i hi j hj ↦
  (h i hi j hj).of_agree fun t ht ↦ hd _ (in_part hw hc (ProverAsm.Runtime.inRange_add (by omega))) (vec_apart hw hn hc hne (by omega))

theorem scs_same {d d' : DataMem} {q : BitVec 64} {w c : Nat} {f : Nat → F192} (hw : NoWrap q (192 * w)) (hc : c < w) (hd : ∀ a, InRange q (192 * w) a → d'.get? a = d.get? a)
    (h : Scs d (off q (192 * c)) 8 f) : Scs d' (off q (192 * c)) 8 f := fun i hi j hj ↦
  (h i hi j hj).of_agree fun t ht ↦ hd _ (in_part hw hc (ProverAsm.Runtime.inRange_add (by omega)))

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 : MachineData} {Q : BitVec 64} {y : Dt} {k kf ka kb kc : Nat} {bs : List (BitVec 64 × Nat)} {ws : List (Nat × BitVec 64)} {st : MachineState}
  {R : MachineState → Prop}

theorem Ctx.w0 (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) : 0 < y.w ∧ y.w < 2 ^ 64 := by have := X.I.hw; have := X.I.wLt; omega

omit [Host] in
theorem free_mem : "free" ∈ runtimeSyms := by simp [runtimeSyms]

/-- **The end at a refused allocation**: `handle_error` with the alignment in RDI. -/
theorem err_run (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) (hR : ∀ st, AllocStop st → R st) (P : Pt rt S σ0 m0 Q σ bs 8 ws st.data) {i r a : Nat} (hpc : st.pc = Host.addrOf (k + i))
    (hc : goS (gotP "free" 8 (frL [(0, 8)])) [] i (.call errL r) r [.rsp, .rdi, .rsi] [(.rsp, .ptr 0 0), (.rdi, .lit a)] [] [] [] [] = true) (h0 : 0 < a) (ha : a < 2 ^ 64) (why : Host.refuses) :
    Eventually (step1 Host.exe) R st := by
  refine P.to (sp' := 0) (ws' := []) X.E X.hp hpc hc free_mem (by decide) (fun _ _ ↦ no_bad) (by simp) (fun _ h ↦ by cases h) rfl (fun _ h ↦ by cases h) fun st' env _ _ _ hs h1 _ ↦ .done _ (hR _ ⟨.inr ⟨hs.1, ?_⟩, why⟩)
  rw [h1 (.rdi, .lit a) (by simp)]
  intro he
  have := ofNat_ne h0 ha
  rw [show BitVec.ofNat 64 a = 0#64 from he] at this
  exact absurd this (by decide)

/-- From the entry to the call for the first block. -/
theorem st_entry (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) (cont : ∀ st, Pt rt S σ0 m0 Q σ0 [] 0 (ws0 m0 Q y) st.data → st.pc = Kraken.label! "malloc" → retOf st.data = Host.addrOf (k + 22) →
    reg st.data .rdi = BitVec.ofNat 64 (192 * y.w) → reg st.data .r12 = BitVec.ofNat 64 y.w → reg st.data .r13 = y.ST → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + 0)⟩ := by
  have h0 := X.w0
  have P0 : Pt rt S σ0 m0 Q σ0 [] 1440 [] (⟨m0, Host.addrOf (k + 0)⟩ : MachineState).data := ⟨X.E.start, (BitVec.sub_add_cancel _ _).symm, fun _ h ↦ by cases h⟩
  have hrc : ∀ {env : Env}, Ev m0 m0 env → env.regs .rcx = BitVec.ofNat 64 y.w := fun ev ↦ (ev.reg .rcx).trans X.I.rcx
  refine P0.to (sp' := 0) (ws' := []) X.E X.hp rfl c0 (by simp [runtimeSyms]) (by decide) (fun env ev ↦ bad1 ?_) (by simp) (by decide) rfl (fun _ h ↦ by cases h) fun st' env ev P _ hs h1 h2 ↦ ?_
  · rw [isZ_ev, show (Sym.reg Reg64.rcx).eval env = _ from hrc ev, ofNat_ne h0.1 h0.2]; rfl
  have g : ∀ (r : Reg64) (o : Nat), (o, Sym.reg r) ∈ mem0 → fw m0 st'.data o = reg m0 r := fun r o h ↦ (h2 _ h).trans (ev.reg r)
  have P := P.add (g .rbp 1432 (by simp [mem0])) |>.add (g .r15 1424 (by simp [mem0])) |>.add (g .r14 1416 (by simp [mem0])) |>.add (g .r13 1408 (by simp [mem0])) |>.add (g .r12 1400 (by simp [mem0]))
    |>.add (g .rbx 1392 (by simp [mem0])) |>.add ((g .rsi 768 (by simp [mem0])).trans X.I.rsi) |>.add ((g .r8 936 (by simp [mem0])).trans X.I.r8) |>.add ((g .r9 184 (by simp [mem0])).trans X.I.r9)
    |>.add ((g .rdi 152 (by simp [mem0])).trans X.I.rdi) |>.add ((h2 (88, sizeS) (by simp [mem0])).trans (sizeS_ev (hrc ev)))
  exact cont st' P hs.1 hs.2 ((h1 (.rdi, sizeS) (by simp)).trans (sizeS_ev (hrc ev))) ((h1 (.r12, .reg .rcx) (by simp)).trans (hrc ev)) ((h1 (.r13, .reg .rdx) (by simp)).trans ((ev.reg .rdx).trans X.I.rdx))

/-- **At the head of the copying loop**, `c` rows copied. -/
structure CpSt (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (Q : BitVec 64) (y : Dt) (k : Nat) (σ : RtState) (q1 : BitVec 64) (c : Nat) (st : MachineState) : Prop where
  P : Pt rt S σ0 m0 Q σ [(q1, 192 * y.w)] 8 (ws1 m0 Q y q1) st.data
  pc : st.pc = Host.addrOf (k + 30)
  r13 : reg st.data .r13 = y.ST
  rcx : reg st.data .rcx = BitVec.ofNat 64 (y.w - c)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (184 + 192 * c)
  rows : Rows y q1 st.data.dmem c

/-- The first block, and the loop's head. -/
theorem st_first (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) (hR : ∀ st, AllocStop st → R st) (P : Pt rt S σ0 m0 Q σ0 [] 0 (ws0 m0 Q y) st.data) (hpc : st.pc = Kraken.label! "malloc")
    (hret : retOf st.data = Host.addrOf (k + 22)) (hdi : reg st.data .rdi = BitVec.ofNat 64 (192 * y.w)) (h12 : reg st.data .r12 = BitVec.ofNat 64 y.w) (h13 : reg st.data .r13 = y.ST)
    (cont : ∀ σ q1 st', CpSt rt S σ0 m0 Q y k σ q1 0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h0 := X.w0
  have hw := X.I.wLt
  have hk : offsOk [(0, 8), (248, 256)] ((ws0 m0 Q y).map (·.1)) = true := ok0 (by decide)
  refine malloc_run X.malloc X.E X.hSr P.run hpc (base_eq P.rsp) (n := 192 * y.w) (by rw [hdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]) (by omega) (fun σ' st' c r hz why ↦ ?_) fun σ' st' c r hz _ ↦ ?_
  · have P' := P.call X.E X.hSr c r (fun _ h ↦ h.elim) hk (fun _ h ↦ h)
    refine P'.to (sp' := 8) (ws' := []) X.E X.hp (c.pc.trans hret) c22' free_mem (by decide) (fun env ev ↦ bad1 ?_) (by simp) (by decide) rfl (fun _ h ↦ by cases h) fun st2 _ _ P2 _ hs _ _ ↦ err_run X hR P2 hs c1051 (by decide) (by decide) why
    rw [isZ_ev, show (Sym.reg Reg64.rax).eval env = _ from (ev.reg .rax).trans hz]; rfl
  · have P' := P.call X.E X.hSr c r (fun _ h ↦ h.elim) hk (fun _ h ↦ h)
    refine P'.to (sp' := 8) (ws' := ws0 m0 Q y) X.E X.hp (c.pc.trans hret) c22 free_mem (by decide) (fun env ev ↦ bad1 ?_) (by simp) (by decide) (ok0 (by decide)) (fun _ h ↦ h) fun st2 env ev P2 D hs h1 h2 ↦ ?_
    · rw [isZ_ev, show (Sym.reg Reg64.rax).eval env = _ from ev.reg .rax]
      simpa using hz
    · have e12 : env.regs .r12 = BitVec.ofNat 64 y.w := (ev.reg .r12).trans ((c.regs .r12 rfl).trans h12)
      refine cont σ' (reg st'.data .rax) st2 ⟨(P2.add ((h2 (120, .reg .r12) (by simp)).trans e12)).add ((h2 (8, .reg .rax) (by simp)).trans (ev.reg .rax)), hs,
        (D.regs .r13 (by simp)).trans ((c.regs .r13 rfl).trans h13), (h1 (.rcx, .reg .r12) (by simp)).trans e12, h1 (.rbx, .lit 184) (by simp), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- **One row copied.** -/
theorem cp_body (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) {q1 : BitVec 64} {c : Nat} (hc : c < y.w) (h : CpSt rt S σ0 m0 Q y k σ q1 c st)
    (cont : ∀ st', Pt rt S σ0 m0 Q σ [(q1, 192 * y.w)] 8 (ws1 m0 Q y q1) st'.data → st'.pc = Host.addrOf (k + 105) → reg st'.data .r13 = y.ST → reg st'.data .rcx = BitVec.ofNat 64 (y.w - c) →
      reg st'.data .rbx = BitVec.ofNat 64 (184 + 192 * c) → Rows y q1 st'.data.dmem (c + 1) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have E := X.E
  have P := h.P
  have hw := X.I.wLt
  have hg := P.run.good E
  have hbl : (q1, 192 * y.w) ∈ [(q1, 192 * y.w)] := List.mem_singleton_self _
  have nwq : NoWrap q1 (192 * y.w) := P.run.nw hbl
  have oS : Obj (cx S σ0 m0 Q [(q1, 192 * y.w)] st.data.dmem) (off y.ST (192 * c)) 192 := (show Obj (cx S σ0 m0 Q [(q1, 192 * y.w)] st.data.dmem) y.ST (192 * y.w) from X.I.st).part (by decide) (by omega)
  have oD : WObj (cx S σ0 m0 Q [(q1, 192 * y.w)] st.data.dmem) (off q1 (192 * c)) 192 := (P.run.wobj hbl (by omega)).part (by decide) (by omega)
  let rs : List (BitVec 64 × Nat) := [(off y.ST (192 * c), 192), (off q1 (192 * c), 192)]
  have hr : Rgs (cx S σ0 m0 Q [(q1, 192 * y.w)] st.data.dmem) cpP ((fB m0, 1448) :: rs) := by
    refine ⟨rfl, by decide, fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' hro hro' ↦ ?_⟩
    · have hi : i < 3 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i <;> first | (cases hb; exact oS) | exact absurd hro (by decide)
    · have hi : i < 3 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i <;> first | (cases hb; exact oD) | exact absurd (by decide) hro
    · have hi : i < 3 := (List.getElem?_eq_some_iff.1 hb).1
      have hi' : i' < 3 := (List.getElem?_eq_some_iff.1 hb').1
      interval_cases i <;> interval_cases i' <;> first | exact absurd rfl hne | exact absurd (by decide) hro | exact absurd (by decide) hro'
  have hwf : (cpP.env ((fB m0, 1448) :: rs) st.data).WFRo := hr.wf hg (Kept.refl _)
  have ev := P.ev (k := k) E hr 0
  have o0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ by simp [off]
  have vS : VecW st.data.dmem (off (off y.ST (192 * c)) 0) (y.sF c) := by
    rw [o0]
    refine (X.I.vS c hc).of_agree fun i hi ↦ ?_
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact P.run.stat X.I.st (by omega)
  have ad : ∀ a : BitVec 64, a + BitVec.ofNat 64 (184 + 192 * c) = off a (192 * c) + BitVec.ofInt 64 184 := fun a ↦ by
    rw [show BitVec.ofInt 64 184 = BitVec.ofNat 64 184 from rfl, off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
  have hS : PSt cpP ((fB m0, 1448) :: rs) k 30 st.data [] (limbN (y.sF c)) (vecTab 1 0 (·)) st := by
    refine hr.start hg (Kept.refl _) h.pc ⟨rfl, rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
      (vec_tab (d := st.data) hwf (r := 1) (n := 192) rfl (by decide) vS fun _ _ ↦ rfl)
    · simp only [cpP, List.mem_singleton, forall_eq]
      exact P.rsp
    · simp only [cpP, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      have e1 : (Sym.bin .add .W64 (.reg .r13) (.reg .rbx)).eval (cpP.env ((fB m0, 1448) :: rs) st.data) = reg st.data .r13 + reg st.data .rbx := by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl
      have e2 : (Sym.bin .add .W64 (.load 0 8 8) (.reg .rbx)).eval (cpP.env ((fB m0, 1448) :: rs) st.data) = fw m0 st.data 8 + reg st.data .rbx := by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [show (cpP.env ((fB m0, 1448) :: rs) st.data).load 0 8 8 = fw m0 st.data 8 from ev.load 8 (by decide)]
        rfl
      refine ⟨e1.trans ?_, e2.trans ?_⟩
      · rw [h.r13, h.rbx]
        exact ad _
      · rw [h.rbx, P.wds (8, q1) (by simp [ws1])]
        exact ad _
  refine hS.toS (L := [(216, 224), (440, 448), (472, 480), (504, 512), (536, 544), (568, 576), (600, 608), (632, 640), (664, 672), (696, 704), (728, 736)]) (W := InRange (off q1 (192 * c)) 192) X.hp hr hg c30
    no_bad (by decide) ?_ fun st' D hs h1 _ h3 hwf' ↦ ?_
  · simp only [cpP, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Nat.lt_irrefl, false_implies, true_and]
    intro _ a n hb u h3 h4
    cases hb
    unfold InRange
    bv_omega
  have hW : ∀ a, InRange (off q1 (192 * c)) 192 a → InRange q1 (192 * y.w) a := fun a ha ↦ in_part nwq hc ha
  refine cont st' (P.did E D (by decide) (fun a ha ↦ .inr ⟨_, hbl, hW a ha⟩) ((h1 (.rsp, .ptr 0 8) (by simp)).trans (ev.ptr 8)) (ok1 (by decide)) (fun _ h ↦ h)) hs ((D.regs .r13 (by simp [cpCh])).trans h.r13)
    ((D.regs .rcx (by simp [cpCh])).trans h.rcx) ((D.regs .rbx (by simp [cpCh])).trans h.rbx) fun c' hc' ↦ ?_
  by_cases he : c' = c
  · subst he
    intro i hi j hj
    have h4 := h3 (.mem 2 (0 + 24 * i + 8 * j), nmT (3 * i + j)) (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩)
    rw [den_nm _ _ hj] at h4
    have := wAt_of_at (o := 0) (o' := 24 * i + 8 * j) (w := limb (y.sF c' i) j) hwf' (r := 2) (n := 192) rfl (by rw [← Nat.add_assoc]; exact h4) (by omega)
    rwa [o0] at this
  · exact scs_far nwq hc (by omega) (Ne.symm he) (fun a ha hn ↦ blk_did E P.run D (by decide) ⟨_, hbl, ha⟩ hn) (h.rows c' (by omega))

/-- **The copying loop**, to the call for the second block. -/
theorem cp_loop (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) {q1 : BitVec 64} (cont : ∀ st', Pt rt S σ0 m0 Q σ [(q1, 192 * y.w)] 0 (ws1 m0 Q y q1) st'.data → st'.pc = Kraken.label! "posix_memalign" →
    retOf st'.data = Host.addrOf (k + 113) → reg st'.data .rdi = fB m0 + 248#64 → reg st'.data .rsi = 64#64 → reg st'.data .rdx = BitVec.ofNat 64 (192 * y.w) → Rows y q1 st'.data.dmem y.w →
      Eventually (step1 Host.exe) R st') : ∀ q c st, c + q + 1 = y.w → CpSt rt S σ0 m0 Q y k σ q1 c st → Eventually (step1 Host.exe) R st := by
  have h0 := X.w0
  intro q
  induction q with
  | zero =>
    intro c st hq h
    refine cp_body X (by omega) h fun s1 P pc r13 rcx rbx rows ↦ ?_
    refine P.to (sp' := 0) (ws' := ws1 m0 Q y q1) X.E X.hp pc c105' (by simp [runtimeSyms]) (by decide) (fun env ev ↦ bad1 ?_) (by simp) (by decide) (ok1 (by decide)) (fun _ h ↦ h) fun s2 env ev P2 D hs h1 _ ↦ ?_
    · rw [moreB_ev ((ev.reg .rcx).trans rcx) (by omega) (by omega)]
      simp; omega
    · refine cont s2 P2 hs.1 hs.2 ((h1 (.rdi, .ptr 0 248) (by simp)).trans (ev.ptr 248)) (h1 (.rsi, .lit 64) (by simp)) ((h1 (.rdx, .load 0 88 8) (by simp)).trans ((ev.load 88 (by decide)).trans (P.wds _ in88))) ?_
      exact fun c' hc' ↦ scs_same (P.run.nw (List.mem_singleton_self _)) hc' (fun a ha ↦ blk_did X.E P.run D (by decide) ⟨_, List.mem_singleton_self _, ha⟩ id) (rows c' (by omega))
  | succ q ih =>
    intro c st hq h
    refine cp_body X (by omega) h fun s1 P pc r13 rcx rbx rows ↦ ?_
    refine P.to (sp' := 8) (ws' := ws1 m0 Q y q1) X.E X.hp pc c105 (by simp [runtimeSyms]) (by decide) (fun env ev ↦ bad1 ?_) (by simp) (by decide) (ok1 (by decide)) (fun _ h ↦ h) fun s2 env ev P2 D hs h1 _ ↦ ?_
    · rw [moreB_ev ((ev.reg .rcx).trans rcx) (by omega) (by omega)]
      simp; omega
    · refine ih (c + 1) s2 (by omega) ⟨P2, hs, (D.regs .r13 (by simp)).trans r13, (h1 (.rcx, decS .rcx) (by simp)).trans ((decS_ev ((ev.reg .rcx).trans rcx) (by omega)).trans ?_),
        (h1 (.rbx, incS .rbx) (by simp)).trans ((incS_ev ((ev.reg .rbx).trans rbx)).trans ?_),
        fun c' hc' ↦ scs_same (P.run.nw (List.mem_singleton_self _)) (by omega) (fun a ha ↦ blk_did X.E P.run D (by decide) ⟨_, List.mem_singleton_self _, ha⟩ id) (rows c' hc')⟩
      · exact congrArg (BitVec.ofNat 64) (by omega)
      · exact congrArg (BitVec.ofNat 64) (by omega)

/-- **From the entry to the call for the second block.** -/
theorem st_copy (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) (hR : ∀ st, AllocStop st → R st) (cont : ∀ σ q1 st', Pt rt S σ0 m0 Q σ [(q1, 192 * y.w)] 0 (ws1 m0 Q y q1) st'.data →
    st'.pc = Kraken.label! "posix_memalign" → retOf st'.data = Host.addrOf (k + 113) → reg st'.data .rdi = fB m0 + 248#64 → reg st'.data .rsi = 64#64 → reg st'.data .rdx = BitVec.ofNat 64 (192 * y.w) →
      Rows y q1 st'.data.dmem y.w → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + 0)⟩ :=
  st_entry X fun _ P h1 h2 h3 h4 h5 ↦ st_first X hR P h1 h2 h3 h4 h5 fun σ q1 s1 h ↦ cp_loop X (cont σ q1) (y.w - 1) 0 s1 (by have := X.w0; omega) h

end

end

end ProverAsm.Bus.X64.Table.Small
