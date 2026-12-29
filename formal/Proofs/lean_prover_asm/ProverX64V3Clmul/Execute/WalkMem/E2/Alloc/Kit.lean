module

public import ProverX64V3Clmul.Execute.WalkMem.E1.Note
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.IdxLook
public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Entry
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.ExitAt
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Disp
public import ProverX64V3Clmul.Execute.WalkMem.E2.CellEntry
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Alloc*` hints (x86-64): the pieces `AllocDyn`, `AllocArm` and `AllocFrames` share

Past the dispatch (`Alloc.AtDisp`), each reads the word of a cell `fp + R13`
(`cell_step`, to `E2.AtCellAt`), then takes its logarithm below `MAX_CELLS` (`g_log_below`),
inlined: the g-power index's probe, then `GPow::log_miss` on a miss. Between their cuts the
handler is in `PutSt` (no register held, `rs = []`).

- `cell_step`: the cell `fp + R13` against `MAX_CELLS`, R15 kept.
- `PutSt.quietD`: a leaf that writes nothing keeps `PutSt`, memory as before.
- `probeP`: `IdxLook.idx_probe` under `PutSt`, from the tag test with the key `y` in register `kR`:
  a miss (`Index::find` is `None`), or `y` found with its exponent `e` (`Some e`), split at
  `MAX_CELLS`.
- `PutSt.logMiss`: `GPow::log_miss(&mut g, y, b)` (`MemLogMissSpec`) from a cut, back with
  `PutSt` at the callee's `Mem`, its result in EAX:EDX (`OptU32`).
- `PutSt.faultG`: a fault's `ExecError::new` and the error exit (`fault_exitG`),
  `HintPost`'s error branch; `PutSt.fault` its instance `BitsBase.fault_exit_at`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (idx_probe idxOf sTag sSlot clearC zeroC emptyC
  keyC nextS Quiet QuietAs)
open ProverX64V3Clmul.Hints (gpowLogMissLabel OptU32)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec execErrorNewLabel)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp (FaultCall FaultRet)
open ProverAsm.Model.Execute (RHint Fault runHint maxCells)
open ProverX64V3Clmul.Execute.WalkMem.E2.Alloc (AtDisp)
open ProverX64V3Clmul.Hints.FindProof (mixB homeOf kOf)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The cell `fp + R13` (`movq 48(%rsp), %rax; addq %r13, %rax`). -/
def cellR13S : Sym := .bin .add .W64 (.reg .r13) (.load 0 56 8)

/-- `jb` below `MAX_CELLS`. -/
def cellR13C : SBool := .cmp .ult .W64 cellR13S (.lit 268435456)

/-- A fault's call of `ExecError::new` into slot `oo`, the fault (tag `t`) at slot `of`, the
program from slot `op`, the writes `lim` (`PutSt.faultG`'s `h1`). -/
def FaultCallD (S : SState) (oo of op t : Nat) (lim : List (Nat × Nat × Nat)) : Prop :=
  S.reg .rdi = some (.ptr 0 ((oo + 8 : Nat) : Int)) ∧
    S.reg .rcx = some (.ptr 0 ((of + 8 : Nat) : Int)) ∧
    S.reg .rsi = some (.load 0 (op + 8) 8) ∧ S.reg .rsp = some (.ptr 0 0) ∧
    writesWithin S lim = true ∧ frameFree true [] lim = true ∧
    (List.range 4).all (fun j ↦ findWrite 0 (of + 8 + j) S.mem == some (.lit t, j)) = true ∧
    dxOk S = true

end

public section

variable [Host] {k : Nat} {c : Ctx} {hl : Bool} {s0 : LS} {L : Nat} {m0 m1 : MachineData}

/-- **The cell** past the dispatch (`AtDisp` at `i0`, R13 `sel`): the walk from `i0` (`hintS`,
nothing written, RAX the cell, RBX, RBP, R14, RSP and R15 kept) to `iOk` below `MAX_CELLS` or `iErr`
past it (`jb`, or `jae` with the test negated); `AtCellAt` of `fp + sel`, R15 as at the
dispatch. -/
theorem cell_step (hpl : Placed ExecuteMem.code k) {s : LS} {i n : Nat} {hp sp : BitVec 64}
    {h : RHint} {sid : Nat} {m : MachineData} (H : HintPre c s L i n hp sp h sid m)
    {t ptr sel i0 iOk iErr iT iF : Nat} {cuts : List Nat} {st : MachineState}
    (hD : AtDisp k m t ptr sel st) (hi0 : jtTarget 1 (t - 1) = i0) {S : SState} {cC : SBool}
    (hcC : cC = cellR13C ∧ iT = iOk ∧ iF = iErr ∨ cC = .not cellR13C ∧ iT = iErr ∧ iF = iOk)
    (hw : run ExecuteMem.code jt cuts i0 hintS = some
      [⟨[(cC, true)], S, .at iT⟩, ⟨[(cC, false)], S, .at iF⟩])
    (hS : S.mem = [] ∧ S.reg .rax = some cellR13S ∧ S.reg .rbx = some (.reg .rbx) ∧
      S.reg .rbp = some (.ptr 2 0) ∧ S.reg .r14 = some (.ptr 5 0) ∧
      S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r15 = some (.reg .r15))
    (hsel : sel < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun st' ↦ AtCellAt k iOk iErr m (s.r.fp + sel) st' ∧
      reg st'.data .r15 = reg st.data .r15) st := by
  obtain ⟨hpc, hd, hrsp, hdf, hrbx, hrbp, hr14, -, h13⟩ := hD
  have hpc' : st.pc = Host.addrOf (k + i0) := by rw [hpc, hi0]
  have hon : On c s L st.data := H.on.congr hd hrsp hdf
  set env := c.env st.data (hintEx hp i) [5] 0 with henv
  have hb5 : env.regions[5]? = some (hintAt hp i, 40) := rfl
  have hb2 : (Sym.ptr 2 0).eval env = c.ma :=
    (eval_ptr (c.env_base_fixed _ _ _ _ (j := 2) rfl) 0).trans (BitVec.add_zero _)
  have hwf : env.WFRo := hon.env_wf_ro (fun e he ↦ by
      rw [hintEx, List.mem_singleton] at he; subst he; rw [hd]; exact H.hint_ok)
    (fun j hj ↦ by simp [hintEx] at hj; subst hj; simp)
  have hm : Match env hintS st.data := by
    refine hon.handler_match (regs := [(.r14, .ptr 5 0), (.rbp, .ptr 2 0)]) (ws := []) (al := [])
      (labs := []) (bd := []) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) ?_ (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact hr14.trans (H.r14.trans ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm)
    · exact hrbp.trans (H.rbp.trans hb2.symm)
  have hfpLt : s.r.fp < 2 ^ 32 := by have := lt_of_wordAt H.on.held.fp; simpa using this
  have hFp : env.load 0 56 8 = BitVec.ofNat 64 s.r.fp :=
    E3.slot_load (o := 48) (by rw [hd]; exact H.iter.2.2.2.2.1)
  have hCell : cellR13S.eval env = BitVec.ofNat 64 (s.r.fp + sel) := by
    show BinOp.apply .add .W64 (env.regs .r13) (env.load 0 56 8) = _
    rw [show env.regs .r13 = _ from h13, hFp]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add, Nat.add_comm]
  have hCellN : (BitVec.ofNat 64 (s.r.fp + sel)).toNat = s.r.fp + sel := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : cellR13C.eval env = decide (s.r.fp + sel < maxCells) := by
    show CmpOp.apply .ult .W64 _ _ = _
    rw [hCell]
    simp only [CmpOp.apply, low_W64, BitVec.ult, hCellN, Sym.eval, BitVec.toNat_ofNat, maxCells]
    rfl
  obtain ⟨hmem, hrax, hrbx', hrbp', hr14', hrsp', hr15'⟩ := hS
  have leaf : ∀ st' : MachineState, Match env S st'.data →
      st'.data.dmem = m.dmem ∧ rspOf st'.data = rspOf m ∧ st'.data.df = m.df ∧
        reg st'.data .rbx = reg m .rbx ∧ reg st'.data .rbp = reg m .rbp ∧
        reg st'.data .r14 = reg m .r14 ∧ reg st'.data .rax = BitVec.ofNat 64 (s.r.fp + sel) ∧
        reg st'.data .r15 = reg st.data .r15 := by
    intro st' hm'
    have hr : ∀ r v, S.reg r = some v → reg st'.data r = v.eval env := hm'.regs
    obtain ⟨hd', hr', hdf', -⟩ := hon.leaf_quiet hwf hm' hmem hrsp'
    refine ⟨hd'.trans hd, hr'.trans hrsp, hdf'.trans hdf, (hr .rbx _ hrbx').trans hrbx,
      ((hr .rbp _ hrbp').trans hb2).trans H.rbp.symm, ?_, (hr .rax _ hrax).trans hCell,
      hm'.regs .r15 _ hr15'⟩
    exact ((hr .r14 _ hr14').trans ((eval_ptr hb5 0).trans (BitVec.add_zero _))).trans
      H.r14.symm
  have fin : ∀ st' : MachineState, Match env S st'.data →
      (st'.pc = Host.addrOf (k + iOk) ∧ s.r.fp + sel < maxCells ∨
        st'.pc = Host.addrOf (k + iErr) ∧ maxCells ≤ s.r.fp + sel) →
      Eventually (step1 Host.exe) (fun st' ↦ AtCellAt k iOk iErr m (s.r.fp + sel) st' ∧
        reg st'.data .r15 = reg st.data .r15) st' := fun st' hm' hp ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := leaf st' hm'
    exact .done _ ⟨⟨h1, h2, h3, h4, h5, h6, h7, hp⟩, h8⟩
  rcases hcC with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine walk_then hpl hw hwf ⟨trivial, trivial, trivial⟩ hpc' hm
      ⟨fun st' ⟨hm', ⟨hc, _⟩, hpc⟩ ↦ fin st' hm' (.inl ⟨hpc, ?_⟩),
        fun st' ⟨hm', ⟨hc, _⟩, hpc⟩ ↦ fin st' hm' (.inr ⟨hpc, ?_⟩), trivial⟩
    · have hc' : cellR13C.eval env = true := hc
      rw [hlt] at hc'
      exact of_decide_eq_true hc'
    · have hc' : cellR13C.eval env = false := hc
      rw [hlt] at hc'
      exact Nat.le_of_not_lt (of_decide_eq_false hc')
  · refine walk_then hpl hw hwf ⟨trivial, trivial, trivial⟩ hpc' hm
      ⟨fun st' ⟨hm', ⟨hc, _⟩, hpc⟩ ↦ fin st' hm' (.inr ⟨hpc, ?_⟩),
        fun st' ⟨hm', ⟨hc, _⟩, hpc⟩ ↦ fin st' hm' (.inl ⟨hpc, ?_⟩), trivial⟩
    · have hc' : (!cellR13C.eval env) = true := hc
      rw [hlt, Bool.not_eq_true', decide_eq_false_iff_not] at hc'
      exact Nat.le_of_not_lt hc'
    · have hc' : (!cellR13C.eval env) = false := hc
      rw [hlt, Bool.not_eq_false', decide_eq_true_iff] at hc'
      exact hc'

/-- **A leaf that writes nothing**, RSP `R`, keeps `PutSt` (no register held); memory as before. -/
theorem PutSt.quietD {s : LS} {m m' : MachineData} (h : PutSt c hl s0 L m0 [] m1 s m)
    {ex : List Region} {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo)
    {S : SState} (hm : Match (c.env m ex ro ret) S m') (hmem : S.mem = [])
    (hrsp : S.reg .rsp = some (.ptr 0 8)) : PutSt c hl s0 L m0 [] m1 s m' ∧ m'.dmem = m.dmem :=
  ⟨(h.quiet hwf hm (rs' := []) (by simp [quietLeaf, keepsRegs, hmem, hrsp])
    (fun _ hx ↦ absurd hx List.not_mem_nil)).1, hm.dmem_eq_ro hwf hmem⟩

/-- **The probe of the g-power index under `PutSt`**, from the tag test (`iT`, `sTag tR .r12 rs`)
of the key `y`'s home slot: RAX the mask, RCX the slot count, RDX the tag bit's shift, `tR` the
tags, R12 the home slot, `kR` the key. The walks: the tag test's (the bit clear to the miss `iM`, no
slots the panic, else the loop `iL`) and the loop's (an empty slot to the miss, `y` found to `iF`
with its exponent (`exR`) below `MAX_CELLS` (`fC`) or else to `iW`, the next slot). Every leaf
stores nothing and keeps `ks` (`kR` among them).

The machine reaches the miss with `Index::find y` `None`, or a found leaf with `Some e`; `PutSt`,
memory and `ks` as at the tag test. -/
theorem probeP (hpl : Placed ExecuteMem.code k) {iT iL iM iF iW iP : Nat} {cT cL : List Nat}
    {tR kR exR : Reg64} {fC : SBool} {rs : List (Reg64 × Sym)} {ks : List Reg64}
    {ST0 ST1 ST2 SL0 SL1 SL2 SL3 : SState}
    (hwT : NativeRustcX64.Sym.run ExecuteMem.code jt cT iT (sTag tR .r12 rs) = some
      [⟨[(clearC .rdx, true)], ST0, .at iM⟩, ⟨[(zeroC, true), (clearC .rdx, false)], ST1, .at iP⟩,
       ⟨[(zeroC, false), (clearC .rdx, false)], ST2, .at iL⟩])
    (hwL : NativeRustcX64.Sym.run ExecuteMem.code jt cL iL (sSlot .rcx .r12) = some
      [⟨[(emptyC, true)], SL0, .at iM⟩,
       ⟨[(fC, true), (keyC (.reg kR), true), (emptyC, false)], SL1, .at iF⟩,
       ⟨[(fC, false), (keyC (.reg kR), true), (emptyC, false)], SL2, .at iW⟩,
       ⟨[(keyC (.reg kR), false), (emptyC, false)], SL3, .at iL⟩])
    (hT0 : QuietAs ST0 rs ks)
    (hT2 : QuietAs ST2 rs (.rax :: .r12 :: ks) ∧ ST2.reg .rcx = some (.load 2 80 8))
    (hL0 : Quiet SL0 ks) (hL1 : Quiet SL1 ks ∧ SL1.reg exR = some (.load 5 8 4))
    (hL2 : Quiet SL2 ks ∧ SL2.reg exR = some (.load 5 8 4))
    (hL3 : Quiet SL3 (.rax :: .rcx :: ks) ∧ SL3.reg .r12 = some nextS)
    (hfC : ∀ (env : Env) (e : Nat), env.load 5 8 4 = BitVec.ofNat 64 e → e < 2 ^ 32 →
      fC.eval env = decide (e < 268435456))
    (hkR : kR ∈ ks) {s : LS} {st : MachineState} (P : PutSt c hl s0 L m0 [] m1 s st.data)
    (hpc : st.pc = Host.addrOf (k + iT)) {y : BitVec 64}
    (hrax : reg st.data .rax = BitVec.ofNat 64 ((idxOf s.hm.gh s.mem.g).n - 1))
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 (idxOf s.hm.gh s.mem.g).n)
    (hrdx : reg st.data .rdx = mixB y >>> (idxOf s.hm.gh s.mem.g).e)
    (htR : reg st.data tR = s.hm.gh.index.tags)
    (hr12 : reg st.data .r12 = BitVec.ofNat 64 (homeOf (idxOf s.hm.gh s.mem.g) y))
    (hkey : reg st.data kR = y)
    (hrs : ∀ p ∈ rs, st.data.regs.get64 p.1 = p.2.eval (c.env st.data
      [(s.hm.gh.index.tags + BitVec.ofNat 64 (homeOf (idxOf s.hm.gh s.mem.g) y), 1)] [5] 0))
    {R : MachineState → Prop}
    (miss : ∀ st' : MachineState, st'.pc = Host.addrOf (k + iM) →
      PutSt c hl s0 L m0 [] m1 s st'.data → st'.data.dmem = st.data.dmem →
      (∀ r ∈ ks, reg st'.data r = reg st.data r) →
      s.mem.g.index.find (kOf y) = none → Eventually (step1 Host.exe) R st')
    (found : ∀ (st' : MachineState) (e : Nat),
      (st'.pc = Host.addrOf (k + iF) ∧ e < 268435456 ∨
        st'.pc = Host.addrOf (k + iW) ∧ 268435456 ≤ e) →
      PutSt c hl s0 L m0 [] m1 s st'.data → st'.data.dmem = st.data.dmem →
      (∀ r ∈ ks, reg st'.data r = reg st.data r) → reg st'.data exR = BitVec.ofNat 64 e →
      s.mem.g.index.find (kOf y) = some e → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨l1mem, l1rsp, l1keep⟩, l1ex⟩ := hL1
  obtain ⟨⟨l2mem, l2rsp, l2keep⟩, l2ex⟩ := hL2
  refine idx_probe hpl (I := fun m ↦ PutSt c hl s0 L m0 [] m1 s m) (fun P ↦ P.on)
    (fun P hwf hm hmem hrsp ↦ (P.quietD hwf hm hmem hrsp).1)
    (fs := [⟨[(fC, true), (keyC (.reg kR), true), (emptyC, false)], SL1, .at iF⟩,
      ⟨[(fC, false), (keyC (.reg kR), true), (emptyC, false)], SL2, .at iW⟩])
    hwT hwL (fun lf hlf ↦ ?_) hT0 hT2 hL0 hL3 P hpc
    (fun m _ _ hk ↦ (hk kR hkR).trans hkey) hrax hrcx hrdx htR hr12 hrs miss
    fun lf hlf m ex st' e P' hd hk hwf ⟨hm3, hc, hpc3⟩ hexp he32 hf ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;>
      exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), _, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · -- The exponent below `MAX_CELLS`.
    have hf' : fC.eval _ = true := hc.1
    rw [hfC _ _ hexp he32] at hf'
    obtain ⟨P3, hd3⟩ := P'.quietD hwf hm3 l1mem l1rsp
    exact found st' e (.inl ⟨hpc3, of_decide_eq_true hf'⟩) P3 (hd3.trans hd)
      (fun r hr ↦ (hm3.regs r _ (l1keep r hr)).trans (hk r hr)) ((hm3.regs _ _ l1ex).trans hexp) hf
  · -- The exponent past `MAX_CELLS`.
    have hf' : fC.eval _ = false := hc.1
    rw [hfC _ _ hexp he32] at hf'
    obtain ⟨P3, hd3⟩ := P'.quietD hwf hm3 l2mem l2rsp
    exact found st' e (.inr ⟨hpc3, by have := of_decide_eq_false hf'; omega⟩) P3 (hd3.trans hd)
      (fun r hr ↦ (hm3.regs r _ (l2keep r hr)).trans (hk r hr)) ((hm3.regs _ _ l2ex).trans hexp) hf

/-- **`GPow::log_miss(&mut m.g, y, b)`** from a hint handler's cut (`j`, the walk to the call,
RDI `704(%rsp)` (the `Mem`'s `48`), RSI `vy` of value `y`, RDX the bound `b`): back at `i` with
`PutSt` at the `Mem` whose table `log_miss` left, its result in EAX:EDX (`OptU32`), the registers
`kr` (callee-saved) as at the cut. -/
theorem PutSt.logMiss (hpl : Placed ExecuteMem.code k) (hlm : MemLogMissSpec c.rt c.S)
    {rs : List Reg64} {s : LS} {st : MachineState} (h : PutSt c hl s0 L m0 rs m1 s st.data)
    {kr : List Reg64} (hcs : ∀ x ∈ kr, calleeSaved x = true) (hsub : ∀ x ∈ rs, x ∈ kr)
    {j i : Nat} {S : SState} (hw : CallWalk j gpowLogMissLabel i kr S)
    (hpc : st.pc = Host.addrOf (k + j)) (hrdi : S.reg .rdi = some (.ptr 2 48)) {vy : Sym}
    (hrsi : S.reg .rsi = some vy) {b : Nat} (hrdx : S.reg .rdx = some (.lit b))
    (hb : b ≤ ProverAsm.Model.Hints.maxIndex) {y : BitVec 64}
    (hvy : vy.eval (c.env st.data [] [] (Host.addrOf (k + i)).toBitVec) = y)
    {R : MachineState → Prop} (hstop : ∀ st, AllocAbort st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i) → ∀ s' : LS,
      PutSt c hl s0 L m0 rs m1 s' st2.data →
      s'.mem = { s.mem with g := (s.mem.g.logMiss (kOf y) b).2 } →
      OptU32 st2.data (s.mem.g.logMiss (kOf y) b).1 →
      (∀ r ∈ kr, reg st2.data r = reg st.data r) → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  have hbI : ProverAsm.Model.Hints.maxIndex = 2 ^ 30 := rfl
  obtain ⟨hw, hS⟩ := hw
  obtain ⟨hwf, hm⟩ := h.on.none_match (Host.addrOf (k + i)).toBitVec
  refine walk_then hpl hw hwf ⟨rfl, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  simp only [callOk, Bool.and_eq_true, beq_iff_eq] at hS
  obtain ⟨⟨hrsp, hwr⟩, hk⟩ := hS
  have hr1 : ∀ r v, S.reg r = some v →
      reg st1.data r = v.eval (c.env st.data [] [] (Host.addrOf (k + i)).toBitVec) :=
    fun r v hv ↦ hm1.regs r v hv
  have h1si : reg st1.data .rsi = y := (hr1 _ _ hrsi).trans hvy
  have h1dx : (reg st1.data .rdx).toNat = b := by
    rw [hr1 _ _ hrdx]
    show (BitVec.ofNat 64 b).toNat = b
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1di : reg st1.data .rdi = c.ma + 48#64 := by
    rw [hr1 _ _ hrdi]; exact ptr2_add _ _ _ _ 48
  set x' : Mem GPow := { s.mem with g := (s.mem.g.logMiss (kOf y) b).2 } with hx'
  refine memCallE h.on hwf hm1 hrsp hwr (hl := hl) (by cases hl <;> rfl) hpc1
    ((hlm s.σ s.hm s.mem s.tb c.ma).at _) (fun _ _ _ _ hpre ↦ ⟨hpre, h1di, by rw [h1dx]; exact hb⟩)
    (Wc := fun _ ↦ False)
    (ret' := fun x'' eb _ m' ↦ x'' = x' ∧ eb = [] ∧ OptU32 m' (s.mem.g.logMiss (kOf y) b).1)
    (fun m' hq ↦ ?_) (fun _ hp ↦ hp.elim) hstop ?_
  · rw [h1si, h1dx] at hq
    exact ⟨x', [], hq.ret_mono fun _ _ hr ↦ ⟨rfl, rfl, hr⟩⟩
  intro st2 hpc2 x'' eb σ' hm' tb' hon hstep ⟨hx'', heb, hret⟩ _ hkeep hsv hfrm hs
  subst hx'' heb
  obtain ⟨hst2, hreg2⟩ := h.of_call hm1 hk hsub hcs hon hstep ⟨rfl, rfl, rfl, rfl, rfl⟩
    hkeep hsv hfrm (fun _ hp ↦ hp.elim) hs (by decide) (by cases hl <;> rfl)
  exact cont st2 hpc2 _ hst2 rfl hret hreg2

/-- The program's word at slot `40`, from the loop's slots. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.prog {s : LS} {d : MachineData} (h : On c s L d) :
    WordAt d.dmem (c.slot 40) 8 c.ph.program.toNat :=
  h.slot (w := (40, 8, c.ph.program.toNat)) (by simp [slotWords])

/-- `PutSt` at a machine of the entry's memory, RSP and direction flag: the loop still at `s`. -/
theorem putSt_at {s : LS} {i n : Nat} {hp sp : BitVec 64} {h : RHint} {sid : Nat}
    {m : MachineData} (H : HintPre c s L i n hp sp h sid m) {d : MachineData}
    (hd : d.dmem = m.dmem) (hrsp : rspOf d = rspOf m) (hdf : d.df = m.df) :
    PutSt c true s L m [] d s d :=
  PutSt.start H.on (H.on.congr hd hrsp hdf) (Step.of_fixed H.on (fun p hp ↦ by rw [hd]; exact hp)
    (W := fun _ ↦ False) (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim)) (fun p _ ↦ by rw [hd])

/-- **A fault from `PutSt`**: `ExecError::new` into slot `oo` with the fault (tag `ft`) at slot
`of` and the program from slot `op` (`fault_exitG`), then the walk from its return `i1`
(`exitLeafOk`, from `sNone` or with the `vmovaps` slots aligned, `bd`); `HintPost`'s error
branch, `runHint` failing with `f`. -/
theorem PutSt.faultG (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    {s' : LS} {h : RHint} {sid : Nat} {st : MachineState}
    (P : PutSt c true s0 L m0 [] m1 s' st.data) {i0 i1 ft oo of op : Nat} {S1 : SState}
    {lim : List (Nat × Nat × Nat)}
    (hoo : frameFree true [] [(0, oo + 8, oo + 8 + 104)] = true) (hooF : oo + 8 + 104 ≤ frameBytes)
    (hof : of + 8 + 72 ≤ frameBytes) (hap : oo + 104 ≤ of ∨ of + 72 ≤ oo)
    (hw1 : run ExecuteMem.code jt [] i0 (handlerS [] [] [] []) =
      some [⟨[], S1, .call execErrorNewLabel i1⟩])
    (h1 : FaultCallD S1 oo of op ft lim)
    (hprog : WordAt st.data.dmem (c.slot op) 8 c.ph.program.toNat) (hft : ft < 2 ^ 32)
    (hft5 : ft ≠ 5) {cuts : List Nat} {lim2 : List (Nat × Nat × Nat)} {bd : List (Sym × Nat)}
    (hbd : bd = [] ∨ bd = BitDecompose.alignW)
    (hw2 : ∃ lv, run ExecuteMem.code jt cuts i1 (handlerS [] [] [] [] [] [] bd) = some lv ∧
      lv.all (exitLeafOk oo lim2) = true)
    (hpc : st.pc = Host.addrOf (k + i0)) {f : Fault}
    (hrun : runHint s0.mem s0.r h sid = .error f) (htf : ft = SegWalk.faultTag f := by rfl) :
    Eventually (step1 Host.exe) (HintPost c k s0 L h sid m0) st := by
  obtain ⟨lv, hw2, hlv⟩ := hw2
  exact (fault_exitG hpl hE babyBlocksPos hoo hooF hof hap hw1
    ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1⟩ P.on hpc
    (prog_load hprog) (fun _ ↦ rfl) hft hft5 (fun hon ↦ by
      rcases hbd with rfl | rfl
      · exact fun _ h ↦ absurd h List.not_mem_nil
      · exact BitDecompose.alignW_ok hon) hw2 hlv
    fun _ hm ↦ P.on.pcIs_dx hm h1.2.2.2.2.2.2.2).mono fun _ hf ↦ P.faultPost hrun hf htf

/-- **A fault from `PutSt`**: `ExecError::new` (from `i0`, `FaultCall` of tag `ft`), then the walk
from its return `i1` to the error exit (`FaultRet`, from `sNone` or `sAlign`):
`BitsBase.fault_exit_at`, then `HintPost`'s error branch, `runHint` failing with `f`. -/
theorem PutSt.fault (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S)
    {s' : LS} {h : RHint} {sid : Nat} {st : MachineState}
    (P : PutSt c true s0 L m0 [] m1 s' st.data) {i0 i1 ft : Nat}
    {S1 S3 : SState} {bd : List (Sym × Nat)} (hbd : bd = [] ∨ bd = BitDecompose.alignW)
    (hw1 : run ExecuteMem.code jt [] i0 (handlerS [] [] [] []) =
      some [⟨[], S1, .call execErrorNewLabel i1⟩])
    (h1 : FaultCall S1 (.lit ft))
    (hw3 : run ExecuteMem.code jt [7658] i1 (handlerS [] [] [] [] [] [] bd) =
      some [⟨[], S3, .at 7658⟩])
    (h3 : FaultRet S3 []) (hft : ft < 2 ^ 32) (hft5 : ft ≠ 5)
    (hpc : st.pc = Host.addrOf (k + i0)) {f : Fault}
    (hrun : runHint s0.mem s0.r h sid = .error f) (htf : ft = SegWalk.faultTag f := by rfl) :
    Eventually (step1 Host.exe) (HintPost c k s0 L h sid m0) st :=
  (BitsBase.fault_exit_at hpl hE babyBlocksPos hw1 (by unfold FaultCall at h1; exact h1) P.on hpc
    (fun _ ↦ rfl) hft hft5 P.on.prog hbd hw3
    (by unfold FaultRet at h3; exact h3)).mono fun _ hf ↦ P.faultPost hrun hf htf

#guard_axioms cell_step
#guard_axioms putSt_at
#guard_axioms PutSt.quietD
#guard_axioms probeP
#guard_axioms PutSt.logMiss
#guard_axioms PutSt.fault
#guard_axioms PutSt.faultG

end

end ProverX64V3Clmul.Execute.WalkMem.E2
