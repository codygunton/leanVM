module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Cond
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Own0
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Shared

/-!
# `heap_base::<Segment>` (x86-64): `slot` of a cell outside `own.0`

From `.LBB538_2` (`34`), the cell `c` outside `own.0`: R15B the flag `c ∉ own.1` (`flagS`); a cell
of `own.1` is read in place (its page at `59`), any other is `Segment::over`'s (the call at `47`,
back at `48`). Both reach `60` at `AtCell`: the machine `slot`'s, RAX the cell `slot` gives
(`slot34`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk.Callee (walk_in call_in)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment2 (code)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem inRange)

@[expose] public section

/-- **At the cell** (`60`): a body state of `slot`'s machine, RAX the cell `slot` gives (32 bytes,
a further region), EDX the cell's number, R15B `0` for an own cell and `1` otherwise. -/
structure AtCell [Host] (c : Ctx) (st : MachineData) : Prop where
  body : ∃ σ1 h1 tb1, Body c σ1 h1 (c.s.slot c.cell).2 tb1 st
  cell : CellAt st.dmem (reg st .rax) (c.s.slot c.cell).1
  off : Off c.E c.F c.sa c.out st.dmem (reg st .rax) 32
  rdx : (reg st .rdx).toNat % 2 ^ 32 = c.cell
  r15 : low .W8 (reg st .r15) = if c.s.own c.cell then 0#8 else 1#8

end

public section

/-- A `u32` truncation's value. -/
theorem trunc32_mod (x : BitVec 64) :
    (UnOp.apply .trunc .W32 x).toNat = x.toNat % 2 ^ 32 := by
  simp [UnOp.apply, ext, low, Width.bits]
  omega

variable [Host] {c : Ctx}

omit [Host] in
/-- The cell's number is a `u32`. -/
theorem Ctx.cell_lt (c : Ctx) : c.cell < 2 ^ 32 := by
  show ((reg c.m0 .rdx).setWidth 32).toNat < 2 ^ 32
  exact BitVec.isLt _

end

public section

variable [Host] {k : Nat} {c : Ctx}

/-- **`slot` of a cell outside `own.0`**, from `34`: a body state of the entry's machine, EDX the
cell. The machine reaches `60` at `AtCell`, or a stop. -/
theorem slot34 (hp : Placed code k) (P : c.Pre) (hO : OverE c.E c.rt c.T) {st : MachineState}
    (B : Body c c.σ c.h c.s c.tb st.data) (hrdx : (reg st.data .rdx).toNat % 2 ^ 32 = c.cell)
    (h0 : inRange c.s.seg.own.1 c.cell = false) (hpc : st.pc = Host.addrOf (k + 34))
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 60) → AtCell c st'.data →
      Eventually c.E.tr (Goal c) st') :
    Eventually c.E.tr (Goal c) st := by
  have H := B.on.held
  have hcell := c.cell_lt
  obtain ⟨hm0, hwf0⟩ := B.match_plain P 0
  set env0 := henv c.F c.sa c.out st.data [] [] (fun _ ↦ 0) 0 with henv0
  obtain ⟨-, -, w232, w236, -, -, -, -, -⟩ := B.toBody0.segWords (rs := []) (ro := []) (rt0 := 0)
  obtain ⟨-, -, l232, l236, -, -⟩ := B.toBody0.segWords_lt
  have hflag : low .W8 (flagS.eval env0) =
      if inRange c.s.seg.own.2 c.cell then 0#8 else 1#8 := flag_val l232 l236 w232 w236 hrdx
  have hnot1 : flagNot1.eval env0 = inRange c.s.seg.own.2 c.cell := by
    show (!CmpOp.apply .eq .W8 (flagS.eval env0) (BitVec.ofNat 64 1)) = _
    rw [flag_eq1 _ _ hflag, Bool.not_not]
  have hown : c.s.own c.cell = inRange c.s.seg.own.2 c.cell := by
    simp [SegMem.own, h0]
  have htr : UnOp.apply .trunc .W32 (env0.regs .rdx) = BitVec.ofNat 64 c.cell := by
    apply BitVec.eq_of_toNat_eq
    rw [trunc32_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c.cell < 2 ^ 64 by omega)]
    exact hrdx
  have hpg : pageOf.eval env0 = BitVec.ofNat 64 (c.cell / 65536) := by
    show BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (env0.regs .rdx)) (BitVec.ofNat 64 16) = _
    rw [htr, shr16_eq hcell]
  have hn80 : env0.load 1 80 8 = BitVec.ofNat 64 c.n :=
    LoopEnv.load_of_wordAt henv_base1 H.full.pages.2
  have hnlt : c.n < 2 ^ 64 := lt_of_lt_of_eq (LoopEnv.lt_of_wordAt H.full.pages.2) (by norm_num)
  have hpage : c.s.own c.cell = true → c.cell / 65536 < c.n := fun h ↦ by
    have h' : c.cell < 65536 * c.n := P.acc.seg.paged c.cell h
    omega
  have hout0 : pageOut.eval env0 = !decide (c.cell / 65536 < c.n) := by
    rw [show pageOut.eval env0 = !CmpOp.apply .ult .W64 (pageOf.eval env0) (env0.load 1 80 8)
      from rfl, hpg, hn80, LoopEnv.ult_eval (by omega) hnlt]
  obtain ⟨-, -, q1, r12_1, rdx1, r15_1, rcx1, rsi1, rax1, q2, r12_2, rdx2, r15_2, rdi2, rsi2,
    rbx2⟩ := wSlot_leaf
  refine walk_in P.acc.ok hp wSlot_run hwf0 (henv_in0 (B.base P)) ⟨trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨fun _ ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_,
      trivial⟩
  · -- Past the pages: excluded, an own cell's page is in the page table.
    have hin : inRange c.s.seg.own.2 c.cell = true := by rw [← hnot1]; exact hc.2.1
    have h' : pageOut.eval env0 = true := hc.1
    rw [hout0, decide_eq_true (hpage (by rw [hown, hin]))] at h'
    cases h'
  · -- `own.1`: the cell in place.
    have hin : inRange c.s.seg.own.2 c.cell = true := by rw [← hnot1]; exact hc.2.1
    have hown' : c.s.own c.cell = true := by rw [hown, hin]
    have hsl : c.s.slot c.cell = (c.s.mem.cells c.cell, c.s) := by simp [SegMem.slot, hown']
    have B1 := B.quiet P hwf0 hm1 q1 (henv_reg_ptr hm1 henv_base1 r12_1)
    have hpage := hpage hown'
    have hrcx1 : reg st1.data .rcx = BitVec.ofNat 64 (c.cell / 65536) := (hm1.regs _ _ rcx1).trans hpg
    have hrsi1 : reg st1.data .rsi = c.pgt := by
      rw [show reg st1.data .rsi = _ from hm1.regs _ _ rsi1, show (Sym.load 1 72 8).eval env0 =
        env0.load 1 72 8 from rfl, LoopEnv.load_of_wordAt (o := 72) henv_base1 H.full.pages.1,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hrax1 : reg st1.data .rax = BitVec.ofNat 64 (32 * (c.cell % 65536)) := by
      rw [show reg st1.data .rax = _ from hm1.regs _ _ rax1]
      show BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32
        (UnOp.apply .trunc .W32 (env0.regs .rdx))) (BitVec.ofNat 64 5) = _
      rw [htr, off32_eq]
    -- The page's pointer, then the cell's address.
    set i := c.cell / 65536 with hi
    set envA := henv c.F c.sa c.out st1.data [(c.pgt + BitVec.ofNat 64 (8 * i), 8)] [3]
      (fun _ ↦ 0) 0 with henvA
    have hbA : envA.base 3 = c.pgt + BitVec.ofNat 64 (8 * i) := henv_base (r := 0) rfl
    have hoA := B1.off P pgt_tail (o := 8 * i) (n := 8) (by omega) (by decide) (P.acc.seg.pgt _)
    have hwfA : envA.WFRo := wf1 (B1.base P) hoA
    have hmA : Match envA (pageS .rsi .rcx) st1.data := by
      refine match_body (sizes := [8]) (k := []) (by simp [RegionsOk]) trivial (B1.rspF P) B1.sa
        B1.out ⟨?_, trivial⟩
      show (mkAdd64 (.reg .rsi) (.bin .mul .W64 (.reg .rcx) (.lit 8))).eval envA = envA.base 3 +
        BitVec.ofInt 64 0
      rw [eval_mkAdd64, hbA, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      show reg st1.data .rsi + BinOp.apply .mul .W64 (reg st1.data .rcx) (BitVec.ofNat 64 8) = _
      rw [hrsi1, hrcx1, mul8_eq]
    obtain ⟨qA, r12A, raxA, rdxA, r15A, memA⟩ := wPage1_leaf
    refine walk_in P.acc.ok hp wPage1 hwfA (henv_in1 (B1.base P) hoA) ⟨trivial, trivial⟩ hpc1 hmA
      ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
    have B2 := B1.quiet P hwfA hm2 qA (henv_reg_ptr hm2 henv_base1 r12A)
    have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq_ro hwfA memA
    have hrax2 : reg st2.data .rax = cellAddr c.pg c.cell := by
      rw [show reg st2.data .rax = _ from hm2.regs _ _ raxA]
      show BinOp.apply .add .W64 (envA.load 3 0 8) (reg st1.data .rax) = _
      rw [LoopEnv.load_of_wordAt (o := 0) hbA (by
        rw [show c.pgt + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 0 =
          c.pgt + BitVec.ofNat 64 (8 * i) from BitVec.add_zero _]
        exact B1.on.held.page i hpage), BitVec.ofNat_toNat, BitVec.setWidth_eq, hrax1]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    have H2 := B2.on.held
    refine cont st2 hpc2 ⟨⟨c.σ, c.h, c.tb, by rw [hsl]; exact B2⟩, ?_, ?_, ?_, ?_⟩
    · rw [hsl, hrax2]
      exact H2.cells c.cell (by show c.cell < 65536 * c.n; omega) (by
        show (segOwn c.s.seg c.cell || _) = true
        rw [show segOwn c.s.seg c.cell = c.s.own c.cell from rfl, hown']; rfl)
    · rw [hrax2, hd2]
      exact B1.offAt P (page_tail hpage) (o := 32 * (c.cell % 65536)) (by
        show 32 * (c.cell % 65536) + 32 ≤ 32 * 65536; omega) (by decide) (fun _ hi ↦ (P.acc.seg.own _ _
      ⟨c.cell, show c.cell < 65536 * c.n by omega, hown', ProverAsm.Runtime.inRange_at _ hi⟩).1)
    · rw [show reg st2.data .rdx = reg st.data .rdx from
        (hm2.regs _ _ rdxA).trans (hm1.regs _ _ rdx1)]
      exact hrdx
    · rw [show reg st2.data .r15 = flagS.eval env0 from
        (hm2.regs _ _ r15A).trans (hm1.regs _ _ r15_1), hflag, hin, hown']
  · -- Another segment's cell: `Segment::over`.
    have hout : inRange c.s.seg.own.2 c.cell = false := by rw [← hnot1]; exact hc.1
    have hown' : c.s.own c.cell = false := by rw [hown, hout]
    have hsl : c.s.slot c.cell = c.s.over c.cell := by simp [SegMem.slot, hown']
    have B1 := B.quiet P hwf0 hm1 q2 (henv_reg_ptr hm1 henv_base1 r12_2)
    obtain ⟨hm1', hwf1⟩ := B1.match_plain P (Host.addrOf (k + 48)).toBitVec
    obtain ⟨okO, rdiO, rsiO, rbxO, r15O, r12O⟩ := wCallO_leaf
    refine walk_in P.acc.ok hp wCallO hwf1 (henv_in0 (B1.base P)) ⟨rfl, trivial⟩ hpc1 hm1' ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
    obtain ⟨hr2, hdf2, hk2, hw2, hout2⟩ := B1.callLeaf P hwf1 hm2 okO
    have hpre := B1.callPre P hr2 hdf2 hk2 hw2
    have hrdi2 : reg st2.data .rdi = c.sa :=
      (hm2.regs _ _ rdiO).trans (henv_reg_ptr hm1 henv_base1 rdi2)
    have hrsi2 : u32Arg st2.data .rsi = c.cell := by
      show ((reg st2.data .rsi).setWidth 32).toNat = _
      rw [show reg st2.data .rsi = UnOp.apply .trunc .W32 (reg st.data .rdx) from
        (hm2.regs _ _ rsiO).trans (hm1.regs _ _ rsi2), BitVec.toNat_setWidth, trunc32_mod,
        Nat.mod_mod]
      exact hrdx
    have hrbx2 : (reg st2.data .rbx).toNat % 2 ^ 32 = c.cell := by
      rw [show reg st2.data .rbx = UnOp.apply .trunc .W32 (reg st.data .rdx) from
        (hm2.regs _ _ rbxO).trans (hm1.regs _ _ rbx2), trunc32_mod, Nat.mod_mod]
      exact hrdx
    have hr15_2 : reg st2.data .r15 = flagS.eval env0 :=
      (hm2.regs _ _ r15O).trans (hm1.regs _ _ r15_2)
    have hr12_2 : reg st2.data .r12 = c.sa := henv_reg_ptr hm2 henv_base1 r12O
    have hpre' : SegCallPre c.rt c.T c.σ (reg st2.data .rdi) c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
        st2.data ∧ SegIn c.E c.T (reg st2.data .rdi) c.h c.s c.pg c.pgt c.ga c.n c.gh st2.data := by
      rw [hrdi2]; exact ⟨hpre, B1.segIn P (.refl _) hr2⟩
    have hS := hO c.σ c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
    unfold overLabel at hS
    refine call_in (env := henv c.F c.sa c.out st1.data [] [] (fun _ ↦ 0) _)
      (Q := fun m m' ↦ SegCallPost c.rt c.T c.σ (reg m .rdi) c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
        (c.s.over (u32Arg m .rsi)).2 (fun _ ↦ False)
        (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
          h'.x.over.key i = u32Arg m .rsi ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
          CellAt m'.dmem (reg m' .rax) (c.s.over (u32Arg m .rsi)).1) m m')
      hpc2 (fun m hm ↦ hS m hm) hpre'
      (fun st3 hpc3 hrsp3 hpost ↦ ?_) fun st' h ↦ .done _ (.inr h)
    rw [hrdi2, hrsi2] at hpost
    obtain ⟨σ2, h2, tb2, B2, hret, hsv⟩ := B1.toBody0.ofCall P hr2 hk2 hw2 hout2 hpost
      (by rw [hrsp3, hr2]; exact P.ret80) (Arith.Back.over_fields c.s c.cell).1
    obtain ⟨j, hj, hfj, -, hrax3, hcell3⟩ := hret
    have B2' : Body c σ2 h2 (c.s.over c.cell).2 tb2 st3.data := ⟨B2, (hsv .r12 rfl).trans hr12_2⟩
    obtain ⟨hm3, hwf3⟩ := B2'.match_plain P 0
    obtain ⟨qV, r12V, rdxV, r15V, raxV, memV⟩ := wOver_leaf
    refine walk_in P.acc.ok hp wOver hwf3 (henv_in0 (B2.base P)) ⟨trivial, trivial⟩ hpc3 hm3 ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
    have B4 := B2'.quiet P hwf3 hm4 qV (henv_reg_ptr hm4 henv_base1 r12V)
    have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq_ro hwf3 memV
    have hrax4 : reg st4.data .rax = reg st3.data .rax := hm4.regs _ _ raxV
    obtain ⟨b, hb, o, hle, hbo⟩ := B2.on.held.overCell_at hj hfj
    refine cont st4 hpc4 ⟨⟨σ2, h2, tb2, by rw [hsl]; exact B4⟩, ?_, ?_, ?_, ?_⟩
    · rw [hsl, hrax4, hd4]; exact hcell3
    · rw [hrax4, hd4, hrax3, hbo]
      exact B2.off P (by simp [segRegions, hb]) (o := o) (n := 32) hle (by decide)
        fun _ hq ↦ (B2.blockE P hb hq).1
    · rw [show reg st4.data .rdx = _ from hm4.regs _ _ rdxV]
      show (UnOp.apply .trunc .W32 (reg st3.data .rbx)).toNat % 2 ^ 32 = _
      rw [trunc32_mod, Nat.mod_mod, show reg st3.data .rbx = reg st2.data .rbx from hsv .rbx rfl]
      exact hrbx2
    · rw [show reg st4.data .r15 = _ from hm4.regs _ _ r15V]
      show low .W8 (reg st3.data .r15) = _
      rw [show reg st3.data .r15 = reg st2.data .r15 from hsv .r15 rfl, hr15_2, hflag, hout,
        hown']

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
