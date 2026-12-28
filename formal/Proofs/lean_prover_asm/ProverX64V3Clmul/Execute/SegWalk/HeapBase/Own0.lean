module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Obs

/-!
# `heap_base::<Segment>` (x86-64): a cell of `own.0`

From `21` (the cell in the segment's first own range, its page below the page count): the page's
pointer (`wPage0`), then the cell in place (`wCell0`), given up on if linked (`264` of the segment
set): `observe` of an own cell (`observe_own`), to `114` or `99` (`own0`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk.Callee (walk_in call_in)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment2 (code)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (inK Cell CellState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

public section

section
variable [Host] {c : Ctx} {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
  {tb1 : Option GPowHdr} {st : MachineData}

omit [Host] in
theorem not_dec_true {P : Prop} [Decidable P] (h : (!decide P) = true) : ¬ P := by simpa using h

omit [Host] in
theorem not_dec_false {P : Prop} [Decidable P] (h : (!decide P) = false) : P := by simpa using h

/-- **`observe`'s end**: a body state of `observe`'s machine, R13, RBP, RBX the word's limbs. -/
theorem AtObs.of {st' : MachineData} (B : Body c σ1 h1 (obsS c.s c.cell) tb1 st') {x : Cell}
    (hx : obsW c.s c.cell = x.word) (h13 : reg st' .r13 = x.word.c0.lane.toBitVec)
    (hbp : reg st' .rbp = x.word.c1.lane.toBitVec) (hbx : reg st' .rbx = x.word.c2.lane.toBitVec) :
    AtObs c st' :=
  ⟨⟨_, _, _, B⟩, by rw [hx]; exact h13, by rw [hx]; exact hbp, by rw [hx]; exact hbx⟩

omit [Host] in
/-- The page table's region of a body state's machine. -/
theorem pgt_tail : (c.pgt, 8 * c.n) ∈ (segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s1.mem.g).tail := by
  simp [segRegions]

omit [Host] in
/-- A page's region of a body state's machine. -/
theorem page_tail {i : Nat} (hi : i < c.n) :
    (c.pg i, cellBytes * pageCells) ∈ (segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s1.mem.g).tail := by
  simp only [segRegions, List.cons_append, List.tail_cons, List.mem_cons, List.mem_append]
  exact .inr (.inr (.inl (.inl (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))))

/-- **Giving up** (`movb $1, 264(%r12)`): a leaf of a body state writing only the segment's
`abandoned` byte is a body state of the machine given up. -/
theorem Body.abandon (P : c.Pre) (B : Body c σ1 h1 s1 tb1 st) {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {rt0 : BitVec 64} {S : SState} {st' : MachineData}
    (hwf : (henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0).WFRo)
    (hm : Match (henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0) S st')
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hr14 : S.reg .r14 = some (.ptr 2 0))
    (hr12 : S.reg .r12 = some (.ptr 1 0)) (hmem : S.mem = [⟨1, 264, 1, .lit 1⟩]) :
    Body c σ1 h1 s1.abandon tb1 st' := by
  have hnw : NoWrap c.sa segBytes := B.on.held.disj.1 _ List.mem_cons_self
  have hnw' : NoWrap (c.sa + 264#64) 1 := by
    unfold NoWrap segBytes at *
    rw [toNat_add_of_lt (i := 264) (by omega)]; omega
  have e264 : (c.sa + 264#64).toNat = c.sa.toNat + 264 := toNat_add_of_lt (i := 264) (by
    unfold NoWrap segBytes at hnw; omega)
  have hW : ∀ p, Written (henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0) S p →
      InRange (c.sa + 264#64) 1 p := by
    rintro p ⟨w, hw, b, sz, hbs, h1, h2⟩
    rw [hmem, List.mem_singleton] at hw
    subst hw
    simp only [Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hbs
    obtain ⟨rfl, rfl⟩ := hbs
    rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat hnw', e264]
    simp only at h1 h2
    omega
  have h1 : st'.dmem.get? (c.sa + 264#64) = some 1 := by
    rw [hm.mem 1 c.sa 272 rfl 264 (by decide), hmem]
    unfold memByte
    rw [show findWrite 1 264 [⟨1, 264, 1, .lit 1⟩] = some (.lit 1, 0) by decide]
    simp [Sym.eval, Sym.byteOf]
  refine B.leaf P hwf hm hrsp hr14 (henv_reg_ptr hm henv_base1 hr12) (fun p hp ↦ .inr (.inl ?_))
    (B.on.held.abandon (hm.kept_ro hwf) (fun p hp ↦ hm.sameOutside_ro hwf p fun hx ↦ hp (hW p hx))
      h1) rfl rfl
  have := hW p hp
  rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat hnw', e264] at this
  rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat hnw]
  unfold segBytes; omega

end

variable [Host] {k : Nat} {c : Ctx}

/-- **A cell of `own.0`**, from `21`: RAX its page, RCX the cell, RDX the page table, the page
below the page count. -/
theorem own0 (hp : Placed code k) (P : c.Pre) {st : MachineState}
    (B : Body c c.σ c.h c.s c.tb st.data) (hpc : st.pc = Host.addrOf (k + 21))
    (hrax : reg st.data .rax = BitVec.ofNat 64 (c.cell / 65536))
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 c.cell) (hrdx : reg st.data .rdx = c.pgt)
    (hpage : c.cell / 65536 < c.n) (hown : c.s.own c.cell = true) :
    Eventually c.E.tr (ObsDone k c) st := by
  have H := B.on.held
  set i := c.cell / 65536 with hi
  have hcell : c.cell < 2 ^ 32 := by
    show ((reg c.m0 .rdx).setWidth 32).toNat < 2 ^ 32; exact BitVec.isLt _
  -- The page's pointer.
  set envA := henv c.F c.sa c.out st.data [(c.pgt + BitVec.ofNat 64 (8 * i), 8)] [3] (fun _ ↦ 0) 0
  have hbA : envA.base 3 = c.pgt + BitVec.ofNat 64 (8 * i) := henv_base (r := 0) rfl
  have hoA := B.off P pgt_tail (o := 8 * i) (n := 8) (by omega) (by decide) (P.acc.seg.pgt _)
  have hwfA : envA.WFRo := wf1 (B.base P) hoA
  have hmA : Match envA (pageS .rdx .rax) st.data := by
    refine match_body (sizes := [8]) (k := []) (by simp [RegionsOk]) trivial (B.rspF P) B.sa B.out
      ⟨?_, trivial⟩
    show (mkAdd64 (.reg .rdx) (.bin .mul .W64 (.reg .rax) (.lit 8))).eval envA = envA.base 3 +
      BitVec.ofInt 64 0
    rw [eval_mkAdd64, hbA, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    show reg st.data .rdx + BinOp.apply .mul .W64 (reg st.data .rax) (BitVec.ofNat 64 8) = _
    rw [hrdx, hrax, mul8_eq]
  obtain ⟨q0, r12A, raxA, rcxA⟩ := wPage0_leaf
  refine walk_in P.acc.ok hp wPage0 hwfA (henv_in1 (B.base P) hoA) ⟨trivial, trivial⟩ hpc hmA
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have B1 := B.quiet P hwfA hm1 q0 (henv_reg_ptr hm1 henv_base1 r12A)
  have H1 := B1.on.held
  have hrax1 : reg st1.data .rax = c.pg i := by
    refine (hm1.regs _ _ raxA).trans ?_
    show envA.load 3 0 8 = _
    rw [LoopEnv.load_of_wordAt (o := 0) hbA (by
      rw [show c.pgt + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 0 = c.pgt + BitVec.ofNat 64 (8 * i)
        from BitVec.add_zero _]
      exact H.page i hpage), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrcx1 : reg st1.data .rcx = BitVec.ofNat 64 (32 * (c.cell % 65536)) := by
    refine (hm1.regs _ _ rcxA).trans ?_
    show BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (reg st.data .rcx)) (BitVec.ofNat 64 5)
      = _
    rw [hrcx, off32_eq]
  -- The cell, in place.
  have hca : cellAddr c.pg c.cell = c.pg i + BitVec.ofNat 64 (32 * (c.cell % 65536)) := rfl
  set envB := henv c.F c.sa c.out st1.data [(cellAddr c.pg c.cell, 32)] [3] (fun _ ↦ 0) 0
  have hbB : envB.base 3 = cellAddr c.pg c.cell := henv_base (r := 0) rfl
  have hoB : Off c.E c.F c.sa c.out st1.data.dmem (cellAddr c.pg c.cell) 32 :=
    B1.offAt P (page_tail hpage) (o := 32 * (c.cell % 65536)) (by
      show 32 * (c.cell % 65536) + 32 ≤ 32 * 65536; omega) (by decide) (fun _ hi ↦ (P.acc.seg.own _ _
      ⟨c.cell, show c.cell < 65536 * c.n by omega, hown, ProverAsm.Runtime.inRange_at _ hi⟩).1)
  have hwfB : envB.WFRo := wf1 (B1.base P) hoB
  have hmB : Match envB cell0S st1.data := by
    refine match_body (sizes := [32]) (k := []) (by simp [RegionsOk]) trivial (B1.rspF P) B1.sa
      B1.out ⟨?_, trivial⟩
    show (mkAdd64 (.reg .rax) (.reg .rcx)).eval envB = envB.base 3 + BitVec.ofInt 64 0
    rw [eval_mkAdd64, hbB, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    show reg st1.data .rax + reg st1.data .rcx = _
    rw [hrax1, hrcx1, hca]
  have hx : CellAt envB.mem0 (cellAddr c.pg c.cell) (c.s.mem.cells c.cell) :=
    H1.cells c.cell (by show c.cell < 65536 * c.n; omega) (by
      show (segOwn c.s.seg c.cell || _) = true
      rw [show segOwn c.s.seg c.cell = c.s.own c.cell from rfl, hown]; rfl)
  obtain ⟨l0, l8, l16, l28⟩ := cell_loads hbB hx
  have hobs := Arith.Back.observe_own hown
  have hW : obsW c.s c.cell = (c.s.mem.cells c.cell).word := by rw [obsW, hobs]
  have hkc : (SBool.cmp .eq .W64 (.bin .or .W64 (.load 3 16 8) (.load 3 8 8)) (.lit 0)).eval envB =
      decide ((c.s.mem.cells c.cell).word.c1 = 0 ∧ (c.s.mem.cells c.cell).word.c2 = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (envB.load 3 16 8) (envB.load 3 8 8))
      (BitVec.ofNat 64 0) = _
    rw [l16, l8, k_test]
  have hlc : (SBool.cmp .eq .W8 (.load 3 28 1) (.lit 1)).eval envB =
      decide ((c.s.mem.cells c.cell).state = .linked) := by
    show CmpOp.apply .eq .W8 (envB.load 3 28 1) (BitVec.ofNat 64 1) = _
    rw [l28, state_eq1]
  obtain ⟨q0, r12B, r13B, rbpB, rbxB, rspB1, r14B1, r12B1, memB1, r13B1, rbpB1, rbxB1⟩ := wCell0_leaf
  -- The end: R13, RBP, RBX the cell's limbs.
  have fin : ∀ {S' : SState} {st' : MachineState}, Match envB S' st'.data →
      S'.reg .r13 = some (.load 3 0 8) → S'.reg .rbp = some (.load 3 8 8) →
      S'.reg .rbx = some (.load 3 16 8) → ∀ {σ2 h2 tb2},
      Body c σ2 h2 (obsS c.s c.cell) tb2 st'.data → AtObs c st'.data := by
    intro S' st' hm' h13 hbp hbx σ2 h2 tb2 B'
    exact AtObs.of B' hW ((hm'.regs _ _ h13).trans l0) ((hm'.regs _ _ hbp).trans l8)
      ((hm'.regs _ _ hbx).trans l16)
  have hs : obsS c.s c.cell = if (c.s.mem.cells c.cell).state = .linked then c.s.abandon else c.s := by
    rw [obsS, hobs]
  have hkcN : (SBool.not (.cmp .eq .W64 (.bin .or .W64 (.load 3 16 8) (.load 3 8 8)) (.lit 0))).eval
      envB = !decide ((c.s.mem.cells c.cell).word.c1 = 0 ∧ (c.s.mem.cells c.cell).word.c2 = 0) := by
    rw [← hkc]; rfl
  have hlcN : (SBool.not (.cmp .eq .W8 (.load 3 28 1) (.lit 1))).eval envB =
      !decide ((c.s.mem.cells c.cell).state = .linked) := by
    rw [← hlc]; rfl
  refine walk_in P.acc.ok hp wCell0 hwfB (henv_in1 (B1.base P) hoB) ⟨trivial, trivial, trivial, trivial, trivial⟩ hpc1 hmB
    ⟨fun st2 ⟨hm2, ⟨hk, hl, _⟩, hpc2⟩ ↦ ?_, fun st2 ⟨hm2, ⟨hk, hl, _⟩, hpc2⟩ ↦ ?_,
      fun st2 ⟨hm2, ⟨hk, hl, _⟩, hpc2⟩ ↦ ?_, fun st2 ⟨hm2, ⟨hk, hl, _⟩, hpc2⟩ ↦ ?_, trivial⟩
  all_goals
    beta_reduce at hk hl
    first | rw [hkc] at hk | rw [hkcN] at hk
    rw [hlcN] at hl
  · have hnl : (c.s.mem.cells c.cell).state ≠ .linked := by simpa using hl
    simp only [hnl, ↓reduceIte] at hs
    have B2 := B1.quiet P hwfB hm2 q0 (henv_reg_ptr hm2 henv_base1 r12B)
    rw [← hs] at B2
    refine .done _ ⟨fin hm2 r13B rbpB rbxB B2, .inl ⟨hpc2, ?_⟩⟩
    rw [hW]; exact of_decide_eq_true hk
  · have hnl : (c.s.mem.cells c.cell).state ≠ .linked := by simpa using hl
    simp only [hnl, ↓reduceIte] at hs
    have B2 := B1.quiet P hwfB hm2 q0 (henv_reg_ptr hm2 henv_base1 r12B)
    rw [← hs] at B2
    refine .done _ ⟨fin hm2 r13B rbpB rbxB B2, .inr ⟨hpc2, ?_⟩⟩
    rw [hW]; exact of_decide_eq_false hk
  · have hl' : (c.s.mem.cells c.cell).state = .linked := by simpa using hl
    simp only [hl', ↓reduceIte] at hs
    have B2 := B1.abandon P hwfB hm2 rspB1 r14B1 r12B1 memB1
    rw [← hs] at B2
    refine .done _ ⟨fin hm2 r13B1 rbpB1 rbxB1 B2, .inr ⟨hpc2, ?_⟩⟩
    rw [hW]; exact not_dec_true hk
  · have hl' : (c.s.mem.cells c.cell).state = .linked := by simpa using hl
    simp only [hl', ↓reduceIte] at hs
    have B2 := B1.abandon P hwfB hm2 rspB1 r14B1 r12B1 memB1
    rw [← hs] at B2
    refine .done _ ⟨fin hm2 r13B1 rbpB1 rbxB1 B2, .inl ⟨hpc2, ?_⟩⟩
    rw [hW]; exact not_dec_false hk

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
