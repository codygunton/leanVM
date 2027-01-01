module

public import ProverX64V3Clmul.Execute.WalkMem.E2.CellEntry
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Get

/-!
# `walk::<Mem>`'s hint handlers (x86-64): `Mem::get` of the value's cell, to its word's address

The handlers that read a cell's word inline `Mem::get` alike (`.LBB484_180` for
`BitDecomposeExp`): `movl %eax, %eax; cmpq %rax, 736(%rbp); jbe` (the cell at or past `used`,
`iMiss`), else the page's entry (its bound's panic, `panic_bounds_check`) and the cell's address
(`iHit`); both reach the `cmove` (`testq %rax, %rax; leaq Cell::UNWRITTEN(%rip), %rcx;
cmoveq %rcx, %rax`), past which RAX points to the word: the cell's, or `Cell::UNWRITTEN`'s.
`GetWalks` states the three walks' shape, and `get_word`: from `AtCellAt` below `MAX_CELLS`, a stop
or `GotWord`, RAX the address of the model's `Mem.word`'s 24 bytes, a read-only region
(`get_wordG`: also the registers `kr` the walks keep; `ex`: registers loaded with the `Mem`'s
pointer in the walk).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (usedC nullC usedC_eval nullC_eval word_of_lt
  word_of_ge ptA cellA)
open ProverX64V3Clmul.Execute.SegRun (cellAddr pageCells)
open ProverX64V3Clmul.Execute.SegWalk (WordE)
open ProverAsm.Model.Execute (maxCells)
open LeanVM.Parameters (E)

@[expose] public section


/-- The cell in RAX at `Mem::get`'s test: zero-extended (`movl %eax, %eax`), or (`wide`) the
whole register, a cell below `MAX_CELLS` already. -/
def cellR (wide : Bool) : Sym := cond wide (.reg .rax) (.un .trunc .W32 (.reg .rax))

/-- `Mem::get`'s test `used ≤ cell`, the cell `cellR wide`. -/
def usedCW (wide : Bool) : SBool :=
  .or (.cmp .ult .W64 (.load 2 736 8) (cellR wide)) (.cmp .eq .W64 (.load 2 736 8) (cellR wide))

/-- The page table's entry of the cell in RAX, its page `rax >> 16` in 64 bits. -/
def ptAW : Sym :=
  .bin .add .W64 (.load 2 8 8) (.bin .mul .W64 (.bin .shr .W64 (.reg .rax) (.lit 16)) (.lit 8))

/-- At `Mem::get`'s test with R14 not the hint (`AllocFrames`): `hintS` without R14. -/
def hintSN : SState := handlerS [40] [5] [(.rbp, .ptr 2 0)] []

/-- `Mem::get`'s start: `hintS`, or `hintSN` when R14 is not the hint (`nh`). -/
def getS (nh : Bool) : SState := cond nh hintSN hintS

/-- R14 at a leaf of `Mem::get`'s walks: kept (`nh`), else the hint, region `r`. -/
def r14S (nh : Bool) (r : Nat) : Sym := cond nh (.reg .r14) (.ptr r 0)

/-- At the hit's start: region `5` the page's entry (the page `ptA`, or `ptAW` in 64 bits for
`wide`), `6` the cell's 32 bytes, `7` the hint, all read-only; R14 the hint unless `nh`; the
registers `ex` also the `Mem`'s pointer. -/
def sHitG (ex : List Reg64) (wide : Bool) (nh : Bool := false) : SState :=
  handlerS [8, 32, 40] [5, 6, 7]
    (cond nh [] [(.r14, .ptr 7 0)] ++ (.rbp, .ptr 2 0) :: ex.map (·, .ptr 2 0)) []
    [(cond wide ptAW (ptA .rax), 5, 0), (cellA 5 .rax, 6, 0)]

/-- At the hit's start (`sHitG`), the page in 32 bits. -/
def sHitX (ex : List Reg64) : SState := sHitG ex false

/-- At the hit's start (`sHitG`), the page in 32 bits, no other register the `Mem`'s. -/
def sHit : SState := sHitX []

/-- At the hit's start (`sHitG`), the page in 64 bits. -/
def sHitW : SState := sHitG [] true

/-- RAX past the `cmove` from the hit: the cell's address unless null (never). -/
def hitRax : Sym := .ite nullC (.label zeroWordLabel) (cellA 5 .rax)

/-- The page of the cell in RAX not below the pages' count: the bounds check of the hit. -/
def pastC (wide : Bool) : SBool :=
  .not (.cmp .ult .W64 (cond wide (.bin .shr .W64 (.reg .rax) (.lit 16)) (.bin .shr .W32 (.un .trunc .W32 (.reg .rax)) (.lit 16))) (.load 2 16 8))

/-- **`Mem::get`'s walks** from `i0` (RAX the cell): the test against `used` (`iMiss` at or past,
`iHit` below), nothing written; from `iHit` the page bound's panic or the `cmove`'s cut `iCut`,
RAX `hitRax`; from `iMiss` the cut, RAX `Cell::UNWRITTEN`. Every cut leaf keeps RBP, R14, RSP and
the registers `kr`, and writes nothing. `wide`: the cell and its page in 64 bits (`cellR`,
`ptAW`). `nh`: R14 is not the hint (`getS`), the walks keep it. -/
structure GetWalks (i0 iHit iMiss iCut : Nat) (ex : List Reg64 := []) (wide : Bool := false)
    (kr : List Reg64 := []) (nh : Bool := false) : Prop where
  w0 : ∃ S : SState, run ExecuteMem.code jt [iHit, iMiss] i0 (getS nh) =
      some [⟨[(usedCW wide, true)], S, .at iMiss⟩, ⟨[(usedCW wide, false)], S, .at iHit⟩] ∧
    S.mem = [] ∧ S.reg .rax = some (cellR wide) ∧
    S.reg .rbp = some (.ptr 2 0) ∧ S.reg .r14 = some (r14S nh 5) ∧ S.reg .rsp = some (.ptr 0 8) ∧
    ex.all (fun x ↦ S.reg x == some (.ptr 2 0)) = true ∧ ∀ r ∈ kr, S.reg r = some (.reg r)
  hit : ∃ (cH : List (SBool × Bool)) (lP : Label) (SP SH : SState),
    run ExecuteMem.code jt [iCut] iHit (sHitG ex wide nh) =
      some [⟨[(pastC wide, true)], SP, .call lP 8090⟩, ⟨cH, SH, .at iCut⟩] ∧
    SH.mem = [] ∧ SH.reg .rax = some hitRax ∧ SH.reg .rbp = some (.ptr 2 0) ∧
    SH.reg .r14 = some (r14S nh 7) ∧ SH.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ kr, SH.reg r = some (.reg r)
  miss : ∃ SM : SState, run ExecuteMem.code jt [iCut] iMiss (getS nh) =
      some [⟨[], SM, .at iCut⟩] ∧
    SM.mem = [] ∧ SM.reg .rax = some (.label zeroWordLabel) ∧ SM.reg .rbp = some (.ptr 2 0) ∧
    SM.reg .r14 = some (r14S nh 5) ∧ SM.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ kr, SM.reg r = some (.reg r)

/-- **Past `Mem::get`**, from the entry `m`: at `iCut`, memory, RSP, the direction flag, RBP and
R14 as at `m`; RAX the address of the word `v`'s 24 bytes, data memory that does not wrap, apart
from the loop's fixed regions. -/
def GotWord [Host] (c : Ctx) (k iCut : Nat) (m : MachineData) (v : E) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + iCut) ∧ st.data.dmem = m.dmem ∧ rspOf st.data = rspOf m ∧
    st.data.df = m.df ∧ reg st.data .rbp = reg m .rbp ∧ reg st.data .r14 = reg m .r14 ∧
    WordE m.dmem (reg st.data .rax) v ∧
    ((Mapped m.dmem (reg st.data .rax) 24 ∧ NoWrap (reg st.data .rax) 24) ∧
      ∀ r ∈ c.fixedRegs, Apart (reg st.data .rax) 24 r.1 r.2)

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData} {h : ProverAsm.Model.Execute.RHint}

omit [Host] in
/-- A word whose three lanes are at `a`, `a + 8`, `a + 16`. -/
theorem wordE_of_lanes {d : DataMem} {a : BitVec 64} {v : E}
    (h : ∀ j < 3, WordAt d (a + BitVec.ofNat 64 (8 * j)) 8
      ([v.c0.lane.toNat, v.c1.lane.toNat, v.c2.lane.toNat].getD j 0)) : WordE d a v := by
  refine ⟨?_, h 1 (by decide), h 2 (by decide)⟩
  have := h 0 (by decide)
  rwa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at this

section
variable [Kraken.Labels] {env : Env}

omit [Host] in
/-- `cellR`'s value, the cell below `2^32` in RAX. -/
theorem cellR_eval {wide : Bool} {cell : Nat} (hc : env.regs .rax = BitVec.ofNat 64 cell)
    (hcl : cell < 2 ^ 32) : (cellR wide).eval env = BitVec.ofNat 64 cell := by
  cases wide
  · apply BitVec.eq_of_toNat_eq
    simp [cellR, Sym.eval, UnOp.apply, low, ext, Width.bits, hc]
    omega
  · exact hc

omit [Host] in
/-- **`Mem::get`'s test**: `used ≤ cell`, the cell in RAX. -/
theorem usedCW_eval {wide : Bool} {used cell : Nat} (hu : env.load 2 736 8 = BitVec.ofNat 64 used)
    (hul : used < 2 ^ 64) (hc : env.regs .rax = BitVec.ofNat 64 cell) (hcl : cell < 2 ^ 32) :
    (usedCW wide).eval env = decide (used ≤ cell) := by
  show (CmpOp.apply .ult .W64 (env.load 2 736 8) ((cellR wide).eval env) ||
    CmpOp.apply .eq .W64 (env.load 2 736 8) ((cellR wide).eval env)) = _
  rw [cellR_eval hc hcl, hu]
  have hcl' : cell < 2 ^ 64 := by omega
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hul,
    Nat.mod_eq_of_lt hcl']
  by_cases h : used = cell
  · subst h; simp
  · have hne : (BitVec.ofNat 64 used == BitVec.ofNat 64 cell) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hul,
        Nat.mod_eq_of_lt hcl'] at this
      exact h this
    rw [hne, Bool.or_false]
    exact decide_eq_decide.mpr (by omega)

omit [Host] in
/-- The page of the cell in RAX, in 64 bits. -/
theorem pageW_eval {a : Nat} (h : env.regs .rax = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    (Sym.bin .shr .W64 (.reg .rax) (.lit 16)).eval env = BitVec.ofNat 64 (a / pageCells) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sym.eval, BinOp.apply, low, ext, Width.bits, shiftCount, shiftMask, h,
    Nat.shiftRight_eq_div_pow, pageCells]
  omega

end

omit [Host] in
/-- **R14 at a leaf of `Mem::get`'s walks** (`r14S`) from `d`: as at `d`, given R14 the hint
(region `r` at `a`) unless `nh`. -/
theorem r14_leaf [Kraken.Labels] {nh : Bool} {d d' : MachineData} {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} {S : SState} {r sz : Nat} {a : BitVec 64}
    (hm : Match (c.env d ex ro ret) S d') (hS : S.reg .r14 = some (r14S nh r))
    (hb : (c.env d ex ro ret).regions[r]? = some (a, sz)) (h0 : nh = false → reg d .r14 = a) :
    reg d' .r14 = reg d .r14 := by
  refine (hm.regs .r14 _ hS).trans ?_
  cases nh
  · exact ((eval_ptr hb 0).trans (BitVec.add_zero _)).trans (h0 rfl).symm
  · rfl

/-- **`Mem::get` of the value's cell**: from `AtCellAt` below `MAX_CELLS` at `i0` (in `HintPre`),
`GetWalks` take the machine to a stop or to `GotWord` of `Mem.word`, the registers `kr` as at
the start; R14 the hint unless `nh`. -/
theorem get_wordG (hpl : Placed ExecuteMem.code k) {i0 iHit iMiss iCut iE : Nat}
    {ex : List Reg64} {wide : Bool} {kr : List Reg64} {nh : Bool}
    (hw : GetWalks i0 iHit iMiss iCut ex wide kr nh)
    (hon : On c s L m) (hr14m : nh = false → reg m .r14 = hintAt hp i) (hrbpm : reg m .rbp = c.ma)
    (hok : (Mapped m.dmem (hintAt hp i) 40 ∧ NoWrap (hintAt hp i) 40) ∧
      ∀ r ∈ c.fixedRegs, Apart (hintAt hp i) 40 r.1 r.2) {cell : Nat} {st0 : MachineState} (hA : AtCellAt k i0 iE m cell st0)
    (hpc : st0.pc = Host.addrOf (k + i0)) (hlt : cell < maxCells) :
    Eventually (step1 Host.exe) (fun st ↦ AllocAbort st ∨ (GotWord c k iCut m (s.mem.word cell) st ∧
      ∀ r ∈ kr, reg st.data r = reg st0.data r)) st0 := by
  obtain ⟨hd0, hrsp0, hdf0, -, hrbp0, hr140, hrax0, -⟩ := hA
  obtain ⟨⟨S0, hw0, hmem0, hrax0', hrbp0', hr140', hrsp0', hex0, hkr0⟩,
    ⟨cH, lP, SP, SH, hwH, hmemH, hraxH, hrbpH, hr14H, hrspH, hkrH⟩,
    ⟨SM, hwM, hmemM, hraxM, hrbpM, hr14M, hrspM, hkrM⟩⟩ := hw
  have hon0 : On c s L st0.data := hon.congr hd0 hrsp0 hdf0
  have Hh := hon.held
  have hcl : cell < 2 ^ 32 := by unfold maxCells at hlt; omega
  have hul : s.mem.used < 2 ^ 64 := by have := lt_of_wordAt Hh.mem.mem.used; simpa using this
  have hint_ok : ∀ {d : DataMem}, d = m.dmem → (Mapped d (hintAt hp i) 40 ∧
      NoWrap (hintAt hp i) 40) ∧ ∀ r ∈ c.fixedRegs, Apart (hintAt hp i) 40 r.1 r.2 := by
    rintro d rfl; exact hok
  have hb2 : ∀ {m1 : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64},
      (Sym.ptr 2 0).eval (c.env m1 ex ro ret) = c.ma := fun {_ _ _ _} ↦
    (eval_ptr (c.env_base_fixed _ _ _ _ (j := 2) rfl) 0).trans (BitVec.add_zero _)
  -- The test against `used`.
  set env0 := c.env st0.data (hintEx hp i) [5] 0 with henv0
  have hb05 : env0.regions[5]? = some (hintAt hp i, 40) := rfl
  have hwf0 : env0.WFRo := hon0.env_wf_ro (fun e he ↦ by
      rw [hintEx, List.mem_singleton] at he; subst he; exact hint_ok hd0)
    (fun j hj ↦ by simp [hintEx] at hj; subst hj; simp)
  -- `getS nh` at a machine of RBP the `Mem` and (unless `nh`) R14 the hint, region `5`.
  have hmS : ∀ {d : MachineData}, On c s L d → reg d .rbp = c.ma →
      (nh = false → reg d .r14 = hintAt hp i) →
      Match (c.env d (hintEx hp i) [5] 0) (getS nh) d := by
    intro d hond hbp h14
    have hb5 : (c.env d (hintEx hp i) [5] 0).regions[5]? = some (hintAt hp i, 40) := rfl
    cases nh
    · refine hond.handler_match (regs := [(.r14, .ptr 5 0), (.rbp, .ptr 2 0)]) (ws := [])
        (al := []) (labs := []) (bd := []) (fun _ h ↦ absurd h List.not_mem_nil)
        (fun _ h ↦ absurd h List.not_mem_nil) ?_ (fun _ h ↦ absurd h List.not_mem_nil)
        (fun _ h ↦ absurd h List.not_mem_nil)
      intro p hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact (h14 rfl).trans ((eval_ptr hb5 0).trans (BitVec.add_zero _)).symm
      · exact hbp.trans hb2.symm
    · refine hond.handler_match (regs := [(.rbp, .ptr 2 0)]) (ws := []) (al := []) (labs := [])
        (bd := []) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ?_
        (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      intro p hp'
      rw [List.mem_singleton] at hp'
      subst hp'
      exact hbp.trans hb2.symm
  have hm0 : Match env0 (getS nh) st0.data :=
    hmS hon0 (hrbp0.trans hrbpm) fun h ↦ hr140.trans (hr14m h)
  have hused : env0.load 2 736 8 = BitVec.ofNat 64 s.mem.used :=
    E3.mem_load (o := 736) (by rw [hd0]; exact Hh.mem.mem.used)
  have hu := usedCW_eval (wide := wide) (env := env0) hused hul hrax0 hcl
  refine walk_then hpl hw0 hwf0 ⟨trivial, trivial, trivial⟩ hpc hm0
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  all_goals
    obtain ⟨hd1, hr1, hdf1, hon1⟩ := hon0.leaf_quiet hwf0 hm1 hmem0 hrsp0'
    have hd1m : st1.data.dmem = m.dmem := hd1.trans hd0
    have hr1m : rspOf st1.data = rspOf m := hr1.trans hrsp0
    have hdf1m : st1.data.df = m.df := hdf1.trans hdf0
    have hrax : reg st1.data .rax = BitVec.ofNat 64 cell :=
      (hm1.regs .rax _ hrax0').trans (cellR_eval hrax0 hcl)
    have hr14 : reg st1.data .r14 = reg m .r14 :=
      (r14_leaf hm1 hr140' hb05 fun h ↦ hr140.trans (hr14m h)).trans hr140
    have hrbp : reg st1.data .rbp = c.ma := (hm1.regs .rbp _ hrbp0').trans hb2
    have hc1' : (usedCW wide).eval env0 = _ := hc1
    rw [hu] at hc1'
    have hk1 : ∀ r ∈ kr, reg st1.data r = reg st0.data r := fun r hr ↦ hm1.regs r _ (hkr0 r hr)
  · -- The cell at or past `used`: `Cell::UNWRITTEN`'s word.
    have hge : s.mem.used ≤ cell := of_decide_eq_true hc1'
    rw [word_of_ge hge]
    set env1 := c.env st1.data (hintEx hp i) [5] 0 with henv1
    have hb15 : env1.regions[5]? = some (hintAt hp i, 40) := rfl
    have hwf1 : env1.WFRo := hon1.env_wf_ro (fun e he ↦ by
        rw [hintEx, List.mem_singleton] at he; subst he; exact hint_ok hd1m)
      (fun j hj ↦ by simp [hintEx] at hj; subst hj; simp)
    have hm1' : Match env1 (getS nh) st1.data :=
      hmS hon1 hrbp fun h ↦ hr14.trans (hr14m h)
    refine walk_then hpl hwM hwf1 ⟨trivial, trivial⟩ hpc1 hm1'
      ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ .done _ (.inr ⟨?_, fun r hr ↦ (hm2.regs r _ (hkrM r hr)).trans
        (hk1 r hr)⟩), trivial⟩
    obtain ⟨hd2, hr2, hdf2, -⟩ := hon1.leaf_quiet hwf1 hm2 hmemM hrspM
    have hrax2 : reg st2.data .rax = addrOf zeroWordLabel := hm2.regs .rax _ hraxM
    have hro := hon1.roData_ok zeroWord_mem_roData
    refine ⟨hpc2, hd2.trans hd1m, hr2.trans hr1m, hdf2.trans hdf1m,
      ((hm2.regs .rbp _ hrbpM).trans hb2).trans hrbpm.symm,
      (r14_leaf hm2 hr14M hb15 fun h ↦ hr14.trans (hr14m h)).trans hr14, ?_, ?_⟩
    · rw [hrax2]
      refine wordE_of_lanes fun j hj ↦ ?_
      have := Hh.wconsts.2.2.2.2.1.2.2.1 j hj
      interval_cases j <;> simpa using this
    · rw [hrax2, ← hd1m]; exact hro
  · -- The cell below `used`: its page's entry, then its address.
    have hlu : cell < s.mem.used := Nat.lt_of_not_le (of_decide_eq_false hc1')
    rw [word_of_lt hlu]
    have hpg : cell < pageCells * s.mem.pages := Nat.lt_of_lt_of_le hlu Hh.mem.mem.usedLe
    have hpgi : cell / pageCells < s.mem.pages := by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
    obtain ⟨hcx, -, hnz⟩ := E3.On.cellEx_ok hon1 hpg
    set env2 := c.env st1.data (E3.cellEx s.hm cell ++ [(hintAt hp i, 40)]) [5, 6, 7]
      (Host.addrOf (k + 8090)).toBitVec with henv2
    have hb25 : env2.regions[5]? =
        some (s.hm.pt.ptr + BitVec.ofNat 64 (8 * (cell / pageCells)), 8) := rfl
    have hb26 : env2.regions[6]? = some (cellAddr s.hm.pg cell, 32) := rfl
    have hb27 : env2.regions[7]? = some (hintAt hp i, 40) := rfl
    have hwf2 : env2.WFRo := E3.On.cell_wf_ro hon1 hpg (fun e he ↦ by
        rw [List.mem_singleton] at he; subst he; exact hint_ok hd1m)
      (fun j hj ↦ by simp at hj; interval_cases j <;> simp) _
    have hrax2 : env2.regs .rax = BitVec.ofNat 64 cell := hrax
    have hptr : env2.load 2 8 8 = s.hm.pt.ptr :=
      (E3.mem_load (o := 8) (by rw [hd1m]; exact Hh.mem.mem.pages.hdr.2)).trans
        (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    have hpgp : env2.load 5 0 8 = s.hm.pg (cell / pageCells) := by
      refine (load_of_wordAt (v := (s.hm.pg (cell / pageCells)).toNat) (Env.base_eq hb25) ?_).trans
        (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
      show WordAt st1.data.dmem _ _ _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hd1m]
      exact Hh.mem.mem.pages.ptr _ hpgi
    have hcellA : (cellA 5 .rax).eval env2 = cellAddr s.hm.pg cell :=
      E3.cell_eval hpgp (E3.low16_eval hrax2) (Nat.mod_lt _ (by decide))
    have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
    have hregs : ∀ p ∈ cond nh [] [(Reg64.r14, Sym.ptr 7 0)] ++ (.rbp, .ptr 2 0) ::
        ex.map (·, .ptr 2 0), st1.data.regs.get64 p.1 = p.2.eval env2 := by
      intro p hp'
      rcases List.mem_append.mp hp' with hp' | hp'
      · cases nh
        · rw [show cond false [] [(Reg64.r14, Sym.ptr 7 0)] = [(.r14, .ptr 7 0)] from rfl,
            List.mem_singleton] at hp'
          subst hp'
          exact (hr14.trans (hr14m rfl)).trans ((eval_ptr hb27 0).trans (BitVec.add_zero _)).symm
        · exact absurd hp' List.not_mem_nil
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact hrbp.trans hb2.symm
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp'
        have := List.all_eq_true.mp hex0 x hx
        rw [beq_iff_eq] at this
        exact (hm1.regs x _ this).trans (hb2.trans hb2.symm)
    have hcellA' : (cellA 5 .rax).eval env2 = env2.base 6 + BitVec.ofInt 64 0 := by
      rw [Env.base_eq hb26, hz]; exact hcellA
    have hm2 : Match env2 (sHitG ex wide nh) st1.data := by
      cases wide
      · refine hon1.handler_match
          (regs := cond nh [] [(.r14, .ptr 7 0)] ++ (.rbp, .ptr 2 0) :: ex.map (·, .ptr 2 0))
          (ws := []) (al := [(ptA .rax, 5, 0), (cellA 5 .rax, 6, 0)]) (labs := []) (bd := [])
          (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) hregs
          (fun _ h ↦ absurd h List.not_mem_nil) ?_
        intro p hp'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl
        · show (ptA .rax).eval env2 = env2.base 5 + BitVec.ofInt 64 0
          rw [Env.base_eq hb25, hz]
          exact E3.entry_eval hptr (E3.pageS_eval hrax2 hcl)
        · exact hcellA'
      · refine hon1.handler_match
          (regs := cond nh [] [(.r14, .ptr 7 0)] ++ (.rbp, .ptr 2 0) :: ex.map (·, .ptr 2 0))
          (ws := []) (al := [(ptAW, 5, 0), (cellA 5 .rax, 6, 0)]) (labs := []) (bd := [])
          (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) hregs
          (fun _ h ↦ absurd h List.not_mem_nil) ?_
        intro p hp'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl
        · show ptAW.eval env2 = env2.base 5 + BitVec.ofInt 64 0
          rw [Env.base_eq hb25, hz]
          exact E3.entry_eval hptr (pageW_eval hrax2 hcl)
        · exact hcellA'
    have hnull := nullC_eval hcellA hnz
    have hcell := Hh.mem.mem.pages.cell cell hpg
    refine walk_then hpl hwH hwf2 ⟨rfl, trivial, trivial⟩ hpc1 hm2
      ⟨fun st ⟨_, ⟨hc, _⟩, _⟩ ↦ (hon1.page_dead hc hpg (i := cond wide (.bin .shr .W64 (.reg .rax) (.lit 16)) _) (by
          cases wide
          · exact E3.pageS_eval hrax2 hcl
          · exact pageW_eval hrax2 hcl)).elim,
        fun st2 ⟨hm3, _, hpc2⟩ ↦ .done _ (.inr ⟨?_, fun r hr ↦ (hm3.regs r _ (hkrH r hr)).trans
          (hk1 r hr)⟩), trivial⟩
    obtain ⟨hd2, hr2, hdf2, -⟩ := hon1.leaf_quiet hwf2 hm3 hmemH hrspH
    have hrax3 : reg st2.data .rax = cellAddr s.hm.pg cell := by
      rw [show reg st2.data .rax = _ from hm3.regs .rax _ hraxH]
      show (if nullC.eval env2 then _ else (cellA 5 .rax).eval env2) = _
      rw [hnull]; exact hcellA
    refine ⟨hpc2, hd2.trans hd1m, hr2.trans hr1m, hdf2.trans hdf1m,
      ((hm3.regs .rbp _ hrbpH).trans hb2).trans hrbpm.symm,
      (r14_leaf hm3 hr14H hb27 fun h ↦ hr14.trans (hr14m h)).trans hr14, ?_, ?_⟩
    · rw [hrax3]; exact ⟨hcell.c0, hcell.c1, hcell.c2⟩
    · obtain ⟨⟨hmap, hnw⟩, hap⟩ := hcx _ (List.mem_cons_of_mem _ List.mem_cons_self)
      dsimp only at hmap hnw hap
      rw [hrax3, ← hd1m]
      exact ⟨⟨fun j hj ↦ hmap j (by omega), by unfold NoWrap at hnw ⊢; omega⟩, fun r hr ↦ by
        have := hap r hr; unfold Apart at this ⊢; omega⟩

/-- **`Mem::get` of the value's cell** (`get_wordG`, in `HintPre`). -/
theorem get_wordK (hpl : Placed ExecuteMem.code k) {i0 iHit iMiss iCut iE : Nat}
    {ex : List Reg64} {wide : Bool} {kr : List Reg64} {nh : Bool}
    (hw : GetWalks i0 iHit iMiss iCut ex wide kr nh)
    (H : HintPre c s L i n hp sp h sid m) {cell : Nat} {st0 : MachineState}
    (hA : AtCellAt k i0 iE m cell st0) (hpc : st0.pc = Host.addrOf (k + i0))
    (hlt : cell < maxCells) :
    Eventually (step1 Host.exe) (fun st ↦ AllocAbort st ∨ (GotWord c k iCut m (s.mem.word cell) st ∧
      ∀ r ∈ kr, reg st.data r = reg st0.data r)) st0 :=
  get_wordG hpl hw H.on (fun _ ↦ H.r14) H.rbp H.hint_ok hA hpc hlt

/-- **`Mem::get` of a cell** (`get_wordG`, no register kept). -/
theorem get_word' (hpl : Placed ExecuteMem.code k) {i0 iHit iMiss iCut iE : Nat}
    {ex : List Reg64} {wide : Bool} (hw : GetWalks i0 iHit iMiss iCut ex wide) (hon : On c s L m)
    (hr14m : reg m .r14 = hintAt hp i) (hrbpm : reg m .rbp = c.ma)
    (hok : (Mapped m.dmem (hintAt hp i) 40 ∧ NoWrap (hintAt hp i) 40) ∧
      ∀ r ∈ c.fixedRegs, Apart (hintAt hp i) 40 r.1 r.2) {cell : Nat}
    {st0 : MachineState} (hA : AtCellAt k i0 iE m cell st0) (hpc : st0.pc = Host.addrOf (k + i0))
    (hlt : cell < maxCells) :
    Eventually (step1 Host.exe) (fun st ↦ AllocAbort st ∨ GotWord c k iCut m (s.mem.word cell) st)
      st0 :=
  (get_wordG hpl hw hon (fun _ ↦ hr14m) hrbpm hok hA hpc hlt).mono fun _ h ↦ h.imp_right And.left

/-- **`Mem::get` of the value's cell** (`get_word'`, in `HintPre`). -/
theorem get_word (hpl : Placed ExecuteMem.code k) {i0 iHit iMiss iCut iE : Nat}
    {ex : List Reg64} {wide : Bool} (hw : GetWalks i0 iHit iMiss iCut ex wide)
    (H : HintPre c s L i n hp sp h sid m) {cell : Nat}
    {st0 : MachineState} (hA : AtCellAt k i0 iE m cell st0) (hpc : st0.pc = Host.addrOf (k + i0))
    (hlt : cell < maxCells) :
    Eventually (step1 Host.exe) (fun st ↦ AllocAbort st ∨ GotWord c k iCut m (s.mem.word cell) st)
      st0 :=
  get_word' hpl hw H.on H.r14 H.rbp H.hint_ok hA hpc hlt

#guard_axioms r14_leaf
#guard_axioms get_wordG
#guard_axioms get_wordK
#guard_axioms get_word'
#guard_axioms get_word

end

end ProverX64V3Clmul.Execute.WalkMem.E2
