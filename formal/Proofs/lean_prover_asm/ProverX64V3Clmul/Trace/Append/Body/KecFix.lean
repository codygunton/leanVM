module

public import ProverX64V3Clmul.Trace.Append.Body.KecRsz
public import ProverX64V3Clmul.Trace.Append.Body.XDrop
public import ProverX64V3Clmul.Trace.Append.Body.XFix
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.KecRsz
public meta import ProverX64V3Clmul.Trace.Append.Body.XFix
public meta import ProverX64V3Clmul.Trace.Append.Body.XDrop

/-!
# The end of the `KECCAK` table's dispatch and its frees (x86-64)

`.LRowSetAppend_634` (blocks 773 to 779, `kecEndSeg`, and `.LRowSetAppend_645`, blocks 784 and 785) is the other tables' dispatch's
end with the `RowSet` in R10 and `end` in R11 (`kecF`), and it does not load R14 (no table follows): `kecFixAs : XFixAs kecFC`, from
its walks run at the `XOR` table's start states renamed. So `xf_runR` is its proof (`kec_fix_run`). The frees (blocks 779 to 783,
`kecDropSeg`) are the `XOR` table's (`kecDropCode`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend

set_option Elab.async false

@[expose] public section

/-- The `KECCAK` table's dispatch's end, blocks 773 (`.LRowSetAppend_634`) to 779 (`.LRowSetAppend_640`). -/
def kecEndSeg : List Directive :=
  b773 ++ (b774 ++ (b775 ++ (b776 ++ (b777 ++ (b778 ++ (b779))))))

theorem kecEndSeg_in_code : kecEndSeg.IsInfixAt code b773Offset := by
  have h778 := isInfixAt_append_of' b778_in_code b778_next b779_in_code
  have h777 := isInfixAt_append_of' b777_in_code b777_next h778
  have h776 := isInfixAt_append_of' b776_in_code b776_next h777
  have h775 := isInfixAt_append_of' b775_in_code b775_next h776
  have h774 := isInfixAt_append_of' b774_in_code b774_next h775
  exact isInfixAt_append_of' b773_in_code b773_next h774

theorem kecEndSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed kecEndSeg (K + b773Offset) :=
  Placed.infix hp kecEndSeg_in_code (append_ne_nil (ne_nil_of_length b773_length (by decide)))

/-- Its cold part, blocks 784 (`.LRowSetAppend_645`) and 785. -/
def kecColdSeg : List Directive :=
  b784 ++ (b785)

theorem kecColdSeg_in_code : kecColdSeg.IsInfixAt code b784Offset :=
  isInfixAt_append_of' b784_in_code b784_next b785_in_code

theorem kecColdSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed kecColdSeg (K + b784Offset) :=
  Placed.infix hp kecColdSeg_in_code (append_ne_nil (ne_nil_of_length b784_length (by decide)))

/-- Its frees, blocks 779 (`.LRowSetAppend_640`) to 783 (`.LRowSetAppend_644`, the return). -/
def kecDropSeg : List Directive :=
  b779 ++ (b780 ++ (b781 ++ (b782 ++ (b783))))

theorem kecDropSeg_in_code : kecDropSeg.IsInfixAt code b779Offset := by
  have h782 := isInfixAt_append_of' b782_in_code b782_next b783_in_code
  have h781 := isInfixAt_append_of' b781_in_code b781_next h782
  have h780 := isInfixAt_append_of' b780_in_code b780_next h781
  exact isInfixAt_append_of' b779_in_code b779_next h780

theorem kecDropSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed kecDropSeg (K + b779Offset) :=
  Placed.infix hp kecDropSeg_in_code (append_ne_nil (ne_nil_of_length b779_length (by decide)))

/-- The `XOR` table's registers in the `KECCAK` table's dispatch's end: the `RowSet` in R10, `end` in R11. -/
def kecF : RegRen where
  f | .rbx => .r10 | .r10 => .r11 | .r11 => .rbx | r => r
  g | .r10 => .rbx | .r11 => .r10 | .rbx => .r11 | r => r
  fg r := by cases r <;> rfl
  gf r := by cases r <;> rfl
  rsp := rfl

/-- The `KECCAK` table's directives: `F + 88` is not loaded, one directive less before the first chunk. -/
def kecFC : FixCuts := { i98 := 15, i100 := 33, i101 := 41, iEnd := 43, ρ := kecF, pl := false }

/-- The `KECCAK` table's labels for the `XOR` table's, in the dispatch's end. -/
def kecFixRelabel (l : Label) : Label :=
  if l = ".LRowSetAppend_187" then ".LRowSetAppend_645"
  else if l = ".LRowSetAppend_98" then ".LRowSetAppend_637"
  else if l = ".LRowSetAppend_101" then ".LRowSetAppend_640"
  else l

end

sym_walk kfX95 := run xEndSeg (jumpTable xEndSeg) xECuts 0 x95S
sym_walk kfX98 := run xEndSeg (jumpTable xEndSeg) xECuts 16 x98S
sym_walk kfX100 := run xEndSeg (jumpTable xEndSeg) xECuts 34 x100S
sym_walk kfX187 := run x187Seg (jumpTable x187Seg) [] 0 x187S
sym_walk kfX44 := run xDropSeg (jumpTable xDropSeg) [7, 13] 2 xdS
sym_walk kfX103 := run xDropSeg (jumpTable xDropSeg) [13] 7 xdS

sym_walk kfK95 := run kecEndSeg (jumpTable kecEndSeg) kecFC.cuts 0 ((x95SH 160).ren kecF)
sym_walk kfK98 := run kecEndSeg (jumpTable kecEndSeg) kecFC.cuts 15 (x98S.ren kecF)
sym_walk kfK100 := run kecEndSeg (jumpTable kecEndSeg) kecFC.cuts 33 (x100S.ren kecF)
sym_walk kfK101 := run kecEndSeg (jumpTable kecEndSeg) [43] 41 ((x101SH 160).ren kecF)
sym_walk kfK187 := run kecColdSeg (jumpTable kecColdSeg) [] 0 (x187S.ren kecF)
sym_walk kfK44 := run kecDropSeg (jumpTable kecDropSeg) [7, 13] 2 xdS
sym_walk kfK103 := run kecDropSeg (jumpTable kecDropSeg) [13] 7 xdS

public section

/-- The frees are the `XOR` table's code. -/
theorem kecDropCode : XDropCode kecDropSeg := ⟨by rw [kfK44, kfX44]; rfl, by rw [kfK103, kfX103]; rfl⟩

variable [Host]

/-- **The `KECCAK` table's dispatch's end is the `XOR` table's**, its registers read through `kecF`, R14 kept. -/
theorem kecFixAs : XFixAs kecFC kecEndSeg kecColdSeg kecFixRelabel 160 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp [kecFixRelabel, kecFC]; rfl, by simp [kecFixRelabel, kecFC]; rfl,
    by simp [kecFixRelabel]; rfl⟩
  · rw [kfX95]
    refine WalksAs.of_ren kfK95 ?_ rfl
    simp only [Option.getD, List.map, LeavesAs, Leaf.adapt, stopRelabel, kecFixRelabel, leafAt, stopTo, FixCuts.map, kecFC,
      ↓reduceIte, Nat.reduceEqDiff]
    exact ⟨by leaf_as, by leaf_as, by leaf_as, trivial⟩
  · rw [kfX98]
    refine WalksAs.of_ren kfK98 ?_ rfl
    simp only [Option.getD, List.map, LeavesAs, Leaf.relabel, stopRelabel, leafAt, stopTo, FixCuts.map, kecFC, ↓reduceIte,
      Nat.reduceEqDiff]
    exact ⟨by leaf_as, by leaf_as, trivial⟩
  · rw [kfX100]
    refine WalksAs.of_ren kfK100 ?_ rfl
    simp only [Option.getD, List.map, LeavesAs, Leaf.relabel, stopRelabel, leafAt, stopTo, FixCuts.map, kecFC, ↓reduceIte,
      Nat.reduceEqDiff]
    exact ⟨by leaf_as, by leaf_as, trivial⟩
  · refine WalksAs.of_ren kfK101 ?_ rfl
    simp only [List.map, LeavesAs]
    exact ⟨by leaf_as, trivial⟩
  · rw [kfX187]
    refine WalksAs.of_ren kfK187 ?_ rfl
    simp only [Option.getD, List.map, LeavesAs, Leaf.relabel, stopRelabel, kecFixRelabel, leafAt, stopTo, ↓reduceIte,
      String.reduceEq]
    exact ⟨by leaf_as, by leaf_as, trivial⟩

/-- **The `KECCAK` table's dispatch's end** (x86-64): from `.LRowSetAppend_634` with what it reads (`XClG`, its header `160` above the
`RowSet`): `IN_TASK` cleared, the chunks' lengths and the table's length set, to the test before `dst`'s `free` (directive 43). -/
theorem kec_fix_run {k k' : Nat} (hp : Placed kecEndSeg k) (hp' : Placed kecColdSeg k') {F rs hb ptr it : BitVec 64}
    {E start Cn : Nat} {st : MachineState} (h : XClG F rs hb ptr it 160 E start Cn st.data.dmem)
    (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (XJEndR kecFC k F rs hb ptr it E start Cn st.data.dmem (reg st.data .r14)) st :=
  xf_runR hp hp' kecFixAs h ((kecF.view_reg st.data .r14).trans rfl) hpc ((kecF.view_rsp st.data).trans hrsp) hdf

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kecDropCode
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.kec_fix_run
