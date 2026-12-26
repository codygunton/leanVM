module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Run
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Entry

/-!
# An opcode handler's row (x86-64): from the last bump's end to the row's drain

`BPre.to_row`: at the last bump's end (`tagOf`, `qTag`), whose words hold the cell's count before the
bump (ghost 90), the state is a piece's entry (`RC.Pre.after`): the row's context `rowDC` there, its
`Pre`, its drain's start cut (`tagCut`), the count a frame word. The words the row's fields come
from are frame words of `rowDC`'s entry (`DC.drow_src`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem segCnt)

public section

/-- **The row's context after the bump of `c`**: the piece's at the bump's end `m'`. -/
abbrev rowDC (r : RC) (T : DT) (hT : T.Ok) (c : Nat) (m' : MachineData) (σ : RtState)
    (h : SegHdrs) (tb : Option GPowHdr) : DC :=
  ⟨r.after (Bump.sB r.s c) m' σ h tb, T, hT, Bump.sB r.s c, rfl⟩

variable [Host] {k : Nat} {r : RC}

/-- **The last bump's end is the row's drain's start.** -/
theorem RC.BPre.to_row {T : DT} (hT : T.Ok) {c : Nat} (H : r.BPre c)
    {D : List (Nat × Nat × Nat)} {ws : List Write} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k (tagOf D T.tag T.tagRegs ws) (r.qTag c) g st)
    (hrsp : (tagOf D T.tag T.tagRegs ws).S.reg .rsp = some (.ptr 0 8))
    (hr15 : (tagOf D T.tag T.tagRegs ws).S.reg .r15 = some (.var 15))
    (hregs : ∀ p ∈ T.tagRegs, (p = (.rdx, .ptr 1 0) ∨ p = (.r14, .var 40)) ∧
      (tagOf D T.tag T.tagRegs ws).S.reg p.1 = some p.2)
    (hlen : T.lenS = .load 1 64 8 ∨ T.lenS = .var 40)
    (hfr : ∀ p, InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p →
      InLim ((tagOf D T.tag T.tagRegs ws).envAt k g st.data) (tagOf D T.tag T.tagRegs ws).dirty p →
      r.fw p) {o : Nat} (hw : ⟨0, o + 8, 8, .var 90⟩ ∈ ws)
    (hrl : r.s.seg.rows T.t < 2 ^ 32) :
    ∃ σ h tb g', (rowDC r T hT c st.data σ h tb).Pre ∧
      (rowDC r T hT c st.data σ h tb).nR < 2 ^ 32 ∧
      WordAt st.data.dmem (r.c.R + BitVec.ofNat 64 o) 8 (segCnt r.s c) ∧ segCnt r.s c < 2 ^ 32 ∧
      (rowDC r T hT c st.data σ h tb).At k (tagCut T) ((rowDC r T hT c st.data σ h tb).qTag k) g'
        st := by
  obtain ⟨hg, hdf, ⟨h40, h90⟩, σ, h, tb, hS, -⟩ := hA.p
  have hrs : (tagOf D T.tag T.tagRegs ws).rs = rs0 ++ [] := rfl
  have P : (rowDC r T hT c st.data σ h tb).Pre :=
    H.pre.after hrs hrsp hr15 (fun w hw ↦ List.mem_append_left _ hw) hA hfr hS (sB_rows r.s c)
  have hkc : segCnt r.s c < 2 ^ 32 := by
    have := H.fit c
    unfold segCnt
    omega
  refine ⟨σ, h, tb, (rowDC r T hT c st.data σ h tb).gE fun _ ↦ g 40, P, ?_, ?_, hkc, ?_⟩
  · show (Bump.sB r.s c).seg.rows T.t < 2 ^ 32
    rw [sB_rows]
    exact hrl
  · refine RC.At.frameWord hrs hA (v := .var 90) (List.mem_append_right _ hw) ?_
      (lt_trans hkc (by decide))
    show (g 90).toNat = _
    rw [show g 90 = _ from h90]
    exact FrameAddress.toNat_ofNat_lt (lt_trans hkc (by decide))
  · have hg' := RC.gE_gh P.toLoc fun _ ↦ g 40
    have hst : st = ⟨st.data, Host.addrOf (k + T.tag)⟩ := by
      have hpc := hA.pc
      obtain ⟨d, pc⟩ := st
      obtain rfl : pc = _ := hpc
      rfl
    obtain ⟨-, b1, -⟩ := RC.base_gh (k := k) hrs hg (d := st.data)
    obtain ⟨-, b1', -⟩ := RC.base_gh (k := k) (B := tagCut T) (more := []) rfl hg' (d := st.data)
    have hE := RC.entry_at (k := k) P.toLoc (D := T.dirty) (i := T.tag) (regs := T.tagRegs) (ws := [])
      (ret := 0)
      (fun _ ↦ g 40) (fun p hp ↦ ?_) (fun _ h ↦ by cases h)
      (Q := (rowDC r T hT c st.data σ h tb).qTag k)
      ⟨⟨σ, h, tb, P.seg, trivial⟩, ?_⟩
    · rw [hst]; exact hE
    · obtain ⟨hp', hreg⟩ := hregs p hp
      refine (hA.m.regs p.1 _ hreg).trans ?_
      rcases hp' with rfl | rfl
      · show _ + BitVec.ofInt 64 0 = _ + BitVec.ofInt 64 0
        exact congrArg (· + BitVec.ofInt 64 0) (b1.trans b1'.symm)
      · rfl
    · show T.lenS.eval _ = _
      rcases hlen with e | e <;> rw [e]
      · exact (RC.loads (k := k) (B := tagCut T) (more := []) rfl hg' P.on.held).plen
      · exact h40

end

#guard_axioms RC.BPre.to_row

end ProverX64V3Clmul.Execute.SegWalk.RowKit
