module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Words
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.DrainRun
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Stop
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushCert

/-!
# An opcode handler's row (x86-64): the drain and the push, composed

- `hdr_run`: from the last chunk's header (`hdrCut`) through the row's push to the row's end;
- `push_run`: from the drain's end (`drainedCut`) through the chunk and the row's push to the
  row's end (`endCut`, `qEnd`: the table after the push), or a stop entry;
- `row_run`: from the drain's start (`tagCut`, `qTag`) to the row's end, or a stop entry: the
  kit's contract, which a handler's row piece composes with its own entry and end;
- `row_runG`: `row_run` for a table whose new chunk goes its own way from the drain's end to the
  last chunk's header (`KECCAK`'s `push_mut`), with the drain's and the row's walks alone;
- `Callees`: the callees the drain and the push call.

At the row's end `Push.finish` gives the rows' tables in place for `sR` (`sD.row t`) and the
handler's `OpStep` from its entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open ProverAsm.Runtime.X64.GrowOneCopies (fixupGrowOneSym)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The row's callees' contracts** for table `T`, with `S` bytes of stack: `grow_one` of the
fixups and of the table's chunks' `Vec`, `malloc`'s stack, under the run `E`. -/
structure Callees [Host] (E : RunCfg) (T : DT) (rt : Runtime) (S : Nat) : Prop where
  fixup : GrowOneE E fixupGrowOneSym 12 4 rt S
  chunks : GrowOneE E T.chunksSym 24 8 rt S
  /-- `malloc`'s stack (`RunCfg.Ok.malloc`). -/
  malloc : rt.budget ≤ S

end

public section

variable [Host] {E : RunCfg} {k : Nat} {r : DC}

namespace DC

/-- A cut over the base regions is within the run's bytes. -/
theorem cut0 (hR : E.Ok) (hI : HIn E r.ctx) {B : Cut2} (hrs : B.rs = rs0 ++ []) (h2 : 2 ∈ B.ro) {g : Nat → BitVec 64} (hg : r.Gh g) (d : DataMem) :
    B.In (E.Rd d) (E.Wr d) g := RC.cut hR hI hrs h2 hg fun _ h ↦ nomatch h

/-- **The last chunk's header is the run's.** -/
theorem hdr_has (hR : E.Ok) (hI : HIn E r.ctx) {b : PB} {σc : RtState} {y : RowTable} {d : MachineData} (P : r.Loc) (hb : r.BaseOk b) (H : r.Push b σc (y.blocks r.t) d) {a : BitVec 64} {n : Nat}
    (pre : PreRow d.dmem a y n) {p : BitVec 64} (hp : p = y.outer.ptr + BitVec.ofNat 64 (24 * (n / chunkRows))) : Has E d.dmem p 24 := by
  obtain ⟨-, -, -, hle⟩ := pre.outer
  have hL := pre.nChunks
  rw [hp]
  exact (Push.has hR hI P hb H (List.mem_append_left _ (block_of_room (L := n / chunkRows) (by omega)))).sub (by dsimp only; omega)

/-- **The row's room is the run's.** -/
theorem row_has (hR : E.Ok) (hI : HIn E r.ctx) {b : PB} {σc : RtState} {y : RowTable} {d : MachineData} (P : r.Loc) (hb : r.BaseOk b) (H : r.Push b σc (y.blocks r.t) d) {a : BitVec 64} {n : Nat}
    (pre : PreRow d.dmem a y n) {p : BitVec 64} (hp : p = (lastHdr y n).ptr + BitVec.ofNat 64 (rowBytes r.t * (n % chunkRows))) : Has E d.dmem p (rowBytes r.t) := by
  have hL := pre.nChunks
  have hk : n / chunkRows < y.chunks.length := by omega
  have hc := pre.caps _ hk
  have hmod : n % chunkRows < chunkRows := Nat.mod_lt _ (by decide)
  rw [hp, lastHdr_eq hk]
  refine (Push.has hR hI P hb H (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.getElem_mem hk, block_of_room (L := 0) (by rw [hc]; decide)⟩))).sub ?_
  dsimp only
  rw [hc]
  exact slot_le _ hmod

/-- **The row's push from the last chunk's header**: to a cut after it. -/
theorem hdr_run {T : DT} {B : Cut2} (hR : E.Ok) (hI : HIn E r.ctx) (P : r.Loc) (hp : Placed code k) (hTr : r.T = T) (W : DWR T) (Z : RowTo T B)
    (hrl : r.nR < 2 ^ 32) {g : Nat → BitVec 64} {st : MachineState}
    (hH : r.At k (hdrCut T) r.qHdr g st) :
    Eventually E.tr
      (fun st' ↦ (∃ g', r.At k B r.qEnd g' st') ∨ E.Stp st') st := by
  obtain ⟨hg, -, b, σc, y, ⟨hb, HP, pre, -⟩, h29⟩ := hH.p
  refine At2.walkE hR hp hH (RC.cut hR hI (more := [(29, 24)]) rfl ro2_mkCut hg fun q hq ↦ by
    rw [List.mem_singleton.1 hq]; exact hdr_has hR hI P hb HP pre h29) W.wHdr ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, -, hpc⟩ := hl
    have hRw := hdr_row P hTr W hH hm hpc
    obtain ⟨hg, -, b, σc, y, ⟨hb, HP, pre, -⟩, h29, -, h35⟩ := hRw.p
    refine At2.walkE hR hp hRw (RC.cut hR hI (more := [(29, 24), (35, T.rb)]) rfl ro2_mkCut hg fun q hq ↦ ?_) Z.wRow ⟨trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hdr_has hR hI P hb HP pre h29
      · subst hTr
        show Has E _ _ r.T.rb
        rw [r.Tok.hrb]
        exact row_has hR hI P hb HP pre h35
    obtain ⟨hm, -, hpc⟩ := hl
    exact .done _ (.inl ⟨_, row_end P hTr Z hrl hRw hm hpc⟩)
  · obtain ⟨-, hc, -⟩ := hl
    exact (hdr_full hH hc).elim

/-- **The chunk and the row's push**: from the drain's end to the row's end, or a stop entry. -/
theorem push_run {T : DT} (hR : E.Ok) (hF : E.Full) (hI : HIn E r.ctx) (P : r.Loc) (hp : Placed code k) (hTr : r.T = T) (W : DW T)
    (hM : r.c.rt.budget ≤ r.c.S) (hG : GrowOneE E T.chunksSym 24 8 r.c.rt r.c.S)
    (hrl : r.nR < 2 ^ 32) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k (drainedCut T) r.qDrained g st) :
    Eventually E.tr
      (fun st' ↦ (∃ g', r.At k (endCut T) r.qEnd g' st') ∨ E.Stp st') st := by
  have hdr : ∀ g st, r.At k (hdrCut T) r.qHdr g st → Eventually E.tr
      (fun st' ↦ (∃ g', r.At k (endCut T) r.qEnd g' st') ∨ E.Stp st') st :=
    fun _ _ hH ↦ hdr_run hR hI P hp hTr W.toR W.toR.toRow hrl hH
  have hdrS : ∀ g st, r.At k (hdrStore T) r.qHdrS g st → Eventually E.tr
      (fun st' ↦ (∃ g', r.At k (endCut T) r.qEnd g' st') ∨ E.Stp st') st := by
    intro g st hS
    obtain ⟨hg, -, -, b, σc, o', N, -, -, h28⟩ := hS.p
    refine At2.walkE hR hp hS (RC.cut hR hI (more := [(28, 24)]) rfl ro2_mkCut hg fun q hq ↦ by
      rw [List.mem_singleton.1 hq, h28]
      exact (Push.has hR hI P N.base N.push (List.mem_append_left _ (block_of_room N.room))).sub (by have := N.room; dsimp only; omega)) W.wHdrS ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    exact hdr _ _ (hdrS_hdr P hTr W hS hm hpc)
  have pushed : ∀ g st, r.At k (pushedCut T) r.qPushed g st → Eventually E.tr
      (fun st' ↦ (∃ g', r.At k (endCut T) r.qEnd g' st') ∨ E.Stp st') st := by
    intro g st hS
    refine At2.walkE hR hp hS (cut0 hR hI rfl ro2_mkCut hS.p.1 _) W.wPushed ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    exact hdrS _ _ (pushed_hdrS P hTr W hS hm hpc)
  have mret : ∀ g st, r.At k (mretCut T) r.qMret g st → Eventually E.tr
      (fun st' ↦ (∃ g', r.At k (endCut T) r.qEnd g' st') ∨ E.Stp st') st := by
    intro g st hS
    refine At2.walkE hR hp hS (cut0 hR hI rfl ro2_mkCut hS.p.1 _) W.wMret ⟨trivial, trivial, rfl, trivial⟩
      ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
    · obtain ⟨hm, hc, hpc⟩ := hl
      exact (mret_stop hR hI hp W hS hm hc hpc).monoR fun _ h ↦ .inr h
    · obtain ⟨hm, hc, hpc⟩ := hl
      exact pushed _ _ (mret_pushed P hTr W hS hm hc hpc)
    · obtain ⟨hm, hc, hpc⟩ := hl
      refine (mret_grow hR hF hI P hTr W hG hrl hS hm hc hpc).bindR fun st2 h2 ↦ ?_
      rcases h2 with h2 | h2
      · exact pushed _ _ h2
      · exact .done _ (.inr h2)
  refine At2.walkE hR hp hA (cut0 hR hI rfl ro2_mkCut hA.p.1 _) W.wDrained ⟨rfl, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hl
    refine (drained_mret hR hF hI P hTr W hM hA hm hc hpc).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact mret _ _ h2
    · exact .done _ (.inr h2)
  · obtain ⟨hm, hc, hpc⟩ := hl
    exact hdr _ _ (drained_hdr P hTr W hA hm hc hpc)

/-- **The row**: from the drain's start, the pending counts drained into the fixups, then the
row pushed to table `t`: the row's end with the table after the push (`qEnd`), or a stop entry. -/
theorem row_run {T : DT} (hR : E.Ok) (hF : E.Full) (hI : HIn E r.ctx) (hsD : r.sD = r.s) (P : r.Loc) (hp : Placed code k) (hTr : r.T = T) (W : DW T)
    (hC : Callees E T r.c.rt r.c.S) (hrl : r.nR < 2 ^ 32) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k (tagCut T) (r.qTag k) g st) :
    Eventually E.tr
      (fun st' ↦ (∃ g', r.At k (endCut T) r.qEnd g' st') ∨ E.Stp st') st := by
  refine (drain_run hR hF hI hsD P hTr hrl W.toD hp hC.fixup hA).bindR fun st1 h1 ↦ ?_
  rcases h1 with ⟨g1, h1⟩ | h1
  · exact push_run hR hF hI P hp hTr W hC.malloc hC.chunks hrl h1
  · exact .done _ (.inr h1)

/-- **The row, its new chunk another way**: the drain (`DWD`), from the drain's end to the last
chunk's header or a stop entry by the table's own way (`mid`), then the row's push (`DWR`) to a cut after it (`RowTo`). -/
theorem row_runG {T : DT} {B : Cut2} (hR : E.Ok) (hF : E.Full) (hI : HIn E r.ctx) (hsD : r.sD = r.s) (P : r.Loc) (hp : Placed code k) (hTr : r.T = T) (D : DWD T)
    (R : DWR T) (Z : RowTo T B) (hG : GrowOneE E fixupGrowOneSym 12 4 r.c.rt r.c.S) (hrl : r.nR < 2 ^ 32)
    (mid : ∀ g st, r.At k (drainedCut T) r.qDrained g st → Eventually E.tr
      (fun st' ↦ (∃ g', r.At k (hdrCut T) r.qHdr g' st') ∨ E.Stp st') st)
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k (tagCut T) (r.qTag k) g st) :
    Eventually E.tr
      (fun st' ↦ (∃ g', r.At k B r.qEnd g' st') ∨ E.Stp st') st := by
  refine (drain_run hR hF hI hsD P hTr hrl D hp hG hA).bindR fun st1 h1 ↦ ?_
  rcases h1 with ⟨g1, h1⟩ | h1
  · refine (mid _ _ h1).bindR fun st2 h2 ↦ ?_
    rcases h2 with ⟨g2, h2⟩ | h2
    · exact hdr_run hR hI P hp hTr R Z hrl h2
    · exact .done _ (.inr h2)
  · exact .done _ (.inr h1)

/-- **The row's end**: the rows' tables in place for `sR`, table `t` replaced by the pushed one,
the handler's `OpStep` from its entry, one row pushed, its fields `fs` from the piece's entry
(`Src`). -/
theorem end_facts {T : DT} (P : r.Pre) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k (endCut T) r.qEnd g st) :
    ∃ b σc x, r.BaseOk b ∧ RowsAt σc st.data.dmem r.c.R r.sR.seg (Function.update r.c.rs r.t x) ∧
      OpStep r.c.rt (r.c.S + 8) r.c.σ r.c.sa r.c.h r.c.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh
        r.c.tb r.c.W (rowBlocks r.c.rs) σc b.h1 r.sR b.tb1
        (rowBlocks (Function.update r.c.rs r.t x)) r.c.m0 st.data ∧
      ∀ fs, r.Src fs → RowNew r.c.m0.dmem st.data.dmem r.c.rs (Function.update r.c.rs r.t x) r.t fs := by
  obtain ⟨-, -, b, σc, x, hb, H, hT, hcnt, hpost⟩ := hA.p
  obtain ⟨RA, OS⟩ := H.finish P hb hT hcnt
  exact ⟨b, σc, x, hb, RA, OS, fun _ hfs ↦
    (H.rowNew P hb hcnt hpost hfs).from_entry P.op.rows.tables P.rowByte⟩

/-- **The row's end from the piece's entry**: the rows' tables in place for `sR`, table `t`
replaced by the pushed one, the `OpStep` from the piece's entry (`Push.finishL`), and the new rows'
blocks apart from `TABLE`'s blocks there (`Push.tableApart`); one row pushed, its fields `fs` from the
piece's entry (`Src`). -/
theorem end_factsL {B : Cut2} (P : r.Loc) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k B r.qEnd g st) :
    ∃ b σc x, r.BaseOk b ∧ RowsAt σc st.data.dmem r.c.R r.sR.seg (Function.update r.c.rs r.t x) ∧
      OpStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
        (fun p ↦ scratchRet r.m (r.c.S + 8) p ∨ InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p)
        (rowBlocks r.c.rs) σc b.h1 r.sR b.tb1 (rowBlocks (Function.update r.c.rs r.t x)) r.m
        st.data ∧
      (∀ tb0, ∀ y ∈ rowBlocks (Function.update r.c.rs r.t x), ∀ z ∈ tableNew tb0 r.tb,
        Apart y.1 y.2 z.1 z.2) ∧
      ∀ fs, r.Src fs → RowNew r.m.dmem st.data.dmem r.c.rs (Function.update r.c.rs r.t x) r.t fs := by
  obtain ⟨-, -, b, σc, x, hb, H, hT, hcnt, hpost⟩ := hA.p
  obtain ⟨RA, OS⟩ := H.finishL P hb hT hcnt
  exact ⟨b, σc, x, hb, RA, OS, H.tableApart P hb, fun _ hfs ↦ H.rowNew P hb hcnt hpost hfs⟩

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
