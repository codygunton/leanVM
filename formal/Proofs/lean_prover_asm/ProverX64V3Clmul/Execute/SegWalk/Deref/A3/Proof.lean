module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.A3.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Deref.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cell
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `a3`: the contract proved

`a3_spec` (`A3Spec`): at `a3`'s entry (6485) the handler's state `m` under `A3Pre` is a piece's
context (`zA3`: `Mid`'s runtime, tables, machine and `TABLE` at `m`, `HFrame`, the loop's locals
at `m`, `ExecError::new`'s reads after the step). From the entry cut (`CellsKit.entry_at`, `o3`
the word at `48(%rsp)`), the cell `a3 = fp + o3` is a step of the cells kit (`cell_core`):

- below `MAX_CELLS`, the write's entry 6503 under `WritePre` (`write_pre`: the walk wrote only
  `48(%rsp)`, now `a3`, `Mid.of_frame`);
- past it, `ExecError::new` and the error exit 9884 (`ErrCall.opErrOut_of_out`: the stepped
  machine, the error's blocks handed out).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.A3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (PF Gh cell_core cellHiS_eval cw_single frame_word
  entry_at)
open ProverAsm.Model.Execute (maxCells cellAt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM LeanVM.Parameters LeanVM.Semantics

public section

variable [Host] {k : Nat} {c : OpCtx}

omit [Host] in
/-- `cell_at`, below `MAX_CELLS`. -/
theorem cellAt_ok {fp o : Nat} (h : fp + o < maxCells) : cellAt fp o = .ok (fp + o) := by
  simp [cellAt, ProverAsm.Model.Execute.runAt, show fp + o + 1 ≤ maxCells from h]

omit [Host] in
/-- `cell_at`, past `MAX_CELLS`. -/
theorem cellAt_err {fp o : Nat} (h : ¬ fp + o < maxCells) : cellAt fp o = .error .outOfMemory := by
  simp [cellAt, ProverAsm.Model.Execute.runAt, show ¬ fp + o + 1 ≤ maxCells by omega]

/-- `48(%rsp)`'s 8 bytes, written by the piece: frame bytes off the rows' area, `fw`'s. -/
theorem w48 (H : OpPre c) {p : BitVec 64} (hp : InRange (c.R + BitVec.ofNat 64 48) 8 p) :
    (InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ ¬ rowsArea c.R p) ∧ fw c p := by
  have hin := Arith.frame_in H.toHFrame (o := 48) (k := 8) (by decide) (by decide) hp
  refine ⟨⟨(Arith.frame_range H.toHFrame (o := 48) (k := 8) (by decide) (by decide)).2.2 p hp,
    fun ha ↦ ?_⟩, .inr ⟨(48, 8), by simp, hp⟩⟩
  have := Arith.frame_in H.toHFrame (o := 1152) (k := 304) (by decide) (by decide)
    (rowsArea_wide ha)
  omega

variable {o3 : Nat} {mode : DerefMode} {a2 : Nat} {s : SegMem GPow} {m : MachineData}
  {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}

/-- **The write's entry** (6503): `WritePre`, `a3 = fp + o3` below `MAX_CELLS` at `48(%rsp)`, the
rest as at `a3`'s entry. -/
theorem write_pre (H : OpPre c) (P : A3Pre c o3 mode a2 s m) {g : Nat → BitVec 64}
    {st : MachineState}
    (hX : At2 k m 8 (Out (RowKit.pctx c σ1 h1 s tb1 m)) NoH exitW
      (PF (RowKit.pctx c σ1 h1 s tb1 m) o3 cw) g st)
    (hlt : c.fp + o3 < maxCells) : WritePre c mode a2 (c.fp + o3) s st.data := by
  obtain ⟨hg, hdf, hsame⟩ := hX.p
  have hfp := H.locals.fpLt
  have h28 : c.fp + o3 < 2 ^ 28 := hlt
  -- memory changed since `m` only at `48(%rsp)`
  have hch : ∀ p, ¬ InRange (c.R + BitVec.ofNat 64 48) 8 p → st.data.dmem.get? p = m.dmem.get? p :=
    fun p hp ↦ hsame p fun h ↦ hp (cw_single.1 h)
  have hkeep : ∀ p, ¬ fw c p → st.data.dmem.get? p = m.dmem.get? p :=
    fun p hp ↦ hch p fun h ↦ hp (w48 H h).2
  -- a frame word off `48(%rsp)`: as at the entry
  have kw : ∀ {o n v : Nat}, 0 < n → o + n ≤ 2800 → (o + n ≤ 48 ∨ 56 ≤ o) →
      WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) n v := fun hn hon hsep hw ↦
    hw.of_agree fun i hi ↦ hch _ fun h48 ↦ by
      have h1 := Arith.frame_in H.toHFrame (o := 48) (k := 8) (by decide) (by decide) h48
      have h2 := Arith.frame_in H.toHFrame hn hon (inRange_off0 (b := c.R + BitVec.ofNat 64 _) hi)
      omega
  have hrsp : rspOf st.data = c.R := by
    show st.data.regs.get64 .rsp = _
    rw [hX.m.regs .rsp _ rfl]
    show (exitW.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
    rw [CellsKit.base_rs (k := k) rfl, hg.base]
    exact BitVec.sub_add_cancel _ _
  have hr15 : reg st.data .r15 = reg m .r15 := (hX.m.regs .r15 _ rfl).trans (hX.fixed.regs .r15)
  have hrbp : reg st.data .rbp = reg m .rbp := (hX.m.regs .rbp _ rfl).trans (hX.fixed.regs .rbp)
  have M' : Mid c s st.data := P.toMid.of_frame hX.kept
    (fun p hp ↦ hch p fun h ↦ hp (w48 H h).1) hrsp hdf hr15
    (fun p _ hf ↦ hkeep p hf)
  exact {
    toMid := M'
    modeW := kw (by decide) (by decide) (by decide) P.modeW
    fp64W := kw (by decide) (by decide) (by decide) P.fp64W
    rbp := by rw [hrbp]; exact P.rbp
    c27 := ⟨kw (by decide) (by decide) (by decide) P.c27.1, kw (by decide) (by decide) (by decide) P.c27.2⟩
    a2Lt := P.a2Lt
    a3Lt := hlt
    a2W := kw (by decide) (by decide) (by decide) P.a2W
    a3W := frame_word rfl hX hg (off := 48) (v := CellsKit.cellHiS 33) List.mem_cons_self
      (by rw [cellHiS_eval (j := 33) hg.hi hg.fp P.o3Lt hfp, toNat_ofNat_lt (by omega)])
      (by show c.fp + o3 < 256 ^ 8; omega) }

/-- **`a3`'s entry as a piece's context**: `Mid`'s step's witnesses at `m`, a handler's frame, the
loop's locals at `m` (the program and the pc kept outside `fw`). -/
theorem a3_ctx (H : OpPre c) (P : A3Pre c o3 mode a2 s m) :
    ∃ σ1 h1 tb1, SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ1 h1 s tb1 c.m0 m ∧ HFrame (RowKit.pctx c σ1 h1 s tb1 m) ∧
      HintLocals m.dmem c.R c.sa c.fp c.prog c.pc := by
  obtain ⟨σ1, h1, tb1, hs0, -, hOn, hFr, hlk, -⟩ := P.step
  obtain ⟨h8, htop⟩ := P.toMid.nums
  have kw0 : ∀ {o n v : Nat}, o + n ≤ 2800 → (∀ q ∈ fwL, o + n ≤ q.1 ∨ q.1 + q.2 ≤ o) →
      WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v → WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v :=
    fun hon hsep hw ↦ kept_word h8 htop (fun p hp hf ↦ P.keep p hp hf) hon hsep hw
  have hpr : ∀ q ∈ fwL, 128 + 8 ≤ q.1 ∨ q.1 + q.2 ≤ 128 := by decide
  have hpc : ∀ q ∈ fwL, 136 + 4 ≤ q.1 ∨ q.1 + q.2 ≤ 136 := by decide
  exact ⟨σ1, h1, tb1, hs0, ⟨P.rsp, hOn, P.align, hFr, hlk⟩,
    { seg := P.segW
      fpW := P.fp64W
      fpLt := H.locals.fpLt
      c27 := P.c27
      progW := kw0 (o := 128) (by decide) hpr H.locals.progW
      pcW := kw0 (o := 136) (by decide) hpc H.locals.pcW
      cache := P.cacheW }⟩

/-- **`a3`'s contract** (`A3Spec`), its code placed at `k`. -/
theorem a3_spec (hp : Placed code k) (hE : ExecErrorNewSpec c.rt c.S) (H : OpPre c) :
    A3Spec k c := by
  intro o3 mode a2 s m P
  obtain ⟨σ1, h1, tb1, hs0, HZ, L⟩ := a3_ctx H P
  have hA : At2 k m 8 (Out (RowKit.pctx c σ1 h1 s tb1 m)) NoH entry
      (PF (RowKit.pctx c σ1 h1 s tb1 m) o3 cw) (CellsKit.gE (RowKit.pctx c σ1 h1 s tb1 m) o3)
      ⟨m, Host.addrOf (k + 6485)⟩ :=
    entry_at (xo := 48) HZ L (fun _ ↦ P.o3W) (by decide) (by decide) cw
  have hfp := H.locals.fpLt
  have hcw : CellsKit.cwOk cw = true := by decide
  have hrd : CellsKit.ErrReads (RowKit.pctx c σ1 h1 s tb1 m) := fun m' hr hd ↦
    ⟨(H.toHCore.sitesOff_step hs0 hr hd).1, (H.toHCore.sitesOff_step hs0 hr hd).2,
      H.toHCore.errConstsAt_step hs0 hr hd⟩
  have hv : (CellsKit.cellHiS 33).eval
      (entry.envAt k (CellsKit.gE (RowKit.pctx c σ1 h1 s tb1 m) o3) m) =
      BitVec.ofNat 64 (c.fp + o3) :=
    cellHiS_eval hA.p.1.hi hA.p.1.fp P.o3Lt hfp
  refine cell_core (z := RowKit.pctx c σ1 h1 s tb1 m) hp hE HZ hrd hcw rfl rfl rfl rfl rfl hA wA
    rfl rfl hv (by have := P.o3Lt; omega) ok_AX ok_AErr wE ok_E (by decide)
    (fun hlt st' hpc hX ↦ .done _ (.inl ⟨hpc, c.fp + o3, cellAt_ok (by omega),
      write_pre H P hX (by omega)⟩))
    (fun hge st' g' hpc hX hb hR ↦ .done _ (.inr (.inl ⟨hpc, cellAt_err (by omega), ?_⟩)))
    (fun st' hs ↦ .done _ (.inr (.inr hs)))
  -- the error exit: the stepped machine, the error's blocks handed out
  sorry

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.A3
