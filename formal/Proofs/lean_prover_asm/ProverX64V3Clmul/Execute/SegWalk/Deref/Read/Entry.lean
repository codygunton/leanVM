module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.EntWalks
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Deref.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cell
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Entry
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Plan
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `read`: the cell `a1` and the read's entry

- `ent_spec`: from the handler's entry (4602), the cells kit's step (`CellsKit.cell_step`): below
  `MAX_CELLS`, the read's entry 4620 with `EntDone` (the mode byte stored, `a1` in R12); past it,
  the error exit 9660 with `OutOfMemory`;
- `EntDone.pre`: at 4620 the handler's state is `RowKit`'s piece precondition (`RC.Pre`), the
  machine still `c.s`;
- `EntDone.at_E`: the read's entry cut `E`, the cell `a1` in ghost 30, `o3` in ghost 54.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Read

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (PF hiOf op_entry cell_step var_reg frame_word
  cellS_eval cw_single)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- **At the read's entry** (4620), the handler's state `m`: RSP `R`, the direction flag clear,
R15 kept; memory as at the entry but the mode byte at `144(%rsp)`; R12 `a1 = fp + o1`; R13, RBP,
R10 as at the entry. -/
structure EntDone (c : OpCtx) (o1 : Nat) (mode : DerefMode) (m : MachineData) : Prop where
  rsp : rspOf m = c.R
  df : m.df = false
  r15 : reg m .r15 = reg c.m0 .r15
  kept : Kept c.m0.dmem m.dmem
  same : ∀ p, ¬ InRange (c.R + BitVec.ofNat 64 144) 1 p → m.dmem.get? p = c.m0.dmem.get? p
  modeW : WordAt m.dmem (c.R + 144#64) 1 (modeByte mode)
  r12 : reg m .r12 = BitVec.ofNat 64 (c.fp + o1)
  r13 : reg m .r13 = reg c.m0 .r13
  rbp : reg m .rbp = reg c.m0 .rbp
  r10 : reg m .r10 = reg c.m0 .r10

end

public section

theorem trunc8 {a : Nat} (ha : a < 2 ^ 8) :
    UnOp.apply .trunc .W8 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {o1 o2 o3 : Nat} {mode : DerefMode}

omit [Host] in
/-- The mode byte, the op's byte at `1`, below `2^8`. -/
theorem mode_lt : modeByte mode < 2 ^ 8 := by
  cases mode <;> decide

/-- **The read's entry from the cut `entB`.** -/
theorem entDone_of (H : OpPre c) (hat : DerefAt c o1 o2 o3 mode) {g : Nat → BitVec 64}
    {st : MachineState}
    (hX : At2 k c.m0 8 (Out c.toHCtx) NoH entB (PF c.toHCtx (hiOf c) cw0) g st)
    (hlt : c.fp + o1 < maxCells) : EntDone c o1 mode st.data := by
  obtain ⟨hg, hdf, hsame⟩ := hX.p
  obtain ⟨hfp, ho1, -⟩ := CellsKit.vals H hat.2.1 hat.2.2.1 hat.2.2.2
  have hfix : ∀ r : Reg64, entB.S.reg r = some (.var r.idx) → reg st.data r = reg c.m0 r :=
    fun r h ↦ (hX.m.regs r _ h).trans (hX.fixed.regs r)
  have h28 : c.fp + o1 < 2 ^ 28 := hlt
  refine ⟨?_, hdf, hfix .r15 rfl, hX.kept, fun p hp ↦ hsame p fun h ↦ hp (cw_single.1 h), ?_, ?_,
    hfix .r13 rfl, hfix .rbp rfl, hfix .r10 rfl⟩
  · show st.data.regs.get64 .rsp = _
    rw [hX.m.regs .rsp _ rfl]
    show (entB.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
    rw [CellsKit.base_rs (k := k) rfl, hg.base]
    exact BitVec.sub_add_cancel _ _
  · refine frame_word rfl hX hg (off := 144) (v := .un .trunc .W8 (.var Reg64.r11.idx))
      (by simp [entB, CellsKit.mkCut]) ?_ (by have := mode_lt (mode := mode); show modeByte mode < 256 ^ 1; omega)
    have h11 : (entB.envAt k g st.data).vars Reg64.r11.idx = BitVec.ofNat 64 (modeByte mode) :=
      var_reg hX .r11 (H.regs.r11.trans hat.1)
    show (UnOp.apply .trunc .W8 ((entB.envAt k g st.data).vars Reg64.r11.idx)).toNat = _
    rw [h11, trunc8 mode_lt, FrameAddress.toNat_ofNat_lt (by have := mode_lt (mode := mode); omega)]
  · show st.data.regs.get64 .r12 = _
    rw [hX.m.regs .r12 (CellsKit.cellS Reg64.r8.idx) rfl,
      cellS_eval (var_reg hX .r8 (H.regs.r8.trans hat.2.1)) hg.fp ho1 hfp,
      Nat.add_comm]

/-- **The cell `a1`**: from the handler's entry (4602), the read's entry (4620) with `EntDone`,
the error exit (9660) with `OutOfMemory`, or a stop entry. -/
theorem ent_spec (hp : Placed code k) (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ c.toHCtx) (hE : ExecErrorNewE ρ c.rt c.S) (H : OpPre c)
    (hat : DerefAt c o1 o2 o3 mode) {R : MachineState → Prop}
    (ok : c.fp + o1 < maxCells → ∀ st', st'.pc = Host.addrOf (k + 4620) →
      EntDone c o1 mode st'.data → Eventually ρ.tr R st')
    (err : ¬ c.fp + o1 < maxCells → ∀ st', st'.pc = Host.addrOf (k + 9660) →
      OpErrOut c (fw c) (faultTag .outOfMemory) 9660 st'.data → Eventually ρ.tr R st')
    (stop : ∀ st', ρ.Stp st' → Eventually ρ.tr R st') :
    Eventually ρ.tr R ⟨c.m0, Host.addrOf (k + 4602)⟩ := by
  have hA : At2 k c.m0 8 (Out c.toHCtx) NoH ent (PF c.toHCtx (hiOf c) cw0)
      (CellsKit.gE c.toHCtx (hiOf c)) ⟨c.m0, Host.addrOf (k + 4602)⟩ :=
    op_entry H (by decide) (by decide) cw0
  obtain ⟨hfp, ho1, -⟩ := CellsKit.vals H hat.2.1 hat.2.2.1 hat.2.2.2
  have hv : (CellsKit.cellS Reg64.r8.idx).eval
      (ent.envAt k (CellsKit.gE c.toHCtx (hiOf c)) c.m0) = BitVec.ofNat 64 (o1 + c.fp) :=
    cellS_eval (var_reg hA .r8 (H.regs.r8.trans hat.2.1)) hA.p.1.fp ho1 hfp
  refine cell_step hp hR hF hI hE H (by decide) rfl rfl rfl rfl rfl hA wEnt rfl rfl hv (by omega) ok_ent
    ok_entErr wEntE ok_entE (by decide) (by decide) rfl
    (fun hlt st' hpc hX ↦ ok (by omega) st' hpc (entDone_of H hat hX (by omega)))
    (fun hge st' hpc hO ↦ err (by omega) st' hpc hO) stop

/-! ## The read's entry as a row piece's -/

/-- The read's piece context at `m`: the handler's, its writes `fw`, the machine `c.s` in the
entry's runtime and tables. -/
abbrev rc0 (c : OpCtx) (m : MachineData) : RC := ⟨c, fw c, c.s, m, c.σ, c.h, c.tb⟩

/-- A frame word at the entry off `144(%rsp)`, at `m`. -/
theorem EntDone.word (H : OpPre c) {m : MachineData} (D : EntDone c o1 mode m) {o n v : Nat}
    (hn : 0 < n) (hon : o + n ≤ 2800) (hsep : o + n ≤ 144 ∨ 145 ≤ o)
    (hw : WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ D.same _ fun h ↦ by
    have h1 := Arith.frame_in H.toHFrame (o := 144) (k := 1) (by decide) (by decide) h
    have h2 := Arith.frame_in H.toHFrame hn hon (inRange_off0 (b := c.R + BitVec.ofNat 64 o) hi)
    omega

/-- **`RowKit`'s precondition at the read's entry**: the walk wrote only the mode byte. -/
theorem EntDone.pre (H : OpPre c) (hF : DerefFrame c) {m : MachineData}
    (D : EntDone c o1 mode m) : (rc0 c m).Pre := by
  have HF := H.toHFrame
  have hin : ∀ p, InRange (c.R + BitVec.ofNat 64 144) 1 p →
      InRange (frameReg c.R).1 (frameReg c.R).2 p :=
    (Arith.frame_range HF (o := 144) (k := 1) (by decide) (by decide)).2.2
  have hsF : SameOutside c.m0.dmem m.dmem (InRange (frameReg c.R).1 (frameReg c.R).2) :=
    fun p hp ↦ D.same p fun hx ↦ hp (hin p hx)
  have hOn : SegOn c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb m :=
    SegOn.of_frame H.on H.frame (by rw [D.rsp, H.rsp]) D.df D.kept hsF
  have hstep : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      c.σ c.h c.s c.tb c.m0 m :=
    SegStep.of_writes (X := InRange (frameReg c.R).1 (frameReg c.R).2) H.on.rt.2.1 H.on.rt.2.2.1
      H.on.rt.2.2.2.2.1 H.on.held.live D.kept hsF (fun p hp ↦ .inr (.inr hp))
      (fun p hp ↦ H.frame.notOwned p ⟨_, List.mem_singleton_self _, hp⟩)
      (fun l hl i hi hp ↦ H.frame.got l hl i hi hp)
      (H.on.held.agree D.kept fun p hp ↦ hsF p (foot_not_frame H.on.held H.frame hp)) rfl
      fun p hp ↦ mapped_byte H.frame.mapped hp
  have hrows : RowsAt c.σ m.dmem c.R c.s.seg c.rs := by
    refine H.rows.agree (fun p hp ↦ D.same p fun hx ↦ ?_) fun b hb ↦ (H.rows.live b hb).1
    have h144 := Arith.frame_in HF (o := 144) (k := 1) (by decide) (by decide) hx
    rcases hp with hp | ⟨b, hb, hpb⟩
    · have := Arith.frame_in HF (o := 1152) (k := 304) (by decide) (by decide) (rowsArea_wide hp)
      omega
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (H.rows.live b hb).2.2 H.frame.noWrap
        (H.rows.frame b hb) hpb (hin p hx)
  have hseg : WordAt m.dmem c.R 8 c.sa.toNat := by
    have e : c.R = c.R + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
    have h := H.locals.seg
    rw [e] at h ⊢
    exact D.word H (by decide) (by decide) (.inl (by decide)) h
  exact {
    op := H
    mid := ⟨D.rsp, D.df, fun p _ hfw ↦ D.same p fun hx ↦ hfw (.inr ⟨(144, 1), by simp, hx⟩),
      D.r15⟩
    step := hstep
    rows := hrows
    on := hOn
    fr := { H.frame with mapped := fun i hi ↦ D.kept _ (H.frame.mapped i hi) }
    lk := H.lookupsOff
    off := ⟨H.rowsSeg, H.rowsEmpty, H.rowsTable, H.rowsStack⟩
    entry := ⟨H.rsp, H.on.rt.2.2.1, H.on.held.live⟩
    own := rfl
    ownPaged := H.ownPaged
    align := H.align
    segW := hseg
    pendW := D.word H (o := 176) (by decide) (by decide) (by decide) hF.1.1
    fixW := D.word H (o := 488) (by decide) (by decide) (by decide) hF.1.2.1
    pcW := D.word H (o := 12) (by decide) (by decide) (by decide) H.opLocals.pc32 }

/-- The read's entry ghosts: `a1` in ghost 30, `o3` in ghost 54. -/
def xE (a1 o3 : Nat) (j : Nat) : BitVec 64 :=
  if j = 30 then BitVec.ofNat 64 a1 else if j = 54 then BitVec.ofNat 64 o3 else 0

omit [Host] in
theorem xE_54 (a1 o3 : Nat) : xE a1 o3 54 = BitVec.ofNat 64 o3 := by simp [xE]

/-- **The read's entry is at the cut `E`**, `RowKit`'s `qE` with the cell `a1 = fp + o1`. -/
theorem EntDone.at_E (H : OpPre c) (hF : DerefFrame c) (hat : DerefAt c o1 o2 o3 mode)
    {m : MachineData} (D : EntDone c o1 mode m) :
    (rc0 c m).At k E ((rc0 c m).qE (c.fp + o1)) ((rc0 c m).gE (xE (c.fp + o1) o3))
      ⟨m, Host.addrOf (k + 4620)⟩ := by
  have P := D.pre H hF
  have hg := RowKit.RC.gE_gh P.toLoc (xE (c.fp + o1) o3)
  have hfx := RowKit.RC.gE_fixed (r := rc0 c m) (xE (c.fp + o1) o3)
  -- `E` as `entry_at` states its cut
  obtain ⟨b0, b1, -⟩ := RowKit.RC.base_gh (k := k)
    (B := RowKit.mkCut readDirty 4620 [] (keepR ++ [(.r10, .ptr 1 0)]) keepW (ret := 5288))
    (more := []) rfl hg (d := m)
  refine RowKit.RC.entry_at P (xE (c.fp + o1) o3) (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_)
    ⟨rfl, c.σ, c.h, c.tb, P.seg, trivial⟩
  · simp only [Read.keepR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact D.r12
    · exact (hfx.regs .r13).symm
    · exact (hfx.regs .rbp).symm
    · show reg m .r10 = ((RowKit.mkCut readDirty 4620 [] (keepR ++ [(.r10, .ptr 1 0)]) keepW
        (ret := 5288)).envAt k _ m).base 1 + BitVec.ofInt 64 0
      rw [b1, D.r10, H.r10, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · simp only [Read.keepW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> dsimp only at hj ⊢ <;> rw [b0]
    · -- `o3` at `48(%rsp)`: the op's high `u32` at `8`, kept
      have hw48 : WordAt m.dmem (c.R + BitVec.ofNat 64 48) 8 o3 := by
        have h := H.regs.hi
        rw [← CellsKit.opWord_hi, hat.2.2.2] at h
        exact D.word H (by decide) (by decide) (by decide) h
      exact known_of_wordAt (FrameAddress.frameW hw48)
        (by show ((rc0 c m).gE (xE (c.fp + o1) o3) 54).toNat = _
            exact toNat_ofNat_of_wordAt hw48 le_rfl) j hj
    · have hw96 : WordAt m.dmem (c.R + BitVec.ofNat 64 96) 8 27 :=
        D.word H (by decide) (by decide) (by decide) H.locals.c27.1
      exact known_of_wordAt (FrameAddress.frameW hw96) rfl j hj

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Read
