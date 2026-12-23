module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs.Setup
public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs.Walks
public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs.Model
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Move
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Err
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), to the loop: the entry

- `Done`: the handler's end as `PutEach.HSpec` states it;
- `fwRs_in`, `dirty_fw`, `lpre`: the handler's frame ranges in the frame, a cut's dirty
  frame bytes are `fw`'s, the piece's facts past the value's cell;
- `err_done`: an error exit after `ExecError::new`, the model's fault;
- `entry_run`: from the entry, the value's cell `t = fp + value` below `MAX_CELLS` at `own1`, or
  `ExecError::new` and the error exit 9593, or the `nbits > 192` panic.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt ult_ofNat sub8_add
  frameBytes)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF LPre Shape AtP WP FrIn Stepped KeptG
  gE regions_rs base_rs regions_eq cut_rsp cut_word frIn_of slot_frame frame_leaf lim0_in)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (errExits kept ErrRegs9593)
open ProverAsm.Model.Execute (Fault maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)

@[expose] public section

/-- **The handler's end** as `PutEach.HSpec` states it, the model's result `res`. -/
def Done [Host] (k : Nat) (c : HCtx) (res : Except Fault (SegMem GPow)) (st : MachineState) :
    Prop :=
  (st.pc = Host.addrOf (k + 250) ∧ ∃ s', res = .ok s' ∧ HandlerNext c (fw c) kept s' st.data) ∨
    (∃ e ∈ errExits, st.pc = Host.addrOf (k + e) ∧ ∃ f tag s', res = .error f ∧
      s'.seg.rows = c.s.seg.rows ∧ ErrOut c (fw c) kept s' (ErrStored c tag) st.data ∧
      (e = 9593 → ErrRegs9593 c st.data)) ∨
    AtStop st

end

public section

variable [Host] {k : Nat} {c : HCtx} {value : Nat} {bits : Exec.BitsDest} {nbits : Nat}

/-- The handler's frame ranges lie in the frame. -/
theorem fwRs_in (H : HFrame c) : FrIn (X c value bits nbits) fwRs :=
  frIn_of (X := X c value bits nbits) H (by decide)

/-- **The piece's facts past the value's cell.** -/
theorem lpre (H : ObsKit.OPre c 24 (fsB value bits nbits)) (ht : c.fp + value < maxCells) :
    LPre (X c value bits nbits) fwRs [56] where
  toHFrame := H.toHFrame
  ex := ObsKit.X_exOk
  tlt := ht
  frIn := fwRs_in H.toHFrame
  osOk := by decide

omit [Host] in
/-- The cuts' dirty ranges are the handler's writes. -/
theorem dirtyRs_in : ObsKit.DirtyIn dirtyRs fwRs = true := by decide +kernel

/-- **A cut's dirty frame bytes are the handler's writes**: the cut's dirty ranges `dirtyRs` over
the frame and the segment. -/
theorem dirty_fw (H : HFrame c) {B : Cut2} (hd : B.dirty = dirtyRs) {env : Env}
    (h0 : env.regions[0]? = some (c.R - 8#64, 2808)) (h1 : env.regions[1]? = some (c.sa, 272)) :
    ∀ p, InLim env B.dirty p → InRange (frameReg c.R).1 (frameReg c.R).2 p → fw c p :=
  fun _ hp hf ↦ ObsKit.dirty_fw H (by rw [hd]; exact dirtyRs_in) h0 h1 hp hf

omit [Host] in
/-- A value's low four bytes depend only on its low 32 bits. -/
private theorem byteOf_low {x y : BitVec 64} (h : x.toNat % 2 ^ 32 = y.toNat % 2 ^ 32) {i : Nat}
    (hi : i < 4) : Sym.byteOf x i = Sym.byteOf y i := by
  apply UInt8.toNat_inj.mp
  simp only [Sym.byteOf, UInt8.toNat_ofNat']
  interval_cases i <;> omega

/-- **A known `u32` word of a cut**: its four bytes, the value's low 32 bits. -/
theorem cut_word_low {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {m0 : MachineData} {O : BitVec 64 → Prop}
    {Hh : (Nat → BitVec 64) → BitVec 64 → Prop} (hA : At2 k m0 8 O Hh B P g st)
    {r off n : Nat} {v : Sym} (hw : ⟨r, off, n, v⟩ ∈ B.words) (hn : 4 ≤ n) :
    WordAt st.data.dmem ((B.envAt k g st.data).base r + BitVec.ofNat 64 off) 4
      ((v.eval (B.envAt k g st.data)).toNat % 2 ^ 32) := by
  have hlt : (v.eval (B.envAt k g st.data)).toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  refine wordAt_of_digits (lt_of_lt_of_eq hlt (by decide)) fun i hi ↦ ?_
  have := hA.m.known ⟨r, off, n, v⟩ hw i (show i < n by omega)
  dsimp only at this
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  refine this.trans ?_
  rw [byteOf_low (y := BitVec.ofNat 64 ((v.eval (B.envAt k g st.data)).toNat % 2 ^ 32))
    (by rw [toNat_ofNat_lt (by omega)]; omega) hi, Sym.byteOf, toNat_ofNat_lt (by omega),
    Nat.pow_mul]

omit [Host] in
theorem low32_ofNat (a : Nat) : low .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

omit [Host] in
theorem eq32 {x y : BitVec 64} {a b : Nat} (hx : low .W32 x = BitVec.ofNat 32 a)
    (hy : low .W32 y = BitVec.ofNat 32 b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .eq .W32 x y = decide (a = b) := by
  simp only [CmpOp.apply, hx, hy]
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 32 a ≠ BitVec.ofNat 32 b := fun e ↦ h (by
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      omega)
    simp [h, this]

omit [Host] in
theorem ult32 {x y : BitVec 64} {a b : Nat} (hx : low .W32 x = BitVec.ofNat 32 a)
    (hy : low .W32 y = BitVec.ofNat 32 b) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .ult .W32 x y = decide (a < b) := by
  simp only [CmpOp.apply, hx, hy, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

/-- **The value's cell** `fp + value` as the code adds it. -/
theorem cellE_eval {env : Env} {fp v : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 fp)
    (h60 : env.vars 60 = BitVec.ofNat 64 v) (hv : v < 2 ^ 32) :
    cellE.eval env = BitVec.ofNat 64 (fp + v) := by
  show BinOp.apply .add .W64 (env.vars 55) ((Sym.un (.bytes 0 4) .W64 (.var 60)).eval env) = _
  rw [Arith.Put.u32v_eval h60 hv, h55]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [BitVec.ofNat_add]

/-- **An error exit**: the model's fault, the machine `s'` with `c.s`'s rows, the error stored. -/
theorem err_done {res : Except Fault (SegMem GPow)} {e : Nat} (he : e ∈ errExits)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + e)) {f : Fault} (hres : res = .error f)
    {tag : Nat} {s' : SegMem GPow} (hrows : s'.seg.rows = c.s.seg.rows)
    (hO : ErrOut c (fw c) kept s' (ErrStored c tag) st.data)
    (h93 : e = 9593 → ErrRegs9593 c st.data) : Done k c res st :=
  .inr (.inl ⟨e, he, hpc, f, tag, s', hres, hrows, hO, h93⟩)

/-- **The low 32 bits of a `u32` ghost** as the code reads it. -/
theorem u32_setWidth {env : Env} (j : Nat) :
    (((Sym.un (.bytes 0 4) .W64 (.var j)).eval env).setWidth 32).toNat =
      (env.vars j).toNat % 2 ^ 32 := by
  show ((Sym.bytesOf (env.vars j) 0 4).setWidth 32).toNat = _
  unfold Sym.bytesOf
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

/-- **The registers the exit 9593 copies from**, at the cut `exitErr`. -/
theorem regs9593 {g : Nat → BitVec 64} {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k c.m0 8 (Out c) NoH exitErr P g st) (h17 : g 17 = c.R - 8#64) :
    ErrRegs9593 c st.data := by
  have hb0 : (exitErr.envAt k g st.data).base 0 = c.R - 8#64 := by
    rw [(base_rs (k := k) (B := exitErr) (rest := []) rfl).1, h17]
  have hax : reg st.data .rax = g 40 := hA.m.regs .rax (.var 40) (by decide)
  have hbx : reg st.data .rbx = (Sym.un (.bytes 0 4) .W64 (.var 42)).eval (exitErr.envAt k g st.data) :=
    hA.m.regs .rbx _ (by decide)
  have w0 := cut_word hA (r := 0) (off := 200) (n := 8) (v := .var 40) (by decide)
    (x := (g 40).toNat) rfl (lt_of_lt_of_eq (g 40).isLt (by decide))
  have w1 := cut_word_low hA (r := 0) (off := 208) (n := 8) (v := .var 42) (by decide) (by decide)
  rw [hb0, sub8_add _ 200 (by decide)] at w0
  rw [hb0, sub8_add _ 208 (by decide)] at w1
  refine ⟨by rw [hax]; exact w0, ?_⟩
  rw [hbx, u32_setWidth]
  exact w1

/-- **The error exit 9593** from the cut after `ExecError::new` (the value's cell past
`MAX_CELLS`), the machine at `s1`. -/
theorem err93 (hp : Placed code k) (H : HFrame c) {s1 : SegMem GPow} {tag : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterErr (PErr c s1 tag (ObsKit.QE c)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 9593) ∧
      ErrOut c (fw c) kept s1 (ErrStored c tag) st'.data ∧ ErrRegs9593 c st'.data) st := by
  obtain ⟨⟨h17, -⟩, -, hcap, -⟩ := hA.p
  refine hA.walk hp wAfterErr ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · obtain ⟨hm, -, hpc⟩ := hl
    obtain ⟨hE, hO⟩ := ObsKit.err_exitG (os := [56]) (A := afterErr) (E := exitErr) H hA hm hpc ok_AX.1 ok_AX.2 rfl rfl rfl
      (by decide) (by decide) (by decide) fun _ h0 h1 ↦ dirty_fw H rfl h0 h1
    exact .done _ ⟨hpc, hO, regs9593 hE (by
      simp only [gOf, sv, List.lookup, Option.getD_none]; exact h17)⟩
  · obtain ⟨-, hc, -⟩ := hl
    have h0 : (SBool.not (SBool.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))).eval
        (afterErr.envAt k g st.data) = false := hc.1
    rw [FrameAddress.niche_ne hcap] at h0
    exact absurd h0 (by decide)

/-- **From the entry**: the value's cell below `MAX_CELLS` at `own1` (the kit's facts on the
entry's machine), or the handler's end (`ExecError::new` and the error exit 9593, the panic of
`nbits > 192`). -/
theorem entry_run (hp : Placed code k) (hE : ExecErrorNewSpec c.rt c.S)
    (H : ObsKit.OPre c 24 (fsB value bits nbits)) :
    Eventually (step1 Host.exe) (fun st ↦ (c.fp + value < maxCells ∧ nbits ≤ 192 ∧
      AtP k (X c value bits nbits) own1 (PF (X c value bits nbits) fwRs c.s fun _ ↦ True) st) ∨
      Done k c (bitDecomposeM c.fp value bits nbits c.s) st)
      ⟨c.m0, Host.addrOf (k + 467)⟩ := by
  have hA := entry_at (k := k) H
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have ho := ObsKit.ogh hg
  have HF := H.toHFrame
  have hval : value < 2 ^ 32 := by
    have := FrameAddress.wordAt_lt (H.fields (4, 4, value) (by simp [fsB, fsOf])).1
    exact lt_of_lt_of_eq this (by show (256 : Nat) ^ 4 = 2 ^ 32; decide)
  have hfp : c.fp < 2 ^ 32 := H.locals.fpLt
  have eC : cellE.eval (entry.envAt k (gE (X c value bits nbits)) c.m0) =
      BitVec.ofNat 64 (c.fp + value) := cellE_eval ho.fp (ho.field 0 (by simp [fsB, fsOf])) hval
  have eT : (SBool.cmp .ult .W64 cellE (.lit 268435456)).eval
      (entry.envAt k (gE (X c value bits nbits)) c.m0) = decide (c.fp + value < 268435456) := by
    show CmpOp.apply .ult .W64 (cellE.eval _) (BitVec.ofNat 64 268435456) = _
    rw [eC, ult_ofNat (by omega) (by decide)]
  have hrsp0 : rspOf c.m0 = c.R := H.rsp
  have hreg := regions_rs (k := k) (B := entry) (rest := [(50, 24)]) rfl
    (g := gE (X c value bits nbits)) (d := c.m0)
  simp only [List.map_cons, List.map_nil] at hreg
  rw [hg.base, hg.sa, (show (gE (X c value bits nbits)) 50 = c.q from ho.q)] at hreg
  refine hA.walk hp wEntry ⟨trivial, trivial, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩
  · -- `nbits > 192`: the panic's block, then `panic_fmt`.
    have hg' : Gh (X c value bits nbits) (gOf [] (entry.envAt k (gE (X c value bits nbits)) c.m0)) :=
      hg.over ObsKit.X_exOk (PutKit.lookup_none (ks := []) rfl (by decide))
    have hP := hA.next (B := panicE) (P' := fun _ _ ↦ True) (H' := NoH) hm hpc ok_EP.1
      (fresh2_none (by decide)) (fun q hq ↦ by simp [panicE, mkCut] at hq)
      (fun q hq ↦ PutKit.bounds_ok H.align (by
        rw [(base_rs (k := k) (B := panicE) (rest := []) rfl).1]; exact hg'.base) (os := [56])
        (by decide) q hq)
      (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) ok_EP.2
        (by rw [List.append_nil] at ha; exact ha.elim id False.elim))) trivial
    exact hP.walk hp wPanicE ⟨rfl, trivial⟩ ⟨fun st2 ⟨_, _, hpc2⟩ ↦
      .done _ (.inr (.inr (.inr ⟨_, by simp [stopEntries], hpc2.1⟩))), trivial⟩
  · -- The cell below `MAX_CELLS`: `own1`.
    have ht : c.fp + value < maxCells := by
      have h : (SBool.cmp .ult .W64 cellE (.lit 268435456)).eval
          (entry.envAt k (gE (X c value bits nbits)) c.m0) = true := hcd.1
      rw [eT] at h
      exact of_decide_eq_true h
    have hnb : nbits ≤ 192 := by
      have hn : nbits < 2 ^ 32 := by
        have := FrameAddress.wordAt_lt (H.fields (8, 4, nbits) (by simp [fsB, fsOf])).1
        exact lt_of_lt_of_eq this (by show (256 : Nat) ^ 4 = 2 ^ 32; decide)
      have h : (SBool.not (SBool.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 61)) (.lit 193))).eval
          (entry.envAt k (gE (X c value bits nbits)) c.m0) = false := hcd.2.1
      show nbits ≤ 192
      simp only [SBool.eval] at h
      rw [Arith.Put.u32v_eval (ho.field 1 (by simp [fsB, fsOf])) hn] at h
      rw [show Sym.eval (entry.envAt k (gE (X c value bits nbits)) c.m0) (.lit 193) =
        BitVec.ofNat 64 193 from rfl, ult32 (low32_ofNat _) (low32_ofNat 193) hn (by decide)] at h
      simp only [Bool.not_eq_false', decide_eq_true_eq] at h
      omega
    have L := lpre H ht
    have hg' : Gh (X c value bits nbits) (gOf [(33, cellE)] (entry.envAt k (gE (X c value bits nbits)) c.m0)) := by
      refine hg.of_eq (fun j _ ↦ ?_) ObsKit.X_exOk
      by_cases hj : j = 33
      · subst hj
        show cellE.eval _ = _
        rw [eC, hg.t]
        rfl
      · simp only [gOf, sv, List.lookup, beq_eq_false_iff_ne.2 hj, Option.getD_none]
        rfl
    refine .done _ (.inl ⟨ht, hnb, _, frame_leaf L (A := entry) (B := own1) (restA := [(50, 24)]) rfl
      rfl hA (fun h ↦ h) rfl ok_EO.1 (by rw [List.append_nil]; exact ok_EO.2)
      (fun q hq ↦ by cases hq) hg' hm hpc (fresh2_none (by decide))
      (fun q hq ↦ by simp [own1, mkCut] at hq)
      (Shape.bd L (B := own1) (rest := []) ⟨rfl, rfl, rfl⟩ hg') fun h ↦ h⟩)
  · -- The cell past `MAX_CELLS`: `ExecError::new`, the error exit 9593.
    have ht : maxCells ≤ c.fp + value := by
      have h : (SBool.cmp .ult .W64 cellE (.lit 268435456)).eval
          (entry.envAt k (gE (X c value bits nbits)) c.m0) = false := hcd.1
      rw [eT] at h
      have := of_decide_eq_false h
      show 268435456 ≤ _
      omega
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_EErr
    refine (ObsKit.err_leafG (os := [56]) (tag := 6) hE H.toPieceCore (fwRs_in HF) (A := entry)
      (B := afterErr) (restA := [(50, 24)]) rfl rfl rfl hA hA.p rfl (fun r b n hb hr i hi ↦ ?_)
      ho.prog hm hpc hok hlim (by decide) hcov hrsp hrdi hrcx hrsi htag rfl (by decide)
      (by decide) rfl rfl rfl (by decide)).bind fun st2 h2 ↦ ?_
    · rw [hreg] at hb
      rcases r with _ | _ | _ | r
      · omega
      · omega
      · obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
        exact H.hint.mapped i (by simp only [hintBytes]; omega)
      · simp at hb
    rcases h2 with hB | hB
    · exact (err93 hp HF hB).mono fun _ ⟨hpc3, hO3, hR3⟩ ↦
        .inr (err_done (by decide) hpc3 (bd_cell_err ht) rfl hO3 fun _ ↦ hR3)
    · exact .done _ (.inr (.inr (.inr hB)))

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs
