module

public import ProverX64V3Clmul.Execute.SegWalk.ErrCall.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.ErrCall.Step
public import ProverX64V3Clmul.Execute.SegWalk.OpTrans
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Err
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Cell
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf
import ProverAsm.Heavy

/-!
# An opcode handler's error call (x86-64)

A handler's fault path from its entry `i` (`entry fb i ret`, `ErrCall/Cuts.lean`) to its error exit
`x`: `ExecError::new(192(%rsp), program, pc, o(%rsp))`, the fault's tag `t` at `o(%rsp)` at the
call, then the jump to the exit (or the exit right after the call, `ret = x`). The path runs over
the handler's context `z` at its entry (`zctx`: the runtime, tables, machine and `TABLE` of a step
there, `HFrame z`).

- `entry_at`: the path's entry is at `entry fb i ret`, from the program's and the pc's words;
- `err_call`: the call, to the cut after it (`afterErr ret`) with `PA z t`: the error stored,
  its fault's tag `t` copied (`CellsKit.err_call_of`, the cuts `CellsKit`'s);
- `err_exit`: from there to the exit (`ExitOk`), `ZOut fb z t` (`CellsKit.err_exit_at`);
- `opErrOut_of`: the handler's `OpErrOut` at an exit after `ExecError::new`, from the state
  between its pieces, for any path's dirty bytes `Dy`, the run to there and the call composed by
  `hstep`; `opErrOut_of_out` after a step (`DEREF`'s `a3` through `CellsKit`), `opErrOut_of_op`
  after a run on the rows (`Jump`'s misses after `row(4)`);
- `err_spec`: the handler's `OpErrOut` at the exit, from the state between its pieces (the
  handler's end so far for its writes `W`, which hold the path's dirty bytes; a step from the
  handler's entry) and the instance's walk (`CallOk`).

`ExecError::new` reads the program's sites and the strings (`ErrReads`), which the step keeps.
Instances: `Arith.Back.Zero` (`BackSolveThroughZero`, the tag stored by the walk), `Jump.Reads`
(a read's `NotInK`, the tag in the read's result).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ErrCall

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.KeccakGkr (isNone_of_kept not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH ErrBody RcIns rc_frame inLim_of
  frame_sub frame_byte out_window scratch_W sub8_add out_frame not_out known_of_wordAt
  toNat_ofNat_of_wordAt edgeOk2_lim)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff frame_range frame_in rowsArea_frame)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (climErr resErr regions_rs frameBytes ErrReads)

@[expose] public section

/-- **The handler's context at `m`**: `c`'s, the runtime `σ1`, the tables `h1`, the machine `s`,
`TABLE` `tb1` (a step's witnesses at `m`). -/
def zctx (c : OpCtx) (σ1 : RtState) (h1 : SegHdrs) (s : SegMem GPow) (tb1 : Option GPowHdr)
    (m : MachineData) : HCtx :=
  { c.toHCtx with σ := σ1, h := h1, s := s, tb := tb1, m0 := m }

/-- The path's ghosts: the fixed ones of `z.m0` with `fsz = 8`; the program, the pc. -/
def gZ [Kraken.Labels] (z : HCtx) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG z.m0 8 j
  else if j = 31 then BitVec.ofNat 64 z.prog else if j = 32 then BitVec.ofNat 64 z.pc else 0

/-- **The ghosts every cut keeps**: the frame's base, the program, the pc. -/
structure Gh (z : HCtx) (g : Nat → BitVec 64) : Prop where
  base : g 17 = z.R - 8#64
  prog : g 31 = BitVec.ofNat 64 z.prog
  pc : g 32 = BitVec.ofNat 64 z.pc

/-- The facts at the entry: the ghosts, the direction flag. -/
def PZ (z : HCtx) (g : Nat → BitVec 64) (d : MachineData) : Prop := Gh z g ∧ d.df = false

/-- The facts after `ExecError::new`: the ghosts (`Gh`), `CellsKit.PQ`'s (the direction flag, the
error's capacity, the exit's body with the fault's tag `t`). -/
def PA [Kraken.Labels] (z : HCtx) (t : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  CellsKit.PQ z (Gh z) t

/-- A byte of the cuts' dirty ranges (`dirtyE fb`, region 0 at `R - 8`), as a number. -/
def DirtyN (fb : Nat) (R p : BitVec 64) : Prop :=
  ∃ q ∈ dirtyE fb, R.toNat - 8 + q.2.1 ≤ p.toNat ∧ p.toNat < R.toNat - 8 + q.2.2

/-- **At the error exit**: RSP `R`, the direction flag clear, R15 kept, the exit's body with the
fault's tag `t`, memory changed since `z.m0` only in the dirty ranges, the callees' outer memory
and unmapped bytes. -/
structure ZOut [Kraken.Labels] (fb : Nat) (z : HCtx) (t : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = z.R
  df : d.df = false
  r15 : reg d .r15 = reg z.m0 .r15
  body : ErrBody z t d
  same : SameOutside z.m0.dmem d.dmem fun p ↦ DirtyN fb z.R p ∨ Out z p ∨ Unm z.m0 p

/-- **The instance's call leaf** `S` from `entry fb i ret`: the edge's check (its writes `limE fb`:
the return slot and the fault's bytes at `528(%rsp)`), the error at `192(%rsp)` (RDI), the fault at
`o(%rsp)` (RCX), the program in RSI. -/
structure CallOk (fb i ret o : Nat) (S : SState) : Prop where
  ok : callOk2 [] [] resErr (entry fb i ret) (afterErr fb ret) 1 S (limE fb) climErr [] = true
  lim : writesWithin S (limE fb) = true
  cov : ((entry fb i ret).dirty ++ limE fb ++ climErr).all
    (covered [] (exOf [] resErr) (entry fb i ret) (afterErr fb ret)) = true
  rsp : S.reg .rsp = some (.ptr 0 0)
  rdi : S.reg .rdi = some (.ptr 0 200)
  rcx : S.reg .rcx = some (.ptr 0 (o + 8))
  rsi : S.reg .rsi = some (.var 31)

/-- **The path from the call's return `ret` to the exit `x`**: the exit itself, or one walk to it
that writes nothing. -/
def ExitOk (fb ret x : Nat) : Prop :=
  ret = x ∨ ∃ jt cs S, run code jt [x] ret (afterErr fb ret).S = some [⟨cs, S, .at x⟩] ∧
    edgeOk2 [] (afterErr fb ret) (exitErr fb x) 1 S [] = true ∧
    (afterErr fb ret).dirty.all (covered [] [] (afterErr fb ret) (exitErr fb x)) = true ∧
    S.reg .rsp = some (.ptr 0 8)

end

public section

variable [Host] {k : Nat} {z : HCtx} {fb : Nat}

theorem gZ_gh (H : HFrame z) : Gh z (gZ z) where
  base := by
    show fixedG z.m0 8 17 = _
    simp [fixedG, H.rsp]
  prog := rfl
  pc := rfl

theorem gZ_fixed (H : HFrame z) : Fixed z.m0 8 (gZ z) where
  regs r := by
    have : r.idx < 18 := by cases r <;> decide
    simp only [gZ, this, ↓reduceIte]
    exact fixedG_reg z.m0 8 r
  ret := by simp [gZ, fixedG]
  base := by
    have := (gZ_gh H).base
    rw [this, H.rsp, BitVec.sub_add_cancel]

/-- **A cut over the frame alone is well formed** where the frame is mapped. -/
theorem wf_rs (H : HFrame z) {B : Cut2} (hrs : B.rs = CellsKit.rs) {g : Nat → BitVec 64}
    (hg : Gh z g) {d : MachineData} (hmap : Mapped d.dmem (z.R - 8#64) (frameBytes + 8)) :
    (B.envAt k g d).WFRo := by
  have hreg := regions_rs (k := k) hrs (g := g) (d := d)
  rw [hg.base] at hreg
  refine Env.wf_of_ro (by rw [hreg]; exact ⟨⟨hmap, H.frame.noWrap⟩, trivial⟩) ?_
  intro r r' b b' n n' _ hne h1 h2
  rw [hreg] at h1 h2
  have hr : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
  have hr' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
  omega

/-- **The path's entry is at the cut `entry fb i ret`**: the program at `88(%rsp)`, the pc at
`12`. -/
theorem entry_at (H : HFrame z) (hdf : z.m0.df = false) {i ret : Nat}
    (hprog : WordAt z.m0.dmem (z.R + 88#64) 8 z.prog)
    (hpc : WordAt z.m0.dmem (z.R + 12#64) 4 z.pc) :
    At2 k z.m0 8 (Out z) NoH (entry fb i ret) (PZ z) (gZ z) ⟨z.m0, Host.addrOf (k + i)⟩ where
  pc := rfl
  fixed := gZ_fixed H
  wf := wf_rs H rfl (gZ_gh H) H.frame.mapped
  m := by
    have hg := gZ_gh H
    have hfx := gZ_fixed H
    have b0 : ((entry fb i ret).envAt k (gZ z) z.m0).base 0 = z.R - 8#64 := by
      rw [CellsKit.base_rs (k := k) rfl]; exact hg.base
    refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_) (fun p hp ↦ by cases hp)
      (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
    · simp only [entry, CellsKit.mkCut, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show rspOf z.m0 = ((entry fb i ret).envAt k (gZ z) z.m0).base 0 + BitVec.ofInt 64 8
        rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
      · exact (hfx.regs .r15).symm
    · simp only [entry, CellsKit.mkCut, List.mem_cons, List.not_mem_nil, or_false] at hw
      change z.m0.dmem.get? (((entry fb i ret).envAt k (gZ z) z.m0).base w.r +
          BitVec.ofNat 64 (w.off + j)) =
        some (Sym.byteOf (w.v.eval ((entry fb i ret).envAt k (gZ z) z.m0)) j)
      rcases hw with rfl | rfl <;> dsimp only at hj ⊢ <;> rw [b0]
      · exact known_of_wordAt (FrameAddress.frameW hprog)
          (by show (gZ z 31).toNat = _; rw [hg.prog]; exact toNat_ofNat_of_wordAt hprog le_rfl)
          j hj
      · exact known_of_wordAt (FrameAddress.frameW hpc)
          (by show (gZ z 32).toNat = _; rw [hg.pc]; exact toNat_ofNat_of_wordAt hpc (by decide))
          j hj
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_rs (k := k) (B := entry fb i ret) rfl (g := gZ z) (d := z.m0)
    rw [(gZ_gh H).base] at hreg
    have hr' : ((entry fb i ret).envAt k (gZ z) z.m0).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr1 : r < 1 := (List.getElem?_eq_some_iff.mp hr').1
    obtain rfl : r = 0 := by omega
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    exact out_frame H
  born r hr := by cases hr
  p := ⟨gZ_gh H, hdf⟩

/-- **The call of `ExecError::new`** from the walk's call leaf, the fault's tag `t` at `o(%rsp)`
at the call: at the cut after it (`afterErr ret`) with `PA z t`, or a stop entry in the call
(`CellsKit.err_call_of` from the path's entry, the ghosts `Gh`). -/
theorem err_call {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hI : HIn E z) (hE : ExecErrorNewE E z.rt z.S) (H : HFrame z) (hrd : ErrReads z)
    (hfb : fb ≤ 32) {i ret o t : Nat} (ho1 : 192 + errBytes ≤ o) (ho2 : o + faultBytes ≤ 2800)
    (ht : t < 2 ^ 32) (ht5 : t ≠ 5)
    (hA : At2 k z.m0 8 (Out z) NoH (entry fb i ret) (PZ z) (gZ z) ⟨z.m0, Host.addrOf (k + i)⟩)
    {S : SState} (hok : CallOk fb i ret o S) {st1 : MachineState}
    (hm : Match ((entry fb i ret).envAt k (gZ z) z.m0) S st1.data)
    (hpc : Stop.Ok ((entry fb i ret).envAt k (gZ z) z.m0) k st1 (.call execErrorNewLabel ret))
    (htag : WordAt st1.data.dmem (z.R + BitVec.ofNat 64 o) 4 t) :
    Eventually E.tr (fun st2 ↦
      At2 k z.m0 8 (Out z) NoH (afterErr fb ret) (PA z t)
        (gC [] [] resErr ((entry fb i ret).envAt k (gZ z) z.m0) st2.data) st2 ∨ E.Stp st2) st1 := by
  obtain ⟨hg, hdf⟩ := hA.p
  exact CellsKit.err_call_of (Q := Gh z) hR hE hF hI H hrd rfl rfl hA hg.base hg.prog hdf
    (fun _ _ ↦ rfl) (fun _ ↦ ⟨hg.base, hg.prog, hg.pc⟩) hm hpc hok.ok hok.lim hok.cov
    (by simp [limE, frameBytes]; omega) hok.rsp hok.rdi hok.rcx hok.rsi ho1 ho2 ht ht5 htag

/-- **At the error exit's cut** `x` (the ghosts `Gh`, the direction flag) with the exit's body:
`ZOut`, the path's memory the cut's frame. -/
theorem zout_of_at (H : HFrame z) {x t : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k z.m0 8 (Out z) NoH (exitErr fb x) (fun g d ↦ Gh z g ∧ d.df = false) g st)
    (hbody : ErrBody z t st.data) : ZOut fb z t st.data := by
  obtain ⟨hg, hdf⟩ := hA.p
  have hreg : ((exitErr fb x).envAt k g st.data).regions = [(z.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) rfl, hg.base]
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  refine ⟨?_, hdf, (hA.m.regs .r15 _ rfl).trans (hA.fixed.regs .r15), hbody,
    fun p hp ↦ hA.frame p fun h ↦ hp ?_⟩
  · -- RSP: region 0's base plus 8
    show st.data.regs.get64 .rsp = _
    rw [hA.m.regs .rsp _ rfl]
    show ((exitErr fb x).envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq (by rw [hreg]; rfl)]
    exact BitVec.sub_add_cancel _ _
  · rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h | h
    · rw [hreg] at hb
      have hq0 : q.1 = 0 := by
        simp only [exitErr, CellsKit.exitErr, CellsKit.mkCut, dirtyE, List.mem_cons,
          List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hq0] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at h1 h2
      exact .inl ⟨q, hq, h1, h2⟩
    · exact h.elim
    · exact .inr (.inl h)
    · exact .inr (.inr h)

/-- **From the cut after `ExecError::new` to the error exit** `x`: `ZOut` (the exit itself, or
the walk to it, `CellsKit.err_exit_at`). -/
theorem err_exit {E : RunCfg} (hR : E.Ok) (hI : HIn E z) (hp : Placed code k) (H : HFrame z) {ret x t : Nat} (hX : ExitOk fb ret x)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k z.m0 8 (Out z) NoH (afterErr fb ret) (PA z t) g st) :
    Eventually E.tr
      (fun st' ↦ st'.pc = Host.addrOf (k + x) ∧ ZOut fb z t st'.data) st := by
  obtain ⟨hg, hdf, -, hbody⟩ := hA.p
  rcases hX with rfl | ⟨jt, cs, S, hw, hok, hcov, hrspE⟩
  · exact .done _ ⟨hA.pc, zout_of_at H
      ({ hA with p := ⟨hg, hdf⟩ } : At2 k z.m0 8 (Out z) NoH (exitErr fb _)
        (fun g d ↦ Gh z g ∧ d.df = false) g st) hbody⟩
  refine At2.walkE hR hp hA (hI.cut hR ((CellsKit.regions_rs' rfl).trans (by rw [hg.base])) _) hw ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hB, hbody', -⟩ := CellsKit.err_exit_at (Q := Gh z) (slot := 0) H (fun hg ↦ hg.base) hA hm
    hpc hok (by rw [List.append_nil]; exact hcov) (fun q hq ↦ by cases hq) (by decide)
  exact .done _ ⟨hpc, zout_of_at H hB hbody'⟩
end

public section

/-- **A fault already in the frame** at `o(%rsp)` (above the walk's own writes `limErr`), its
tag `t` at the path's entry: the tag at the call, for `err_spec`'s `htag`. -/
theorem tag_kept [Kraken.Labels] {fb i ret o : Nat} {S : SState} (hok : CallOk fb i ret o S)
    (ho : 528 + fb ≤ o) (ho2 : o + 4 ≤ 2800) {R : BitVec 64} (hR : 8 ≤ R.toNat)
    (htop : R.toNat + 2800 ≤ 2 ^ 64) {m : MachineData} {t : Nat}
    (hw : WordAt m.dmem (R + BitVec.ofNat 64 o) 4 t) :
    ∀ (env : Env) (d : MachineData), env.regions = [(R - 8#64, frameBytes + 8)] →
      env.mem0 = m.dmem → env.WFRo → Match env S d → WordAt d.dmem (R + BitVec.ofNat 64 o) 4 t := by
  intro env d hreg hmem hwf hm
  have e8 : (R - 8#64).toNat = R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) hR
  refine hw.of_agree fun j hj ↦ ?_
  rw [← hmem]
  refine (hm.sameOutside_within hwf hok.lim) _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
  have ep : (R + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = R.toNat + o + j := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show R.toNat + o < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show R.toNat + o + j < 2 ^ 64 by omega)]
  rw [ep] at h1 h2
  simp only [limE, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> rw [hreg] at hb <;>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb <;>
    obtain ⟨rfl, rfl⟩ := hb <;> rw [e8] at h1 h2 <;> dsimp only at h1 h2 <;> omega

end

/-! ## The handler's error exit -/

public section

variable [Host] {k : Nat} {c : OpCtx} {fb : Nat}

omit [Host] in
/-- **A dirty byte of the path**, as a number: in the frame's first 568 bytes. -/
theorem dirty_lt (hfb : fb ≤ 32) {R p : BitVec 64} (hp : DirtyN fb R p) :
    R.toNat - 8 ≤ p.toNat ∧ p.toNat < R.toNat - 8 + 568 := by
  obtain ⟨q, hq, h1, h2⟩ := hp
  simp only [dirtyE, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega

/-- **The rows' blocks apart from the machine are none of its tables'.** -/
theorem rows_not_mem {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr}
    (ho : RowsOff c h' s' tb') : ∀ b ∈ rowBlocks c.rs, b ∉ h'.blocks := fun b hb hbh ↦ by
  have := apart_self_pos (ho.seg b hb b (mem_segRegions hbh))
  have := rowBlocks_pos hb
  omega

/-- **The handler's `OpErrOut` at an error exit** `x`, from the state `m` between its pieces and
the call's composer `hstep`: at `m` the handler's end so far for its writes `W`, the rows' tables
`rs'` in place and apart (`RowsOff` at `rs'`), the machine `s` on its segment; `hstep` composes the
run from the handler's entry to `m` with `ExecError::new`'s call from `m` into one `OpStep` (a
`SegStep` with `opStep_of_err`, an `OpStep` with `OpStep.err`). At `d` after the call (`ErrBody`
at the context `zctx` of `m`), RSP `R`, R15 `m`'s, memory changed since `m` only in `Dy` (frame
bytes below `R - 8 + 568`, all `W`'s), the callees' outer memory and unmapped bytes. -/
theorem opErrOut_of (H : OpPre c) {W Dy : BitVec 64 → Prop} (hdW : ∀ p, Dy p → W p)
    (hDy : ∀ p, Dy p → c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat - 8 + 568)
    {s : SegMem GPow} {m : MachineData}
    (hO : OpEnd c W m) {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr} {rs' : Nat → RowTable}
    (hra : RowsAt σ1 m.dmem c.R s.seg rs')
    (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m)
    (hFr : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1)
    (hlk : ∀ l ∈ lookupLabels, OffTable tb1 [(addrOf l, 16)])
    (hro : RowsOff { c with rs := rs' } h1 s tb1) (hown : s.seg.own = c.s.seg.own)
    {t x : Nat} {d : MachineData}
    (hstep : ∀ {σ2 : RtState} {eb : List Region},
      ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ2
        (fun p ↦ SegW c.sa h1 s.seg c.pg c.n p ∨ TableMem tb1 p ∨ c.W p) (InRegions h1.blocks) m d →
      SegHeld σ2 d.dmem c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 →
      LiveSwap σ1 σ2 h1.blocks (h1.blocks ++ tableNew tb1 tb1 ++ eb) →
      (∀ b ∈ eb, b ∈ h1.blocks ∨ Handed (c.S + 8) σ1 σ2 (InRegions h1.blocks) m d b.1 b.2) →
      (∀ b ∈ rowBlocks rs' ++ eb, ∀ r ∈ h1.blocks ++ tableNew c.tb tb1, Apart b.1 b.2 r.1 r.2) →
      HoleKept m d →
      OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W (rowBlocks c.rs)
        σ2 h1 s tb1 (rowBlocks rs' ++ eb) c.m0 d)
    (hrsp : rspOf d = c.R) (hdf : d.df = false) (hr15 : reg d .r15 = reg m .r15)
    (hbody : ErrBody (zctx c σ1 h1 s tb1 m) t d)
    (hsame : SameOutside m.dmem d.dmem
      fun p ↦ Dy p ∨ Out (zctx c σ1 h1 s tb1 m) p ∨ Unm m p)
    (hR : ErrExitRegs c x d) : OpErrOut c W t x d := by
  set z := zctx c σ1 h1 s tb1 m with hz
  have HZ : HFrame z := ⟨hO.rsp, hOn, H.align, hFr, hlk, ownPaged_of_own H.ownPaged hown⟩
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  obtain ⟨σ2, eb, hfr, hH, hls, hfresh, hhk, hst⟩ := hbody
  have hpos := ErrAt.pos hst.1
  have hlv : ∀ z ∈ h1.blocks ++ rowBlocks rs' ++ tableNew c.tb tb1, z ∈ σ1.live := by
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · rcases List.mem_append.1 hz with hz | hz
      · exact (hOn.held.live z hz).1
      · exact (hra.live z hz).1
    · obtain ⟨-, x, hx, hzx⟩ := mem_tableNew hz
      exact SegHeld.table_live (hx ▸ hOn.held) hzx
  have hnot := fresh_not_mem hOn.rt.2.2.1 hlv hpos fun b hb p hp ↦ (hfresh b hb).fresh hp
  -- A frame byte the path did not dirty: as at `m`.
  have frameByte : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ Dy p →
      d.dmem.get? p = m.dmem.get? p := fun p hpF hnd ↦ by
    have hpe : c.R - 8#64 + BitVec.ofNat 64 (p - (c.R - 8#64)).toNat = p := base_off _ _
    have hi : (p - (c.R - 8#64)).toNat < frameBytes + 8 := hpF
    refine hsame p fun h ↦ ?_
    rcases h with h | h | h
    · exact hnd h
    · exact out_frame HZ _ hi (by
        rw [show z.R - 8#64 + BitVec.ofNat 64 (p - (c.R - 8#64)).toNat = p from hpe]; exact h)
    · have hmF := hFr.mapped _ hi
      rw [show (frameReg c.R).1 = c.R - 8#64 from rfl, hpe] at hmF
      exact not_isNone_of_isSome hmF h
  -- A row block: none of the bytes the path changed.
  have rowByte : ∀ b ∈ rowBlocks rs', ∀ p, InRange b.1 b.2 p →
      d.dmem.get? p = m.dmem.get? p := fun b hb p hpb ↦ by
    obtain ⟨hσ, hmap, hnw⟩ := hra.live b hb
    have hpe : b.1 + BitVec.ofNat 64 (p - b.1).toNat = p := base_off _ _
    have hi : (p - b.1).toNat < b.2 := hpb
    refine hsame p fun h ↦ ?_
    rcases h with h | h | h
    · have hd := hDy p h
      have hpF : InRange (frameReg c.R).1 (frameReg c.R).2 p := by
        have hnw' : NoWrap (c.R - 8#64) frameRegBytes := hFr.noWrap
        show InRange (c.R - 8#64) frameRegBytes p
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnw', e8]
        unfold frameRegBytes
        omega
      exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw hFr.noWrap
        (hra.frame b hb) hpb hpF
    · refine not_out HZ hnw (fun j hj ho ↦ not_own_of_live hOn.rt.2.2.1 hσ
          (inRange_off0 hj) ho)
        (by
          have : Apart b.1 b.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16) := hro.stack b hb
          show Apart b.1 b.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) c.S
          unfold Apart at *; omega)
        (fun r hr ↦ hro.seg b hb r (by
          have hr' : r ∈ pageRegs c.pg c.n ++ h1.blocks := hr
          rcases List.mem_append.1 hr' with h | h <;> simp [segRegions, h]))
        (fun r hr ↦ by rw [List.mem_singleton.1 hr]; exact hro.table b hb) _ hi
        (by rw [show b.1 + BitVec.ofNat 64 (p - b.1).toNat = p from hpe]; exact h)
    · have := hmap _ hi
      rw [hpe] at this
      exact not_isNone_of_isSome this h
  have hrows : RowsAt σ2 d.dmem c.R s.seg rs' :=
    hra.agree (fun p hp ↦ hp.elim (fun ha ↦ frameByte p (rowsArea_frame ha) fun hd ↦ by
        have := hDy _ hd
        have := frame_in H.toHFrame (o := 1152) (k := 304) (by decide) (by decide)
          (rowsArea_wide ha)
        omega) fun ⟨b, hb, hpb⟩ ↦ rowByte b hb p hpb)
      fun b hb ↦ (hls b).2 (.inl ⟨(hra.live b hb).1, rows_not_mem hro b hb⟩)
  have hfr' : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ2
      (fun p ↦ SegW c.sa h1 s.seg c.pg c.n p ∨ TableMem tb1 p ∨ c.W p) (InRegions h1.blocks)
      m d :=
    ProverX64V3Clmul.KeccakGkr.Frame.mono hfr (fun p hp ↦ by
      rcases hp with hp | hp | hp | hp
      · exact .inl hp
      · exact .inr (.inl hp)
      · refine .inr (.inr (.inl ?_))
        have e : rspOf m = rspOf c.m0 := hO.rsp.trans H.rsp.symm
        have hp' : InRange (rspOf m - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) p := hp
        rw [e] at hp'
        exact hp'
      · exact .inr (.inr (.inr hp))) fun _ h ↦ h
  have hst2 := hstep hfr' hH hls (fun b hb ↦ .inr ((hfresh b hb).mono_gift fun _ h ↦ h.elim))
    (fun b hb z hz ↦ by
      rcases List.mem_append.1 hb with hb | hb
      · rcases List.mem_append.1 hz with hz | hz
        · exact hro.seg b hb z (mem_segRegions hz)
        · obtain ⟨-, x, hx, hzx⟩ := mem_tableNew hz
          exact (hro.table b hb).2 x hx z hzx
      · exact hOn.held.apart_fresh hOn.rt.2.2.1 (o := []) (fun _ h ↦ by cases h) hz
          (fun _ h ↦ by cases h) (hfresh b hb).2.1 (hpos b hb)
          fun p hp ↦ ((hfresh b hb).fresh hp).elim .inl (.inr ∘ .inl)) hhk
  exact {
    rsp := hrsp
    df := hdf
    r15 := hr15.trans hO.r15
    keep := fun p hpF hfw ↦ (frameByte p hpF fun hd ↦ hfw (hdW p hd)).trans
      (hO.keep p hpF hfw)
    err := ⟨σ2, h1, s, tb1, rs', eb, hst2, hrows, hst.1, hst.2, hnot, hown⟩
    regs := hR }

/-- **The handler's `OpErrOut` at an error exit** `x` after a step (`opErrOut_of`): from the state
`m` between its pieces (the handler's end so far for its writes `W`; the machine `s` stepped from
the handler's entry, its rows in place and apart, on its segment): at `d` after `ExecError::new`
(`ErrBody` at the context `zctx` of `m`), RSP `R`, R15 `m`'s, memory changed since `m` only in
`Dy` (frame bytes below `R - 8 + 568`, all `W`'s), the callees' outer memory and unmapped
bytes. -/
theorem opErrOut_of_out (H : OpPre c) {W Dy : BitVec 64 → Prop} (hdW : ∀ p, Dy p → W p)
    (hDy : ∀ p, Dy p → c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat - 8 + 568)
    {s : SegMem GPow} {m : MachineData}
    (hO : OpEnd c W m) {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}
    (hs0 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ1 h1 s tb1 c.m0 m) (hra : RowsAt σ1 m.dmem c.R s.seg c.rs)
    (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m)
    (hFr : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1)
    (hlk : ∀ l ∈ lookupLabels, OffTable tb1 [(addrOf l, 16)]) (hro : RowsOff c h1 s tb1)
    (hent : rspOf c.m0 = c.R ∧ LiveApart c.σ c.m0.dmem ∧ BlocksLive c.σ c.m0.dmem c.h.blocks)
    (hown : s.seg.own = c.s.seg.own) {t x : Nat} {d : MachineData} (hrsp : rspOf d = c.R)
    (hdf : d.df = false) (hr15 : reg d .r15 = reg m .r15)
    (hbody : ErrBody (zctx c σ1 h1 s tb1 m) t d)
    (hsame : SameOutside m.dmem d.dmem
      fun p ↦ Dy p ∨ Out (zctx c σ1 h1 s tb1 m) p ∨ Unm m p)
    (hR : ErrExitRegs c x d) : OpErrOut c W t x d :=
  opErrOut_of H hdW hDy hO hra hOn hFr hlk hro hown
    (fun hf hH hls hhd hap hhk ↦ opStep_of_err hent.2.1 hent.2.2 hs0 hown
      (by rw [hO.rsp, hent.1]) hf hH hls hhd (rb := rowBlocks c.rs) (fun b hb ↦
        ⟨(H.rows.live b hb).1, rows_not_mem ⟨H.rowsSeg, H.rowsEmpty, H.rowsTable, H.rowsStack⟩ b hb,
          rowBlocks_pos hb⟩) hap hhk)
    hrsp hdf hr15 hbody hsame hR

/-- **The handler's `OpErrOut` at an error exit** `x` after a run on the machine and the rows
(`opErrOut_of`): from the state `m` between its pieces (the handler's end so far for its writes
`W`; the machine `s` and the rows run from the handler's entry, the rows' new tables `rs'` in
place and apart, the machine on its segment): at `d` after `ExecError::new`, as
`opErrOut_of_out`. -/
theorem opErrOut_of_op (H : OpPre c) {W Dy : BitVec 64 → Prop} (hdW : ∀ p, Dy p → W p)
    (hDy : ∀ p, Dy p → c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat - 8 + 568)
    {s : SegMem GPow} {m : MachineData}
    (hO : OpEnd c W m) {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr} {rs' : Nat → RowTable}
    (hs0 : OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      (rowBlocks c.rs) σ1 h1 s tb1 (rowBlocks rs') c.m0 m)
    (hra : RowsAt σ1 m.dmem c.R s.seg rs')
    (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m)
    (hFr : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1)
    (hlk : ∀ l ∈ lookupLabels, OffTable tb1 [(addrOf l, 16)])
    (hro : RowsOff { c with rs := rs' } h1 s tb1)
    (hown : s.seg.own = c.s.seg.own) {t x : Nat} {d : MachineData} (hrsp : rspOf d = c.R)
    (hdf : d.df = false) (hr15 : reg d .r15 = reg m .r15)
    (hbody : ErrBody (zctx c σ1 h1 s tb1 m) t d)
    (hsame : SameOutside m.dmem d.dmem
      fun p ↦ Dy p ∨ Out (zctx c σ1 h1 s tb1 m) p ∨ Unm m p)
    (hR : ErrExitRegs c x d) : OpErrOut c W t x d :=
  opErrOut_of H hdW hDy hO hra hOn hFr hlk hro hown
    (fun hf hH hls hhd hap hhk ↦ OpStep.err hs0 hown (by rw [hO.rsp, H.rsp]) hf hH hls hhd
      (fun b hb ↦ ⟨(hra.live b hb).1, rows_not_mem hro b hb⟩) hap hhk)
    hrsp hdf hr15 hbody hsame hR

/-- **The handler's fault path to its error exit** `x`: from the state `m` between the handler's
pieces (the handler's end so far for its writes `W`, which hold the path's dirty bytes; the
machine `s` stepped from the handler's entry, its rows in place and apart, on its segment; the
program and the pc in the frame) at the path's entry `i`, the instance's call leaf (`CallOk`)
with the fault's tag `t` at `o(%rsp)` at the call (`htag`, from the leaf's state), its exit
(`ExitOk`): the exit with `OpErrOut`, or a stop entry. -/
theorem err_spec {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hp : Placed code k) (hE : ExecErrorNewE E c.rt c.S) (H : OpPre c)
    (hfb : fb ≤ 32)
    {W : BitVec 64 → Prop} (hdW : ∀ p, DirtyN fb c.R p → W p) {s : SegMem GPow} {m : MachineData}
    (hO : OpEnd c W m) {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}
    (hs0 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ1 h1 s tb1 c.m0 m) (hra : RowsAt σ1 m.dmem c.R s.seg c.rs)
    (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m)
    (hFr : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1)
    (hlk : ∀ l ∈ lookupLabels, OffTable tb1 [(addrOf l, 16)]) (hro : RowsOff c h1 s tb1)
    (hI : HIn E (zctx c σ1 h1 s tb1 m)) (hent : rspOf c.m0 = c.R ∧ LiveApart c.σ c.m0.dmem ∧ BlocksLive c.σ c.m0.dmem c.h.blocks)
    (hown : s.seg.own = c.s.seg.own)
    (hprog : WordAt m.dmem (c.R + 88#64) 8 c.prog) (hpc : WordAt m.dmem (c.R + 12#64) 4 c.pc)
    {i ret x o t : Nat} (ho1 : 192 + errBytes ≤ o) (ho2 : o + faultBytes ≤ 2800)
    (ht : t < 2 ^ 32) (ht5 : t ≠ 5) {jt : List (Nat × Nat)} {cs : List (SBool × Bool)}
    {S : SState}
    (hw : run code jt [] (entry fb i ret).i (entry fb i ret).S =
      some [⟨cs, S, .call execErrorNewLabel ret⟩])
    (hok : CallOk fb i ret o S)
    (htag : ∀ (env : Env) (d : MachineData), env.regions = [(c.R - 8#64, frameBytes + 8)] →
      env.mem0 = m.dmem → env.WFRo → Match env S d →
      WordAt d.dmem (c.R + BitVec.ofNat 64 o) 4 t)
    (hX : ExitOk fb ret x) (hRx : ∀ d, ErrExitRegs c x d) :
    Eventually E.tr
      (fun st ↦ (st.pc = Host.addrOf (k + x) ∧ OpErrOut c W t x st.data) ∨ E.Stp st)
      ⟨m, Host.addrOf (k + i)⟩ := by
  set z := zctx c σ1 h1 s tb1 m with hz
  have HZ : HFrame z := ⟨hO.rsp, hOn, H.align, hFr, hlk, ownPaged_of_own H.ownPaged hown⟩
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hA := entry_at (k := k) (fb := fb) (i := i) (ret := ret) HZ hO.df hprog hpc
  refine At2.walkE hR hp hA (hI.cut hR ((CellsKit.regions_rs' rfl).trans (by rw [(gZ_gh HZ).base])) _) hw ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc1⟩ := hl
  have htag1 := htag _ st1.data (by rw [regions_rs (k := k) rfl, (gZ_gh HZ).base]; rfl) rfl hA.wf hm
  refine (err_call (z := z) hR hF hI hE HZ
    (fun m' hr hd ↦ ⟨(H.toHCore.sitesOff_step hs0 hr hd).1, (H.toHCore.sitesOff_step hs0 hr hd).2,
      H.toHCore.errConstsAt_step hs0 hr hd⟩) hfb ho1 ho2 ht ht5 hA hok hm hpc1 htag1).bindR
    fun st2 h2 ↦ ?_
  rcases h2 with hA2 | hs
  · refine (err_exit (z := z) hR hI hp HZ hX hA2).monoR fun st3 ⟨hpc3, hO3⟩ ↦ .inl ⟨hpc3,
      opErrOut_of_out H hdW (fun p h ↦ dirty_lt hfb h) hO hs0 hra hOn hFr hlk hro hent hown hO3.rsp
        hO3.df hO3.r15 hO3.body hO3.same (hRx _)⟩
  · exact .done _ (.inr hs)

end

#guard_axioms err_call
#guard_axioms err_exit
#guard_axioms opErrOut_of
#guard_axioms opErrOut_of_out
#guard_axioms opErrOut_of_op
#guard_axioms err_spec
#guard_axioms tag_kept

end ProverX64V3Clmul.Execute.SegWalk.ErrCall
