module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Tail.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Reads.Keep
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Eval
public import ProverX64V3Clmul.Execute.SegWalk.OpTrans
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `tail`: the branch

From 5153 under `Tail` (`Tail/Walks.lean`'s walk, over `ErrCall`'s path entry): `c = 0` the back
edge (9534) with the machine as at the row's end and EBP the next pc (`OpNext`); `c ≠ 0` `jumpD`'s
entry (5155), still under `Tail`. `tail_spec`: `TailSpec` from the taken branch's `TakenSpec`.

- `not_fw_low`: the frame's first 24 bytes are none of `fw`'s; `After.pcW`: the pc at `12(%rsp)`;
- `Tail.congr`, `Tail.opNext`: `Tail` and `OpNext` at a machine of the same memory;
- `zeroC_iff`, `inc_eval`: the test of `c` and `incl %ebp`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Plan Run)

public section

variable [Host] {k : Nat} {c : OpCtx} {cv d f : K} {s : SegMem GPow} {m : MachineData}

/-- **The frame's first 24 bytes** (the pc's and the loop's locals below `c`) are none of `fw`'s. -/
theorem not_fw_low (H : OpPre c) {p : BitVec 64} (h1 : c.R.toNat ≤ p.toNat)
    (h2 : p.toNat < c.R.toNat + 24) : ¬ fw c p := by
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  intro hfw
  unfold fw frameW at hfw
  rcases hfw with h | ⟨q, hq, h⟩
  · have hnw : NoWrap (c.R - 8#64) 8 := by
      have := H.frame.noWrap
      unfold NoWrap at this ⊢
      unfold frameReg frameRegBytes at this
      dsimp only at this
      omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw,
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at h
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · dsimp only at h
        have := Arith.frame_in H.toHFrame (by decide) (by decide) h
        try simp only [show rowsOff 4 = 1280 from rfl] at this
        omega

/-- **The pc at `12(%rsp)`** under `After`: the entry's, off `fw`. -/
theorem After.pcW (H : OpPre c) (T : After c s m) : WordAt m.dmem (c.R + 12#64) 4 c.pc :=
  H.opLocals.pc32.of_agree fun i hi ↦ by
    have hin := inRange_of_lt (c.R + 12#64) hi
    have hn := Arith.frame_in H.toHFrame (o := 12) (k := 4) (by decide) (by decide) hin
    exact T.keep _ ((Arith.frame_range H.toHFrame (o := 12) (k := 4) (by decide)
      (by decide)).2.2 _ hin) (not_fw_low H (by omega) (by omega))

/-- **`Tail` at a machine of the same memory**, RSP, R15 and RBP. -/
theorem Tail.congr (T : Tail c cv d f s m) {m' : MachineData} (hd : m'.dmem = m.dmem)
    (hrsp : rspOf m' = rspOf m) (hdf : m'.df = false) (hr15 : reg m' .r15 = reg m .r15)
    (hrbp : reg m' .rbp = reg m .rbp) : Tail c cv d f s m' := by
  obtain ⟨σ', h', tb', rs', hs, hra, hOn, hF, hlk, hro, hnew⟩ := T.step
  exact {
    rsp := hrsp.trans T.rsp
    df := hdf
    keep := fun p hp hn ↦ by rw [hd]; exact T.keep p hp hn
    r15 := hr15.trans T.r15
    step := ⟨σ', h', tb', rs', hs.congr' hd, by rw [hd]; exact hra,
      hOn.of_frame hF hrsp hdf (by rw [hd]; exact fun _ h ↦ h) (fun _ _ ↦ by rw [hd]),
      by rw [hd]; exact hF, hlk, hro, by rw [hd]; exact hnew⟩
    entry := T.entry
    own := T.own
    align := T.align
    segW := by rw [hd]; exact T.segW
    progW := by rw [hd]; exact T.progW
    cacheW := by rw [hd]; exact T.cacheW
    fpW := by rw [hd]; exact T.fpW
    rbp := by rw [hrbp]; exact T.rbp
    cW := by rw [hd]; exact T.cW
    dW := by rw [hd]; exact T.dW
    fW := by rw [hd]; exact T.fW }

/-- **`OpNext` at a machine of `Tail`'s memory**: the machine `s`, the pc `pc'` in EBP, `fp`. -/
theorem Tail.opNext (T : Tail c cv d f s m) {m' : MachineData} (hd : m'.dmem = m.dmem)
    (hrsp : rspOf m' = rspOf m) (hdf : m'.df = false) (hr15 : reg m' .r15 = reg m .r15)
    {pc' : Nat} (hrbp : (reg m' .rbp).toNat % 2 ^ 32 = pc') :
    OpNext c (fw c) s pc' c.fp 4 (rowFs c) m' := by
  obtain ⟨σ', h', tb', rs', hs, hra, -, -, -, -, hnew⟩ := T.step
  exact {
    rsp := hrsp.trans T.rsp
    df := hdf
    keep := fun p hp hn ↦ by rw [hd]; exact T.keep p hp hn
    r15 := hr15.trans T.r15
    pc := hrbp
    fp := by rw [hd]; exact T.fpW
    step := ⟨σ', h', tb', rs', hs.congr' hd, by rw [hd]; exact hra, by rw [hd]; exact hnew⟩ }

/-- **The test of `c`** at `24(%rsp)`: `c = 0`. -/
theorem zeroC_iff {env : Env} (hb : env.base 0 = c.R - 8#64)
    (hw : WordAt env.mem0 (c.R + 24#64) 8 cv.lane.toNat) : Tail.zeroC.eval env = true ↔ cv = 0 := by
  have hl : (Sym.load 0 32 8).eval env = BitVec.ofNat 64 cv.lane.toNat :=
    load_word (o := 24) hb (by decide) hw
  show CmpOp.apply .eq .W64 ((Sym.load 0 32 8).eval env) ((Sym.lit 0).eval env) = true ↔ _
  rw [hl, show (Sym.lit 0).eval env = BitVec.ofNat 64 0 from rfl,
    Arith.Put.eq64 (UInt64.toNat_lt_size _) (by decide), decide_eq_true_iff]
  constructor
  · intro h
    exact K.lane_injective (UInt64.toNat_inj.mp (h.trans (rfl : 0 = (0 : K).lane.toNat)))
  · rintro rfl
    rfl

omit [Host] in
/-- **`incl %ebp`**: the pc's successor, below `2^32`. -/
theorem inc_eval {x : BitVec 64} {pc : Nat} (hx : x.toNat % 2 ^ 32 = pc) (h : pc + 1 < 2 ^ 32) :
    (BinOp.apply .add .W32 x (BitVec.ofNat 64 1)).toNat % 2 ^ 32 = pc + 1 := by
  show ((x.setWidth 32 + (BitVec.ofNat 64 1).setWidth 32).setWidth 64).toNat % 2 ^ 32 = pc + 1
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth, hx,
    BitVec.toNat_ofNat]
  omega

/-- **The run's bytes after the row**: at a run from the handler's entry that also builds the rows' blocks `rb`, what `ExecError::new` reads off them. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.HIn.of_rowStep {E : RunCfg} {z : HCtx} (hI : HIn E z) {rb : List Region} (hR : ReadsOff z rb) {S : Nat} {σ' : RtState}
    {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr} {rb' : List Region} {m : MachineData}
    (hs : OpStep z.rt S z.σ z.sa z.h z.s z.pg z.pgt z.ga z.n z.gh z.tb z.W rb σ' h' s' tb' rb' z.m0 m) (hr : SegMem.SameRanges z.s s') (hroom : Room E s' 1 1) :
    HIn E { z with σ := σ', h := h', s := s', tb := tb', m0 := m } := by
  obtain ⟨P, hP, hPr⟩ := hR.sites
  exact hI.next rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs.g hr.1 hr.reads hs.empty (fun d hd q hq ↦ sitesFoot_of_agree (fun q hq ↦ by
    have hp := hP.foot _ (fun _ _ ↦ rfl) q hq
    exact (hd q fun hin ↦ hP.w q hp (.inr hin)).trans
      (hs.keeps (hP.mapped q hp) (hP.notOwned q hp) (hP.seg q hp) (hP.table q hp) (hP.w q hp) (hPr q hp))) hq) hroom

/-- **The branch** from 5153 under `Tail`: `c = 0` the back edge with `OpNext` at the row's
machine and the pc's successor; `c ≠ 0` `jumpD`'s entry (5155) under `Tail`. -/
theorem tail_branch {E : RunCfg} (hp : Placed code k) (hR : E.Ok) (hI : HIn E c.toHCtx) (hRd : ReadsOff c.toHCtx (rowBlocks c.rs)) (H : OpPre c)
    (hr : SegMem.SameRanges c.s s) (hroom : Room E s 1 1) (hpcLt : c.pc + 1 < 2 ^ 32)
    (T : Tail c cv d f s m) :
    Eventually E.tr
      (fun st ↦
        (cv = 0 ∧ st.pc = Host.addrOf (k + 9534) ∧ OpNext c (fw c) s (c.pc + 1) c.fp 4 (rowFs c)
          st.data) ∨
        (cv ≠ 0 ∧ st.pc = Host.addrOf (k + 5155) ∧ Tail c cv d f s st.data))
      ⟨m, Host.addrOf (k + 5153)⟩ := by
  obtain ⟨σ', h', tb', rs', hs, -, hOn, hF, hlk, -⟩ := T.step
  set z : HCtx := ErrCall.zctx c σ' h' s tb' m with hz
  have HZ : HFrame z := ⟨T.rsp, hOn, T.align, hF, hlk, ownPaged_of_own H.ownPaged T.own⟩
  have hA := ErrCall.entry_at (k := k) (fb := 0) (i := 5153) (ret := 0) HZ T.df T.progW (T.pcW H)
  have hb0 : (Tail.T.envAt k (ErrCall.gZ z) m).base 0 = c.R - 8#64 := by
    rw [CellsKit.base_rs (k := k) rfl]
    exact (ErrCall.gZ_gh HZ).base
  -- RSP at a leaf whose RSP is region 0's `8`.
  have rsp_of : ∀ {S : SState} {d1 : MachineData}, Match (Tail.T.envAt k (ErrCall.gZ z) m) S d1 →
      S.reg .rsp = some (.ptr 0 8) → rspOf d1 = rspOf m := by
    intro S d1 hm h
    show d1.regs.get64 .rsp = _
    rw [hm.regs .rsp _ h, T.rsp]
    show (Tail.T.envAt k (ErrCall.gZ z) m).base 0 + BitVec.ofInt 64 8 = _
    rw [hb0]
    exact BitVec.sub_add_cancel _ _
  refine At2.walkE hR hp hA ((hI.of_rowStep hRd hs hr hroom : HIn E z).cut hR ((CellsKit.regions_rs' rfl).trans (by rw [(ErrCall.gZ_gh HZ).base]; rfl)) _) Tail.ok_T ⟨trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · -- `c = 0`: the back edge
    obtain ⟨hm, ⟨hc, -⟩, hpc1⟩ := hl
    obtain ⟨h0, h1, h2, h3⟩ := Tail.ok_S0
    have hcv : cv = 0 := (zeroC_iff hb0 T.cW).1 hc
    refine .done _ (.inl ⟨hcv, hpc1, T.opNext (hm.dmem_eq_ro hA.wf h0) (rsp_of hm h1)
      (hm.df.trans hA.p.2) ((hm.regs .r15 _ h2).trans (hA.fixed.regs .r15)) ?_⟩)
    show (st1.data.regs.get64 .rbp).toNat % 2 ^ 32 = _
    rw [hm.regs .rbp _ h3]
    exact inc_eval T.rbp hpcLt
  · -- `c ≠ 0`: `jumpD`'s entry
    obtain ⟨hm, ⟨hc, -⟩, hpc1⟩ := hl
    obtain ⟨h0, h1, h2, h3⟩ := Tail.ok_S1
    have hcv : cv ≠ 0 := fun e ↦ by
      have := ((zeroC_iff hb0 T.cW).2 e).symm.trans hc
      cases this
    exact .done _ (.inr ⟨hcv, hpc1, T.congr (hm.dmem_eq_ro hA.wf h0) (rsp_of hm h1)
      (hm.df.trans hA.p.2) ((hm.regs .r15 _ h2).trans (hA.fixed.regs .r15)) (hm.regs .rbp _ h3)⟩)

variable {plan : Plan} {ks : Array KeccakState} {r : Run}

/-- **`tail`'s contract** from the taken branch's. -/
theorem tail_spec {E : RunCfg} (hp : Placed code k) (hR : E.Ok) (hI : HIn E c.toHCtx) (hRd : ReadsOff c.toHCtx (rowBlocks c.rs))
    (hK : TakenSpec E k c plan ks r) : TailSpec E k c plan ks r := by
  intro cv d f s m H hr hroom hcs hplan hpcLt hpc hfp T
  refine (tail_branch hp hR hI hRd H hr hroom hpcLt T).bindR fun st h ↦ ?_
  rcases h with ⟨hcv, hpc1, hN⟩ | ⟨hcv, hpc1, T'⟩
  · refine .done _ (.inl ⟨hpc1, { r with pc := r.pc + 1 }, s, ?_, ?_⟩)
    · simp only [branchE, hcv, ne_eq, not_true_eq_false, ↓reduceIte]
    · show OpNext c (fw c) s (r.pc + 1) r.fp 4 (rowFs c) st.data
      rw [hpc, hfp]
      exact hN
  · obtain ⟨d', pc'⟩ := st
    dsimp only at hpc1 T'
    subst hpc1
    have hB : branchE plan ks r cv d f s = takenE plan ks r d f s := by
      simp only [branchE, ne_eq, hcv, not_false_eq_true, ↓reduceIte]
    refine (hK _ _ _ _ _ H hr hroom hcs hplan hcv T').monoR fun st h ↦ ?_
    rcases h with ⟨h1, r', s', hb, hN⟩ | ⟨h1, e, hb, hE⟩ | hs
    · exact .inl ⟨h1, r', s', hB.trans hb, hN⟩
    · exact .inr (.inl ⟨h1, e, hB.trans hb, hE⟩)
    · exact .inr (.inr hs)

end

#guard_axioms not_fw_low
#guard_axioms Tail.congr
#guard_axioms Tail.opNext
#guard_axioms tail_branch
#guard_axioms tail_spec

end ProverX64V3Clmul.Execute.SegWalk.Jump
