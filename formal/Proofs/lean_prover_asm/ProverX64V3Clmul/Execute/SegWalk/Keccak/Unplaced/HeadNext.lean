module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.HeadRun
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the unplaced write: from the head to `put` done

- `head_at`: the head's machine is at the cut `head` (`head_match`);
- `lane_eval`: the cell's word's lanes, indexed by `j`, are `outW j`'s (`CellsW`);
- `head_next`: `j = 13` is infeasible; the cell past `2^28` to `errCut` (`ErrLeaf`); else
  `ensure(base + j)`, to `ens` (`PutKit.ens_leaf`);
- `put_run`: from the head to `put(base + j, outW j)` done at `exit` (`run_ensK`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx gE Gh PF PN PX AtP ExOk LPre KeptG)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx} {base written j : Nat}

/-- **The head's machine is at the cut `head`.** -/
theorem head_at (H : HFrame X.d) (hex : X.ex = loopEx j base written) (hj : j < 13)
    (rbp : reg X.d.m0 .rbp = BitVec.ofNat 64 j)
    (r13 : reg X.d.m0 .r13 = X.d.R + BitVec.ofNat 64 (552 + 16 * j))
    (rcx : reg X.d.m0 .rcx = BitVec.ofNat 64 base) (rbx : reg X.d.m0 .rbx = X.d.sa)
    (segW : WordAt X.d.m0.dmem X.d.R 8 X.d.sa.toNat)
    (writtenW : WordAt X.d.m0.dmem (X.d.R + 64#64) 8 written)
    (baseW : WordAt X.d.m0.dmem (X.d.R + 112#64) 8 base) (hdf : X.d.m0.df = false) :
    At2 k X.d.m0 8 (Out X.d) NoH head (PH X) (gE X) ⟨X.d.m0, Host.addrOf (k + 7336)⟩ where
  pc := rfl
  fixed := PutKit.gE_fixed
  wf := PutKit.wf_rs H rfl (PutKit.gE_gh H (exOk hex)) H.frame.mapped
    (H.on.held.mapped _ List.mem_cons_self)
  m := head_match H hex hj rbp r13 rcx rbx segW writtenW baseW
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := PutKit.regions_rs (k := k) (B := head) (rest := []) rfl (g := gE X)
      (d := X.d.m0)
    have hg : Gh X (gE X) := PutKit.gE_gh H (exOk hex)
    rw [hg.base, hg.sa] at hreg
    have hr' : (head.envAt k (gE X) X.d.m0).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact FrameAddress.out_frame H
    · exact FrameAddress.out_seg H
  born r hr := by cases hr
  p := ⟨PutKit.gE_gh H (exOk hex), hdf, PutKit.stepped_refl H⟩

omit [Host] in
/-- **The cell's word's lane at `off + 16 j`** (`off` `552` or `560`, region 0's), indexed by
`j`: the word in the frame. -/
theorem lane_eval [Kraken.Labels] {env : Env} {R : BitVec 64} (hb : env.base 0 = R - 8#64)
    (h50 : env.vars 50 = BitVec.ofNat 64 j) (hj : j < 13) {off v : Nat}
    (hw : WordAt env.mem0 (R + BitVec.ofNat 64 (off - 8 + 16 * j)) 8 v) (hoff : 8 ≤ off) :
    (Sym.loadx 0 off (.bin .mul .W64 (.var 50) (.lit 16)) 8).eval env = BitVec.ofNat 64 v := by
  have hi : ((Sym.bin .mul .W64 (.var 50) (.lit 16)).eval env).toNat = 16 * j := by
    show (BinOp.apply .mul .W64 (env.vars 50) (BitVec.ofNat 64 16)).toNat = _
    rw [h50]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
      BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  show env.load 0 (off + _) 8 = _
  rw [hi]
  have := Arith.Put.load_word (E := env) (r := 0) (o := off + 16 * j) hb (by
    rw [show off + 16 * j = off - 8 + 16 * j + 8 by omega]
    exact FrameAddress.frameW hw)
  exact this

omit [Host] in
/-- **The ghosts at `ens`**: the kit's kept ones, the word's lanes and the cell `σE`'s. -/
theorem gh_ens [Kraken.Labels] {Y : PCtx} (hex : Y.ex = loopEx j base written) {env : Env}
    (hg : Gh Y env.vars) (e30 : lane0S.eval env = Y.v.c0.lane.toBitVec)
    (e31 : lane1S.eval env = Y.v.c1.lane.toBitVec)
    (e32 : (Sym.lit 0).eval env = Y.v.c2.lane.toBitVec)
    (e33 : (Sym.un .trunc .W32 cellS).eval env = BitVec.ofNat 64 Y.t) :
    Gh Y (gOf σE env) := by
  refine hg.of_eq (fun i hi ↦ ?_) (exOk hex)
  by_cases h3 : i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33
  · rcases h3 with rfl | rfl | rfl | rfl
    · exact e30.trans hg.v0.symm
    · exact e31.trans hg.v1.symm
    · exact e32.trans hg.v2.symm
    · exact e33.trans hg.t.symm
  · have h47 : i ≠ 47 := by
      rcases hi with hi | hi
      · intro h; subst h; simp [PutKit.keptGh] at hi
      · omega
    simp only [gOf, sv, σE, List.lookup, beq_eq_false_iff_ne.2 (show i ≠ 30 by omega),
      beq_eq_false_iff_ne.2 (show i ≠ 31 by omega), beq_eq_false_iff_ne.2 (show i ≠ 32 by omega),
      beq_eq_false_iff_ne.2 (show i ≠ 33 by omega), beq_eq_false_iff_ne.2 h47,
      Option.getD_none]
    rfl

variable {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {flags : KeccakFlags} {s0 : SegMem GPow}

/-- **An iteration's piece** at the head's machine `m`, its witnesses `σ1`, `h1`, `tb1`. -/
abbrev XI (c : OpCtx) (σ1 : RtState) (h1 : SegHdrs) (sj : SegMem GPow) (tb1 : Option GPowHdr)
    (m : MachineData) (lanes : KeccakState) (flags : KeccakFlags) (base j : Nat) : PCtx :=
  Xj (RowKit.pctx c σ1 h1 sj tb1 m) (keccakF1600 lanes) flags.outOdd base flags.written j

/-- **From the head**: the cell past `2^28` to `errCut` (`ErrLeaf`), else `ensure(base + j)`, to
`ens`. -/
theorem head_next (hOF : OfFrame c la hk ks) (hpl : flags.place = none)
    {base j : Nat} (hj : j < flags.written) {st : MachineState}
    {w : List Nat × UInt64}
    (Hd : HeadAt k c la hk ks lanes flags w base s0 j st) {σ1 : RtState} {h1 : SegHdrs}
    {tb1 : Option GPowHdr} {hk' : VecHdr}
    (W : MidW c la hk ks lanes (wrun base (outW (keccakF1600 lanes) flags.outOdd) s0 j) σ1 h1 tb1
      hk' st.data)
    (hp : Under ρ k (RowKit.pctx c σ1 h1 (wrun base (outW (keccakF1600 lanes) flags.outOdd) s0 j) tb1 st.data)) :
    Eventually ρ.tr (fun st' ↦
      (base + j < maxCells ∧ AtP k (XI c σ1 h1 (wrun base (outW (keccakF1600 lanes) flags.outOdd)
        s0 j) tb1 st.data lanes flags base j) ens
        (PN (XI c σ1 h1 (wrun base (outW (keccakF1600 lanes) flags.outOdd) s0 j) tb1 st.data
          lanes flags base j) fr) st') ∨
      (maxCells ≤ base + j ∧ ErrLeaf k c la hk ks lanes
        (wrun base (outW (keccakF1600 lanes) flags.outOdd) s0 j) st')) st := by
  set sj := wrun base (outW (keccakF1600 lanes) flags.outOdd) s0 j with hsj
  set X := XI c σ1 h1 sj tb1 st.data lanes flags base j with hX
  have M := Hd.mid
  have H : HFrame X.d := MidW.hframe M W
  have hw13 := (written_le hpl).2
  have hj13 : j < 13 := by omega
  have hbase : base < 2 ^ 32 := by
    have := Hd.room; unfold maxCells at this; omega
  have hA : At2 k X.d.m0 8 (Out X.d) NoH head (PH X) (gE X) ⟨X.d.m0, Host.addrOf (k + 7336)⟩ :=
    head_at H rfl hj13 Hd.rbp Hd.r13 Hd.rcx Hd.rbx M.segW Hd.writtenW Hd.baseW M.df
  have hst : st = ⟨st.data, Host.addrOf (k + 7336)⟩ := by rw [← Hd.pc]
  rw [hst]
  have hg : Gh X (gE X) := PutKit.gE_gh H (exOk rfl)
  obtain ⟨h50, h51, -⟩ := loopGh rfl hg
  set E := head.envAt k (gE X) X.d.m0 with hE
  have hreg : E.regions = [(c.R - 8#64, 2808), (c.sa, 272)] := by
    have := PutKit.regions_rs (k := k) (B := head) (rest := []) rfl (g := gE X) (d := X.d.m0)
    rw [hg.base, hg.sa] at this
    exact this
  have hb0 : E.base 0 = c.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hr0 : E.regions[0]? = some (c.R - 8#64, 2808) := by rw [hreg]; rfl
  have hN := frame_num H
  have hcell : cellS.eval E = BitVec.ofNat 64 (base + j) := by
    show BinOp.apply .add .W64 (E.vars 51) (E.vars 50) = _
    rw [show E.vars 51 = gE X 51 from rfl, show E.vars 50 = gE X 50 from rfl, h51, h50]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [← BitVec.ofNat_add]
  have eUlt : (SBool.cmp .ult .W64 (.bin .add .W64 (.var 51) (.var 50))
      (.lit 268435456)).eval E = decide (base + j < 2 ^ 28) := by
    show CmpOp.apply .ult .W64 (cellS.eval E) (BitVec.ofNat 64 268435456) = _
    rw [hcell, FrameAddress.ult_ofNat (by omega) (by decide)]
    rfl
  have e13 : (SBool.cmp .eq .W64 (.var 50) (.lit 13)).eval E = decide (j = 13) := by
    show CmpOp.apply .eq .W64 (gE X 50) (BitVec.ofNat 64 13) = _
    rw [h50, Arith.Put.eq64 (by omega) (by decide)]
  refine hp.walk hA (PutKit.cut_rs (X := X) hp.ok hp.hin rfl hg.base hg.sa _) wH ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hcd, hpc⟩ := hl <;> change CondsOk E _ at hcd <;>
    simp only [CondsOk, AllOf, eval_not, eUlt, e13, decide_eq_true_eq, decide_eq_false_iff_not,
      Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false, and_true] at hcd
  · omega
  · -- the cell past `2^28`
    obtain ⟨-, rbx, rsp, -, r15, hwl⟩ := ok_HErr
    refine .done _ (.inr ⟨by unfold maxCells; omega, hpc, ?_, ?_⟩)
    · refine hOF lanes sj X.d.m0 st'.data M (hm.kept_ro hA.wf)
        ((hm.sameOutside_within hA.wf hwl).mono fun p hp ↦ lim_fw hr0 hN (by decide) hp)
        ?_ (hm.df.trans M.df) ((hm.regs .r15 _ r15).trans (hA.fixed.regs .r15))
      show st'.data.regs.get64 .rsp = _
      rw [hm.regs .rsp _ rsp]
      show E.base 0 + BitVec.ofInt 64 8 = c.R
      rw [hb0]
      exact BitVec.sub_add_cancel _ _
    · refine (hm.regs .rbx _ rbx).trans ?_
      show E.base 1 + BitVec.ofInt 64 0 = c.sa
      rw [Env.base_eq (by rw [hreg]; rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
  · -- `ensure`, to `ens`
    have ht : base + j < 2 ^ 28 := hcd.1
    have LP : LPre X fr [] :=
      { toHFrame := H, ex := exOk rfl, tlt := ht, frIn := PutKit.frIn_of H (by decide),
        osOk := fun _ h ↦ by cases h }
    have hcw := Hd.cellsW j hj13
    have w0 : WordAt E.mem0 (c.R + BitVec.ofNat 64 (552 - 8 + 16 * j)) 8
        (outW (keccakF1600 lanes) flags.outOdd j).c0.lane.toNat := hcw.1
    have w1 : WordAt E.mem0 (c.R + BitVec.ofNat 64 (560 - 8 + 16 * j)) 8
        (outW (keccakF1600 lanes) flags.outOdd j).c1.lane.toNat := hcw.2
    have e30 : lane0S.eval E = (outW (keccakF1600 lanes) flags.outOdd j).c0.lane.toBitVec :=
      (lane_eval (off := 552) hb0 h50 hj13 w0 (by decide)).trans (Arith.Put.lane_eval _)
    have e31 : lane1S.eval E = (outW (keccakF1600 lanes) flags.outOdd j).c1.lane.toBitVec :=
      (lane_eval (off := 560) hb0 h50 hj13 w1 (by decide)).trans (Arith.Put.lane_eval _)
    have e33 : (Sym.un .trunc .W32 cellS).eval E = BitVec.ofNat 64 (base + j) :=
      PutKit.trunc_eval hcell (by omega)
    have hu : sj.seg.used < 2 ^ 64 := FrameAddress.wordAt_lt H.on.held.full.seg.used
    have e47 : gOf σE E 47 = BitVec.ofNat 64 (max sj.seg.used (base + j + 1)) :=
      PutKit.usedT_eval hcell hg.used (by omega) hu
    have hg' : Gh X (gOf σE E) := gh_ens rfl hg e30 e31 rfl e33
    exact .done _ (.inl ⟨by unfold maxCells; omega,
      PutKit.ens_leaf LP (A := head) (B := ens) (rest := []) (limF := limH) rfl rfl
        ⟨rfl, rfl, rfl⟩ rfl (by simp [ens, mkCut, usedW, putWords]) hA (fun h ↦ h) ok_HE.1 ok_HE.2
        (by decide) hg' e47 hm hpc⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
