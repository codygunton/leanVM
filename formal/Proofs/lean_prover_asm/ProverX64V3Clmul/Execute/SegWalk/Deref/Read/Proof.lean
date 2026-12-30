module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Uses
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Tail
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Entry
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Keep
public import ProverX64V3Clmul.Execute.SegWalk.Deref.A2.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Deref.A3.Proof
import ProverAsm.Heavy
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `read`: the contract

`read_spec` (`ReadSpec`): from the handler's entry, the cell `a = fp + o1` (`ent_spec`): past
`MAX_CELLS` the error exit 9660; below it the read's entry `E`, the copy to `R0` (`to_R0`), where
the piece's context is rebased on the copy's machine (`rebase`: `RowKit.RC.after`, the kit's
`entry_at`), then `bump(a)` (`from_R0`) to

- `X` (5456): `p` in the base field, `a2`'s entry with `A2Pre` (`a2Pre_at`);
- `W` (9938): `p.as_base()`'s `WildPointer` through `ExecError::new` to the error exit 10190
  (`ErrCall.err_spec`).

The model's read is `readE`, split by `read_fst`, `read_snd` (`Read.Model`) and `baseRes`'s lemmas;
no step reduces `SegMem`'s operations.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Read

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC rs0 kitDirty)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (known_of_wordAt toNat_ofNat_of_wordAt)
open ProverAsm.Model.Execute (maxCells cellAt asBase Fault)
open ProverAsm.Model.Execute.Except (ok_bind' error_bind')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM LeanVM.Parameters LeanVM.Semantics

public section

/-! ## The model -/

theorem K_zero {x : K} (h : x.lane.toBitVec = 0#64) : x = 0 := by
  obtain ⟨l⟩ := x
  have hl : l = 0 := UInt64.toBitVec_inj.1 h
  subst hl
  rfl

theorem asBase_of_lz {v : LeanVM.Parameters.E} (h : Lz v) : asBase v = some v.c0 := by
  unfold asBase
  split
  · rfl
  · next hn => exact absurd ⟨K_zero h.2, K_zero h.1⟩ hn

theorem asBase_of_not_lz {v : LeanVM.Parameters.E} (h : ¬ Lz v) : asBase v = none := by
  unfold asBase
  split
  · next hy => exact absurd ⟨by rw [hy.2]; rfl, by rw [hy.1]; rfl⟩ h
  · rfl

theorem baseRes_some {M : Type} {p : LeanVM.Parameters.E} {x : K} (h : asBase p = some x) (s' : M) :
    baseRes p s' = .ok (x, p, s') := by
  unfold baseRes
  rw [h]

theorem baseRes_none {M : Type} {p : LeanVM.Parameters.E} (h : asBase p = none) (s' : M) :
    baseRes p s' = .error (.wildPointer p) := by
  unfold baseRes
  rw [h]

/-- **The read in the base field.** -/
theorem readE_ok {s : SegMem GPow} {fp o1 a : Nat} (hc : cellAt fp o1 = .ok a)
    (hz : Lz (s.read a).1) :
    readE s fp o1 = .ok ((s.read a).1.c0, (s.read a).1, (s.read a).2.2) := by
  rw [readE, hc, ok_bind']
  exact baseRes_some (asBase_of_lz hz) _

/-- **The read's `WildPointer`.** -/
theorem readE_wild {s : SegMem GPow} {fp o1 a : Nat} (hc : cellAt fp o1 = .ok a)
    (hz : ¬ Lz (s.read a).1) : readE s fp o1 = .error (.wildPointer (s.read a).1) := by
  rw [readE, hc, ok_bind']
  exact baseRes_none (asBase_of_not_lz hz) _

/-- **The cell's fault.** -/
theorem readE_err {s : SegMem GPow} {fp o1 : Nat} {f : Fault} (hc : cellAt fp o1 = .error f) :
    readE s fp o1 = .error f := by
  rw [readE, hc, error_bind']

/-! ## The frame -/

variable [Host] {ρ : RunCfg} {k : Nat} {r : RC}

/-- **A dirty frame byte at a cut of the piece is `fw`'s.** -/
theorem dirty_fw_read (P : r.Pre) {B : Cut2} (hrs : B.rs = rs0 ++ [])
    (hd : B.dirty = kitDirty ++ readDirty ++ []) {g : Nat → BitVec 64} (hg : r.Gh g)
    {d : MachineData} {p : BitVec 64} (hp : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p)
    (hin : InLim (B.envAt k g d) B.dirty p) : fw r.c p := by
  obtain ⟨h8, e8, htop⟩ := RowKit.RC.frame_nums P.toLoc
  have hnw : NoWrap (r.c.R - 8#64) 2808 := P.fr.noWrap
  have hpn := (ProverX64V3Clmul.Runtime.inRange_iff hnw).1 hp
  rw [e8] at hpn
  rcases cover_D (p.toNat + 8 - r.c.R.toNat) (by omega) with h | h
  · exfalso
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
    rw [hd, List.append_nil] at hq
    have hq' := List.all_eq_true.1 h q hq
    simp only [offOk, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq'
    rw [RowKit.RC.regions_gh (k := k) hrs hg] at hb
    obtain ⟨n0, hn0⟩ : ∃ n0, q.1 = n0 := ⟨_, rfl⟩
    rw [hn0] at hb hq'
    have hlt : n0 < 3 := (List.getElem?_eq_some_iff.mp hb).1
    interval_cases n0 <;>
      simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
    · rw [e8] at h1 h2
      omega
    · have hap : Apart (r.c.R - 8#64) 2808 r.c.sa 272 := P.fr.seg _ List.mem_cons_self
      unfold Apart at hap
      rw [e8] at hap
      omega
    · have hap := (RowKit.RC.got_facts P.toLoc).2.2.1
      unfold Apart at hap
      rw [e8] at hap
      omega
  · exact fw_of_num h8 htop (by omega) h

/-! ## The rebase at `R0` -/

/-- The rebased entry's ghosts: `a`, `o3`, `v`'s lanes, the own range's ends. -/
def xR (a o3 lo hi : Nat) (v : LeanVM.Parameters.E) (j : Nat) : BitVec 64 :=
  if j = 30 then BitVec.ofNat 64 a else if j = 54 then BitVec.ofNat 64 o3
  else if j = 25 then v.c0.lane.toBitVec else if j = 26 then v.c1.lane.toBitVec
  else if j = 28 then v.c2.lane.toBitVec else if j = 41 then BitVec.ofNat 64 lo
  else if j = 42 then BitVec.ofNat 64 hi else 0

omit [Host] in
theorem regs_R0 : R0.S.reg .r12 = some (.var 30) ∧ R0.S.reg .r10 = some (.ptr 1 0) ∧
    R0.S.reg .r14 = some T ∧ R0.S.reg .rbx = some (.var 25) ∧ R0.S.reg .rdx = some (.var 41) ∧
    R0.S.reg .rsi = some (.var 42) := by
  decide

omit [Host] in
theorem regs_X : X.S.reg .rbx = some (.var 25) ∧ X.S.reg .rdi = some (.ptr 1 0) ∧
    W.S.reg .rdi = some (.ptr 1 0) := by
  decide

variable {a o3 : Nat} {v : LeanVM.Parameters.E}

/-- The context rebased on the copy's machine at `d`. -/
abbrev rb (r : RC) (a : Nat) (d : MachineData) (σc : RtState) (hc : SegHdrs)
    (tbc : Option GPowHdr) : RC :=
  r.after (copyM r.s a) d σc hc tbc

/-- The rebased entry's ghosts. -/
abbrev xb (r : RC) (a o3 : Nat) : Nat → BitVec 64 :=
  xR a o3 (copyM r.s a).seg.own.1.1 (copyM r.s a).seg.own.1.2 (r.s.read a).1

/-- **The copy's end is the kit's entry** in the context rebased on the copy's machine. -/
theorem R0_at (B : r.BPre a) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k R0 (Q0 r a o3) g st) {σc : RtState} {hc : SegHdrs} {tbc : Option GPowHdr}
    (P' : (rb r a st.data σc hc tbc).Pre) :
    (rb r a st.data σc hc tbc).At k R0 ((rb r a st.data σc hc tbc).qE a)
      ((rb r a st.data σc hc tbc).gE (xb r a o3)) ⟨st.data, Host.addrOf (k + 5304)⟩ := by
  have hfx := RowKit.RC.gE_fixed (r := rb r a st.data σc hc tbc) (xb r a o3)
  have hg' := RowKit.RC.gE_gh P'.toLoc (xb r a o3)
  obtain ⟨hg, -, h30, h54, h41, h42, hL, -⟩ := hA.p
  obtain ⟨b0, b1, -⟩ := RowKit.RC.base_gh (k := k) (B := R0) (more := []) rfl hg (d := st.data)
  obtain ⟨b0', b1', -⟩ := RowKit.RC.base_gh (k := k)
    (B := RowKit.mkCut readDirty 5304 [] (keepR ++ [(.r10, .ptr 1 0), (.r14, T), (.rbx, .var 25),
      (.rdx, .var 41), (.rsi, .var 42)]) (keepW ++ laneW) (ret := 5432)) (more := []) rfl hg'
    (d := (rb r a st.data σc hc tbc).m)
  obtain ⟨R12, R10, R14, RBX, RDX, RSI⟩ := regs_R0
  have ho := (copyM_fields r.s a).2.1
  have hacl := B.c_lt
  refine RowKit.RC.entry_at P' (D := readDirty) (i := 5304) (ret := 5432)
    (regs := keepR ++ [(.r10, .ptr 1 0), (.r14, T), (.rbx, .var 25), (.rdx, .var 41),
      (.rsi, .var 42)]) (ws := keepW ++ laneW) (Q := (rb r a st.data σc hc tbc).qE a) (xb r a o3) (fun p hp ↦ ?_)
    (fun w hw j hj ↦ ?_)
    ⟨rfl, σc, hc, tbc, P'.seg, trivial⟩
  · simp only [keepR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
    · refine (hA.m.regs .r12 _ R12).trans ?_
      show g 30 = _
      rw [h30]
      rfl
    · exact (hfx.regs .r13).symm
    · exact (hfx.regs .rbp).symm
    · refine (hA.m.regs .r10 _ R10).trans ?_
      show (R0.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _ + BitVec.ofInt 64 0
      rw [b1, b1']
      rfl
    · refine (hA.m.regs .r14 _ R14).trans ?_
      rw [T_eval h30 hacl, T_eval (by rfl) hacl]
    · refine (hA.m.regs .rbx _ RBX).trans ?_
      show g 25 = _
      rw [hL.1]
      rfl
    · refine (hA.m.regs .rdx _ RDX).trans ?_
      show g 41 = _
      rw [h41, ← ho]
      rfl
    · refine (hA.m.regs .rsi _ RSI).trans ?_
      show g 42 = _
      rw [h42, ← ho]
      rfl
  · have hw' : w ∈ R0.S.known := List.mem_append_right _ hw
    have h := hA.m.known w hw' j hj
    simp only [keepW, laneW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> dsimp only at h hj ⊢ <;> rw [b0] at h <;>
      rw [b0'] <;> refine h.trans ?_
    · show some (Sym.byteOf (g 54) j) = _
      rw [h54]
      rfl
    · rfl
    · show some (Sym.byteOf (g 26) j) = _
      rw [hL.2.1]
      rfl
    · show some (Sym.byteOf (g 28) j) = _
      rw [hL.2.2]
      rfl

/-- **The rebased context's precondition** at `R0`, and `bump(a)`'s. -/
theorem rebase (B : r.BPre a) (hfw : r.fw = fw r.c) (hnb : r.s.seg.nbump = 0)
    (hfit : CountsFit 3 r.s) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k R0 (Q0 r a o3) g st) :
    ∃ σc hc tbc, (rb r a st.data σc hc tbc).BPre a := by
  obtain ⟨hg, -, -, -, -, -, -, σc, hc, tbc, hS, -⟩ := hA.p
  obtain ⟨-, -, -, -, rR0, -, -, -, -, -, -, -, -, -, r15, -⟩ := rsp_read
  refine ⟨σc, hc, tbc, B.pre.after rfl rR0 r15 (fun w hw ↦ List.mem_append_left _ hw) hA
    (fun p hp hin ↦ hfw ▸ dirty_fw_read B.pre rfl rfl hg hp hin) hS (copyM_fields r.s a).2.2.2.1,
    B.lt, fun j ↦ ?_, ?_⟩
  · show ((copyM r.s a).slot j).1.count + 1 < 2 ^ 32
    have := copyM_fit hfit a j
    omega
  · show (copyM r.s a).seg.nbump + 1 < 2 ^ 8
    rw [(copyM_fields r.s a).2.2.2.2.1, hnb]
    decide

/-! ## At `bump(a)`'s end -/

variable {c : OpCtx} {o1 o2 : Nat} {mode : DerefMode} {m : MachineData}

omit [Host] in
theorem lane_lt8 (x : K) : x.lane.toNat < 256 ^ 8 :=
  lt_of_lt_of_eq x.lane.toBitVec.isLt (by norm_num)

/-- **`Mid` at the bump's end** (`X` or `W`), the machine `sB` of the copy's; the count the bump
read is `a1`'s before the step (`copyM_slot`). -/
theorem mid_end (H : OpPre c) (hF : DerefFrame c) (ho1 : opWord c 4 4 = o1) (hfit : CountsFit 3 c.s) (hcs : CacheSound c.s)
    (D : EntDone c o1 mode m) {g1 : Nat → BitVec 64} {st1 : MachineState}
    (hA1 : (rc0 c m).At k R0 (Q0 (rc0 c m) (c.fp + o1) o3) g1 st1) {σc : RtState} {hc : SegHdrs}
    {tbc : Option GPowHdr} (P' : (rb (rc0 c m) (c.fp + o1) st1.data σc hc tbc).Pre) {B : Cut2}
    (hrs : B.rs = rs0 ++ []) (hd : B.dirty = kitDirty ++ readDirty ++ [])
    (hrsp : B.S.reg .rsp = some (.ptr 0 8)) (hr15 : B.S.reg .r15 = some (.var 15))
    (hwB : (⟨0, 160 + 8, 8, .var 90⟩ : Write) ∈ B.words) {gB : Nat → BitVec 64} {st : MachineState}
    (hAB : (rb (rc0 c m) (c.fp + o1) st1.data σc hc tbc).At k B
      ((rb (rc0 c m) (c.fp + o1) st1.data σc hc tbc).qTag (c.fp + o1)) gB st) :
    Mid c (RowKit.Bump.sB (copyM c.s (c.fp + o1)) (c.fp + o1)) st.data := by
  have P0 := D.pre H hF
  obtain ⟨-, -, ⟨-, h90⟩, σx, hx, tbx, hS, -⟩ := hAB.p
  have hf := copyM_fields c.s (c.fp + o1)
  have hk : ProverAsm.Model.Segments.segCnt c.s (c.fp + o1) < 2 ^ 32 := by
    have := hfit (c.fp + o1)
    unfold ProverAsm.Model.Segments.segCnt
    omega
  have h90' : gB 90 = BitVec.ofNat 64 (ProverAsm.Model.Segments.segCnt c.s (c.fp + o1)) :=
    h90.trans (congrArg (BitVec.ofNat 64) (copyM_slot c.s (c.fp + o1) (c.fp + o1)))
  exact mid_at P' rfl hrs hd hrsp hr15 hAB hS
    (by rw [RowKit.sB_rows, hf.2.2.2.1]; rfl) (RowKit.sB_rows _ _)
    (by rw [RowKit.sB_nbump, hf.2.2.2.2.1, H.pending.2]) (RowKit.fit_bump (copyM_fit hfit _) _)
    ((copyM_core c.s (c.fp + o1)).trans (SegMem.bump_core _ _)).1
    (hcs.core ((copyM_core c.s (c.fp + o1)).trans (SegMem.bump_core _ _)))
    (keep_word P0 rfl hA1 (o := 88) (by decide) (by decide)
      (D.word H (by decide) (by decide) (by decide) hF.1.2.2))
    (keep_word P0 rfl hA1 (o := 496) (by decide) (by decide)
      (D.word H (by decide) (by decide) (by decide) hF.2))
    (keep_word P0 rfl hA1 (o := 124) (by decide) (by decide)
      (D.word H (by decide) (by decide) (by decide) H.opLocals.fp32))
    (by
      rw [show opWord (rb (rc0 c m) (c.fp + o1) st1.data σc hc tbc).c 4 4 = o1 from ho1]
      exact RowKit.RC.At.frameWord (o := 160) (n := 8) (v := .var 90) hrs hAB hwB
        (by show (gB 90).toNat = _
            rw [h90']; exact FrameAddress.toNat_ofNat_lt (lt_trans hk (by decide)))
        (lt_trans hk (by decide)))

/-- **`a2`'s precondition at `X`.** -/
theorem a2pre_X (H : OpPre c) (hF : DerefFrame c) (hat : DerefAt c o1 o2 o3 mode)
    (hfit : CountsFit 3 c.s) (hcs : CacheSound c.s) (D : EntDone c o1 mode m) {g1 : Nat → BitVec 64}
    {st1 : MachineState} (hA1 : (rc0 c m).At k R0 (Q0 (rc0 c m) (c.fp + o1) o3) g1 st1)
    {σc : RtState} {hc : SegHdrs} {tbc : Option GPowHdr}
    (P' : (rb (rc0 c m) (c.fp + o1) st1.data σc hc tbc).Pre) {gX : Nat → BitVec 64}
    {st : MachineState}
    (hAX : (rb (rc0 c m) (c.fp + o1) st1.data σc hc tbc).At k X
      ((rb (rc0 c m) (c.fp + o1) st1.data σc hc tbc).qTag (c.fp + o1)) gX st)
    (hK : Kp o3 (c.s.read (c.fp + o1)).1 gX) :
    A2Pre c o2 o3 mode (c.s.read (c.fp + o1)).1.c0 (c.s.read (c.fp + o1)).1
      (c.s.read (c.fp + o1)).2.2 st.data := by
  rw [read_snd]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, rX, -, -, -, -, r15X, -⟩ := rsp_read
  have M := mid_end H hF hat.2.1 hfit hcs D hA1 P' (B := X) rfl rfl rX r15X
    (by simp [X, RowKit.tagOf, RowKit.mkCut, cntW]) hAX
  obtain ⟨-, -, -, ho3, ho2⟩ := CellsKit.vals H hat.2.1 hat.2.2.1 hat.2.2.2
  have P0 := D.pre H hF
  obtain ⟨hgX, -⟩ := hAX.p
  obtain ⟨-, b1X, -⟩ := RowKit.RC.base_gh (k := k) (B := X) (more := []) rfl hgX (d := st.data)
  obtain ⟨RBX, RDI, -⟩ := regs_X
  have kk : ∀ {o n w : Nat}, o + n ≤ 2800 →
      (List.range n).all (fun i ↦ R0.dirty.all (offOk (o + 8 + i))) = true →
      (List.range n).all (fun i ↦ X.dirty.all (offOk (o + 8 + i))) = true →
      WordAt m.dmem (c.R + BitVec.ofNat 64 o) n w →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) n w := fun hon h1 h2 hw ↦
    keep_word P' rfl hAX hon h2 (keep_word P0 rfl hA1 hon h1 hw)
  have kreg : ∀ q : Reg64, X.S.reg q = some (.var q.idx) → R0.S.reg q = some (.var q.idx) →
      reg st.data q = reg m q := fun q hX h0 ↦
    ((hAX.m.regs q _ hX).trans (hAX.fixed.regs q)).trans
      ((hA1.m.regs q _ h0).trans (hA1.fixed.regs q))
  exact { M with
    modeW := kk (by decide) (by decide) (by decide) D.modeW
    fp64W := kk (by decide) (by decide) (by decide)
      (D.word H (by decide) (by decide) (by decide) H.locals.fpW)
    rbp := by rw [kreg .rbp rfl rfl, D.rbp]; exact H.regs.rbp
    c27 := ⟨RowKit.RC.At.frameWord (o := 96) (n := 8) (v := .lit 27) rfl hAX
        (by simp [X, RowKit.tagOf, RowKit.mkCut, keepW]) (x := 27) rfl (by decide),
      kk (by decide) (by decide) (by decide)
        (D.word H (by decide) (by decide) (by decide) H.locals.c27.2)⟩
    rbx := (hAX.m.regs .rbx _ RBX).trans hK.2.1
    c1W := RowKit.RC.At.frameWord (o := 112) (n := 8) (v := .var 26) rfl hAX
      (by simp [X, RowKit.tagOf, RowKit.mkCut, laneW])
      (by show (gX 26).toNat = _; rw [hK.2.2.1]; rfl) (lane_lt8 _)
    c2W := RowKit.RC.At.frameWord (o := 24) (n := 8) (v := .var 28) rfl hAX
      (by simp [X, RowKit.tagOf, RowKit.mkCut, laneW])
      (by show (gX 28).toNat = _; rw [hK.2.2.2]; rfl) (lane_lt8 _)
    r13 := by rw [kreg .r13 rfl rfl, D.r13, H.regs.r13]; exact ho2
    o3W := RowKit.RC.At.frameWord (o := 48) (n := 8) (v := .var 54) rfl hAX
      (by simp [X, RowKit.tagOf, RowKit.mkCut, keepW])
      (by show (gX 54).toNat = _; rw [hK.1]; exact FrameAddress.toNat_ofNat_lt (by omega))
      (by show o3 < 256 ^ 8; omega)
    o3Lt := ho3
    rdi := by
      refine (hAX.m.regs .rdi _ RDI).trans ?_
      show (X.envAt k gX st.data).base 1 + BitVec.ofInt 64 0 = _
      rw [b1X, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl }

/-- **`p.as_base()`'s `WildPointer`** from `W` (9938): `ExecError::new`, the error exit 10190. -/
theorem w_spec (hR : ρ.Ok) (hFl : ρ.Full) (hI : HIn ρ c.toHCtx) (hp : Placed code k) (hE : ExecErrorNewE ρ c.rt c.S) (H : OpPre c)
    (hF : DerefFrame c) (ho1 : opWord c 4 4 = o1) (hfit : CountsFit 3 c.s) (hcs : CacheSound c.s)
    (D : EntDone c o1 mode m) {g1 : Nat → BitVec 64} {st1 : MachineState}
    (hA1 : (rc0 c m).At k R0 (Q0 (rc0 c m) (c.fp + o1) o3) g1 st1) {σc : RtState} {hc : SegHdrs}
    {tbc : Option GPowHdr} (P' : (rb (rc0 c m) (c.fp + o1) st1.data σc hc tbc).Pre)
    {gW : Nat → BitVec 64} {st : MachineState}
    (hAW : (rb (rc0 c m) (c.fp + o1) st1.data σc hc tbc).At k W
      ((rb (rc0 c m) (c.fp + o1) st1.data σc hc tbc).qTag (c.fp + o1)) gW st)
    (hroom : Room ρ (RowKit.Bump.sB (copyM c.s (c.fp + o1)) (c.fp + o1)) 1 1) :
    Eventually ρ.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 10190) ∧ OpErrOut c (fw c) 1 10190 st.data) ∨ ρ.Stp st)
      st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, rW, -, -, -, -, r15W⟩ := rsp_read
  have M := mid_end H hF ho1 hfit hcs D hA1 P' (B := W) rfl rfl rW r15W
    (by simp [W, RowKit.tagOf, RowKit.mkCut, cntW]) hAW
  obtain ⟨σ1, h1, tb1, hs0, hra, hOn, hFr, hlk, hro⟩ := M.step
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi⟩ := ok_W
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + 9938) := hAW.pc
  subst hpc
  refine ErrCall.err_spec hR hFl (i := 9938) (ret := 9951) (x := 10190) (o := 528) (t := 1) hp hE H
    (by decide) (fun _ ↦ A2.dirty_fw H) M.toOpEnd hs0 hra hOn hFr hlk hro (M.hin H hI hs0 hroom) M.entry M.own M.progW
    (A2.pc_kept H M.toOpEnd) (by decide) (by decide) (by decide) (by decide) wW
    ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi⟩ (fun env d' hreg _ _ hm ↦ ?_)
    (.inr ⟨_, _, _, wWX, ok_WX⟩) fun _ ↦ trivial
  -- `WildPointer`'s tag `1`, stored by the walk at `528(%rsp)`.
  have hbw := hm.bytesAt_write (r := 0) (o := 536) (n := 4) (v := .lit 1)
    (b := c.R - 8#64) (sz := CellsKit.frameBytes + 8) (by rw [hreg]; rfl) (by decide) ok_W_tag
  show WordAt d'.dmem (c.R + BitVec.ofNat 64 528) 4 1
  refine wordAt_of_digits (by decide) fun i hi ↦ ?_
  rw [show c.R + BitVec.ofNat 64 528 = c.R - 8#64 + BitVec.ofNat 64 536 from
    (FrameAddress.sub8_add _ 536 (by decide)).symm, hbw i (by simpa using hi)]
  interval_cases i <;> rfl

/-! ## The contract -/

/-- `ReadSpec`'s end. -/
abbrev RGoal (ρ : RunCfg) (k : Nat) (c : OpCtx) (o1 o2 o3 : Nat) (mode : DerefMode) (st : MachineState) :
    Prop :=
  (st.pc = Host.addrOf (k + 5456) ∧ ∃ pAddr p s1, readE c.s c.fp o1 = .ok (pAddr, p, s1) ∧
    A2Pre c o2 o3 mode pAddr p s1 st.data) ∨
  (∃ e ∈ readErrExits, st.pc = Host.addrOf (k + e) ∧ ∃ f, readE c.s c.fp o1 = .error f ∧
    OpErrOut c (fw c) (faultTag f) e st.data) ∨ ρ.Stp st

/-- **From the copy's end** (`R0`): the rebase, `bump(a)`, `a2`'s entry or the `WildPointer`. -/
theorem tail_spec (hR : ρ.Ok) (hFl : ρ.Full) (hI : HIn ρ c.toHCtx) (hp : Placed code k) (hE : ExecErrorNewE ρ c.rt c.S) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ Arith.Reads.RC.pendGrowLabel 8 4 c.rt c.S) (H : OpPre c)
    (hF : DerefFrame c) (hat : DerefAt c o1 o2 o3 mode) (hfit : CountsFit 3 c.s) (hcs : CacheSound c.s)
    (D : EntDone c o1 mode m) (hlt : c.fp + o1 < maxCells) (B0 : (rc0 c m).BPre (c.fp + o1))
    {g1 : Nat → BitVec 64} {st1 : MachineState}
    (hA1 : (rc0 c m).At k R0 (Q0 (rc0 c m) (c.fp + o1) o3) g1 st1) (hroom : Room ρ c.s 1 2) :
    Eventually ρ.tr (RGoal ρ k c o1 o2 o3 mode) st1 := by
  obtain ⟨σc, hc, tbc, B'⟩ := rebase B0 rfl H.pending.2 hfit hA1
  have hA' := R0_at B0 hA1 B'.pre
  obtain ⟨d1, pc1⟩ := st1
  have hpc1 : pc1 = Host.addrOf (k + 5304) := hA1.pc
  subst hpc1
  have hua : c.fp + o1 + 1 ≤ (copyM c.s (c.fp + o1)).seg.used := by
    rw [copyM_used]
    exact Nat.le_max_right _ _
  refine (from_R0 (o3 := o3) (v := (c.s.read (c.fp + o1)).1) hR hFl (B'.pre.hin hI (copyM_core c.s (c.fp + o1)).1
    ((hroom.same (copyM_uses _ hlt)).mono (by decide) (by decide))) B' hp hO hG hA' ⟨rfl, rfl, rfl, rfl⟩
    rfl rfl hua).bindR fun st h ↦ ?_
  rcases h with ⟨gX, hAX, hKX, hz⟩ | ⟨gW, hAW, -, hz⟩ | hs
  · exact .done _ (.inl ⟨hAX.pc, _, _, _, readE_ok (A3.cellAt_ok hlt) hz,
      a2pre_X H hF hat hfit hcs D hA1 B'.pre hAX hKX⟩)
  · refine (w_spec hR hFl hI hp hE H hF hat.2.1 hfit hcs D hA1 B'.pre hAW
      (hroom.uses (n := 1) (k := 0) (r := 1) (j := 1) ((copyM_uses _ hlt).trans (.bump _ hlt)))).monoR fun st h ↦ ?_
    rcases h with ⟨hpc, hO'⟩ | hs
    · exact .inr (.inl ⟨10190, by decide, hpc, _, readE_wild (A3.cellAt_ok hlt) hz, hO'⟩)
    · exact .inr (.inr hs)
  · exact .done _ (.inr (.inr hs))

/-- **`read`'s contract** (`ReadSpec`), its code placed at `k`, the callees' contracts given. -/
theorem read_spec (hR : ρ.Ok) (hFl : ρ.Full) (hp : Placed code k) (hI : HIn ρ c.toHCtx) (hroom : Room ρ c.s 1 2) (hcs : CacheSound c.s) (hE : ExecErrorNewE ρ c.rt c.S) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ Arith.Reads.RC.pendGrowLabel 8 4 c.rt c.S) :
    ReadSpec ρ k c o1 o2 o3 mode := by
  intro H hF hat hfit
  refine ent_spec (R := RGoal ρ k c o1 o2 o3 mode) hp hR hFl hI hE H hat (fun hlt st' hpc D ↦ ?_)
    (fun hge st' hpc hO' ↦ .done _ (.inr (.inl ⟨9660, by decide, hpc, _,
      readE_err (A3.cellAt_err hge), hO'⟩))) (fun st' hs ↦ .done _ (.inr (.inr hs)))
  obtain ⟨m, pc⟩ := st'
  dsimp only at hpc D
  subst hpc
  have B0 : (rc0 c m).BPre (c.fp + o1) := ⟨D.pre H hF, hlt, fun j ↦ by
    show (c.s.slot j).1.count + 1 < 2 ^ 32
    have := hfit j
    omega, by show c.s.seg.nbump + 1 < 2 ^ 8; rw [H.pending.2]; decide⟩
  refine (to_R0 (o3 := o3) hR hFl (B0.pre.hin hI (.refl _) (hroom.mono (by decide) (by decide))) B0 hp hO (D.at_E H hF hat)
    (by simp only [RowKit.RC.gE]; exact xE_54 _ _)).bindR fun st1 h1 ↦ ?_
  rcases h1 with ⟨g1, hA1⟩ | hs
  · exact tail_spec hR hFl hI hp hE hO hG H hF hat hfit hcs D hlt B0 hA1 hroom
  · exact .done _ (.inr (.inr hs))

end

#guard_axioms read_spec

end ProverX64V3Clmul.Execute.SegWalk.Deref.Read
