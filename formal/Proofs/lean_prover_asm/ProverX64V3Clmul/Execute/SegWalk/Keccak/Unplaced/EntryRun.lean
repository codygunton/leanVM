module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Loop
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.LoopWalks
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Flags
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Step
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Glue
public import ProverX64V3Clmul.Pool.Fixups.Common
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the unplaced write: its entry

From the write's entry (6768) under `BaseDone`, the walk `wE` reads the flags, the base and the
lanes from the entry's machine (`entry_at`: the entry over the frame and the segment):

- the placed write's leaf, and the two leaves whose layout tests disagree, are infeasible
  (`place_bit`, `outOdd_bit`);
- the other two (the odd and the even layout) reach the loop's head with `j = 0` (`head0`): the
  cells' lanes copied to `544(%rsp)` (`laneSym_eval`), `written` (`two_bit`) and the base stored.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH wordOfN_lt toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx gE Gh)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (wordOf_add)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Trace (readCountsN)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The write's entry as a piece: the handler's context at `d`, no cell. -/
abbrev X0 (d : HCtx) : PCtx := ⟨d, 0, 0, []⟩

end

public section

/-! ## Words -/

/-- **A word's low bytes.** -/
theorem wordAt_lo {d : DataMem} {a : BitVec 64} {n n' v : Nat} (h : WordAt d a (n + n') v) :
    WordAt d a n (v % 256 ^ n) := by
  refine ⟨fun i hi ↦ h.1 i (by omega), ?_⟩
  rw [← h.2, wordOf_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (wordOfN_lt _ _ _)]

/-- `!b`'s value. -/
theorem eval_not [Kraken.Labels] {env : Env} (b : SBool) : (SBool.not b).eval env = !(b.eval env) :=
  rfl

/-- **Cell `i`'s lanes** (`i < 13`) name lanes below `25`. -/
theorem cellLanes_lt : ∀ odd : Bool, ∀ i < 13,
    ((cellLanes odd i).1.all (· < 25)) = true ∧ ((cellLanes odd i).2.all (· < 25)) = true := by
  decide

/-- **A cell's lane `hi` as the entry copies it**: the output's lane, or `0`. -/
theorem laneSym_eval [Kraken.Labels] {env : Env} {o : KeccakState}
    (hL : ∀ l (hl : l < 25), (Sym.load 0 (856 + 8 * l) 8).eval env = o[l].toBitVec)
    (odd hi : Bool) {i : Nat} (hi13 : i < 13) :
    (laneSym odd hi i).eval env =
      (if hi then (outW o odd i).c1 else (outW o odd i).c0).lane.toBitVec := by
  obtain ⟨h1, h2⟩ := cellLanes_lt odd i hi13
  have hmod : i % 13 = i := Nat.mod_eq_of_lt hi13
  have lane_get : ∀ l (hl : l < 25), (Keccak.lane o l) = o[l] := fun l hl ↦ by
    simp [Keccak.lane, Array.getD, hl]
  unfold laneSym outW cellsOfState
  simp only [hmod]
  cases hi with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases hc : (cellLanes odd i).1 with
    | none => rfl
    | some l =>
      rw [hc] at h1
      have hl : l < 25 := by simpa using h1
      show (Sym.load 0 (856 + 8 * l) 8).eval env = (K.ofLane (Keccak.lane o l)).lane.toBitVec
      rw [hL l hl, lane_get l hl]
  | true =>
    simp only [↓reduceIte] at h2 ⊢
    cases hc : (cellLanes odd i).2 with
    | none => rfl
    | some l =>
      rw [hc] at h2
      have hl : l < 25 := by simpa using h2
      show (Sym.load 0 (856 + 8 * l) 8).eval env = (K.ofLane (Keccak.lane o l)).lane.toBitVec
      rw [hL l hl, lane_get l hl]

variable [Host] {ρ : RunCfg} {k : Nat}

/-- **The write's entry is at the cut `entry`**, over the frame and the segment. -/
theorem entry_at {d : HCtx} (H : HFrame d) :
    At2 k d.m0 8 (Out d) NoH entry (fun g _ ↦ Gh (X0 d) g) (gE (X0 d))
      ⟨d.m0, Host.addrOf (k + 6768)⟩ where
  pc := rfl
  fixed := PutKit.gE_fixed (X := X0 d)
  wf := PutKit.wf_rs H rfl (PutKit.gE_gh H fun p hp ↦ by cases hp) H.frame.mapped
    (H.on.held.mapped _ List.mem_cons_self)
  m := by
    have hg : Gh (X0 d) (gE (X0 d)) := PutKit.gE_gh H fun p hp ↦ by cases hp
    obtain ⟨b0, -⟩ := PutKit.base_rs (k := k) (B := entry) (rest := []) rfl (g := gE (X0 d))
      (d := d.m0)
    rw [hg.base] at b0
    refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw ↦ by cases hw) (fun p hp ↦ by cases hp)
      (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
    simp only [entry, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show rspOf d.m0 = (entry.envAt k _ d.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · exact ((PutKit.gE_fixed (X := X0 d)).regs .r15).symm
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := PutKit.regions_rs (k := k) (B := entry) (rest := []) rfl (g := gE (X0 d))
      (d := d.m0)
    have hg : Gh (X0 d) (gE (X0 d)) := PutKit.gE_gh H fun p hp ↦ by cases hp
    rw [hg.base, hg.sa] at hreg
    have hr' : (entry.envAt k (gE (X0 d)) d.m0).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact FrameAddress.out_frame H
    · exact FrameAddress.out_seg H
  born r hr := by cases hr
  p := PutKit.gE_gh H fun p hp ↦ by cases hp

/-- **The frame's bounds**: `R` at least `8`, the frame's `2800` bytes from it not wrapping. -/
theorem frame_num {d : HCtx} (H : HFrame d) : 8 ≤ d.R.toNat ∧ d.R.toNat + 2800 ≤ 2 ^ 64 := by
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hnw : NoWrap (d.R - 8#64) 2808 := H.frame.noWrap
  unfold NoWrap at hnw
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at hnw
  omega

variable {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}

/-- The entry walk's leaf state's facts (`ok_E_regs`). -/
def ERegs (S : SState) : Prop :=
  S.reg .rcx = some (.un .trunc .W32 (.reg .rcx)) ∧ S.reg .rbx = some (.load 0 8 8) ∧
    S.reg .rbp = some (.lit 0) ∧ S.reg .r13 = some (.ptr 0 560) ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r15 = some (.var 15) ∧
    writesWithin S limE = true ∧
    (∀ b < 8, findWrite 0 (72 + b) S.mem = some (writtenS, b)) ∧
    (∀ b < 8, findWrite 0 (120 + b) S.mem = some (.un .trunc .W32 (.reg .rcx), b))

/-- **A leaf to the loop's head with `j = 0`**: the cells' lanes in the layout `odd`, the
flags' `out_odd`. -/
theorem head0 {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2}
    {flags : KeccakFlags} {lanes : KeccakState} {s : SegMem GPow} {base : Nat} {m : MachineData}
    (hOF : OfFrame c la hk ks)
    (hpl : flags.place = none) (P : Pre c mo tail b8 cap out x flags la hk ks)
    {w : List Nat × UInt64} (B : BaseDone c la hk ks lanes out w s base m)
    {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr} {hk' : VecHdr}
    (W : MidW c la hk ks lanes s σ1 h1 tb1 hk' m)
    (hA : At2 k m 8 (Out (RowKit.pctx c σ1 h1 s tb1 m)) NoH entry
      (fun g _ ↦ Gh (X0 (RowKit.pctx c σ1 h1 s tb1 m)) g)
      (gE (X0 (RowKit.pctx c σ1 h1 s tb1 m))) ⟨m, Host.addrOf (k + 6768)⟩)
    {S : SState} {st' : MachineState}
    (hm : Match (entry.envAt k (gE (X0 (RowKit.pctx c σ1 h1 s tb1 m))) m) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + 7336)) (hR : ERegs S) {odd : Bool}
    (hcells : ((List.range 13).all fun i ↦ (List.range 8).all fun b ↦
      findWrite 0 (552 + 16 * i + b) S.mem == some (laneSym odd false i, b) &&
      findWrite 0 (560 + 16 * i + b) S.mem == some (laneSym odd true i, b)) = true)
    (hodd : flags.outOdd = odd) :
    HeadAt k c la hk ks lanes flags w base s 0 st' := by
  have M : MidL c la hk ks lanes s m := B.toMidL
  have H := MidW.hframe M W
  obtain ⟨rcx, rbx, rbp, r13, rsp, r15, hwl, w72, w120⟩ := hR
  have hg : Gh (X0 (RowKit.pctx c σ1 h1 s tb1 m)) (gE (X0 (RowKit.pctx c σ1 h1 s tb1 m))) :=
    PutKit.gE_gh H fun p hp ↦ by cases hp
  set E := entry.envAt k (gE (X0 (RowKit.pctx c σ1 h1 s tb1 m))) m with hE
  have hreg : E.regions = [(c.R - 8#64, 2808), (c.sa, 272)] := by
    have := PutKit.regions_rs (k := k) (B := entry) (rest := []) rfl
      (g := gE (X0 (RowKit.pctx c σ1 h1 s tb1 m))) (d := m)
    rw [hg.base, hg.sa] at this
    exact this
  have hb0 : E.base 0 = c.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hr0 : E.regions[0]? = some (c.R - 8#64, 2808) := by rw [hreg]; rfl
  have hN := frame_num H
  have ld : ∀ {o n v : Nat}, WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v →
      (Sym.load 0 (o + 8) n).eval E = BitVec.ofNat 64 v := fun h ↦
    Arith.Put.load_word hb0 (FrameAddress.frameW h)
  -- A word the leaf wrote, in region 0 from `off`.
  have wr : ∀ {off : Nat} {v : Sym} {xv : Nat}, off + 8 ≤ 2808 →
      (∀ b < 8, findWrite 0 (off + b) S.mem = some (v, b)) → v.eval E = BitVec.ofNat 64 xv →
      xv < 256 ^ 8 → WordAt st'.data.dmem (c.R - 8#64 + BitVec.ofNat 64 off) 8 xv :=
    fun hle hw hv hx ↦ Pool.Fixups.wordAt_of_write hm hr0 hle hw hv hx (by decide)
  have addr : ∀ o : Nat, c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.R + BitVec.ofNat 64 o := fun o ↦ by
    rw [BitVec.ofNat_add]
    ring
  have hrsp : rspOf st'.data = c.R := by
    show st'.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ rsp]
    show E.base 0 + BitVec.ofInt 64 8 = c.R
    rw [hb0]
    exact BitVec.sub_add_cancel _ _
  -- The row's words.
  have hN' : 8 ≤ c.R.toNat ∧ c.R.toNat + 2800 ≤ 2 ^ 64 := hN
  have hkept : ∀ o, (1792 ≤ o ∧ o < 1800) ∨ (2112 ≤ o ∧ o < 2232) →
      st'.data.dmem.get? (c.R + BitVec.ofNat 64 o) = m.dmem.get? (c.R + BitVec.ofNat 64 o) :=
    fun o ho ↦ hm.sameOutside_within hA.wf hwl _ fun ⟨q, hq, b, sz, hbq, h1, h2⟩ ↦ by
      have hq' : ∀ q ∈ limE, q.1 = 0 ∧ q.2.2 ≤ 1408 := by decide
      obtain ⟨h0, hle⟩ := hq' q hq
      rw [h0, hr0] at hbq
      obtain ⟨rfl, rfl⟩ := Option.some.inj hbq |> Prod.mk.inj
      rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) hN'.1,
        ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by have := hN'.2; omega)] at h2
      have := hN'.1
      omega
  -- The flags.
  have hF := B.flagsW
  have l1084 : (Sym.load 0 1084 1).eval E = BitVec.ofNat 64 (opWord c 4 4 / 2 ^ 8 % 256 ^ 1) :=
    ld (wordAt_lo (n := 1) (n' := 3) hF.w1076)
  have eTwo := bit0_eval (env := E) l1084
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 256 ^ 1), two_bit P.op] at eTwo
  have hwr : writtenS.eval E = BitVec.ofNat 64 flags.written := by
    show (if (SBool.not _).eval E then _ else _) = _
    rw [eval_not, eTwo]
    simp only [KeccakFlagBits.written, hpl]
    cases flags.two <;> rfl
  -- The lanes.
  have hL : ∀ l (hl : l < 25), (Sym.load 0 (856 + 8 * l) 8).eval E =
      ((keccakF1600 lanes)[l]).toBitVec := fun l hl ↦ by
    have := ld (B.lanesW l hl)
    rw [show 848 + 8 * l + 8 = 856 + 8 * l by omega] at this
    rw [this, Arith.Put.lane_eval]
  have hbase : base < 2 ^ 32 := by
    have := B.baseLt
    unfold maxCells at this
    omega
  have hrcx : (Sym.un .trunc .W32 (.reg .rcx)).eval E = BitVec.ofNat 64 base :=
    PutKit.trunc_eval (e := .reg .rcx) (by
      show reg m .rcx = _
      exact BitVec.eq_of_toNat_eq (by rw [B.rcx, toNat_ofNat_lt (by omega)])) hbase
  refine
    { pc := hpc
      mid := hOF lanes s m st'.data M (hm.kept_ro hA.wf)
        ((hm.sameOutside_within hA.wf hwl).mono fun p hp ↦ lim_fw hr0 hN (by decide) hp)
        hrsp (hm.df.trans M.df) ((hm.regs .r15 _ r15).trans (hA.fixed.regs .r15))
      rbp := hm.regs .rbp _ rbp
      r13 := ?_
      rcx := (hm.regs .rcx _ rcx).trans hrcx
      rbx := ?_
      writtenW := ?_
      baseW := ?_
      cellsW := ?_
      room := by have := B.baseLt; omega
      wLen := B.rowW.len
      cnts := by
        rw [List.range_zero, List.map_nil, readCountsN, List.append_nil]
        exact B.rowW.cnts.agree fun o h1 h2 ↦ hkept o (.inr ⟨h1, h2⟩)
      fillW := B.rowW.fill.of_agree fun i hi ↦ by
        rw [show (1792#64 : BitVec 64) = BitVec.ofNat 64 1792 from rfl, BitVec.add_assoc,
          ← BitVec.ofNat_add]
        exact hkept _ (.inl ⟨by omega, by omega⟩) }
  · refine (hm.regs .r13 _ r13).trans ?_
    show E.base 0 + BitVec.ofInt 64 560 = _
    rw [hb0, show BitVec.ofInt 64 560 = 552#64 + 8#64 from rfl]
    show _ = c.R + 552#64
    ring
  · refine (hm.regs .rbx _ rbx).trans ?_
    have hw0 : WordAt m.dmem (c.R + BitVec.ofNat 64 0) 8 c.sa.toNat := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact M.segW
    rw [ld hw0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · have := wr (off := 72) (by decide) w72 hwr (by
      simp only [KeccakFlagBits.written, hpl]; split <;> decide)
    rwa [addr 64] at this
  · have := wr (off := 120) (by decide) w120 hrcx (by
      have : base < 2 ^ 64 := by omega
      exact this)
    rwa [addr 112] at this
  · intro i hi
    have hc := List.all_eq_true.1 (List.all_eq_true.1 hcells i (List.mem_range.2 hi))
    have hw : ∀ (hi' : Bool), ∀ b < 8,
        findWrite 0 ((if hi' then 560 else 552) + 16 * i + b) S.mem =
          some (laneSym odd hi' i, b) := fun hi' b hb ↦ by
      have := hc b (List.mem_range.2 hb)
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      cases hi'
      · exact this.1
      · exact this.2
    have hlo := wr (off := 552 + 16 * i) (by omega) (hw false)
      ((laneSym_eval hL odd false hi).trans (Arith.Put.lane_eval _).symm) (UInt64.toNat_lt _)
    have hhi := wr (off := 560 + 16 * i) (by omega) (hw true)
      ((laneSym_eval hL odd true hi).trans (Arith.Put.lane_eval _).symm) (UInt64.toNat_lt _)
    rw [show 552 + 16 * i = 544 + 16 * i + 8 by omega, addr] at hlo
    rw [show 560 + 16 * i = 552 + 16 * i + 8 by omega, addr] at hhi
    rw [hodd]
    exact ⟨hlo, hhi⟩

variable {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}

/-- **From the write's entry** (6768) to the loop's head at `j = 0`, or a stop entry. -/
theorem entry_head (hp : KOn ρ k c la) (hOF : OfFrame c la hk ks) : EntryOk ρ k c la hk ks := by
  intro mo tail b8 cap out x flags lanes w s base m hpl P B hrm
  have M : MidL c la hk ks lanes s m := B.toMidL
  obtain ⟨σ1, h1, tb1, hk', W⟩ := MidL.witness M
  have H := MidW.hframe M W
  have hU := hp.later P.readsOff W.1 M.ranges (hrm.mono le_rfl (by decide))
  have hA := entry_at (k := k) H
  have hg : Gh (X0 (RowKit.pctx c σ1 h1 s tb1 m)) (gE (X0 (RowKit.pctx c σ1 h1 s tb1 m))) :=
    PutKit.gE_gh H fun p hp ↦ by cases hp
  set E := entry.envAt k (gE (X0 (RowKit.pctx c σ1 h1 s tb1 m))) m with hE
  have hb0 : E.base 0 = c.R - 8#64 := by
    rw [hE, (PutKit.base_rs (k := k) (B := entry) (rest := []) rfl).1]
    exact hg.base
  have ld : ∀ {o n v : Nat}, WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v →
      (Sym.load 0 (o + 8) n).eval E = BitVec.ofNat 64 v := fun h ↦
    Arith.Put.load_word hb0 (FrameAddress.frameW h)
  -- The flags' words.
  have hF := B.flagsW
  have ho1 : opWord c 1 4 < 256 ^ 4 := wordOfN_lt _ _ _
  have l1320_8 : (Sym.load 0 1320 8).eval E = BitVec.ofNat 64 (opWord c 1 4) := ld hF.w1312
  have l1320_4 : (Sym.load 0 1320 4).eval E = BitVec.ofNat 64 (opWord c 1 4) := by
    have := ld (wordAt_lo (n := 4) (n' := 4) hF.w1312)
    rwa [Nat.mod_eq_of_lt ho1] at this
  have l1088 : (Sym.load 0 1088 1).eval E = BitVec.ofNat 64 (opWord c 4 4 / 2 ^ 16 % 256 ^ 1) :=
    ld (wordAt_lo (n := 1) (n' := 3) hF.w1080)
  have l1084 : (Sym.load 0 1084 1).eval E = BitVec.ofNat 64 (opWord c 4 4 / 2 ^ 8 % 256 ^ 1) :=
    ld (wordAt_lo (n := 1) (n' := 3) hF.w1076)
  have hm2 : ∀ q : Nat, q % 256 ^ 1 % 2 = q % 2 := fun q ↦
    Nat.mod_mod_of_dvd q (by decide)
  -- The tests.
  have eOdd4 := bit8_eval (env := E) l1320_4
  have eOdd8 := bit8_eval (env := E) l1320_8
  have ePl := bit0_eval (env := E) l1088
  rw [hm2, place_bit P.op, hpl] at ePl
  have hodd : opWord c 1 4 / 2 ^ 8 % 2 = flags.outOdd.toNat := outOdd_bit P.op
  obtain ⟨rS1, rS2⟩ : ERegs wE.S1 ∧ ERegs wE.S2 :=
    ⟨ok_E_regs wE.S1 (by simp), ok_E_regs wE.S2 (by simp)⟩
  refine hU.walk hA (PutKit.cut_rs (X := X0 (RowKit.pctx c σ1 h1 s tb1 m)) hU.ok hU.hin rfl hg.base hg.sa _) wE ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hcd, hpc⟩ := hl <;> change CondsOk E _ at hcd <;>
    simp only [CondsOk, AllOf, eval_not, eOdd4, eOdd8, ePl, Option.isSome_none, Bool.toNat_false,
      decide_true, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not,
      Bool.not_true, Bool.not_false, and_true, and_not_self_iff, not_and_self_iff,
      Bool.true_eq_false] at hcd
  · exact .done _ (.inl (head0 hOF hpl P B W hA hm hpc rS1 ok_E_cells.1 (by
      cases ho : flags.outOdd
      · rw [ho] at hodd; exact absurd hodd hcd.1
      · rfl)))
  · exact .done _ (.inl (head0 hOF hpl P B W hA hm hpc rS2 ok_E_cells.2 (by
      cases ho : flags.outOdd
      · rfl
      · rw [ho] at hodd
        exact absurd hcd.1 fun h ↦ by
          rw [show (256 : Nat) = 2 ^ 8 from rfl, hodd] at h
          exact absurd h (by decide))))

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
