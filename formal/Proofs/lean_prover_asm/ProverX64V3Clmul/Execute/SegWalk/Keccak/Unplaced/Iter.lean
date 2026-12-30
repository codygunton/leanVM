module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Uses
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.Iter
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Counts
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Bump
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.PutDone
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Err
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Ends
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Call
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the unplaced write: an iteration

From the loop's head after `j` writes (`HeadAt`, `MidL` at `wrun … j`), as the placed write's
(`Placed.Put.Iter`, `Placed.Put.Run`) with no temporary block:

- `put(base + j, outW j)` to `exit` (`put_run`), the placed write's state `PAt` carried across the
  piece (`exit_facts`: `PAt.of_step`, `wp_mid`, `keep_at`), the kept bytes (`KeptO`) kept
  (`put_keep`); the cell past `2^28` to the error exit (`err_goal`);
- `bump(base + j)` (`to_tag`) from `RowKit`'s piece over `PAt` (`loc_of`), `PAt` across it
  (`tag_facts`);
- the tag walk (`ok_G`, `tag_leaf`): the old count to `2180 + 4 j` (`PAt.of_writes`), to the
  head after `j + 1` writes or, all `written` done, to the row (8143) with `RowPre` and the model's
  write (`unplaced_run`);
- `iter_ok`: `IterOk`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC rs0)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx gE Gh PF PN PX AtP WP)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (maxCells keccakWriteS)
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Trace (readCountsN)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed (PAt)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow} {tb1 : Option GPowHdr}
  {m : MachineData}

/-- **The placed write's state with no temporary block is `MidL`'s step at its witnesses.** -/
theorem midW_of (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' [] m) :
    MidW c la hk ks lanes s σ1 h1 tb1 hk' m :=
  ⟨by simpa only [List.append_nil] using M.step, M.rows, M.on, M.frame, M.lookups, M.rowsOff,
    M.lanes, by simpa only [List.append_nil] using M.live, M.lanesRows,
    fun b hb ↦ ⟨M.off.frame b (List.mem_append_left _ hb),
      M.off.stack b (List.mem_append_left _ hb), M.off.seg b (List.mem_append_left _ hb),
      M.off.empty b (List.mem_append_left _ hb)⟩,
    fun b hb ↦ M.off.table b (List.mem_append_left _ hb),
    fun p ⟨b, hb, hp⟩ ↦ M.off.notOwned p ⟨b, List.mem_append_left _ (by
      rw [List.mem_singleton.1 hb]; exact List.mem_cons_self), hp⟩⟩

omit [Host] in
theorem lt256 {y : Nat} (h : y < 2 ^ 32) : y < 256 ^ 8 := lt_of_lt_of_le h (by norm_num)

/-! ## `put`'s end to `PAt` -/

variable {flags : KeccakFlags} {base j : Nat} {sj : SegMem GPow}

/-- **After `put`**: `PAt` at the machine `sj.put t v`, the loop's words, the registers the bump
reads; the kept bytes (`KeptO`) kept. -/
theorem exit_facts (A : PAt c la hk ks lanes σ1 h1 sj tb1 hk' [] m) {X : PCtx}
    (hX : X = XI c σ1 h1 sj tb1 m lanes flags base j) (ht : base + j < 2 ^ 28)
    (hw : flags.written ≤ 13) {g : Nat → BitVec 64} {st : MachineState}
    (hE : At2 k X.d.m0 8 (Out X.d) NoH exit (PX X fr) g st) :
    ∃ σ2 h2 tb2, PAt c la hk ks lanes σ2 h2
        (sj.put (base + j) (outW (keccakF1600 lanes) flags.outOdd j)) tb2 hk' [] st.data ∧
      BumpW c (base + j) base flags.written st.data.dmem ∧
      reg st.data .r13 = c.R + BitVec.ofNat 64 (552 + 16 * j) ∧
      reg st.data .rbp = BitVec.ofNat 64 j ∧ reg st.data .rbx = BitVec.ofNat 64 (base + j) ∧
      ∀ o, KeptO o → st.data.dmem.get? (c.R + BitVec.ofNat 64 o) =
        m.dmem.get? (c.R + BitVec.ofNat 64 o) := by
  subst hX
  set X := XI c σ1 h1 sj tb1 m lanes flags base j with hXd
  have H : HFrame X.d := MidW.hframe A.toMidL (midW_of A)
  have hXt : X.t = base + j := rfl
  have hWd : ∀ p, WP X fr p → X.d.W p := fun p hp ↦ by
    rcases hp with h | h | ⟨q, hq, hin⟩
    · exact .inl h
    · exact .inr (PutKit.slot_frame H h)
    · exact .inr (PutKit.frIn_of H (fr := fr) (by decide) q hq p hin)
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, -⟩ := hE.p
  obtain ⟨h50, h51, h52⟩ := loopGh (X := X) rfl hg
  have hfr : ∀ q ∈ fr, 0 < q.2 ∧ q.1 + q.2 ≤ 2800 ∧
      (q.1 + q.2 ≤ 1152 ∨ (1312 ≤ q.1 ∧ q.1 + q.2 ≤ 1424) ∨ 1456 ≤ q.1) := by decide
  have hWm : ∀ p, WP X fr p → scratchRet c.m0 (c.S + 8) p ∨
      (InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ ¬ rowsArea c.R p) :=
    fun p hp ↦ wp_mid H rfl rfl A.entry.1 hfr hp
  obtain ⟨b0, b1⟩ := PutKit.base_rs (k := k) (B := exit) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base] at b0
  rw [hg.sa] at b1
  have hreg := PutKit.regions_rs (k := k) (B := exit) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have hN : 8 ≤ c.R.toNat ∧ c.R.toNat + 2800 ≤ 2 ^ 64 := frame_num (d := X.d) H
  have hrsp : rspOf st.data = c.R := by
    show st.data.regs.get64 .rsp = _
    rw [hE.m.regs .rsp _ rfl]
    show (exit.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [b0]; exact BitVec.sub_add_cancel _ _
  -- a word of the cut, at the frame's `o`
  have fw' : ∀ {o n : Nat} {v : Sym} {x : Nat}, (⟨0, o + 8, n, v⟩ : Write) ∈ exit.words →
      (v.eval (exit.envAt k g st.data)).toNat = x → x < 256 ^ n →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) n x := fun hw hx hxn ↦ by
    have := PutKit.cut_word hE hw hx hxn
    rwa [b0, unframe] at this
  have hsegW : WordAt st.data.dmem c.R 8 c.sa.toNat := by
    have := fw' (o := 0) (n := 8) (v := .ptr 1 0) (by decide) (by
      show ((exit.envAt k g st.data).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl)
      (lt_of_lt_of_eq c.sa.isLt (by norm_num))
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have M1 := A.of_step hs hWm
    (fun p hp ↦ ProverX64V3Clmul.Execute.SegWalk.W_ro H (hWd p hp))
    (ProverAsm.Model.Segments.SegMem.put_own _ _ _) (ProverAsm.Model.Segments.SegMem.put_ranges _ _ _)
    (ProverAsm.Model.Segments.SegMem.put_rows _ _ _) hrsp hdf
    ((hE.m.regs .r15 _ rfl).trans (hE.fixed.regs .r15))
    (keep_at H rfl (B := exit) (rest := []) rfl hE hg (by decide)) hsegW
  refine ⟨σ2, h2, tb2, M1, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun o ho ↦ ?_⟩
  · exact fw' (o := 32) (v := .var 33) (by decide)
      (by show (g 33).toNat = _; rw [hg.t, hXt]; exact toNat_ofNat_lt (by omega)) (lt256 (by omega))
  · refine fw' (o := 24) (v := .bin .add .W64 (.var 33) (.lit 1))
      (by decide) ?_ (lt256 (by omega))
    show (BinOp.apply .add .W64 (g 33) (BitVec.ofNat 64 1)).toNat = _
    rw [hg.t, hXt]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega
  · exact fw' (o := 64) (v := .var 52) (by decide)
      (by show (g 52).toNat = _; rw [h52]; exact toNat_ofNat_lt (by omega)) (lt256 (by omega))
  · exact fw' (o := 112) (v := .var 51) (by decide)
      (by show (g 51).toNat = _; rw [h51]; exact toNat_ofNat_lt (by omega)) (lt256 (by omega))
  · show st.data.regs.get64 .r13 = _
    rw [hE.m.regs .r13 _ rfl]
    exact r13_eval b0 h50
  · show st.data.regs.get64 .rbp = _
    rw [hE.m.regs .rbp _ rfl]
    exact h50
  · show st.data.regs.get64 .rbx = _
    rw [hE.m.regs .rbx _ rfl]
    exact hg.t.trans (by rw [hXt])
  · exact put_keep H hE (kept_inFrame hN ho)
      (kept_not_lim (by rw [hreg]; rfl) (by rw [hreg]; rfl) hN
        (H.frame.seg _ List.mem_cons_self) (by decide) ho)

/-! ## The bump's end to `PAt` -/

variable {r : RC}

/-- **A dirty frame byte at a tag cut is `fw`'s.** -/
theorem tag_fw (P : r.Loc) (H : OpPre r.c) {T0 : Cut2} (hrs : T0.rs = rs0 ++ [])
    (hd : T0.dirty = RowKit.kitDirty) {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData}
    {p : BitVec 64} (hf : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p)
    (hp : InLim (T0.envAt k g d) T0.dirty p) : fw r.c p := by
  have HF := H.toHFrame
  obtain ⟨h0, h1, -, -, -⟩ := RC.env_gh (k := k) (B := T0) (more := []) hrs hg (d := d)
  obtain ⟨h8, e8, htop⟩ := RC.frame_nums P
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := hp
  have fwr : ∀ {o n : Nat}, (o, n) ∈ fwOffs → 0 < n → o + n ≤ 2800 →
      r.c.R.toNat + o ≤ p.toNat → p.toNat < r.c.R.toNat + o + n → fw r.c p :=
    fun hm hn hle h1' h2' ↦ .inr ⟨_, hm, by
      obtain ⟨hnw, he, -⟩ := Arith.frame_range HF hn hle
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, he]; exact ⟨h1', h2'⟩⟩
  rw [hd] at hq
  simp only [RowKit.kitDirty, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only at hb hlo hhi
  all_goals try
    rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [e8] at hlo hhi
  · refine .inl ?_
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8]
    omega
  · exact fwr (o := 48) (n := 24) (by simp [fwOffs]) (by decide) (by decide) (by omega) (by omega)
  · exact fwr (o := 96) (n := 24) (by simp [fwOffs]) (by decide) (by decide) (by omega) (by omega)
  · exact fwr (o := 184) (n := 280) (by simp [fwOffs]) (by decide) (by decide) (by omega)
      (by omega)
  · rw [h1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnwS : NoWrap r.c.sa 272 := P.on.held.disj.1 _ List.mem_cons_self
    exact absurd ((ProverX64V3Clmul.Runtime.inRange_iff hnwS).2 ⟨by omega, by omega⟩)
      (not_inRange_of_apart' P.fr.noWrap hnwS (P.fr.seg _ List.mem_cons_self) hf)

/-- **At `tagCut`**: `PAt` at the machine `(s.bump t).2`, the loop's words (from the loop's ghosts
kept, `KeepL`), the kept bytes (`KeptO`) kept. -/
theorem tag_facts (Pre0 : OpPre c) (Fr : Frame c la) (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' [] m)
    {t j base written : Nat} (hb : base < 2 ^ 32) (hw : written < 2 ^ 32) {g' : Nat → BitVec 64}
    {st : MachineState} (hA : (rc c s m σ1 h1 tb1).At k tagCut ((rc c s m σ1 h1 tb1).qTag t) g' st)
    (hK : KeepL ((rc c s m σ1 h1 tb1).gE (xU t j base written)) g') :
    ∃ σ3 h3 tb3, PAt c la hk ks lanes σ3 h3 (s.bump t).2 tb3 hk' [] st.data ∧
      WordAt st.data.dmem (c.R + 64#64) 8 written ∧ WordAt st.data.dmem (c.R + 112#64) 8 base ∧
      ∀ o, KeptO o → st.data.dmem.get? (c.R + BitVec.ofNat 64 o) =
        m.dmem.get? (c.R + BitVec.ofNat 64 o) := by
  set r := rc c s m σ1 h1 tb1 with hr
  have P : r.Loc := loc_of Pre0 Fr M
  obtain ⟨hg, hdf, -, σ3, h3, tb3, hS, -⟩ := hA.p
  obtain ⟨-, b1, -⟩ := RC.base_gh (k := k) (B := tagCut) (more := []) rfl hg (d := st.data)
  obtain ⟨h0, h1', -, -, -⟩ := RC.env_gh (k := k) (B := tagCut) (more := []) rfl hg
    (d := st.data)
  obtain ⟨-, -, -, -, -, -, -, rT, r15T⟩ := rsp_bump
  have hrspd : rspOf st.data = c.R := RC.rsp_at (A := tagCut) (more := []) rfl rT hA
  obtain ⟨h8, -, htop⟩ := RC.frame_nums P
  have hfw : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      st.data.dmem.get? p = m.dmem.get? p := fun p hp hn ↦
    rc_keep P hA hp fun h ↦ hn (tag_fw P Pre0 (T0 := tagCut) rfl rfl hg hp h)
  have fword : ∀ {o n : Nat} {v : Sym} {y : Nat}, (⟨0, o + 8, n, v⟩ : Write) ∈ tagCut.words →
      (v.eval (tagCut.envAt k g' st.data)).toNat = y → y < 256 ^ n →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) n y := fun hw hy hyn ↦
    RowKit.RC.At.frameWord (more := []) rfl hA hw hy hyn
  have hsegW : WordAt st.data.dmem c.R 8 c.sa.toNat := by
    have := fword (o := 0) (n := 8) (v := .ptr 1 0)
      (by simp [tagCut, RowKit.tagOf, RowKit.mkCut, RowKit.baseWords]) (by
      show ((tagCut.envAt k g' st.data).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
      (lt_of_lt_of_eq c.sa.isLt (by norm_num))
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have M3 := M.of_step hS.step
    (fun p hp ↦ hp.elim (fun h ↦ .inl ((Placed.scratchRet_congr (M.rsp.trans M.entry.1.symm)).1 h))
      .inr)
    (fun p hp ↦ P.W_ro hp) (ProverAsm.Model.Segments.SegMem.bump_grows _ _).1 (ProverAsm.Model.Segments.SegMem.bump_ranges _ _)
    (RowKit.bump_rows _ _) hrspd hdf ((hA.m.regs .r15 _ r15T).trans (hA.fixed.regs .r15)) hfw
    hsegW
  refine ⟨σ3, h3, tb3, M3, ?_, ?_, fun o ho ↦ ?_⟩
  · exact fword (o := 64) (v := .var 52) (by simp [tagCut, RowKit.tagOf, RowKit.mkCut, bWords])
      (by show (g' 52).toNat = _; rw [hK 52 (by decide)]; exact toNat_ofNat_lt (by omega))
      (lt256 hw)
  · exact fword (o := 112) (v := .var 51) (by simp [tagCut, RowKit.tagOf, RowKit.mkCut, bWords])
      (by show (g' 51).toNat = _; rw [hK 51 (by decide)]; exact toNat_ofNat_lt (by omega))
      (lt256 hb)
  · exact rc_keep P hA (kept_inFrame ⟨h8, htop⟩ ho)
      (kept_not_lim h0 h1' ⟨h8, htop⟩ (P.fr.seg _ List.mem_cons_self) (by decide) ho)

/-! ## The tag walk -/

/-- **A tag walk's leaf**: the old count stored at `2180 + 4 j` (and, to the row, `2080` to
`2112` zeroed); `PAt`, the loop's words and the output cells' lanes kept; the next iteration's
registers. -/
theorem tag_leaf (hrc : r.c = c) {g : Nat → BitVec 64} {st st' : MachineState}
    {Q : (Nat → BitVec 64) → MachineData → Prop} (hA : r.At k tagCut Q g st) (hj : j < 13)
    (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' [] st.data) (hg : r.Gh g) {S : SState}
    (hm : Match (tagCut.envAt k g st.data) S st'.data) (hok : TagLeafOk j S = true) {cnt : Nat}
    (h90 : g 90 = BitVec.ofNat 64 cnt) (hcnt : cnt < 2 ^ 32)
    (h50 : g 50 = BitVec.ofNat 64 j) (h51 : g 51 = BitVec.ofNat 64 base)
    (hr15m : reg r.m .r15 = reg st.data .r15) {written : Nat} {o : KeccakState} {odd : Bool}
    (hWr : WordAt st.data.dmem (c.R + 64#64) 8 written)
    (hBa : WordAt st.data.dmem (c.R + 112#64) 8 base) (hC : CellsW c o odd st.data.dmem) :
    PAt c la hk ks lanes σ1 h1 s tb1 hk' [] st'.data ∧
      WordAt st'.data.dmem (c.R + 64#64) 8 written ∧
      WordAt st'.data.dmem (c.R + 112#64) 8 base ∧ CellsW c o odd st'.data.dmem ∧
      reg st'.data .rcx = BitVec.ofNat 64 base ∧
      reg st'.data .r13 = c.R + BitVec.ofNat 64 (552 + 16 * (j + 1)) ∧
      reg st'.data .rbp = BitVec.ofNat 64 (j + 1) ∧ reg st'.data .rbx = c.sa ∧
      WordAt st'.data.dmem (c.R + BitVec.ofNat 64 (2112 + 4 * (17 + j))) 4 cnt ∧
      ∀ o, KeptO o → o < 2112 + 4 * (17 + j) ∨ 2116 + 4 * (17 + j) ≤ o →
        st'.data.dmem.get? (c.R + BitVec.ofNat 64 o) =
          st.data.dmem.get? (c.R + BitVec.ofNat 64 o) := by
  subst hrc
  simp only [TagLeafOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hwl, hrcx⟩, hr13⟩, hrbp⟩, hrbx⟩, hrsp⟩, hr15⟩, hc4⟩ := hok
  obtain ⟨h0, h1', -, -, -⟩ := RC.env_gh (r := r) (k := k) (B := tagCut) (more := []) rfl hg
    (d := st.data)
  have hN : 8 ≤ r.c.R.toNat ∧ r.c.R.toNat + 2800 ≤ 2 ^ 64 :=
    frame_num (d := Placed.zAt r.c σ1 h1 s tb1 st.data) M.hframe
  have hb0 : (tagCut.envAt k g st.data).base 0 = r.c.R - 8#64 := Env.base_eq h0
  have hsoJ := hm.sameOutside_within hA.wf hwl
  have hso := hsoJ.mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦
    show InLim (tagCut.envAt k g st.data) limG p by
      simp only [limJ, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> dsimp only at hb h1 h2
      · exact ⟨(0, 2088, 2120), by simp [limG], b, sz, hb, h1, h2⟩
      · exact ⟨(0, 2188, 2240), by simp [limG], b, sz, hb, by dsimp only; omega,
          by dsimp only; omega⟩
  have hk := hm.kept_ro hA.wf
  have hX : ∀ p, InLim (tagCut.envAt k g st.data) limG p → Placed.OwnW r.c [] p := fun p hp ↦
    .inl (lim_fw h0 hN (by decide) hp)
  have hrsp' : rspOf st'.data = r.c.R := by
    show st'.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (tagCut.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [hb0]; exact BitVec.sub_add_cancel _ _
  have keepW : ∀ {o n v : Nat}, o + n ≤ 2800 →
      (limG.all (fun q ↦ q.1 == 0 && (decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1))) =
        true) →
      WordAt st.data.dmem (r.c.R + BitVec.ofNat 64 o) n v →
      WordAt st'.data.dmem (r.c.R + BitVec.ofNat 64 o) n v := fun hon hoff h ↦
    word_off_lim h0 hN hso hon hoff h
  have hsegW : WordAt st'.data.dmem r.c.R 8 r.c.sa.toNat := by
    have := keepW (o := 0) (n := 8) (v := r.c.sa.toNat) (by decide) (by decide)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact M.segW)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  refine ⟨M.of_writes hk hso hX hrsp' (hm.df.trans M.df) ?_ hsegW,
    keepW (by decide) (by decide) hWr, keepW (by decide) (by decide) hBa,
    CellsW.agree hC fun i hi ↦ hso _ (cells_not_lim h0 h1' hN
      (M.frame.seg _ List.mem_cons_self) (by decide) hi), ?_, ?_, ?_, ?_, ?_, fun o ho hoff ↦ ?_⟩
  · exact ((hm.regs .r15 _ hr15).trans (hA.fixed.regs .r15)).trans hr15m
  · show st'.data.regs.get64 .rcx = _
    rw [hm.regs .rcx _ hrcx]
    exact h51
  · show st'.data.regs.get64 .r13 = _
    rw [hm.regs .r13 _ hr13]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (r13S.eval (tagCut.envAt k g st.data)) = _
    rw [r13_eval hb0 h50]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [show 552 + 16 * (j + 1) = 552 + 16 * j + 16 by ring, BitVec.ofNat_add (552 + 16 * j)]
    ring
  · show st'.data.regs.get64 .rbp = _
    rw [hm.regs .rbp _ hrbp]
    rfl
  · show st'.data.regs.get64 .rbx = _
    rw [hm.regs .rbx _ hrbx]
    show (tagCut.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h1', show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · refine leaf_word hm h0 (by omega) (fun b hb ↦ ?_) (v := .un .trunc .W32 (.var 90)) ?_
      (lt_of_lt_of_eq hcnt (by norm_num))
    · have := List.all_eq_true.1 hc4 b (List.mem_range.2 hb)
      rw [show 2112 + 4 * (17 + j) + 8 + b = 2188 + 4 * j + b by omega]
      exact beq_iff_eq.1 this
    · show (UnOp.apply .trunc .W32 (g 90)).toNat = _
      rw [h90, RowKit.trunc32 hcnt, toNat_ofNat_lt (by omega)]
  · refine hsoJ _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
    unfold KeptO at ho
    have e8 : (r.c.R - 8#64).toNat = r.c.R.toNat - 8 :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) hN.1
    have eo : (r.c.R + BitVec.ofNat 64 o).toNat = r.c.R.toNat + o :=
      ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by have := hN.2; omega)
    have := hN.1
    simp only [limJ, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> dsimp only at hb h1 h2 <;> rw [h0] at hb <;>
      obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj <;> rw [e8, eo] at h1 h2 <;> omega

/-! ## An iteration -/

/-- **An iteration** (`IterOk`): from the head after `j` writes, `put(base + j, outW j)`,
`bump(base + j)` and the tag walk to the head after `j + 1` or, all `written` done, the row; the
cell past `2^28` to the error exit 10166; or a stop entry. -/
theorem iter_ok (hp : KOn ρ k c la) (Cl : SegKeccakCallees ρ c.rt c.S) (hOF : OfFrame c la hk ks) :
    IterOk ρ k c la hk ks := by
  intro mo tail b8 cap out x flags lanes w s base hpl P sd hfit hnb hrm j hj st Hd
  set sj := wrun base (outW (keccakF1600 lanes) flags.outOdd) s j with hsj
  have H0 := P.toOpPre
  have hw13 := (written_le hpl).2
  have hj13 : j < 13 := by omega
  have hroom := Hd.room
  have hmc : maxCells = 268435456 := rfl
  obtain ⟨σ1, h1, tb1, hk', A⟩ := Placed.PAt.ofMidL P Hd.mid
  have hbj : base + j ≤ maxCells := by omega
  have hrj : Room ρ sj 1 1 :=
    (hrm.mono le_rfl (by omega : 1 + j ≤ 14)).uses (n := 1) (k := 0) (r := 1) (j := j) (wrun_uses s _ hbj)
  have hU1 := hp.later P.readsOff A.step A.ranges hrj
  refine (put_run Cl hOF hpl hj Hd (midW_of A) hU1 (paged_X sd rfl Hd.mid.own)).bindR
    fun st1 h ↦ ?_
  rcases h with ⟨hlt, ⟨g, hE⟩ | hS⟩ | ⟨hge, hL⟩
  rotate_left
  · exact .done _ (.inr (.inr (.inr hS)))
  · exact (err_goal hp Cl.errNew P hpl hj (by omega) hge hrj hL).monoR fun _ h ↦ .inr h
  -- `put` done: `PAt`, the bump's entry
  obtain ⟨σ2, h2, tb2, M1, BW1, r13, rbp, rbx, hc1⟩ :=
    exit_facts A rfl (by rw [hmc] at hlt; omega) hw13 hE
  set r := rc c (sj.put (base + j) (outW (keccakF1600 lanes) flags.outOdd j)) st1.data σ2 h2 tb2
    with hr
  have hU2 : Under ρ k r.ctx := hp.later P.readsOff M1.step M1.ranges
    ((hrm.mono le_rfl (by omega : 1 + j ≤ 14)).uses (n := 1) (k := 0) (r := 1) (j := j) (wput_uses s _ hlt _))
  have Loc : r.Loc := loc_of H0 P.frameW M1
  have B : r.BLoc (base + j) :=
    ⟨Loc, hlt, fit_next hfit j _, by
      show (sj.put (base + j) _).seg.nbump + 1 < 2 ^ 8
      rw [ProverAsm.Model.Segments.SegMem.put_nbump, hsj, wrun_nbump]
      omega⟩
  have hA := bump_at (k := k) Loc (by omega) (by omega) (by omega) BW1 r13 rbp rbx
  have hpagedB : r.s.own (base + j) = true → (base + j) / pageCells < r.c.n := fun h ↦
    paged sd ((ProverAsm.Model.Segments.SegMem.put_own _ _ _).trans Hd.mid.own) h
  have hpc1 : st1.pc = Host.addrOf (k + 7456) := hE.pc
  have hst1 : st1 = ⟨st1.data, Host.addrOf (k + 7456)⟩ := by rw [← hpc1]
  rw [hst1]
  refine (to_tag B hU2 Cl.over Cl.pend hpagedB hA).bindR fun st2 h ↦ ?_
  rcases h with ⟨g', hT, hK⟩ | hS2
  swap
  · exact .done _ (.inr (.inr (.inr hS2)))
  -- `bump` done: `PAt` at `wrun … (j + 1)`, the tag walk
  have h50 : g' 50 = BitVec.ofNat 64 j := hK 50 (by decide)
  have h51 : g' 51 = BitVec.ofNat 64 base := hK 51 (by decide)
  have h52 : g' 52 = BitVec.ofNat 64 flags.written := hK 52 (by decide)
  obtain ⟨σ3, h3, tb3, M2', hW2, hB2, hc2⟩ :=
    tag_facts H0 P.frameW M1 (by omega) (by omega) hT hK
  have M2 : PAt c la hk ks lanes σ3 h3 (wrun base (outW (keccakF1600 lanes) flags.outOdd) s (j + 1))
      tb3 hk' [] st2.data := by
    rw [wrun_succ]; exact M2'
  have hgT : r.Gh g' := hT.p.1
  -- the cell's count before the bump
  have hfitj := fit_next (base := base)
    (v := outW (keccakF1600 lanes) flags.outOdd) hfit j (outW (keccakF1600 lanes) flags.outOdd j)
  have hcntE : segCnt r.s (base + j) = segCnt sj (base + j) :=
    ProverAsm.Model.Segments.SegMem.put_count _ _ _ _
  have hcnt : segCnt sj (base + j) < 2 ^ 32 := by
    rw [← hcntE]
    exact Nat.lt_of_succ_lt hfitj
  have h90 : g' 90 = BitVec.ofNat 64 (segCnt sj (base + j)) := by
    rw [← hcntE]
    exact hT.p.2.2.1.2
  have hr15m : reg r.m .r15 = reg st2.data .r15 := M1.r15.trans M2.r15.symm
  have hC2 : CellsW c (keccakF1600 lanes) flags.outOdd st2.data.dmem :=
    CellsW.agree (CellsW.agree Hd.cellsW fun i hi ↦ hc1 _ (.inl ⟨by omega, by omega⟩))
      fun i hi ↦ hc2 _ (.inl ⟨by omega, by omega⟩)
  have hkO : ∀ o, KeptO o → st2.data.dmem.get? (c.R + BitVec.ofNat 64 o) =
      st.data.dmem.get? (c.R + BitVec.ofNat 64 o) := fun o ho ↦ (hc2 o ho).trans (hc1 o ho)
  have hlen : (w.1 ++ readCountsN ((List.range j).map (base + ·)) (segCnt s)).length = 17 + j := by
    rw [List.length_append, Arith.readCountsN_length, List.length_map, List.length_range, Hd.wLen]
  -- the row's words after the count's store
  have rowsW : ∀ {st3 : MachineState},
      WordAt st3.data.dmem (c.R + BitVec.ofNat 64 (2112 + 4 * (17 + j))) 4
        (segCnt sj (base + j)) →
      (∀ o, KeptO o → o < 2112 + 4 * (17 + j) ∨ 2116 + 4 * (17 + j) ≤ o →
        st3.data.dmem.get? (c.R + BitVec.ofNat 64 o) =
          st2.data.dmem.get? (c.R + BitVec.ofNat 64 o)) →
      Keccak.CntsW c st3.data.dmem
        (w.1 ++ readCountsN ((List.range (j + 1)).map (base + ·)) (segCnt s)) ∧
      WordAt st3.data.dmem (c.R + 1792#64) 8 w.2.toNat := fun hw3 hk3 ↦ by
    refine ⟨?_, Hd.fillW.of_agree fun i hi ↦ ?_⟩
    · rw [writeCnts_succ (v := outW (keccakF1600 lanes) flags.outOdd), ← List.append_assoc]
      exact Hd.cnts.snoc hlen hw3 fun o h1 h2 h3 ↦
        (hk3 o (.inr (.inr ⟨h1, h2⟩)) h3).trans (hkO o (.inr (.inr ⟨h1, h2⟩)))
    · rw [show (1792#64 : BitVec 64) = BitVec.ofNat 64 1792 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      have ho : KeptO (1792 + i) := .inr (.inl ⟨by omega, by omega⟩)
      exact (hk3 _ ho (by omega)).trans (hkO _ ho)
  -- the tag walk, RBP the literal `j`
  have hrbpT : st2.data.regs.get64 .rbp = g' 50 := hT.m.regs .rbp (.var 50) (by decide)
  have hm0 : Match (tagCut.envAt k g' st2.data) (tagJ j) st2.data :=
    Reads.Match.setReg_same hT.m .rbp (u := .lit j) (by rw [hrbpT, h50]; rfl)
  have hx := List.all_eq_true.1 ok_G j (List.mem_range.2 hj13)
  generalize hrun : run code jt [head.i, 8143] tagCut.i (tagJ j) = res at hx
  obtain ⟨l0, l1, rfl⟩ : ∃ l0 l1, res = some [l0, l1] := by
    match res, hx with
    | some [l0, l1], _ => exact ⟨l0, l1, rfl⟩
    | none, hx => exact absurd hx (by simp [tagChk])
    | some [], hx => exact absurd hx (by simp [tagChk])
    | some [_], hx => exact absurd hx (by simp [tagChk])
    | some (_ :: _ :: _ :: _), hx => exact absurd hx (by simp [tagChk])
  simp only [tagChk, Bool.and_eq_true, decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨hc0, hstop0⟩, hok0⟩, hz⟩, hcd1⟩, hstop1⟩, hok1⟩ := hx
  have eL : (lastB j).eval (tagCut.envAt k g' st2.data) = decide (flags.written = j + 1) := by
    show CmpOp.apply .eq .W64 (g' 52) (BitVec.ofNat 64 (j + 1)) = _
    rw [h52, ProverX64V3Clmul.Execute.SegWalk.Arith.Put.eq64 (by omega) (by omega)]
  refine hU2.walk_then hrun hT.wf (hT.cut0 hU2.ok hU2.hin rfl RowKit.ro2_mkCut) ⟨by show Stop.RetOk _ k l0.stop; rw [hstop0]; trivial,
    by show Stop.RetOk _ k l1.stop; rw [hstop1]; trivial, trivial⟩ hT.pc hm0
    ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
  · -- all `written` done: the row
    obtain ⟨hm, hcd, hpc⟩ := hl
    rw [hstop0] at hpc
    change CondsOk _ l0.conds at hcd
    rw [hc0] at hcd
    simp only [CondsOk, AllOf, eL, decide_eq_true_eq, and_true] at hcd
    obtain ⟨M3, -, -, -, -, -, -, hrbx, hw3, hk3⟩ :=
      tag_leaf rfl hT hj13 M2 hgT hm hok0 h90 hcnt h50 h51 hr15m hW2 hB2 hC2
    obtain ⟨hcn, hfl⟩ := rowsW hw3 hk3
    refine .done _ (.inr (.inl ⟨hpc, Vector.replicate 4 0,
      wrun base (outW (keccakF1600 lanes) flags.outOdd) s flags.written, writeE_none hpl ?_, ?_⟩))
    · rw [unplaced_run _ hpl (by omega)]
      simp only [show base + flags.written ≤ maxCells by omega, ↓reduceIte]
    · obtain ⟨h0, -, -, -, -⟩ := RC.env_gh (r := r) (k := k) (B := tagCut) (more := []) rfl hgT
        (d := st2.data)
      rw [outsOf, hcd]
      exact { M3.toMidL with
        rbx := hrbx
        rowP := ⟨hcn, hfl, fun i hi ↦ leaf_word hm h0 (by omega) (v := .lit 0) (fun b hb ↦ by
          have := List.all_eq_true.1 (List.all_eq_true.1 hz i (List.mem_range.2 hi)) b
            (List.mem_range.2 hb)
          rw [show 2080 + 8 * i + 8 + b = 2088 + 8 * i + b by omega]
          exact beq_iff_eq.1 this) (by simp [Sym.eval]) (UInt64.toNat_lt _)⟩ }
  · -- the next iteration's head
    obtain ⟨hm, hcd, hpc⟩ := hl
    rw [hstop1] at hpc
    change CondsOk _ l1.conds at hcd
    rw [hcd1] at hcd
    simp only [CondsOk, AllOf, eL, decide_eq_false_iff_not, and_true] at hcd
    obtain ⟨M3, hW3, hB3, hC3, hrcx, hr13, hrbp, hrbx, hw3, hk3⟩ :=
      tag_leaf rfl hT hj13 M2 hgT hm hok1 h90 hcnt h50 h51 hr15m hW2 hB2 hC2
    obtain ⟨hcn, hfl⟩ := rowsW hw3 hk3
    exact .done _ (.inl ⟨by omega,
      { pc := hpc, mid := M3.toMidL, rbp := hrbp, r13 := hr13, rcx := hrcx, rbx := hrbx,
        writtenW := hW3, baseW := hB3, cellsW := hC3, room := by omega,
        wLen := Hd.wLen, cnts := hcn, fillW := hfl }⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
