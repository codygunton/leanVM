module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.RowW
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Keep
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put.Bump
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Step
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Model

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's put: an iteration

From the loop's head after `j` words (`HeadW`, the machine `wrun … j`):

- `put(base + j, wv j)` to `exit` (`head_run`), `PAt` carried across the piece (`PAt.of_step`,
  `wp_mid`, `keep_at`), the temporary blocks' bytes kept (`PAt.step_kept`);
- `bump(base + j)` (`to_tag`) from `RowKit`'s piece over `PAt` (`loc_of`), `PAt` across it;
- the tag walk: `j = 13` (the bounds panic `.LBB520_1358`, dead: `j < n ≤ 3`), the old count to
  `2180 + 4 j` (`PAt.of_writes`), to the head after `j + 1` words or, all `n` done, to 8125
  (`iter`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC rs0)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx gE Gh PF PN PX AtP ExOk LPre WP)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced (wrun wstep wrun_succ Paged)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

public section

variable [Host] {k : Nat} {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {T : List Region} {σ1 σ2 : RtState} {h1 h2 : SegHdrs}
  {s s' : SegMem GPow} {tb1 tb2 : Option GPowHdr} {m m' : MachineData}

/-! ## The temporary blocks' bytes -/

/-- **The temporary blocks' bytes across a step of the machine** whose writes are the handler's
(`c.W`). -/
theorem step_kept (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {W : BitVec 64 → Prop}
    (hs : SegStep c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 W σ2 h2 s' tb2 m m')
    (hWc : ∀ p, W p → c.W p) :
    ∀ b ∈ T, ∀ p, InRange b.1 b.2 p → m'.dmem.get? p = m.dmem.get? p := fun b hb ↦
  (BlocksOff.of_step hs M.on.held M.off M.mapped
    fun _ hb' p hp hw ↦ M.not_W hb' hp (hWc p hw)).2 b (mem_L_of_T hb)

omit [Host] in
/-- **The cells kept** where memory agrees on the cells' block. -/
theorem cellsW_agree {cc : Fin 8} {base : Nat} {cp : BitVec 64} {d d' : DataMem}
    (h : CellsW cc base cp d)
    (hag : ∀ p, InRange cp 16 p → d'.get? p = d.get? p) : CellsW cc base cp d' := fun j hj ↦
  (h j hj).of_agree fun i hi ↦ hag _ (by
    have := placedCells_le cc
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off0 (by omega))

omit [Host] in
/-- **The words kept** where memory agrees on their block. -/
theorem limbsAt_agree {ws : List (K × K)} {a : BitVec 64} {N : Nat} {d d' : DataMem}
    (h : LimbsAt d a ws) (hN : 16 * ws.length ≤ N)
    (hag : ∀ p, InRange a N p → d'.get? p = d.get? p) : LimbsAt d' a ws := fun j hj ↦
  ⟨(h j hj).1.of_agree fun i hi ↦ hag _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_off0 (by omega)),
    (h j hj).2.of_agree fun i hi ↦ hag _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_off0 (by omega))⟩

/-! ## Words of the frame -/

omit [Host] in
theorem unframe {R : BitVec 64} (o : Nat) : R - 8#64 + BitVec.ofNat 64 (o + 8) =
    R + BitVec.ofNat 64 o := by
  rw [BitVec.ofNat_add]; ring

omit [Host] in
/-- **A frame word kept by writes to the frame ranges `lim`** (region 0, offsets from `R - 8`)
that miss it. -/
theorem word_off_lim [Kraken.Labels] {E : Env} {R : BitVec 64}
    (hb : E.regions[0]? = some (R - 8#64, 2808))
    (hR : 8 ≤ R.toNat ∧ R.toNat + 2800 ≤ 2 ^ 64) {lim : List (Nat × Nat × Nat)}
    {d d' : DataMem} (hso : SameOutside d d' (InLim E lim)) {o n v : Nat} (hon : o + n ≤ 2800)
    (hoff : lim.all (fun q ↦ q.1 == 0 && (decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)))
      = true)
    (h : WordAt d (R + BitVec.ofNat 64 o) n v) : WordAt d' (R + BitVec.ofNat 64 o) n v :=
  h.of_agree fun i hi ↦ hso _ fun ⟨q, hq, b, sz, hbq, h1, h2⟩ ↦ by
    have hq' := List.all_eq_true.1 hoff q hq
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hq'
    obtain ⟨h0, hq'⟩ := hq'
    rw [h0, hb] at hbq
    obtain ⟨rfl, rfl⟩ := Option.some.inj hbq |> Prod.mk.inj
    have e8 : (R - 8#64).toNat = R.toNat - 8 :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) hR.1
    have ea : (R + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = R.toNat + o + i := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      exact ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := R) (i := o + i) (by omega)
    rw [e8, ea] at h1 h2
    omega

/-! ## `put`'s end to `PAt` -/

variable {cc : Fin 8} {base : Nat} {ws : List (K × K)} {sj : SegMem GPow} {j : Nat}
  {cp pp : BitVec 64} {hv : VecHdr} {v : RowV}

/-- A piece's own writes are the handler's (`c.W`). -/
theorem wp_W {X : PCtx} (H : HFrame X.d) {fr' : List (Nat × Nat)}
    (hfr : ∀ q ∈ fr', 0 < q.2 ∧ q.1 + q.2 ≤ 2800) {p : BitVec 64} (hp : WP X fr' p) : X.d.W p := by
  rcases hp with h | h | ⟨q, hq, hin⟩
  · exact .inl h
  · exact .inr (PutKit.slot_frame H h)
  · exact .inr (PutKit.frIn_of H hfr q hq p hin)

/-- **After `put`**: `PAt` at the machine `sj.put t v`, the temporary blocks' bytes, the loop's
words, the registers the bump reads. -/
theorem exit_facts (W : HeadW c la hk ks lanes cc base ws v sj j σ1 h1 tb1 hk' cp pp hv m)
    {g : Nat → BitVec 64} {st : MachineState}
    (hE : At2 k m 8 (Out (zAt c σ1 h1 sj tb1 m)) NoH exit
      (PX (XI c σ1 h1 sj tb1 m base j ws cp pp hv) fr) g st) :
    ∃ σ2 h2 tb2, PAt c la hk ks lanes σ2 h2 (sj.put (base + j) (wv ws j)) tb2 hk'
        (tBlocks cc cp pp hv) st.data ∧
      (∀ b ∈ tBlocks cc cp pp hv, ∀ p, InRange b.1 b.2 p → st.data.dmem.get? p = m.dmem.get? p) ∧
      BumpW c cc cp pp hv j st.data.dmem ∧ reg st.data .r13 = BitVec.ofNat 64 (4 * j) ∧
      reg st.data .rbp = BitVec.ofNat 64 (4 * placedCells cc) ∧
      reg st.data .r12 = BitVec.ofNat 64 (base + j) ∧ RowP c st.data.dmem v := by
  set X := XI c σ1 h1 sj tb1 m base j ws cp pp hv with hX
  have M := W.pat
  have H : HFrame X.d := M.hframe
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, -⟩ := hE.p
  obtain ⟨h50, h51, h52, h54, h56, h57, h58, h59, h61⟩ := loopGh (X := X) rfl hg
  have hlen := W.len
  have hn23 := placedCells_le cc
  have hlt := W.lt
  have hfr : ∀ q ∈ fr, 0 < q.2 ∧ q.1 + q.2 ≤ 1152 := by decide
  have hfr' : ∀ q ∈ fr, 0 < q.2 ∧ q.1 + q.2 ≤ 2800 := fun q hq ↦
    ⟨(hfr q hq).1, by have := (hfr q hq).2; omega⟩
  have hWX : ∀ p, WP X fr p → X.d.W p := fun p hp ↦ wp_W H hfr' hp
  have hWc : ∀ p, WP X fr p → c.W p := fun p hp ↦ (hWX p hp).elim
    (fun h ↦ .inl ((scratchRet_congr (M.rsp.trans M.entry.1.symm)).1 h)) .inr
  obtain ⟨b0, -⟩ := PutKit.base_rs (k := k) (B := exit) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base] at b0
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
    have := fw' (o := 0) (n := 8) (v := .ptr 1 0) (by simp [exit, mkCut, putWords]) (by
      show ((exit.envAt k g st.data).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [(PutKit.base_rs (k := k) (B := exit) (rest := []) rfl).2, hg.sa,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
      (lt_of_lt_of_eq c.sa.isLt (by norm_num))
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have M1 := M.of_step hs (fun p hp ↦ wp_mid H rfl rfl M.entry.1 hfr hp)
    (fun p hp ↦ ProverX64V3Clmul.Execute.SegWalk.W_ro H (hWX p hp))
    (ProverAsm.Model.Segments.SegMem.put_own _ _ _) (ProverAsm.Model.Segments.SegMem.put_ranges _ _ _)
    (ProverAsm.Model.Segments.SegMem.put_rows _ _ _) hrsp hE.p.2.1
    ((hE.m.regs .r15 _ rfl).trans (hE.fixed.regs .r15))
    (keep_at H rfl (B := exit) (rest := []) rfl hE hg (by decide)) hsegW
  have hu : ∀ {y : BitVec 64}, y.toNat < 256 ^ 8 := fun {y} ↦ lt_of_lt_of_eq y.isLt (by norm_num)
  have hN : 8 ≤ c.R.toNat ∧ c.R.toNat + 2800 ≤ 2 ^ 64 := frame_nums (d := X.d) H
  refine ⟨σ2, h2, tb2, M1, step_kept M hs hWc, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
    W.rowP.agree fun o h1 h2 ↦ ?_⟩
  · exact fw' (o := 96) (v := .var 52) (by simp [exit, mkCut, putWords, iterWords])
      (by show (g 52).toNat = _; rw [h52]) hu
  · exact fw' (o := 112) (v := .lit 4) (by simp [exit, mkCut, putWords, keepWords]) rfl
      (by norm_num)
  · exact fw' (o := 144) (v := .var 59) (by simp [exit, mkCut, putWords, keepWords])
      (by show (g 59).toNat = _; rw [h59]) hu
  · exact fw' (o := 472) (v := .var 61) (by simp [exit, mkCut, putWords, keepWords])
      (by show (g 61).toNat = _; rw [h61, hlen]; exact toNat_ofNat_lt (by omega))
      (by norm_num; omega)
  · exact fw' (o := 512) (v := .var 58) (by simp [exit, mkCut, putWords, keepWords])
      (by show (g 58).toNat = _; rw [h58]) hu
  · exact fw' (o := 160) (v := .var 57) (by simp [exit, mkCut, putWords, keepWords])
      (by show (g 57).toNat = _; rw [h57]) hu
  · exact fw' (o := 24) (v := .var 54) (by simp [exit, mkCut, putWords, iterWords])
      (by show (g 54).toNat = _; rw [h54]) hu
  · exact fw' (o := 64) (v := .var 56) (by simp [exit, mkCut, putWords, iterWords])
      (by show (g 56).toNat = _; rw [h56, hlen]; exact toNat_ofNat_lt (by omega))
      (by norm_num; omega)
  · show st.data.regs.get64 .r13 = _
    rw [hE.m.regs .r13 _ rfl]
    exact r13_eval (show (exit.envAt k g st.data).vars 50 = BitVec.ofNat 64 j from h50)
  · show st.data.regs.get64 .rbp = _
    rw [hE.m.regs .rbp _ rfl]
    show g 51 = _
    rw [h51, hlen]
  · show st.data.regs.get64 .r12 = _
    rw [hE.m.regs .r12 _ rfl]
    exact hg.t
  · have hreg := PutKit.regions_rs (k := k) (B := exit) (rest := []) rfl (g := g) (d := st.data)
    rw [hg.base, hg.sa] at hreg
    exact Unplaced.put_keep (X := X) H hE (Unplaced.byte_inFrame hN h2)
      (Unplaced.hi_not_lim (R := c.R) (sa := c.sa) (by rw [hreg]; rfl) (by rw [hreg]; rfl)
        hN (H.frame.seg _ List.mem_cons_self) (by decide) h1 h2)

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
    (rw [h0, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; rw [e8] at hlo hhi)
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

/-- **At a tag cut**: `PAt` at the machine `sB`, the temporary blocks' bytes, the loop's words
(from the loop's ghosts kept, `KeepL`). -/
theorem tag_facts (Pre0 : OpPre c) (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m)
    {T0 : Cut2} (hrs : T0.rs = rs0 ++ []) (hd : T0.dirty = RowKit.kitDirty)
    (hrsp : T0.S.reg .rsp = some (.ptr 0 8)) (hr15 : T0.S.reg .r15 = some (.var 15))
    (hbw : ∀ w ∈ RowKit.baseWords ++ bWords, w ∈ T0.words) {t : Nat}
    {x g' : Nat → BitVec 64} {st : MachineState}
    (hA : (rc c s m σ1 h1 tb1).At k T0 ((rc c s m σ1 h1 tb1).qTag t) g' st)
    (hx : KeepL ((rc c s m σ1 h1 tb1).gE x) g')
    (hxv : x 52 = cp ∧ x 54 = hv.ptr + BitVec.ofNat 64 (16 * j) ∧
      x 56 = BitVec.ofNat 64 (16 * (placedCells cc - j)) ∧ x 57 = hv.ptr ∧ x 58 = hv.cap ∧
      x 59 = pp ∧ x 61 = BitVec.ofNat 64 (placedCells cc)) (Fr : Frame c la) :
    ∃ σ3 h3 tb3, PAt c la hk ks lanes σ3 h3 (s.bump t).2 tb3 hk' T st.data ∧
      (∀ b ∈ T, ∀ p, InRange b.1 b.2 p → st.data.dmem.get? p = m.dmem.get? p) ∧
      BumpW c cc cp pp hv j st.data.dmem ∧
      ∀ o, 1792 ≤ o → o < 2800 → st.data.dmem.get? (c.R + BitVec.ofNat 64 o) =
        m.dmem.get? (c.R + BitVec.ofNat 64 o) := by
  set r := rc c s m σ1 h1 tb1 with hr
  have P : r.Loc := loc_of Pre0 Fr M
  obtain ⟨hg, hdf, -, σ3, h3, tb3, hS, -⟩ := hA.p
  obtain ⟨-, b1, -⟩ := RC.base_gh (k := k) hrs hg (d := st.data)
  have hrspd : rspOf st.data = c.R := RC.rsp_at hrs hrsp hA
  have hWc : ∀ p, r.W p → c.W p := fun p hp ↦ hp.elim
    (fun h ↦ .inl ((scratchRet_congr (M.rsp.trans M.entry.1.symm)).1 h)) fun h ↦ .inr h.1
  have hfw : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      st.data.dmem.get? p = m.dmem.get? p := fun p hp hn ↦ hA.frame p fun h ↦ by
    rcases h with h | (h | h) | h | h
    · exact hn (tag_fw P Pre0 hrs hd hg hp h)
    · exact P.frame_not_O hp h
    · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome (mapped_byte P.fr.mapped hp) h
    · exact P.frame_not_O hp h
    · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome (mapped_byte P.fr.mapped hp) h
  have fword : ∀ {o n : Nat} {v : Sym} {y : Nat}, (⟨0, o + 8, n, v⟩ : Write) ∈ T0.words →
      (v.eval (T0.envAt k g' st.data)).toNat = y → y < 256 ^ n →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) n y := fun hw hy hyn ↦
    RowKit.RC.At.frameWord hrs hA hw hy hyn
  have hsegW : WordAt st.data.dmem c.R 8 c.sa.toNat := by
    have := fword (o := 0) (n := 8) (v := .ptr 1 0) (hbw _ (by simp [RowKit.baseWords])) (by
      show ((T0.envAt k g' st.data).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
      (lt_of_lt_of_eq c.sa.isLt (by norm_num))
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have M3 := M.of_step hS.step
    (fun p hp ↦ hp.elim (fun h ↦ .inl ((scratchRet_congr (M.rsp.trans M.entry.1.symm)).1 h))
      .inr)
    (fun p hp ↦ P.W_ro hp) (ProverAsm.Model.Segments.SegMem.bump_grows _ _).1 (ProverAsm.Model.Segments.SegMem.bump_ranges _ _)
    (RowKit.bump_rows _ _) hrspd hdf ((hA.m.regs .r15 _ hr15).trans (hA.fixed.regs .r15)) hfw
    hsegW
  have hn23 := placedCells_le cc
  obtain ⟨x52, x54, x56, x57, x58, x59, x61⟩ := hxv
  have gv : ∀ i ∈ loopKeys, g' i = x i := fun i hi ↦ by
    rw [hx i hi]
    simp only [loopKeys, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hu : ∀ {y : BitVec 64}, y.toNat < 256 ^ 8 := fun {y} ↦ lt_of_lt_of_eq y.isLt (by norm_num)
  have mem : ∀ w ∈ bWords, w ∈ T0.words := fun w hw ↦ hbw w (List.mem_append_right _ hw)
  have kHi : ∀ o, 1792 ≤ o → o < 2800 → st.data.dmem.get? (c.R + BitVec.ofNat 64 o) =
      m.dmem.get? (c.R + BitVec.ofNat 64 o) := fun o h1 h2 ↦ by
    obtain ⟨e0, e1, -, -, -⟩ := RC.env_gh (r := r) (k := k) (B := T0) (more := []) hrs hg
      (d := st.data)
    have hN := frame_nums M.hframe
    exact Unplaced.rc_keep P hA (Unplaced.byte_inFrame hN h2)
      (Unplaced.hi_not_lim (R := c.R) (sa := c.sa) e0 e1 hN (P.fr.seg _ List.mem_cons_self)
        (by rw [hd]; decide) h1 h2)
  refine ⟨σ3, h3, tb3, M3, step_kept M hS.step hWc, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, kHi⟩
  · exact fword (o := 96) (v := .var 52) (mem _ (by simp [bWords, iterWords]))
      (by show (g' 52).toNat = _; rw [gv 52 (by decide), x52]) hu
  · exact fword (o := 112) (v := .lit 4) (mem _ (by simp [bWords, keepWords])) rfl (by norm_num)
  · exact fword (o := 144) (v := .var 59) (mem _ (by simp [bWords, keepWords]))
      (by show (g' 59).toNat = _; rw [gv 59 (by decide), x59]) hu
  · exact fword (o := 472) (v := .var 61) (mem _ (by simp [bWords, keepWords]))
      (by show (g' 61).toNat = _; rw [gv 61 (by decide), x61]; exact toNat_ofNat_lt (by omega))
      (by norm_num; omega)
  · exact fword (o := 512) (v := .var 58) (mem _ (by simp [bWords, keepWords]))
      (by show (g' 58).toNat = _; rw [gv 58 (by decide), x58]) hu
  · exact fword (o := 160) (v := .var 57) (mem _ (by simp [bWords, keepWords]))
      (by show (g' 57).toNat = _; rw [gv 57 (by decide), x57]) hu
  · exact fword (o := 24) (v := .var 54) (mem _ (by simp [bWords, iterWords]))
      (by show (g' 54).toNat = _; rw [gv 54 (by decide), x54]) hu
  · exact fword (o := 64) (v := .var 56) (mem _ (by simp [bWords, iterWords]))
      (by show (g' 56).toNat = _; rw [gv 56 (by decide), x56]; exact toNat_ofNat_lt (by omega))
      (by norm_num; omega)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put
