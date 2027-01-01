module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Counts
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Reads.Keep
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Reads.Model
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Cert
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `reads`: the contract

`reads_spec`: from the reads' entry (4830) under `CellsDone`, `Mid` there (`mid_of_cells`) gives
the piece's context `Mid.rc` and precondition (`Mid.pre`); the entry is at the cut `E`
(`RowKit.RC.entry_at`). Each read is a call of `{closure#17}` (`read_call`) to the cut after it
(`R1`, `R2`, `R3`), where the code tests the result's tag (`tag_eval`):

- the `Ok` niche: the next read (`from_R1`, `from_R2`), or after the third the row's entry `X`
  (`from_R3`), where `RowPre` holds (`mid_at`, the three words from `X`'s cut);
- a fault (`NotInK`): its block with the result's tag `2` in the frame (`AtFault`, `reads_cut`), then `ErrCall`'s path to the error exit 10053 (`fault_at`, `reads_spec`).

`Q1`, `Q2`, `Q3` are the facts at `R1`, `R2`, `R3`: the machine on its segment after the reads so
far, the last read's result (`ReadOut`), the cells still to read (their ghosts) and the words read.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (sub8_add known_of_wordAt toNat_ofNat_of_wordAt)
open ProverAsm.Model.Execute (inK maxCells)
open LeanVM.Parameters (K)
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **At `R1`**: the machine after `read(ac)` on its segment, its result at `2456(%rsp)`, the
cells `ad`, `af` in the ghosts `41`, `42`. -/
def Q1 [Kraken.Labels] (r : RC) (ac ad af : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ σ h tb, r.Seg σ h (r.s.read ac).2.2 tb d) ∧
    Reads.ReadOut (r.s.read ac) (r.c.R + BitVec.ofNat 64 2456) d ∧
    ((g 41).setWidth 32).toNat = ad ∧ ((g 42).setWidth 32).toNat = af

/-- **At `R2`**: the machine after `read(ad)` on `s1`, its result at `2528(%rsp)`, `af` in the
ghost `42`, `c` in the ghost `43`, its count `kc` in `46`. -/
def Q2 [Kraken.Labels] (r : RC) (s1 : SegMem GPow) (ad af : Nat) (cv : K) (kc : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ σ h tb, r.Seg σ h (s1.read ad).2.2 tb d) ∧
    Reads.ReadOut (s1.read ad) (r.c.R + BitVec.ofNat 64 2528) d ∧
    ((g 42).setWidth 32).toNat = af ∧ g 43 = BitVec.ofNat 64 cv.lane.toNat ∧
    g 46 = BitVec.ofNat 64 kc

/-- **At `R3`**: the machine after `read(af)` on `s2`, its result at `2600(%rsp)`, `c`, `d` in the
ghosts `43`, `44`, their counts in `46`, `47`. -/
def Q3 [Kraken.Labels] (r : RC) (s2 : SegMem GPow) (af : Nat) (cv dv : K) (kc kd : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∃ σ h tb, r.Seg σ h (s2.read af).2.2 tb d) ∧
    Reads.ReadOut (s2.read af) (r.c.R + BitVec.ofNat 64 2600) d ∧
    g 43 = BitVec.ofNat 64 cv.lane.toNat ∧ g 44 = BitVec.ofNat 64 dv.lane.toNat ∧
    g 46 = BitVec.ofNat 64 kc ∧ g 47 = BitVec.ofNat 64 kd

/-- **A read's fault**, at its block (`F 9952`, `F 9959`, `F 10047`), before `ExecError::new`: the first read whose word is not in `K`, the machine `s` after it, the result's tag `2`. -/
def AtFault [Host] (E : RunCfg) (k : Nat) (c : OpCtx) (ac ad af : Nat) (st : MachineState) : Prop :=
  ∃ (i o : Nat) (s : SegMem GPow) (e : ProverAsm.Model.Execute.Fault), st.pc = Host.addrOf (k + i) ∧ Mid c s st.data ∧ SegMem.SameRanges c.s s ∧ Room E s 1 1 ∧
    s.seg.rows = c.s.seg.rows ∧ WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 4 2 ∧ readsE c.s ac ad af = .error e ∧ faultTag e = 2 ∧
    ((i = 9952 ∧ o = 2456 ∧ ∃ e, inK (c.s.read ac).1 = .error e) ∨
      (i = 9959 ∧ o = 2528 ∧ ∃ cv s1 e, readK c.s ac = .ok (cv, s1) ∧ inK (s1.read ad).1 = .error e) ∨
      (i = 10047 ∧ o = 2600 ∧ ∃ cv dv s1 s2 e, readK c.s ac = .ok (cv, s1) ∧ readK s1 ad = .ok (dv, s2) ∧ inK (s2.read af).1 = .error e))

/-- **The reads' end, before a fault's message**: the row's entry, a fault's block, or a stop. -/
def GoalCut [Host] (E : RunCfg) (k : Nat) (c : OpCtx) (ac ad af : Nat) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 4868) ∧ ∃ cv d f s3, readsE c.s ac ad af = .ok ((cv, d, f), s3) ∧
    RowPre c cv d f s3 st.data) ∨ AtFault E k c ac ad af st ∨ E.Stp st

end

public section

-- The machine's reads stay folded: the elaborator never evaluates `read` on a variable machine.
attribute [local irreducible] ProverAsm.Model.Segments.SegMem.read
  ProverAsm.Model.Segments.SegMem.ensure

variable [Host] {E : RunCfg} {k : Nat} {c : OpCtx}

omit [Host] in
theorem lane_lt (v : K) : v.lane.toNat < 2 ^ 64 := v.lane.toBitVec.isLt

omit [Host] in
/-- **A ghost after a call** that `σ` does not name: the cut's. -/
theorem gC_var [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {d : MachineData} {j : Nat}
    (h : σ.lookup j = none) : gC σ [] [] env d j = env.vars j := by
  rw [gC_gok σ [] [] env d j rfl]
  simp [sv, h, Sym.eval]

omit [Host] in
/-- **A ghost after a call** that `σ` sets to `v`. -/
theorem gC_set [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {d : MachineData} {j : Nat}
    {v : Sym} (h : σ.lookup j = some v) : gC σ [] [] env d j = v.eval env := by
  rw [gC_gok σ [] [] env d j rfl]
  simp [sv, h]

omit [Host] in
/-- A read's result's word at `out + 8`, as `R + (o + 8)`. -/
theorem out8 (R : BitVec 64) (o : Nat) :
    R + BitVec.ofNat 64 o + 8#64 = R + BitVec.ofNat 64 (o + 8) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

omit [Host] in
/-- A read's result's count at `out + 16`. -/
theorem out16 (R : BitVec 64) (o : Nat) :
    R + BitVec.ofNat 64 o + 16#64 = R + BitVec.ofNat 64 (o + 16) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

omit [Host] in
/-- **The three reads' counts** are the row's. -/
theorem cnts_of {ac ad af : Nat} (hcl : [ac, ad, af] = cellsOf c) {cv dv : K}
    {s1 s2 : SegMem GPow} (h1 : readK c.s ac = .ok (cv, s1)) (h2 : readK s1 ad = .ok (dv, s2)) :
    cntsOf c = [segCnt c.s ac, segCnt s1 ad, segCnt s2 af] := by
  unfold cntsOf
  rw [← hcl, readK_snd h2, Arith.segCnt_read, readK_snd h1, Arith.segCnt_read]
  rfl

omit [Host] in
/-- **A read of a word in `K`** uses one count. -/
theorem readK_uses {s t : SegMem GPow} {a : Nat} {v : K} (ha : a < maxCells) (h : readK s a = .ok (v, t)) : ProverAsm.Model.Segments.Uses 0 1 s t := by
  rw [readK_snd h]
  exact .read s ha

/-- **The piece's bytes are the run's**, at a `Mid` whose machine has the segment's ranges. -/
theorem Mid.hin (H : OpPre c) (hI : HIn E c.toHCtx) {s : SegMem GPow} {m : MachineData} (M : Mid c s m) (hr : SegMem.SameRanges c.s s) (hroom : Room E s 1 1) :
    HIn E M.rc.ctx := hI.of_segStep H.toPieceCore M.step.choose_spec.choose_spec.choose_spec.1 hr hroom

/-- A cut over the base regions is within the run's bytes. -/
theorem cut_reads (hR : E.Ok) {r : RC} (hI : HIn E r.ctx) {B : Cut2} (hrs : B.rs = RowKit.rs0 ++ []) (h2 : 2 ∈ B.ro) {g : Nat → BitVec 64}
    (hg : r.Gh g) {d : DataMem} : B.In (E.Rd d) (E.Wr d) g := RC.cut hR hI hrs h2 hg fun _ h ↦ nomatch h

/-- **A read's fault**: from `Mid` at the fault's entry `i`, the result's tag `2` at `o(%rsp)`,
`ErrCall`'s path to the error exit (10053) with `OpErrOut`, or a stop entry. -/
theorem fault_at (hp : Placed code k) (hR : E.Ok) (hF : E.Full) (hI : HIn E c.toHCtx) (hE : ExecErrorNewE E c.rt c.S) (H : OpPre c)
    {s' : SegMem GPow} {d : MachineData} (M' : Mid c s' d) (hr : SegMem.SameRanges c.s s') (hroom : Room E s' 1 1) {i ret o : Nat}
    {jt : List (Nat × Nat)} {cs : List (SBool × Bool)} {S : SState}
    (hw : run code jt [] (ErrCall.entry 0 i ret).i (ErrCall.entry 0 i ret).S =
      some [⟨cs, S, .call execErrorNewLabel ret⟩])
    (hok : ErrCall.CallOk 0 i ret o S) (hX : ErrCall.ExitOk 0 ret 10053) (ho : 528 ≤ o)
    (ho2 : o + faultBytes ≤ 2800) (htag : WordAt d.dmem (c.R + BitVec.ofNat 64 o) 4 2) :
    Eventually E.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 10053) ∧ OpErrOut c (fw c) 2 10053 st.data) ∨ E.Stp st)
      ⟨d, Host.addrOf (k + i)⟩ := by
  obtain ⟨σ1, h1, tb1, hs0, hra, hOn, hFr, hlk, hro⟩ := M'.step
  obtain ⟨h8, -, htop⟩ := RowKit.RC.frame_nums ((Mid.pre H M')).toLoc
  exact ErrCall.err_spec hR hF hp hE H (by decide) (fun _ ↦ dirty_fw H (by decide)) M'.toOpEnd hs0 hra hOn hFr hlk hro (hI.of_segStep H.toPieceCore hs0 hr hroom) M'.entry
    M'.own M'.progW (Mid.pre H M').pcW (by simp only [errBytes]; omega) ho2 (by decide)
    (by decide) hw hok
    (ErrCall.tag_kept hok ho (by simp only [faultBytes] at ho2; omega) h8 htop htag) hX
    fun _ ↦ trivial

/-- **The fault's leaf** of a tag test at a cut `A` of the piece to `F i`: at `F i` with `Mid` and the tag word. -/
theorem fault_leaf (H : OpPre c)
    {s : SegMem GPow} {m : MachineData} (M : Mid c s m) {A : Cut2} (hArs : A.rs = RowKit.rs0 ++ [])
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : M.rc.At k A Q g st)
    {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow} {tbc : Option GPowHdr}
    (hS : M.rc.Seg σc hc sc tbc st.data) (hrows : sc.seg.rows = s.seg.rows)
    (hhi : RowKit.highBorn A (A.dirty ++ []) = true) {o : Nat}
    (htag : WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 4 2) {S : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) {i : Nat}
    (hpc : st'.pc = Host.addrOf (k + (Reads.F i).i))
    (hok : edgeOk2 [] A (Reads.F i) 3 S [] = true ∧
      A.dirty.all (covered [] [] A (Reads.F i)) = true) :
    st'.pc = Host.addrOf (k + i) ∧ Mid c sc st'.data ∧ WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) 4 2 := by
  have P := Mid.pre H M
  obtain ⟨hS', heq⟩ := RowKit.RC.leaf_seg0 P hArs hArsp hA hS hm hok.1
  have hAF := RowKit.RC.next (Q' := fun _ d ↦ M.rc.Seg σc hc sc tbc d ∧
      WordAt d.dmem (c.R + BitVec.ofNat 64 o) 4 2) hA hm hpc hok.1
    (all_low (by rw [List.append_nil]; exact hok.2)) hhi (by decide)
    (fresh2_none (Nat.le_of_eq rfl)) (fun q hq ↦ by cases hq) rfl
    ⟨hS', htag.of_agree fun j _ ↦ heq _⟩
  obtain ⟨d', pc'⟩ := st'
  dsimp only at hpc
  subst hpc
  exact ⟨rfl, mid_at H M rfl rfl rfl rfl hAF hAF.p.2.2.1 hrows, hAF.p.2.2.2⟩

/-- **From `R3`**: the third read's tag; the row's entry with `RowPre`, or its fault. -/
theorem from_R3 (hp : Placed code k) (hR : E.Ok) (hI : HIn E c.toHCtx) (H : OpPre c)
    {m : MachineData} (M : Mid c c.s m) {ac ad af : Nat} {cv dv : K} {s1 s2 : SegMem GPow}
    (hroom : Room E c.s 1 4) (hlt : ac < maxCells ∧ ad < maxCells ∧ af < maxCells) (hcl : [ac, ad, af] = cellsOf c) (hfit : CountsFit 3 c.s)
    (h1 : readK c.s ac = .ok (cv, s1)) (h2 : readK s1 ad = .ok (dv, s2))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : M.rc.At k Reads.R3 (Q3 M.rc s2 af cv dv (segCnt c.s ac) (segCnt s1 ad)) g st) :
    Eventually E.tr (GoalCut E k c ac ad af) st := by
  have P := Mid.pre H M
  obtain ⟨hg, hdf, ⟨σ3, h3, tb3, hS⟩, hro, h43, h44, h46, h47⟩ := hA.p
  have hb0 := (RowKit.RC.base_gh (k := k) (B := Reads.R3) rfl hg (d := st.data)).1
  have htag := tag_eval (o := 2600) hb0 rfl hro
  have hrows : (s2.read af).2.2.seg.rows = c.s.seg.rows :=
    (Arith.Reads.rows_read s2 af).trans ((readK_rows h2).trans (readK_rows h1))
  refine At2.walkE hR hp hA (cut_reads hR (M.hin H hI (.refl _) (hroom.mono (Nat.le_refl _) (by decide))) rfl RowKit.ro2_mkCut hA.p.1) Reads.ok_tag3 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hcs, hpc⟩ := hl
  all_goals dsimp only [CondsOk, AllOf] at hcs
  · -- the fault
    rcases hk : inK (s2.read af).1 with e | fv
    · have hw : WordAt st.data.dmem (c.R + BitVec.ofNat 64 2600) 4 2 := by
        unfold Reads.ReadOut at hro; rw [hk] at hro; exact hro
      obtain ⟨p1, M', w⟩ := fault_leaf H M rfl rfl hA hS hrows born_F.2.2.1 hw hm hpc Reads.ok_R3F
      exact .done _ (.inr (.inl ⟨10047, 2600, _, e, p1, M', (((readK_core h1).1.trans (readK_core h2).1).trans ((SegMem.read_core s2 af).1)),
        (((hroom.uses (r := 3) (k := 0) (j := 1) (readK_uses hlt.1 h1)).uses (r := 2) (k := 0) (j := 1) (readK_uses hlt.2.1 h2)).uses (r := 1) (k := 0) (j := 1) (.read s2 hlt.2.2)), hrows, w, readsE_err3 h1 h2 (readK_err hk), inK_err_tag hk, .inr (.inr ⟨rfl, rfl, cv, dv, s1, s2, e, h1, h2, hk⟩)⟩))
    · rw [htag, hk] at hcs
      simp at hcs
  · -- the row's entry
    rcases hk : inK (s2.read af).1 with e | fv
    · rw [htag, hk] at hcs
      simp at hcs
    have h3' := readK_ok hk
    unfold Reads.ReadOut at hro
    rw [hk] at hro
    obtain ⟨-, hfw, hfk⟩ := hro
    rw [Arith.read_cnt, out16] at hfk
    have h48 : (Sym.load 0 2624 4).eval (Reads.R3.envAt k g st.data) =
        BitVec.ofNat 64 (segCnt s2 af) := load_word (o := 2616) hb0 (by decide) hfk
    have h45 : (Sym.load 0 2616 8).eval (Reads.R3.envAt k g st.data) =
        BitVec.ofNat 64 fv.lane.toNat :=
      load_word (o := 2608) hb0 (by decide) (by have h := hfw; rw [out8] at h; exact h)
    have hAX := RowKit.RC.next (σ := Reads.σf) (lim := Reads.limF)
      (Q' := fun g d ↦ M.rc.Seg σ3 h3 (s2.read af).2.2 tb3 d ∧
        g 43 = BitVec.ofNat 64 cv.lane.toNat ∧ g 44 = BitVec.ofNat 64 dv.lane.toNat ∧
        g 45 = BitVec.ofNat 64 fv.lane.toNat ∧ g 46 = BitVec.ofNat 64 (segCnt c.s ac) ∧
        g 47 = BitVec.ofNat 64 (segCnt s1 ad) ∧ g 48 = BitVec.ofNat 64 (segCnt s2 af)) hA hm hpc Reads.ok_R3.1 (all_low Reads.ok_R3.2)
      born_F.2.2.2.1 born_F.2.2.2.2.1 (fresh2_none X_words.2.2.2) (fun q hq ↦ by cases hq) rfl
      ⟨leaf_segF P rfl rfl hA hS hm Reads.ok_R3.1 born_F.2.2.2.2.2.1 born_F.2.2.2.2.2.2, h43, h44,
        h45, h46, h47, h48⟩
    obtain ⟨d', pc'⟩ := st'
    dsimp only at hpc
    subst hpc
    obtain ⟨hgX, -, hSX, hc, hd, hf, hk0, hk1, hk2⟩ := hAX.p
    have M3 := mid_at H M rfl rfl rfl rfl hAX hSX hrows
    have hbX := (RowKit.RC.base_gh (k := k) (B := Reads.X) rfl hgX (d := d')).1
    have word : ∀ {o j : Nat} {v : K}, 8 ≤ o → ⟨0, o, 8, .var j⟩ ∈ Reads.X.words →
        gOf Reads.σf (Reads.R3.envAt k g st.data) j = BitVec.ofNat 64 v.lane.toNat →
        WordAt d'.dmem (c.R + BitVec.ofNat 64 (o - 8)) 8 v.lane.toNat := by
      intro o j v ho hmem hj
      have h := Arith.Put.cut_word hAX hmem (x := v.lane.toNat)
        (by show (gOf _ _ j).toNat = _; rw [hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lane_lt v)])
        (by have := lane_lt v; simpa using this)
      rwa [hbX, sub8_add _ _ ho] at h
    have kword : ∀ {o j x : Nat}, 8 ≤ o → ⟨0, o, 4, .var j⟩ ∈ Reads.X.words →
        gOf Reads.σf (Reads.R3.envAt k g st.data) j = BitVec.ofNat 64 x → x < 2 ^ 32 →
        WordAt d'.dmem (c.R + BitVec.ofNat 64 (o - 8)) 4 x := by
      intro o j x ho hmem hj hx
      have h := Arith.Put.cut_word hAX hmem (x := x)
        (by show (gOf _ _ j).toNat = _
            rw [hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hx (by decide))]) hx
      rwa [hbX, sub8_add _ _ ho] at h
    have hf1 : CountsFit 2 s1 := readK_fit hfit h1
    have hf2 : CountsFit 1 s2 := readK_fit hf1 h2
    have b0 : segCnt c.s ac < 2 ^ 32 := by have := hfit ac; unfold segCnt; omega
    have b1 : segCnt s1 ad < 2 ^ 32 := by have := hf1 ad; unfold segCnt; omega
    have b2 : segCnt s2 af < 2 ^ 32 := by have := hf2 af; unfold segCnt; omega
    have ek := cnts_of hcl h1 h2
    have nb : (s2.read af).2.2.seg.nbump = 3 := by
      rw [readK_nbump h3', readK_nbump h2, readK_nbump h1, H.pending.2]
    exact .done _ (.inl ⟨rfl, cv, dv, fv, (s2.read af).2.2, readsE_ok h1 h2 h3',
      { M3 with
        cW := word (o := 32) (j := 43) (by decide) X_words.1 hc
        dW := word (o := 168) (j := 44) (by decide) X_words.2.1 hd
        fW := word (o := 40) (j := 45) (by decide) X_words.2.2.1 hf
        nbump := nb
        k0W := by rw [ek]; exact kword (o := 72) (by decide) X_cnts.1 hk0 b0
        k1W := by rw [ek]; exact kword (o := 120) (by decide) X_cnts.2.1 hk1 b1
        k2W := by rw [ek]; exact kword (o := 152) (by decide) X_cnts.2.2 hk2 b2 }⟩)

/-- **The third read's call** from `R2`, the second read's word in `K`. -/
theorem call_R2 (hp : Placed code k) (hR : E.Ok) (hF : E.Full) (hI : HIn E c.toHCtx) (hK : ReadKE E c.rt c.S)
    (H : OpPre c) (hfit : CountsFit 3 c.s) {ac ad af : Nat} (hroom : Room E c.s 1 4) (hlt : ac < maxCells ∧ ad < maxCells ∧ af < maxCells) (hcl : [ac, ad, af] = cellsOf c) {m : MachineData} (M : Mid c c.s m)
    {cv dv : K} {s1 : SegMem GPow} (h1 : readK c.s ac = .ok (cv, s1))
    (h2' : readK s1 ad = .ok (dv, (s1.read ad).2.2))
    {g : Nat → BitVec 64} {st : MachineState} (hA : M.rc.At k Reads.R2 (Q2 M.rc s1 ad af cv (segCnt c.s ac)) g st)
    {st' : MachineState} (hm : Match (Reads.R2.envAt k g st.data) Reads.wR2.S1 st'.data)
    (hpc : Stop.Ok (Reads.R2.envAt k g st.data) k st' (.call readKLabel 4862))
    (hdw : WordAt st.data.dmem (c.R + BitVec.ofNat 64 2536) 8 dv.lane.toNat)
    (hdk : WordAt st.data.dmem (c.R + BitVec.ofNat 64 2544) 4 (segCnt s1 ad)) :
    Eventually E.tr (GoalCut E k c ac ad af) st' := by
  have P := Mid.pre H M
  obtain ⟨hg, -, ⟨σ2, h2, tb2, hS⟩, -, haf, h43, h46⟩ := hA.p
  have hb0 := (RowKit.RC.base_gh (k := k) (B := Reads.R2) rfl hg (d := st.data)).1
  have h44 : (Sym.load 0 2544 8).eval (Reads.R2.envAt k g st.data) =
      BitVec.ofNat 64 dv.lane.toNat :=
    load_word (o := 2536) hb0 (by decide) hdw
  have h47 : (Sym.load 0 2552 4).eval (Reads.R2.envAt k g st.data) =
      BitVec.ofNat 64 (segCnt s1 ad) := load_word (o := 2544) hb0 (by decide) hdk
  have hfit2 : CountsFit 1 (s1.read ad).2.2 := Arith.Reads.fit_read (readK_fit hfit h1) ad
  obtain ⟨ok, cov, hrsp1, hrdi, hrsi, hr8⟩ := Reads.ok_R2
  have e43 : ∀ d, gC Reads.σd [] [] (Reads.R2.envAt k g st.data) d 43 =
      BitVec.ofNat 64 cv.lane.toNat := fun d ↦
    (gC_var (by decide)).trans
      (((RowKit.RC.env_gh (k := k) (B := Reads.R2) rfl hg).2.2.2.2 43).trans h43)
  have e44 : ∀ d, gC Reads.σd [] [] (Reads.R2.envAt k g st.data) d 44 =
      BitVec.ofNat 64 dv.lane.toNat := fun d ↦ (gC_set (by decide)).trans h44
  have e46 : ∀ d, gC Reads.σd [] [] (Reads.R2.envAt k g st.data) d 46 =
      BitVec.ofNat 64 (segCnt c.s ac) := fun d ↦
    (gC_var (by decide)).trans
      (((RowKit.RC.env_gh (k := k) (B := Reads.R2) rfl hg).2.2.2.2 46).trans h46)
  have e47 : ∀ d, gC Reads.σd [] [] (Reads.R2.envAt k g st.data) d 47 =
      BitVec.ofNat 64 (segCnt s1 ad) := fun d ↦ (gC_set (by decide)).trans h47
  have hnb : (s1.read ad).2.2.seg.nbump + 1 < 2 ^ 8 := by
    rw [Arith.Reads.nbump_read, readK_nbump h1, H.pending.2]; decide
  have hcnt : ((s1.read ad).2.2.slot af).1.count + 1 < 2 ^ 32 := hfit2 af
  refine (Reads.read_call hR hF (M.hin H hI (.refl _) (hroom.mono (Nat.le_refl _) (by decide))) hK P (A := Reads.R2) (B := Reads.R3) (sc := (s1.read ad).2.2)
    (a := af) (v := 42) rfl rfl hA hS ((readK_core h1).1.trans ((SegMem.read_core s1 ad).1))
    (((hroom.uses (r := 3) (k := 0) (j := 1) (readK_uses hlt.1 h1)).uses (r := 2) (k := 0) (j := 1) (.read s1 hlt.2.1)).mono (Nat.le_refl _) (by decide)) hm hpc
    (σ := Reads.σd) (lim := Reads.limD) (o := 2600)
    (Q' := Q3 M.rc (s1.read ad).2.2 af cv dv (segCnt c.s ac) (segCnt s1 ad)) ok hrsp1 hrdi hrsi hr8 haf
    kit_R2.l kit_R2.l0 kit_R2.hi (by norm_num) (by norm_num) hnb hcnt (all_low cov) kit_R2.born kit_R2.gh kit_R2.bd kit_R2.al
    kit_R2.rs fun st2 σ' h' tb' hS' hro2 _ ↦ ⟨⟨σ', h', tb', hS'⟩, hro2, e43 st2.data,
      e44 st2.data, e46 st2.data, e47 st2.data⟩).bindR fun st2 h ↦ ?_
  rcases h with hA3 | hs
  · exact from_R3 hp hR hI H M hroom hlt hcl hfit h1 h2' hA3
  · exact .done _ (.inr (.inr hs))

/-- **From `R2`**: the second read's tag; the third read's call, or the fault. -/
theorem from_R2 (hp : Placed code k) (hR : E.Ok) (hF : E.Full) (hI : HIn E c.toHCtx) (hK : ReadKE E c.rt c.S)
    (H : OpPre c) (hfit : CountsFit 3 c.s) {ac ad af : Nat} (hroom : Room E c.s 1 4) (hlt : ac < maxCells ∧ ad < maxCells ∧ af < maxCells) (hcl : [ac, ad, af] = cellsOf c) {m : MachineData} (M : Mid c c.s m)
    {cv : K} {s1 : SegMem GPow} (h1 : readK c.s ac = .ok (cv, s1))
    {g : Nat → BitVec 64} {st : MachineState} (hA : M.rc.At k Reads.R2 (Q2 M.rc s1 ad af cv (segCnt c.s ac)) g st) :
    Eventually E.tr (GoalCut E k c ac ad af) st := by
  have P := Mid.pre H M
  obtain ⟨hg, hdf, ⟨σ2, h2, tb2, hS⟩, hro, haf, h43, -⟩ := hA.p
  have hb0 := (RowKit.RC.base_gh (k := k) (B := Reads.R2) rfl hg (d := st.data)).1
  have htag := tag_eval (o := 2528) hb0 rfl hro
  have hrows : (s1.read ad).2.2.seg.rows = c.s.seg.rows :=
    (Arith.Reads.rows_read s1 ad).trans (readK_rows h1)
  refine At2.walkE hR hp hA (cut_reads hR (M.hin H hI (.refl _) (hroom.mono (Nat.le_refl _) (by decide))) rfl RowKit.ro2_mkCut hA.p.1) Reads.ok_tag2 ⟨trivial, rfl, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hcs, hpc⟩ := hl
  all_goals dsimp only [CondsOk, AllOf] at hcs
  · rcases hk : inK (s1.read ad).1 with e | dv
    · have hw : WordAt st.data.dmem (c.R + BitVec.ofNat 64 2528) 4 2 := by
        unfold Reads.ReadOut at hro; rw [hk] at hro; exact hro
      obtain ⟨p1, M', w⟩ := fault_leaf H M rfl rfl hA hS hrows born_F.2.1 hw hm hpc Reads.ok_R2F
      exact .done _ (.inr (.inl ⟨9959, 2528, _, e, p1, M', ((readK_core h1).1.trans ((SegMem.read_core s1 ad).1)),
        (((hroom.uses (r := 3) (k := 0) (j := 1) (readK_uses hlt.1 h1)).uses (r := 2) (k := 0) (j := 1) (.read s1 hlt.2.1)).mono (Nat.le_refl _) (by decide)), hrows, w, readsE_err2 h1 (readK_err hk), inK_err_tag hk, .inr (.inl ⟨rfl, rfl, cv, s1, e, h1, hk⟩)⟩))
    · rw [htag, hk] at hcs
      simp at hcs
  · rcases hk : inK (s1.read ad).1 with e | dv
    · rw [htag, hk] at hcs
      simp at hcs
    have hro' := hro
    unfold Reads.ReadOut at hro'
    rw [hk] at hro'
    obtain ⟨-, hdw, hdk⟩ := hro'
    rw [Arith.read_cnt, out16] at hdk
    exact call_R2 hp hR hF hI hK H hfit hroom hlt hcl M h1 (readK_ok hk) hA hm hpc
      (by have h := hdw; rw [out8] at h; exact h) hdk

/-- **The second read's call** from `R1`, the first read's word in `K`. -/
theorem call_R1 (hp : Placed code k) (hR : E.Ok) (hF : E.Full) (hI : HIn E c.toHCtx) (hK : ReadKE E c.rt c.S)
    (H : OpPre c) (hfit : CountsFit 3 c.s) {ac ad af : Nat} (hroom : Room E c.s 1 4) (hlt : ac < maxCells ∧ ad < maxCells ∧ af < maxCells) (hcl : [ac, ad, af] = cellsOf c) {m : MachineData} (M : Mid c c.s m)
    {cv : K} (h1' : readK c.s ac = .ok (cv, (c.s.read ac).2.2))
    {g : Nat → BitVec 64} {st : MachineState} (hA : M.rc.At k Reads.R1 (Q1 M.rc ac ad af) g st)
    {st' : MachineState} (hm : Match (Reads.R1.envAt k g st.data) Reads.wR1.S1 st'.data)
    (hpc : Stop.Ok (Reads.R1.envAt k g st.data) k st' (.call readKLabel 4850))
    (hcw : WordAt st.data.dmem (c.R + BitVec.ofNat 64 2464) 8 cv.lane.toNat)
    (hck : WordAt st.data.dmem (c.R + BitVec.ofNat 64 2472) 4 (segCnt c.s ac)) :
    Eventually E.tr (GoalCut E k c ac ad af) st' := by
  have P := Mid.pre H M
  obtain ⟨hg, -, ⟨σ1, h1, tb1, hS⟩, -, had, haf⟩ := hA.p
  have hb0 := (RowKit.RC.base_gh (k := k) (B := Reads.R1) rfl hg (d := st.data)).1
  have h43 : (Sym.load 0 2472 8).eval (Reads.R1.envAt k g st.data) =
      BitVec.ofNat 64 cv.lane.toNat :=
    load_word (o := 2464) hb0 (by decide) hcw
  have h46 : (Sym.load 0 2480 4).eval (Reads.R1.envAt k g st.data) =
      BitVec.ofNat 64 (segCnt c.s ac) := load_word (o := 2472) hb0 (by decide) hck
  have hfit2 : CountsFit 2 (c.s.read ac).2.2 := Arith.Reads.fit_read hfit ac
  obtain ⟨ok, cov, hrsp1, hrdi, hrsi, hr8⟩ := Reads.ok_R1
  have e42 : ∀ d, ((gC Reads.σc [] [] (Reads.R1.envAt k g st.data) d 42).setWidth 32).toNat =
      af := fun d ↦ by
    rw [gC_var (by decide), (RowKit.RC.env_gh (k := k) (B := Reads.R1) rfl hg).2.2.2.2 42]
    exact haf
  have e43 : ∀ d, gC Reads.σc [] [] (Reads.R1.envAt k g st.data) d 43 =
      BitVec.ofNat 64 cv.lane.toNat := fun d ↦ (gC_set (by decide)).trans h43
  have e46 : ∀ d, gC Reads.σc [] [] (Reads.R1.envAt k g st.data) d 46 =
      BitVec.ofNat 64 (segCnt c.s ac) := fun d ↦ (gC_set (by decide)).trans h46
  have hnb : (c.s.read ac).2.2.seg.nbump + 1 < 2 ^ 8 := by
    rw [Arith.Reads.nbump_read, H.pending.2]; decide
  have hcnt : ((c.s.read ac).2.2.slot ad).1.count + 1 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_succ _) (hfit2 ad)
  refine (Reads.read_call hR hF (M.hin H hI (.refl _) (hroom.mono (Nat.le_refl _) (by decide))) hK P (A := Reads.R1) (B := Reads.R2) (sc := (c.s.read ac).2.2)
    (a := ad) (v := 41) rfl rfl hA hS ((SegMem.read_core c.s ac).1) ((hroom.uses (r := 3) (k := 0) (j := 1) (.read c.s hlt.1)).mono (Nat.le_refl _) (by decide)) hm hpc
    (σ := Reads.σc) (lim := Reads.limC) (o := 2528)
    (Q' := Q2 M.rc (c.s.read ac).2.2 ad af cv (segCnt c.s ac)) ok hrsp1 hrdi hrsi hr8 had
    kit_R1.l kit_R1.l0 kit_R1.hi (by norm_num) (by norm_num) hnb hcnt (all_low cov) kit_R1.born kit_R1.gh kit_R1.bd kit_R1.al
    kit_R1.rs fun st2 σ' h' tb' hS' hro2 _ ↦ ⟨⟨σ', h', tb', hS'⟩, hro2, e42 st2.data,
      e43 st2.data, e46 st2.data⟩).bindR fun st2 h ↦ ?_
  rcases h with hA2 | hs
  · exact from_R2 hp hR hF hI hK H hfit hroom hlt hcl M h1' hA2
  · exact .done _ (.inr (.inr hs))

/-- **From `R1`**: the first read's tag; the second read's call, or the fault. -/
theorem from_R1 (hp : Placed code k) (hR : E.Ok) (hF : E.Full) (hI : HIn E c.toHCtx) (hK : ReadKE E c.rt c.S)
    (H : OpPre c) (hfit : CountsFit 3 c.s) {ac ad af : Nat} (hroom : Room E c.s 1 4) (hlt : ac < maxCells ∧ ad < maxCells ∧ af < maxCells) (hcl : [ac, ad, af] = cellsOf c) {m : MachineData} (M : Mid c c.s m)
    {g : Nat → BitVec 64} {st : MachineState} (hA : M.rc.At k Reads.R1 (Q1 M.rc ac ad af) g st) :
    Eventually E.tr (GoalCut E k c ac ad af) st := by
  have P := Mid.pre H M
  obtain ⟨hg, hdf, ⟨σ1, h1, tb1, hS⟩, hro, had, haf⟩ := hA.p
  rw [Mid.rc_s] at hro hS
  have hb0 := (RowKit.RC.base_gh (k := k) (B := Reads.R1) rfl hg (d := st.data)).1
  have htag := tag_eval (o := 2456) hb0 rfl hro
  have hrows : (c.s.read ac).2.2.seg.rows = c.s.seg.rows := Arith.Reads.rows_read c.s ac
  refine At2.walkE hR hp hA (cut_reads hR (M.hin H hI (.refl _) (hroom.mono (Nat.le_refl _) (by decide))) rfl RowKit.ro2_mkCut hA.p.1) Reads.ok_tag1 ⟨trivial, rfl, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hcs, hpc⟩ := hl
  all_goals dsimp only [CondsOk, AllOf] at hcs
  · rcases hk : inK (c.s.read ac).1 with e | cv
    · have hw : WordAt st.data.dmem (c.R + BitVec.ofNat 64 2456) 4 2 := by
        unfold Reads.ReadOut at hro; rw [hk] at hro; exact hro
      obtain ⟨p1, M', w⟩ := fault_leaf H M rfl rfl hA hS hrows born_F.1 hw hm hpc Reads.ok_R1F
      exact .done _ (.inr (.inl ⟨9952, 2456, _, e, p1, M', ((SegMem.read_core c.s ac).1),
        ((hroom.uses (r := 3) (k := 0) (j := 1) (.read c.s hlt.1)).mono (Nat.le_refl _) (by decide)), hrows, w, readsE_err1 (readK_err hk), inK_err_tag hk, .inl ⟨rfl, rfl, e, hk⟩⟩))
    · rw [htag, hk] at hcs
      simp at hcs
  · rcases hk : inK (c.s.read ac).1 with e | cv
    · rw [htag, hk] at hcs
      simp at hcs
    have hro' := hro
    unfold Reads.ReadOut at hro'
    rw [hk] at hro'
    obtain ⟨-, hcw, hck⟩ := hro'
    rw [Arith.read_cnt, out16] at hck
    exact call_R1 hp hR hF hI hK H hfit hroom hlt hcl M (readK_ok hk) hA hm hpc
      (by have h := hcw; rw [out8] at h; exact h) hck

/-- **The reads up to a fault's block**: from the reads' entry (4830) to the row's entry, to the block of the first read whose word is not in `K`, or to a stop. -/
theorem reads_cut (hp : Placed code k) (hR : E.Ok) (hF : E.Full) (hI : HIn E c.toHCtx) (hK : ReadKE E c.rt c.S)
    {ac ad af : Nat} {m : MachineData} (H : OpPre c) (hFr : JumpFrame c) (hac : ac < maxCells) (had : ad < maxCells) (haf : af < maxCells)
    (hroom : Room E c.s 1 4) (hfit : CountsFit 3 c.s) (hcl : [ac, ad, af] = cellsOf c) (hD : CellsDone c ac ad af m) :
    Eventually E.tr (GoalCut E k c ac ad af) ⟨m, Host.addrOf (k + 4830)⟩ := by
  have hlt := And.intro hac (And.intro had haf)
  have M := mid_of_cells H hFr hD
  have P := Mid.pre H M
  let x : Nat → BitVec 64 := fun j ↦
    if j = 31 then BitVec.ofNat 64 c.prog else if j = 40 then reg m .rbx
    else if j = 41 then reg m .r12 else if j = 42 then reg m .r14 else 0
  have hg := RowKit.RC.gE_gh P.toLoc x
  have b0 := (RowKit.RC.base_gh (k := k) (B := Reads.E) rfl hg (d := M.rc.m)).1
  have hA0 : M.rc.At k Reads.E (fun _ _ ↦ True) (M.rc.gE x) ⟨m, Host.addrOf (k + 4830)⟩ :=
    RowKit.RC.entry_at P (D := Reads.D) (i := 4830)
      (regs := [(.rbx, .var 40), (.r12, .var 41), (.r14, .var 42)]) (ws := [Reads.progW])
      (ret := 4838) x
      (fun p hp ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> rfl)
      (fun w hw j hj ↦ by
        simp only [List.mem_singleton] at hw
        subst hw
        show M.rc.m.dmem.get? ((Reads.E.envAt k (M.rc.gE x) M.rc.m).base 0 +
          BitVec.ofNat 64 (96 + j)) = some (Sym.byteOf ((Sym.var 31).eval
            (Reads.E.envAt k (M.rc.gE x) M.rc.m)) j)
        rw [b0]
        exact known_of_wordAt (FrameAddress.frameW M.progW)
          (by show (BitVec.ofNat 64 c.prog).toNat = _
              exact toNat_ofNat_of_wordAt M.progW le_rfl) j hj)
      trivial
  -- The cells, as the call's argument takes them.
  have cell : ∀ {v : BitVec 64} {a : Nat}, v.toNat = a → a < maxCells → (v.setWidth 32).toNat = a :=
    fun hv ha ↦ by
      rw [BitVec.toNat_setWidth, hv]
      exact Nat.mod_eq_of_lt (lt_trans ha (by decide))
  refine At2.walkE hR hp hA0 (cut_reads hR (M.hin H hI (.refl _) (hroom.mono (Nat.le_refl _) (by decide))) rfl RowKit.ro2_mkCut hA0.p.1) Reads.wE ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨ok, cov, hrsp1, hrdi, hrsi, hr8⟩ := Reads.ok_E
  have hv : ∀ d, ∀ j, 40 ≤ j → j ≤ 42 →
      gC [] [] [] (Reads.E.envAt k (M.rc.gE x) m) d j = x j := fun d j h1 h2 ↦ by
    rw [gC_var rfl, (RowKit.RC.env_gh (k := k) (B := Reads.E) rfl hg).2.2.2.2 j]
    simp only [RowKit.RC.gE, show ¬ j < 18 by omega, show j ≠ 20 by omega, show j ≠ 27 by omega,
      show j ≠ 33 by omega, ↓reduceIte]
  have hB : ∀ st2 : MachineState, ∀ σ' h' tb', M.rc.Seg σ' h' (c.s.read ac).2.2 tb' st2.data →
      Reads.ReadOut (c.s.read ac) (M.rc.c.R + BitVec.ofNat 64 2456) st2.data →
      st2.data.df = false →
      Q1 M.rc ac ad af (gC [] [] [] (Reads.E.envAt k (M.rc.gE x) m) st2.data) st2.data :=
    fun st2 σ' h' tb' hS hro _ ↦ ⟨⟨σ', h', tb', hS⟩, hro,
      cell (by rw [hv _ 41 (by decide) (by decide)]; exact hD.r12) had,
      cell (by rw [hv _ 42 (by decide) (by decide)]; exact hD.r14) haf⟩
  have h40 : ((M.rc.gE x 40).setWidth 32).toNat = ac := cell hD.rbx hac
  have hnb : c.s.seg.nbump + 1 < 2 ^ 8 := by rw [H.pending.2]; decide
  have hcnt : (c.s.slot ac).1.count + 1 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right _ 2) 1) (hfit ac)
  refine (Reads.read_call hR hF (M.hin H hI (.refl _) (hroom.mono (Nat.le_refl _) (by decide))) hK P (A := Reads.E) (B := Reads.R1) (sc := c.s) (a := ac) (v := 40)
    rfl rfl hA0 P.seg (.refl _) (hroom.mono (Nat.le_refl _) (by decide)) hm hpc
    (σ := []) (lim := Reads.limR) (o := 2456) (Q' := Q1 M.rc ac ad af) ok hrsp1 hrdi hrsi hr8
    h40 kit_E.l kit_E.l0 kit_E.hi (by norm_num) (by norm_num) hnb hcnt (all_low cov)
    kit_E.born kit_E.gh kit_E.bd kit_E.al kit_E.rs hB).bindR
    fun st2 h ↦ ?_
  rcases h with hA1 | hs
  · exact from_R1 hp hR hF hI hK H hfit hroom hlt hcl M hA1
  · exact .done _ (.inr (.inr hs))


/-- **`reads`' contract**, its code placed at `k`, `{closure#17}`'s and `ExecError::new`'s
contracts given. -/
theorem reads_spec (hp : Placed code k) (hR : E.Ok) (hF : E.Full) (hI : HIn E c.toHCtx) (hK : ReadKE E c.rt c.S)
    (hE : ExecErrorNewE E c.rt c.S) : ReadsSpec E k c := by
  intro ac ad af m H hFr hac had haf hroom hfit hcl hD
  refine (reads_cut hp hR hF hI hK H hFr hac had haf hroom hfit hcl hD).bindR fun st h ↦ ?_
  rcases h with h | ⟨i, o, s', e, hpc, M', hr, hroom', -, w, hrd, htag, hi⟩ | hs
  · exact .done _ (.inl h)
  · have key : Eventually E.tr (fun st ↦ (st.pc = Host.addrOf (k + 10053) ∧ OpErrOut c (fw c) 2 10053 st.data) ∨ E.Stp st) ⟨st.data, Host.addrOf (k + i)⟩ := by
      rcases hi with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · exact fault_at hp hR hF hI hE H M' hr hroom' Reads.wF1 Reads.ok_F1 Reads.exit1 (by decide) (by decide) w
      · exact fault_at hp hR hF hI hE H M' hr hroom' Reads.wF2 Reads.ok_F2 Reads.exit2 (by decide) (by decide) w
      · exact fault_at hp hR hF hI hE H M' hr hroom' Reads.wF3 Reads.ok_F3 Reads.exit3 (by decide) (by decide) w
    obtain ⟨d, pc⟩ := st
    obtain rfl : pc = Host.addrOf (k + i) := hpc
    refine key.monoR fun st h ↦ ?_
    rcases h with ⟨hpc', hO⟩ | hs
    · exact .inr (.inl ⟨hpc', e, hrd, by rw [htag]; exact hO⟩)
    · exact .inr (.inr hs)
  · exact .done _ (.inr (.inr hs))

end

#guard_axioms reads_cut
#guard_axioms reads_spec

end ProverX64V3Clmul.Execute.SegWalk.Jump
