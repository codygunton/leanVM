module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps26
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The segment worker (x86-64): the counts (nodes 28, 29)

`cntS_step`: the streams copied, with no counts `walk::<Segment>`'s call (`atW`), else the
counts' `calloc(4 n_c, 1)` (`callocC`; its size fits by `WorkerPre.countsLow`). `callocC_step`: a
stop on a null pointer, else `atW`. At `atW` the run's words (`RunG`): the counts' length, the
pc, `start(a)`'s frame and `next_free` in `u32` arithmetic (`lin32`), the stream.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable foldHash)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (emptyGroupLabel)
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

/-! ## The run's words -/

theorem lin_mod (u v k : Nat) :
    (u % 2 ^ 32 + v % 2 ^ 32 * (k % 2 ^ 64) % 2 ^ 32) % 2 ^ 32 = (u + k * v) % 2 ^ 32 := by
  rw [Nat.mul_comm k v]
  simp [Nat.add_mod, Nat.mul_mod]

section
variable [Host]

/-- **`u + (a - 2) v` in `u32` arithmetic**, `u` and `v` ghosts' `u32`s, `a` ghost 30 (`fpA`,
`nfA`). -/
theorem lin32 {E : Env} {p q u v a : Nat} (hu : E.vars p = BitVec.ofNat 64 u)
    (hv : E.vars q = BitVec.ofNat 64 v) (h30 : E.vars 30 = BitVec.ofNat 64 a) (ha : 2 ≤ a)
    (hu32 : u < 2 ^ 32) (hv32 : v < 2 ^ 32) :
    (Sym.bin .add .W32 (lo32 (.var p)) (.bin .mul .W32 (lo32 (.var q)) am2)).eval E =
      BitVec.ofNat 64 ((u + (a - 2) * v) % 2 ^ 32) := by
  have hm : am2.eval E = BitVec.ofNat 64 (a - 2) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551614) (E.vars 30) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h30, BitVec.add_comm]
    exact sub2_val ha
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .add .W32 (UnOp.apply (.bytes 0 4) .W64 (E.vars p))
    (BinOp.apply .mul .W32 (UnOp.apply (.bytes 0 4) .W64 (E.vars q)) (am2.eval E))).toNat = _
  rw [toNat_add32, toNat_mul32, toNat_lo32, toNat_lo32, hu, hv, hm, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : u < 2 ^ 64), Nat.mod_eq_of_lt (by omega : v < 2 ^ 64),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide) :
      (u + (a - 2) * v) % 2 ^ 32 < 2 ^ 64)]
  exact lin_mod u v (a - 2)

end

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] [Host] {c : Call T}

/-- **The run's words at `atW`**, from a leaf's ghosts `σRun cp pc` at a cut of segment `cc`. -/
theorem runG_of (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Nat → Cell} {d : MachineData} (hmid : Mid c cc σ' bl xb F d)
    (hhi : cc < c.hi) {E : Env} (hm : E.mem0 = d.dmem) (h9 : E.base 9 = c.E.pr)
    {g : Nat → BitVec 64} (hv : ∀ j, E.vars j = g j) (hpg : PredG c g) (hg : Ghosts c g cc)
    {cp pc : Sym} {g' : Nat → BitVec 64}
    (hσ : ∀ j ∈ [170, 171, 172, 173], g' j = (sv (σRun cp pc) j).eval E)
    (h129 : g' 129 = BitVec.ofNat 64 c.pcs) (h147 : g' 147 = BitVec.ofNat 64 c.p.pc) :
    RunG c g' cc := by
  have W : ∀ {o n v : Nat}, o + n ≤ 96 → WordAt c.m0.dmem (c.E.pr + BitVec.ofNat 64 o) n v →
      E.load 9 o n = BitVec.ofNat 64 v := fun ho hw ↦
    load_of h9 (by rw [hm]; exact hmid.word he hhi Call.pr_mem (by simpa [predBytes] using ho) hw)
  have hlen : cc < c.bs.length := Nat.lt_trans hhi he.hi
  have ha : 2 ≤ c.ka cc := he.two cc hlen
  have h30 : E.vars 30 = BitVec.ofNat 64 (c.ka cc) := (hv 30).trans hg.a
  refine ⟨h129, h147, (hσ 173 (by simp)).trans (W (by decide) he.pred.pc), ?_, ?_,
    (hσ 172 (by simp)).trans (W (by decide) he.pred.stream)⟩
  · rw [hσ 170 (by simp)]
    exact lin32 ((hv 110).trans hpg.fp) ((hv 111).trans hpg.stride) h30 ha
      (wordAt_lt4 he.pred.fp) (wordAt_lt4 he.pred.stride)
  · rw [hσ 171 (by simp)]
    exact lin32 ((hv 108).trans hpg.nf) ((hv 109).trans hpg.dnf) h30 ha
      (wordAt_lt4 he.pred.nextFree) (wordAt_lt4 he.pred.dnf)

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- **The streams copied stay** while the copy's block does. -/
theorem StreamsDone.keep {g g' : Nat → BitVec 64} {cc : Nat} {sx : List Region} {d d' : DataMem}
    (h : StreamsDone c g cc sx d) (h134 : g' 134 = g 134)
    (hs : ∀ q ∈ sx, ∀ i < q.2, d'.get? (q.1 + BitVec.ofNat 64 i) = d.get? (q.1 + BitVec.ofNat 64 i)) :
    StreamsDone c g' cc sx d' := by
  rcases h with ⟨h0, h8, rfl⟩ | ⟨hpos, hn, rfl, hc⟩
  · exact .inl ⟨h0, h134.trans h8, rfl⟩
  · refine .inr ⟨hpos, by rw [h134]; exact hn, by rw [h134], ?_⟩
    rw [h134]
    exact hc.keep fun i hi ↦ hs (g 134, 40 * c.ns) (by simp) i hi

end

/-! ## The steps -/

section
variable {T : Type} [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

omit [Host] in
/-- `own1Idx` has none of the run's ghosts. -/
theorem own1_run : ∀ j ∈ own1Idx, j ≠ 129 ∧ j ≠ 133 ∧ j ≠ 134 ∧ j ≠ 147 ∧ j ≠ 148 ∧ j ≠ 170 ∧
    j ≠ 171 ∧ j ≠ 172 ∧ j ≠ 173 := by
  unfold own1Idx; decide

omit [Host] in
theorem hdr_run : ∀ j ∈ [61, 62, 102, 103], j ≠ 129 ∧ j ≠ 133 ∧ j ≠ 134 ∧ j ≠ 147 ∧ j ≠ 148 ∧
    j ≠ 170 ∧ j ≠ 171 ∧ j ≠ 172 ∧ j ≠ 173 := by
  decide

/-- **After the streams' copy**: with no counts, `walk::<Segment>`'s call; else the counts'
`calloc`'s return. -/
theorem cntS_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 28) cntS (PcN c) g st) : Goal k ρ c 28 g st := by
  obtain ⟨cc, cb, sb, t0, sx, ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, hO, hSD⟩ := hA.p
  have hbg : BaseG c g := base_of rfl rfl he hA
  obtain ⟨-, -, -, -, -, -, -, -, -, hokW, hokC, -⟩ := ok_streams
  obtain ⟨-, -, -, -, -, -, -, -, rsp1, rdi1, rsi1, -⟩ := ok_streams_regs
  set E := cntS.envAt k g st.data with hE
  have h0 := region0 (B := cntS) rfl hA
  have hrs : cntS.rs.take 16 = segRs := rfl
  have h9 : E.base 9 = c.E.pr := (seg_base hrs g st.data (by decide) rfl).trans hg.pr
  have h13 : E.base 13 = c.E.sv := (seg_base hrs g st.data (by decide) rfl).trans hg.sv
  have h14 : E.base 14 = c.E.cv := (seg_base hrs g st.data (by decide) rfl).trans hg.cv
  obtain ⟨-, -, l14⟩ := run_loads he hmid hhi rfl h13 h14
  have hlow := he.countsLow
  have hpcs64 : c.pcs < 2 ^ 64 := by omega
  have hpc9 : E.load 9 80 4 = BitVec.ofNat 64 c.p.pc :=
    load_of h9 (hmid.word he hhi Call.pr_mem (by simp [predBytes]) he.pred.pc)
  have hk : ∀ {d : MachineData} {S : SState}, Match E S d → Kept st.data.dmem d.dmem :=
    fun hm ↦ hm.kept_ro hA.wf
  have hsb : ∀ q ∈ sb ++ cb, q ∈ sx ++ sb ++ cb := fun q hq ↦ by
    rw [List.append_assoc]; exact List.mem_append_right _ hq
  have hsx : ∀ q ∈ sx, q ∈ sx ++ sb ++ cb := fun q hq ↦ by
    rw [List.append_assoc]; exact List.mem_append_left _ hq
  -- the test `n_c = 0`
  have nzE := fun {b : Bool} (h : (SBool.cmp .eq .W64 (.bin .and .W64 ncS ncS) (.lit 0)).eval E = b) ↦
    (nz_eval (E := E) (x := ncS) l14 hpcs64).symm.trans h
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hg hhi) wCntS ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no counts: `walk::<Segment>`'s call
    have hm : Match E wCntS.S0 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + atW.i) := hpc
    have hn0 : c.pcs = 0 := of_decide_eq_true (nzE hc.1)
    simp only [edgeL, Bool.and_eq_true] at hokW
    set σ : List (Nat × Sym) := (129, ncS) :: σRun (.lit 4) (.load 9 80 4) with hσ
    have hK : KeepsG σ = true := rfl
    have hkeep := gOf_keep hK E
    set g' := gOf σ E with hg'
    have k' : ∀ j, j ≠ 129 → j ≠ 148 → j ≠ 147 → j ≠ 170 → j ≠ 171 → j ≠ 172 → j ≠ 173 →
        g' j = g j := fun j a b c d e f h ↦
      gOf_none (by simp only [σ, σRun, List.lookup, beq_eq_false_iff_ne.mpr a,
        beq_eq_false_iff_ne.mpr b, beq_eq_false_iff_ne.mpr c, beq_eq_false_iff_ne.mpr d,
        beq_eq_false_iff_ne.mpr e, beq_eq_false_iff_ne.mpr f, beq_eq_false_iff_ne.mpr h]) E
    have hk1 : ∀ j ∈ own1Idx, g' j = g j := fun j hj ↦ by
      obtain ⟨x1, -, -, x2, x3, x4, x5, x6, x7⟩ := own1_run j hj
      exact k' j x1 x3 x2 x4 x5 x6 x7
    have hg2 : Ghosts c g' cc := hg.keep hkeep
    have hpg' : PredG c g' := ⟨(hk1 39 (by decide)).trans hO.pred.n, hO.pred.nlt,
      (hk1 108 (by decide)).trans hO.pred.nf, (hk1 109 (by decide)).trans hO.pred.dnf,
      (hk1 110 (by decide)).trans hO.pred.fp, (hk1 111 (by decide)).trans hO.pred.stride⟩
    have hs := hm.sameOutside_within hA.wf (edgeOk2_within hokW.1)
    have hmid' := hmid.leaf he hlo hhi (hk hm) h0 hs
    have hB : At2 k c.m0 frameSize c.Out (heap c 30) atW (fun g2 d2 ↦ (∀ i < 32,
        d2.dmem.get? (c.seedsA + BitVec.ofNat 64 i) =
          st.data.dmem.get? (c.seedsA + BitVec.ofNat 64 i)) → PwC c g2 d2) g' st' := by
      refine hA.next hm hpc hokW.1 (fresh2_none (by decide))
        (seg_aliases hg2 (segRs_get10 (B := atW) rfl _) (segRs_get15 (B := atW) rfl _)
          fun _ ↦ rfl)
        (seg_bounds hpg' fun _ ↦ rfl) (covered_cov (fun _ _ ↦ rfl) hokW.2 fun _ h ↦ h)
        fun hhdr ↦ ?_
      show PwC c g' st'.data
      refine ⟨cc, cb, sb, t0, sx, [], ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl, hmid'⟩,
        hO.leaf he hk1 hmid hsb h0 hs hhdr,
        hSD.keep (k' 134 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)) (fun q hq i hi ↦ leaf_off he h0 hs (hmid.blk_off he (hsx q hq) hi)),
        .inl ⟨hn0, rfl, rfl⟩, ?_⟩
      refine runG_of he hmid hhi rfl h9 (fun _ ↦ rfl) hO.pred hg (cp := .lit 4)
        (pc := .load 9 80 4) (fun j hj ↦ ?_) l14 hpc9
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> rfl
    exact .done _ (.inr ⟨30, _, At2.hdr hA hB rfl rfl (hdr_post (B := cntS) rfl)
      (fun w hw ↦ by
        have h := hdr_postOwn w hw
        simp only [hdrWords, List.mem_cons, List.not_mem_nil, or_false] at hw
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_filter.mpr ⟨h, by rcases hw with rfl | rfl | rfl | rfl <;> rfl⟩))))
      (fun j hj ↦ by
        obtain ⟨x1, -, -, x2, x3, x4, x5, x6, x7⟩ := hdr_run j hj
        exact k' j x1 x3 x2 x4 x5 x6 x7),
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) (hkeep 26 (by decide))⟩)
  · -- `calloc(4 n_c, 1)`
    have hm : Match E wCntS.S1 st1.data := hm
    have hn0 : c.pcs ≠ 0 := of_decide_eq_false (nzE hc.1)
    simp only [callL, Bool.and_eq_true] at hokC
    have hw : writesWithin wCntS.S1 lim0 = true := by
      have := hokC.1
      simp only [callOk2, Bool.and_eq_true] at this
      exact this.1.1.1.1.2
    have hbase : rspOf st1.data = c.fr.base := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ rsp1,
        show (Sym.ptr 0 0 : Sym) = Sym.ptr 0 ((0 : Nat) : Int) from rfl, eval_ptr h0]
      exact BitVec.add_zero _
    have hs := hm.sameOutside_within hA.wf hw
    have hmid1 := hmid.leaf he hlo hhi (hk hm) h0 hs
    have hPc : RtPre c.rt c.S σ' st1.data ∧ st1.data.df = false :=
      ⟨he.ok.rtPre_call hmid1.rt hbase hmid1.kept.toRel, hm.df.trans hdf⟩
    have hn : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = 4 * c.pcs := by
      have e1 : (reg st1.data .rdi).toNat = 4 * c.pcs := by
        show (st1.data.regs.get64 .rdi).toNat = _
        rw [hm.regs .rdi _ rdi1]
        show (BinOp.apply .mul .W64 (E.load 14 16 8) (BitVec.ofNat 64 4)).toNat = _
        simp only [BinOp.apply, low_W64, ext_W64, l14, BitVec.toNat_mul, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hpcs64, show (4 : Nat) % 2 ^ 64 = 4 from rfl,
          Nat.mod_eq_of_lt (by omega : c.pcs * 4 < 2 ^ 64)]
        omega
      have e2 : (reg st1.data .rsi).toNat = 1 := by
        show (st1.data.regs.get64 .rsi).toNat = _
        rw [hm.regs .rsi _ rsi1]
        rfl
      rw [e1, e2, Nat.mul_one]
    set σ : List (Nat × Sym) := [(129, ncS), (147, .load 9 80 4)] with hσ
    have hK : KeepsG σ = true := rfl
    have hK' := gC_keep hK (res := [(.rax, 133)]) rfl E
    refine (At2.callR (P' := fun g2 d2 ↦ (∀ i < 32,
        d2.dmem.get? (c.seedsA + BitVec.ofNat 64 i) =
          st.data.dmem.get? (c.seedsA + BitVec.ofNat 64 i)) → PcC c g2 d2) hA hm hpc
      (hρ.calloc σ') ⟨⟨hPc.1, by rw [hn]; omega, .of (by rw [hbase]; exact he.base_al) hPc.2⟩, hρ.onStk he hbase⟩ rfl (σ := σ) (res := [(.rax, 133)]) (resM := []) (p := 16) (lim := lim0)
      (clim := []) (cp := []) (Rc := c.fr.rtFoot σ' st1.data (fun _ ↦ False)) hokC.1
      fun st2 ⟨hcp, hdf2⟩ ↦ ?_).monoR fun st2 hB ↦
        .inr ⟨29, _, At2.hdr hA hB rfl rfl (hdr_post (B := cntS) rfl)
          (fun w hw ↦ by
            have h := hdr_postOwn w hw
            simp only [hdrWords, List.mem_cons, List.not_mem_nil, or_false] at hw
            exact List.mem_append_left _ (List.mem_append_left _
              (List.mem_filter.mpr ⟨h, by rcases hw with rfl | rfl | rfl | rfl <;> rfl⟩)))
          (fun j hj ↦ by
            obtain ⟨x1, x2, -, x3, -⟩ := hdr_run j hj
            show gC σ _ _ E st2.data j = g j
            simp only [gC, List.find?, show ((133 : Nat) == j) = false from by
              simpa using Ne.symm x2]
            exact gOf_none (by simp only [σ, List.lookup, beq_eq_false_iff_ne.mpr x1,
              beq_eq_false_iff_ne.mpr x3]) E),
          μ_lt (by decide) (by decide) (by decide) (by decide) (by decide)
            (gC_keep hK rfl E st2.data 26 (by decide))⟩
    obtain ⟨σ'', hal, hz⟩ := hcp
    rw [hn] at hal hz
    have hk12 : Kept st1.data.dmem st2.data.dmem := hρ.kept hmid1.rt.at'.1 hal.1
    set g2 := gC σ [(.rax, 133)] [] E st2.data with hg2
    have v : ∀ j, j ≠ 133 → g2 j = (sv σ j).eval E := fun j hj ↦ by
      simp only [hg2, gC, List.find?, show ((133 : Nat) == j) = false from by
        simpa using (Ne.symm hj)]
    have k2 : ∀ j, j ≠ 129 → j ≠ 147 → j ≠ 133 → g2 j = g j := fun j x1 x2 x3 ↦ by
      rw [v j x3]
      exact gOf_none (by simp only [σ, List.lookup, beq_eq_false_iff_ne.mpr x1,
        beq_eq_false_iff_ne.mpr x2]) E
    have hk1 : ∀ j ∈ own1Idx, g2 j = g j := fun j hj ↦ by
      obtain ⟨x1, x2, -, x3, -⟩ := own1_run j hj
      exact k2 j x1 x3 x2
    have hg' : Ghosts c g2 cc := hg.keep (hK' st2.data)
    have hrt : ∀ xb, c.fr.RtNow σ'' (xb ++ doneBlocks bl c.lo cc) st2.data →
        (∀ b ∈ xb, ∀ i < b.2, ¬DoneFoot c cc bl (b.1 + BitVec.ofNat 64 i)) →
        (ProverAsm.Statement.TranscriptTier.Disjoint xb ∧ ∀ b ∈ xb, 0 < b.2) →
        InSeg c g2 cc xb (c.x0 cc).1.1.cells st2.data := fun xb hrt hxb hxd ↦
      ⟨hlo, hhi, hg', hdf2, σ'', bl, hmid1.call he hlo hhi hbase (fun _ h ↦ h.elim)
        (fun _ h ↦ h.elim) hal.1 hk12 hrt hxb hxd⟩
    -- the bytes the facts read: off the frame (the leaf), not the runtime's (the call)
    have hblk : ∀ q ∈ sx ++ sb ++ cb, ∀ i < q.2, st2.data.dmem.get? (q.1 + BitVec.ofNat 64 i) =
        st.data.dmem.get? (q.1 + BitVec.ofNat 64 i) := fun q hq i hi ↦
      (Mid.block_same he hmid1 hbase (fun _ h ↦ h.elim) hal.1 hq i hi).trans
        (leaf_off he h0 hs (hmid.blk_off he hq hi))
    have hgrp : ∀ i < 16, st2.data.dmem.get? (addrOf emptyGroupLabel + BitVec.ofNat 64 i) =
        st.data.dmem.get? (addrOf emptyGroupLabel + BitVec.ofNat 64 i) := fun i hi ↦
      (clean_call he hmid1.rt hbase hmid1.kept hal.1 (he.read_clean Call.group_mem) hi id).trans
        (leaf_off he h0 hs (read_off he Call.group_mem hi))
    refine ⟨callEff_seg he hmid1.rt hbase hmid1.kept (fun _ h ↦ h.elim) hal.1 hk12
        (fun r b n hr ↦ .inl (seg_clean16R he rfl hbg hg hhi r b n hr)) (fun _ _ _ _ h ↦ h)
        (fun r b n hr i hi ↦ hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)),
      ?_, fresh2_none (by decide), ?_, ?_, ?_, fun hhdr ↦ ?_⟩
    · intro q hq; cases hq
    · exact seg_aliases hg' (segRs_get10 (B := callocC) rfl _) (segRs_get15 (B := callocC) rfl _)
        fun _ ↦ rfl
    · exact seg_bounds (c := c) ⟨(hk1 39 (by decide)).trans hO.pred.n, hO.pred.nlt,
        (hk1 108 (by decide)).trans hO.pred.nf, (hk1 109 (by decide)).trans hO.pred.dnf,
        (hk1 110 (by decide)).trans hO.pred.fp, (hk1 111 (by decide)).trans hO.pred.stride⟩
        fun _ ↦ rfl
    · exact fun a h ↦ h.elim (fun h ↦ .inl (covered_all (gC_gok _ _ _ _ _) hokC.2 h))
        (fun h ↦ Or.inr (Or.inl h))
    have hO2 : Own1 c g2 cc cb sb t0 st2.data :=
      hO.keep hk1 hhdr (fun q hq ↦ hblk q (by
        rw [List.append_assoc]; exact List.mem_append_right _ hq)) hgrp
    have hSD2 : StreamsDone c g2 cc sx st2.data.dmem :=
      hSD.keep (k2 134 (by decide) (by decide) (by decide)) fun q hq ↦ hblk q (hsx q hq)
    have h129 : g2 129 = BitVec.ofNat 64 c.pcs := (v 129 (by decide)).trans l14
    have h147 : g2 147 = BitVec.ofNat 64 c.p.pc := (v 147 (by decide)).trans hpc9
    rcases hal.2 with ⟨h0', hlive⟩ | ⟨h0', hH, -, hlive⟩
    · exact ⟨cc, cb, sb, t0, sx, [], hrt _ (Fr.RtNow.same hmid1.rt hmid1.kept.toRel hal.1 hlive.1 hal.2.2)
        hmid1.xbFoot hmid1.xbDisj, hO2, hSD2, Nat.pos_of_ne_zero hn0, h129, h147,
        .inl ⟨h0', rfl, hlive.2⟩⟩
    · have hrt2 := Fr.RtNow.alloc he.ok hmid1.rt hmid1.kept.toRel hal.1 hH hlive hal.2.2
      refine ⟨cc, cb, sb, t0, sx, [(g2 133, 4 * c.pcs)], hrt _ hrt2 ?_ ?_, hO2, hSD2,
        Nat.pos_of_ne_zero hn0, h129, h147, .inr ⟨h0', rfl, fun i hi ↦ ?_⟩⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact handed_foot he hhi.le hmid1.rt hmid1.kept hH
        · exact hmid1.xbFoot b hb
      · exact xbDisj_alloc (xb := sx ++ sb ++ cb) hrt2 (.of_eq hlive)
          (fun b hb ↦ (hmid1.rt.live b).mpr (.inl (List.mem_append_left _ hb))) hmid1.xbDisj
          (by omega)
      · have := (hz h0').2 i (by rw [List.length_replicate]; exact hi)
        rw [List.getElem_replicate] at this
        exact this


/-- **After the counts' `calloc`**: a stop on a null pointer, else `walk::<Segment>`'s call. -/
theorem callocC_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 29) callocC (PcC c) g st) : Goal k ρ c 29 g st := by
  obtain ⟨cc, cb, sb, t0, sx, xb, ⟨hlo, hhi, hg, hdf, σ', bl, hmid⟩, hO, hSD, hpos, h129, h147,
    hblk⟩ := hA.p
  have hbg : BaseG c g := base_of rfl rfl he hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hokW, -⟩ := ok_streams
  obtain ⟨-, -, -, -, -, -, -, rC, -⟩ := ok_streams_regs
  set E := callocC.envAt k g st.data with hE
  have h0 := region0 (B := callocC) rfl hA
  have hrs : callocC.rs.take 16 = segRs := rfl
  have h9 : E.base 9 = c.E.pr := (seg_base hrs g st.data (by decide) rfl).trans hg.pr
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hg hhi) wCallocC ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc0, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact (stop_leaf he hρ hp (B := callocC) rfl hA hm rC ok_abort.2.2.2 (by decide) hpc
      ((hblk.resolve_right fun h ↦ h.1 (nz_null (E := E) (x := .var 133) (v := g 133) rfl hc0.1)).2.2)).monoR fun _ h ↦ .inl (.inr h)
  have hm : Match E wCallocC.S1 st'.data := hm
  have hpc : st'.pc = Host.addrOf (k + atW.i) := hpc
  have h133 : g 133 ≠ 0 := by
    have h1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self, beq_eq_false_iff_ne] at h1
    exact h1
  obtain ⟨hxb, hz⟩ : xb = [(g 133, 4 * c.pcs)] ∧ ∀ i < 4 * c.pcs,
      st.data.dmem.get? (g 133 + BitVec.ofNat 64 i) = some 0 := by
    rcases hblk with ⟨h, -, -⟩ | ⟨-, h, hz⟩
    · exact absurd h h133
    · exact ⟨h, hz⟩
  subst hxb
  simp only [edgeL, Bool.and_eq_true] at hokW
  set σ : List (Nat × Sym) := σRun (.var 133) (lo32 (.var 147)) with hσ
  have hK : KeepsG σ = true := rfl
  have hkeep := gOf_keep hK E
  set g' := gOf σ E with hg'
  have k' : ∀ j, j ≠ 148 → j ≠ 147 → j ≠ 170 → j ≠ 171 → j ≠ 172 → j ≠ 173 → g' j = g j :=
    fun j b c d e f h ↦
      gOf_none (by simp only [σ, σRun, List.lookup, beq_eq_false_iff_ne.mpr b,
        beq_eq_false_iff_ne.mpr c, beq_eq_false_iff_ne.mpr d, beq_eq_false_iff_ne.mpr e,
        beq_eq_false_iff_ne.mpr f, beq_eq_false_iff_ne.mpr h]) E
  have hk1 : ∀ j ∈ own1Idx, g' j = g j := fun j hj ↦ by
    obtain ⟨-, -, -, x2, x3, x4, x5, x6, x7⟩ := own1_run j hj
    exact k' j x3 x2 x4 x5 x6 x7
  have hg2 : Ghosts c g' cc := hg.keep hkeep
  have hpg' : PredG c g' := ⟨(hk1 39 (by decide)).trans hO.pred.n, hO.pred.nlt,
    (hk1 108 (by decide)).trans hO.pred.nf, (hk1 109 (by decide)).trans hO.pred.dnf,
    (hk1 110 (by decide)).trans hO.pred.fp, (hk1 111 (by decide)).trans hO.pred.stride⟩
  have hs := hm.sameOutside_within hA.wf (edgeOk2_within hokW.1)
  have hmid' := hmid.leaf he hlo hhi (hm.kept_ro hA.wf) h0 hs
  have hq : (g 133, 4 * c.pcs) ∈ (g 133, 4 * c.pcs) :: sx ++ sb ++ cb := by simp
  have hpc32 : c.p.pc < 2 ^ 32 := wordAt_lt4 he.pred.pc
  have g147 : g' 147 = BitVec.ofNat 64 c.p.pc := by
    show (lo32 (.var 147)).eval E = _
    apply BitVec.eq_of_toNat_eq
    show (UnOp.apply (.bytes 0 4) .W64 (E.vars 147)).toNat = _
    rw [toNat_lo32, show E.vars 147 = g 147 from rfl, h147, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : c.p.pc < 2 ^ 64), Nat.mod_eq_of_lt hpc32]
  have hB : At2 k c.m0 frameSize c.Out (heap c 30) atW (fun g2 d2 ↦ (∀ i < 32,
      d2.dmem.get? (c.seedsA + BitVec.ofNat 64 i) =
        st.data.dmem.get? (c.seedsA + BitVec.ofNat 64 i)) → PwC c g2 d2) g' st' := by
    refine hA.next hm hpc hokW.1 (fresh2_none (by decide))
      (seg_aliases hg2 (segRs_get10 (B := atW) rfl _) (segRs_get15 (B := atW) rfl _)
        fun _ ↦ rfl)
      (seg_bounds hpg' fun _ ↦ rfl) (covered_cov (fun _ _ ↦ rfl) hokW.2 fun _ h ↦ h)
      fun hhdr ↦ ?_
    show PwC c g' st'.data
    have hsb : ∀ q ∈ sb ++ cb, q ∈ (g 133, 4 * c.pcs) :: sx ++ sb ++ cb := fun q hq ↦ by
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hq ⊢
      rcases hq with h | h <;> simp [h]
    have hsx : ∀ q ∈ sx, q ∈ (g 133, 4 * c.pcs) :: sx ++ sb ++ cb := fun q hq ↦ by simp [hq]
    refine ⟨cc, cb, sb, t0, sx, [(g' 148, 4 * c.pcs)], ⟨hlo, hhi, hg2, hm.df.trans hdf, σ', bl,
        hmid'⟩, hO.leaf he hk1 hmid hsb h0 hs hhdr,
      hSD.keep (k' 134 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (fun q hq i hi ↦ leaf_off he h0 hs (hmid.blk_off he (hsx q hq) hi)),
      .inr ⟨hpos, h133, rfl, fun i hi ↦
        (leaf_off he h0 hs (hmid.blk_off he hq hi)).trans (hz i hi)⟩, ?_⟩
    refine runG_of he hmid hhi rfl h9 (fun _ ↦ rfl) hO.pred hg (cp := .var 133)
      (pc := lo32 (.var 147)) (fun j hj ↦ ?_)
      ((k' 129 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h129)
      g147
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> rfl
  exact .done _ (.inr ⟨30, _, At2.hdr hA hB rfl rfl
    (fun w hw ↦ by
      have h := hdr_postOwn w hw
      simp only [hdrWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_filter.mpr ⟨h, by rcases hw with rfl | rfl | rfl | rfl <;> rfl⟩)))
    (fun w hw ↦ by
      have h := hdr_postOwn w hw
      simp only [hdrWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_filter.mpr ⟨h, by rcases hw with rfl | rfl | rfl | rfl <;> rfl⟩))))
    (fun j hj ↦ by
      obtain ⟨-, -, -, x2, x3, x4, x5, x6, x7⟩ := hdr_run j hj
      exact k' j x3 x2 x4 x5 x6 x7),
    μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) (hkeep 26 (by decide))⟩)

end

end

#guard_axioms cntS_step
#guard_axioms callocC_step

end ProverX64V3Clmul.Execute.SegRun.Worker
