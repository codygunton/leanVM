module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.PushLem
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.AllocStop
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the drain's end's leaves

At the drain's end the leaf clears `nbump` (`drained_seg`) and tests the row's index:

- `drained_hdr`: not a multiple of `2^14`, to the last chunk's header (`hdrCut`), the table as
  at the drain's end (`preRow_of`);
- `drained_mret`: a multiple, `malloc` of a chunk for a new chunk, to `mretCut` (`Push.malloc`), or
  a stop entry in it.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {r : DC}

/-- A contract is one that may also stop. -/
theorem specOrStop_of {E : RunCfg} {e : Int64} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (h : SpecR E.tr e Pc Qc) : E.SpecStop e Pc Qc :=
  fun m hm ↦ (h m hm).monoR fun _ h' ↦ .inl h'

omit [Host] in
theorem inLim_cons {env : Env} {q : Nat × Nat × Nat} {l : List (Nat × Nat × Nat)} {a : BitVec 64}
    (h : InLim env l a) : InLim env (q :: l) a := by
  obtain ⟨q', hq, rest⟩ := h
  exact ⟨q', List.mem_cons_of_mem _ hq, rest⟩

namespace DC

variable {T : DT} {g : Nat → BitVec 64} {st : MachineState}

/-- The table's outer header at the drain's end, as `drainedCut`'s loads read it. -/
theorem drained_outer (P : r.Loc) (hTr : r.T = T)
    (hA : r.At k (drainedCut T) r.qDrained g st) :
    (Sym.load 0 (T.off + 16) 8).eval ((drainedCut T).envAt k g st.data) = r.xT.outer.ptr ∧
      (Sym.load 0 (T.off + 24) 8).eval ((drainedCut T).envAt k g st.data) =
        BitVec.ofNat 64 r.L ∧ r.L ≤ r.xT.outer.cap.toNat := by
  obtain ⟨hg, -, ⟨σc, hc0, tbc, hS, -⟩, -⟩ := hA.p
  have hrs : (drainedCut T).rs = rs0 ++ [] := rfl
  obtain ⟨RA, -⟩ := RC.Seg.rows P hS r.rowsD
  obtain ⟨-, w8, w16, hle⟩ := (RA.tables r.t r.Tok.ht).outer
  refine ⟨?_, tA_load hTr hrs hg (j := 16) (by omega) w16, hle⟩
  rw [tA_load hTr hrs hg (j := 8) (by omega) w8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The drain's end, no new chunk**: to the last chunk's header. -/
theorem drained_hdr (P : r.Loc) (hTr : r.T = T) (W : DW T)
    {st' : MachineState} (hA : r.At k (drainedCut T) r.qDrained g st)
    (hm : Match ((drainedCut T).envAt k g st.data) W.drained1 st'.data)
    (hc : CondsOk ((drainedCut T).envAt k g st.data) [(chunkC, false)])
    (hpc : st'.pc = Host.addrOf (k + (hdrCut T).i)) :
    r.At k (hdrCut T) r.qHdr (gOf (σHdr T) ((drainedCut T).envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, -, h45⟩ := hA.p
  set E := (drainedCut T).envAt k g st.data with hE
  have hrs : (drainedCut T).rs = rs0 ++ [] := rfl
  have hchk := W.ok
  simp only [drainOk, drainChecks, drainDChecks, drainedChecks, newChecks, rowChecks,
    List.cons_append, List.nil_append, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨-, -, -, -, -, -, -, -, ⟨hok, hcov⟩, -⟩ := hchk
  have hz : chunkC.eval E = false := hc.1
  rw [chunkC_eval (x := r.nR) (by rw [show E.vars 45 = g 45 from rfl, h45, r.rowsD])] at hz
  have hmod : r.nR % chunkRows ≠ 0 := of_decide_eq_false hz
  obtain ⟨hk, hso⟩ := RC.leaf_same hA hm hok
  obtain ⟨σ1, h1, tb1, hS1⟩ := drained_seg P hA hm hk (lim := limDrained)
    (fun q hq ↦ by simp only [limDrained, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> simp) hso
    (fun i hi ↦ by rw [W.mDrained.2]; revert i; decide)
  have hr' : rspOf st'.data = r.c.R := by
    rw [leaf_rsp hrs hg hm W.rsp.2.1]; exact BitVec.sub_add_cancel _ _
  let b : PB := ⟨σ1, h1, tb1, st'.data⟩
  have hb : r.BaseOk b := ⟨hS1, hr', hm.df.trans hdf, fun s hs ↦ by
    rw [show r.T.stg = [] from hTr ▸ W.noStg] at hs; cases hs⟩
  have H := Push.init P hb
  obtain ⟨RA, -⟩ := hb.rows P
  have hTa : RowTableAl st'.data.dmem r.tA r.xT := RA.tables r.t r.Tok.ht
  have hcnt : r.xT.count = r.nR := (RA.counts r.t r.Tok.ht).trans (by rw [r.sZ_rows])
  have pre := preRow_of hTa hcnt hmod
  obtain ⟨hptr, hlen, hle⟩ := drained_outer P hTr hA
  have hL : r.L = r.nR / chunkRows + 1 := pre.nChunks
  have hcap : r.xT.outer.cap ≠ 0 := fun h0 ↦ by
    have : r.xT.outer.cap.toNat = 0 := by rw [h0]; rfl
    have h2 : r.nR / chunkRows + 1 ≤ r.xT.outer.cap.toNat := hL ▸ hle
    rw [this] at h2
    exact Nat.not_succ_le_zero _ h2
  set g' := gOf (σHdr T) E with hg'
  have hg2 : r.Gh g' := RC.gh_of (k := k) (A := drainedCut T) (d := st.data) (by rfl) hg
  have hLt : r.L < 2 ^ 64 := by have := r.xT.outer.cap.isLt; omega
  have h29 : g' 29 = r.xT.outer.ptr + BitVec.ofNat 64 (24 * (r.nR / chunkRows)) :=
    (gOf_of rfl).trans (lastHdr_eval hptr (by rw [hlen, hL]) (by omega))
  have h50 : g' 50 = g' 29 := (gOf_of rfl).trans (gOf_of rfl).symm
  have hreg := RC.regions_gh (k := k) (B := hdrCut T) (more := [(29, 24)]) rfl hg2 (d := st'.data)
  refine RC.next hA hm hpc hok hcov W.hb_drained (by rfl)
    (fresh2_nb (more := []) P hb H (B := hdrCut T) (j := 29) (len := 24) (by decide) rfl
      ro2_mkCut (mem_born (by decide)) hg2
      (fun q hq ↦ by cases hq) (y := (r.xT.outer.ptr, 24 * r.xT.outer.cap.toNat))
      (List.mem_append_left _ (by
        simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton])) (o := 24 * (r.nR / chunkRows))
      (by dsimp only; omega) h29) ?_ rfl ⟨b, σ1, r.xT, ⟨hb, H, pre, List.prefix_refl _⟩, h29⟩
  -- the aliases: the last chunk's header and its end
  intro q hq
  simp only [hdrCut, mkCut, lastAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  have hb3 : ((hdrCut T).envAt k g' st'.data).base 3 = g' 29 := Env.base_eq (by rw [hreg]; rfl)
  rcases hq with rfl | rfl
  · show g' 50 = _ + BitVec.ofInt 64 0
    rw [hb3, h50, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show (mkAdd64 (.var 53) (mkBin .mul .W64 (.var 52) (.lit 8))).eval _ = _ + BitVec.ofInt 64 24
    rw [eval_mkAdd64, eval_mkBin, hb3, h29]
    show g' 53 + BinOp.apply .mul .W64 (g' 52) (BitVec.ofNat 64 8) = _
    have h53 : g' 53 = (Sym.load 0 (T.off + 16) 8).eval E := gOf_of rfl
    have h52 : g' 52 = (n3Of (Sym.load 0 (T.off + 24) 8)).eval E := gOf_of rfl
    rw [h53, h52, hptr]
    show r.xT.outer.ptr + BinOp.apply .mul .W64 (BinOp.apply .add .W64 ((Sym.load 0 (T.off + 24) 8).eval E)
      (BinOp.apply .mul .W64 ((Sym.load 0 (T.off + 24) 8).eval E) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8) = _
    rw [hlen, n3_8, BitVec.add_assoc, show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl,
      ← BitVec.ofNat_add, hL]
    congr 2

/-- **The drain's end, a new chunk**: `malloc` of a chunk, to `mretCut`, or a stop entry in it. -/
theorem drained_mret {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hI : HIn E r.ctx) (P : r.Loc) (hTr : r.T = T) (W : DW T)
    (hb8 : r.c.rt.budget ≤ r.c.S) {st1 : MachineState}
    (hA : r.At k (drainedCut T) r.qDrained g st)
    (hm : Match ((drainedCut T).envAt k g st.data) W.drained0 st1.data)
    (hc : CondsOk ((drainedCut T).envAt k g st.data) [(chunkC, true)])
    (hpc : Stop.Ok ((drainedCut T).envAt k g st.data) k st1 (.call "malloc" T.mret)) :
    Eventually E.tr (fun st2 ↦
      r.At k (mretCut T) r.qMret (gC [] [(.rax, 48)] [] ((drainedCut T).envAt k g st.data)
        st2.data) st2 ∨ E.Stp st2) st1 := by
  obtain ⟨hg, hdf, -, h45⟩ := hA.p
  set V := (drainedCut T).envAt k g st.data with hV
  have hrs : (drainedCut T).rs = rs0 ++ [] := rfl
  have hchk := W.ok
  simp only [drainOk, drainChecks, drainDChecks, drainedChecks, newChecks, rowChecks,
    List.cons_append, List.nil_append, List.all_cons, List.all_nil, id_eq, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨-, -, -, -, -, -, -, ⟨⟨⟨⟨hcall, hwl⟩, hcov⟩, hrdi⟩, hrsp1⟩, -⟩ := hchk
  have hz : chunkC.eval V = true := hc.1
  rw [chunkC_eval (x := r.nR) (by rw [show V.vars 45 = g 45 from rfl, h45, r.rowsD])] at hz
  have hmod : r.nR % chunkRows = 0 := of_decide_eq_true hz
  have hk1 := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf hwl
  obtain ⟨σ1, h1, tb1, hS1⟩ := drained_seg P hA hm hk1 (lim := (0, 0, 8) :: limDrained)
    (fun q hq ↦ by simp only [limDrained, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> simp) hso1
    (fun i hi ↦ by rw [W.mDrained.1]; revert i; decide)
  have hr1 : rspOf st1.data = r.c.R - 8#64 := by
    rw [leaf_rsp hrs hg hm hrsp1]; exact BitVec.add_zero _
  let m1 : MachineData := { st1.data with regs := st1.data.regs.set64 .rsp r.c.R }
  let b : PB := ⟨σ1, h1, tb1, m1⟩
  have hb : r.BaseOk b :=
    ⟨⟨hS1.own, SegStep.congr' hS1.step rfl, hS1.kept⟩,
      show (st1.data.regs.set64 .rsp r.c.R).get64 .rsp = _ from get64_set64_self _ _ _,
      hm.df.trans hdf, fun s hs ↦ by
    rw [show r.T.stg = [] from hTr ▸ W.noStg] at hs; cases hs⟩
  have H0 : r.Push b σ1 r.ob st1.data := (Push.init P hb).congr rfl
  obtain ⟨RA, -⟩ := hb.rows P
  have hTa : RowTableAl st1.data.dmem r.tA r.xT := RA.tables r.t r.Tok.ht
  have hrdi1 : (reg st1.data .rdi).toNat = r.cb := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi _ hrdi, ← hTr]
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, r.Tok.hrb, Nat.mod_eq_of_lt (by have := (rowBytes_bounds r.T.t).2; omega)]
  have hrt : r.c.rt = E.rt := hI.rt
  have hspec := specOrStop_of (hR.malloc r.c.S (hrt ▸ hb8) σ1)
  have hkm : ∀ {σ' : RtState} {G : BitVec 64 → Prop} {m2 : MachineData}, RtPost E.rt r.c.S σ1 σ' G st1.data m2 → Kept st1.data.dmem m2.dmem := fun h ↦
    hF.kept (hrt ▸ (H0.rtPre P hb hr1).2.1) h.2.1 h.2.2.1 (G := fun _ ↦ False) (fun _ h ↦ h.elim) h.1.2
  refine callRt P (by rw [hrs]; rfl) hA hm hpc rfl hcall hspec
    ⟨⟨hrt ▸ H0.rtPre P hb hr1, by rw [hrdi1]; exact r.cb_pos, (.of_push P.align hr1 (hm.df.trans hdf))⟩, hI.onStk hr1⟩ (fun m2 hq ↦ ?_) (by simpa using hcov)
    W.hb_drainedC (by decide) rfl
    fun st2 hq ↦ ⟨fresh2_none (by simp [mretCut, mkCut, rs0]),
      fun q hq ↦ by simp [mretCut, mkCut] at hq, hmod,
      fun h0 ↦ let ⟨⟨_, hal⟩, _⟩ := hq; ProverAsm.Runtime.cause_of_null hal.2.1 h0, fun hp0 ↦ ?_⟩
  · obtain ⟨⟨σ', hal⟩, hdf2⟩ := hq
    refine ⟨hdf2, ⟨hal.1.1.1, hkm hal.1⟩, fun a ha ↦ ?_⟩
    rcases Push.chg hb H0 hr1 (hrt ▸ hal.1) (X := fun _ ↦ False) (fun _ h ↦ h.elim) ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact h.elim
  · obtain ⟨⟨σ', hal⟩, -⟩ := hq
    have h48 : gC [] [(.rax, 48)] [] V st2.data 48 = reg st2.data .rax := by simp [gC]
    rw [h48] at hp0 ⊢
    rcases hal.2.1 with ⟨h0, -⟩ | ⟨-, hd, hal8, hl⟩
    · exact absurd h0 hp0
    rw [hrdi1] at hd hl
    refine ⟨b, σ', hb, Push.malloc P hb H0 hr1 (hrt ▸ hal.1) (hkm hal.1) hd hl r.cb_pos hal.2.2, ?_,
      hal8 3 (by decide) (by rw [hrdi1]; exact Nat.le_trans (by decide) (Nat.le_mul_of_pos_right chunkRows (rowBytes_bounds r.t).1))⟩
    refine rowTableAt_agree (t := r.t) hTa fun p hp ↦ hal.1.2.2.2.1 p fun hc ↦ ?_
    obtain ⟨n1, n2, n3⟩ := H0.stable P hb hr1 hp
    rcases hc with h | h | h | h
    · exact n1 h
    · exact n2 h
    · exact h
    · exact not_isNone_of_isSome n3 h

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
