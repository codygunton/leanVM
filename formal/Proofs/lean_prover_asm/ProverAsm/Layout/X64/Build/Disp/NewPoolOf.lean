module

public import ProverAsm.Layout.X64.Build.Disp.NewPool
public import ProverAsm.Layout.X64.Build.Disp.Cold
public import ProverAsm.Layout.X64.Build.ColdKept
import ProverAsm.Contract.Prove.ImageAll
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Contract.Prove.LeftHeld
import ProverAsm.Contract.Layout.TraceFrame
import ProverAsm.Contract.Bus.LayoutMove
import ProverAsm.Heavy

/-!
# `NewPool` from the setup's result

- `foot_moved`: the build's arguments are read from the same bytes at the moved start;
- `newPool`: the build's start with no pool (`WarmStartAt (some n)`), its facts at the test of `POOL` (`PastAt (some
n)`) and the
  setup's result (`ColdEnd`) give `NewPool`, for the moved start.
-/

namespace ProverAsm.Layout.X64.Build.Disp

open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime.X64.DispSite (ColdEnd)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Layout.X64.Build
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.Callees
open NativeRustcX64.Sym.Cfg (Unm)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S Si : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64} {off n k : Nat} {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {pool wp0 p wp : BitVec 64}
  {line : BitVec 64 × Nat} {m0 m e d : MachineData} {d' : DataMem} {q : BitVec 64}

/-- **The arguments' bytes at the moved start** are those at the start. -/
theorem foot_moved (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line) m0)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0)) (B : BeforeSetup rt S σ0 tb off
    [lineBlock line] line m0 σ m)
    (M : Moved σ0 tb off [lineBlock line] m0 e d') : onFoot a { m0 with dmem := d' } = onFoot a m0 := by
  have inR : ∀ {rs : List (BitVec 64 × Nat)} {r : BitVec 64 × Nat} {q}, r ∈ rs → InRange r.1 r.2 q → InRegions rs q :=
    fun h hq ↦ ⟨_, h, hq⟩
  have caller : ∀ q, InRegions (frameRegion S m0 :: callerRegions a m0) q → Firm σ0 tb [lineBlock line] m0 q :=
      fun q hq ↦
      F.firm F.gone_line hreads hq
  have inR : ∀ {rs : List (BitVec 64 × Nat)} {r : BitVec 64 × Nat} {q}, r ∈ rs → InRange r.1 r.2 q → InRegions rs q :=
      fun h hq ↦ ⟨_, h, hq⟩
  have same : ∀ q, InRegions (frameRegion S m0 :: callerRegions a m0) q → d'.get? q = m0.dmem.get? q := fun q hq ↦
      M.same_firm B (caller q hq)
  -- the lists of blocks and pointers
  have frameSame : ∀ {o w : Nat}, o + w ≤ 2888 → ∀ i < w, d'.get? (frameAt m0 o + BitVec.ofNat 64 i) = m0.dmem.get?
      (frameAt m0 o + BitVec.ofNat 64 i) :=
    fun {o w} ho i hi' ↦ same _ (inR List.mem_cons_self (F.frame_of_rsp (by
      show InRange (rspOf m0) 2888 (rspOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact inRange_offset (by omega))))
  have eExec : proveBuildLoc.exec { m0 with dmem := d' } = proveBuildLoc.exec m0 := by
    show BitVec.ofNat 64 (wordOf d' (frameAt m0 192) 8) = BitVec.ofNat 64 (wordOf m0.dmem (frameAt m0 192) 8)
    rw [ProverAsm.Runtime.wordOf_congr fun i hi' ↦ frameSame (o := 192) (w := 8) (by decide) i hi']
  have regSame : ∀ {r}, r ∈ argRegions a m0 → ∀ q, InRange r.1 r.2 q → d'.get? q = m0.dmem.get? q := fun hr q hq ↦
    same q (inR (List.mem_cons_of_mem _ (List.mem_append_left _ hr)) hq)
  have rd : ∀ {r}, r ∈ buildReads proveBuildLoc m0 → r ∈ argRegions a m0 := fun h ↦ List.mem_append_left _ h
  have progWord : ∀ o, o + 8 ≤ 24 → wordOf d' (ProverAsm.Statement.Commit.off (proveBuildLoc.program m0) o) 8 =
      wordOf m0.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.program m0) o) 8 := fun o ho ↦
          ProverAsm.Runtime.wordOf_congr fun i hi' ↦ by
    refine regSame (r := (proveBuildLoc.program m0, 24)) (rd (by simp [buildReads])) _ ?_
    show InRange (proveBuildLoc.program m0) 24 (proveBuildLoc.program m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact inRange_offset (by omega)
  have eReads : buildReads proveBuildLoc { m0 with dmem := d' } = buildReads proveBuildLoc m0 := by
    unfold buildReads
    rw [eExec]
    show [_, _, _, (BitVec.ofNat 64 (wordOf d' (ProverAsm.Statement.Commit.off (proveBuildLoc.program m0) 8) 8),
      48 * wordOf d' (ProverAsm.Statement.Commit.off (proveBuildLoc.program m0) 16) 8)] = _
    rw [progWord 8 (by decide), progWord 16 (by decide)]
    rfl
  have eTrace : traceBlocks d' (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m0) 56) =
      traceBlocks m0.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m0) 56) := by
    refine (F.args.1.2.2.2.2.2.1.congr fun q hq ↦ ?_).2
    rcases hq with hq | ⟨b, hb, hq⟩
    · refine regSame (r := (proveBuildLoc.exec m0, 296)) (rd (by simp [buildReads])) q ?_
      obtain ⟨i, hi', rfl⟩ := range_offset hq
      show InRange (proveBuildLoc.exec m0) 296 (proveBuildLoc.exec m0 + BitVec.ofNat 64 56 + BitVec.ofNat 64 i)
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact inRange_offset (by omega)
    · exact regSame (List.mem_append_right _ (List.mem_append_right _ hb)) q hq
  have eLayout : layoutBlocks a.layout d' (proveBuildLoc.layout m0) = layoutBlocks a.layout m0.dmem
      (proveBuildLoc.layout m0) := by
    refine layoutBlocks_move F.args.2.2.2.2 (fun i hi' ↦ frameSame (o := 2432) (w := 208) (by decide) i hi') fun q
        ⟨b, hb, hq⟩ ↦ ?_
    exact same q (inR (List.mem_cons_of_mem _ (List.mem_append_right _ hb)) hq)
  have eArgs : argRegions a { m0 with dmem := d' } = argRegions a m0 := by
    unfold argRegions
    rw [eReads, eExec, eTrace]
  unfold onFoot argFoot
  rw [eArgs, show layoutBlocks a.layout ({ m0 with dmem := d' } : MachineData).dmem
    (proveBuildLoc.layout { m0 with dmem := d' }) = _ from eLayout]
  rfl

/-- **After the setup the build has a pool**, from a start that has it; that start is a `WarmStart` that keeps
the start's facts. -/
theorem newPool (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line) m0)
    (hl : ImageLink proveImage tb) (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0))
    (hc : ColdAt proveImage rt σ0 tb off line m0)
    (hr : PastAt (some n) rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line) (onFoot a m0)
      (tb + addrOf inTaskDtpoffLabel) m0 σ d)
    (E : ColdEnd rt Si σ tb off line n (rspOf m0) (PlAt tb off) d m e σ' p wp) (h2 : 2 ≤ n) (h16 : 16 ≤ S)
    (hSi : Si + 8 ≤ S) :
    ∃ m1, NewPool rt (weakRt rt σ'.tls σ'.thr) S σ0 (movedRt σ0 σ σ' [lineBlock line] (lineBlock line)) σ σ' n p wp
        (tb + addrOf workerIdDtpoffLabel) tb
      (setUpScratches σ' off line) (onFoot a m0) k m0 m1 d e ∧
      WarmStart (weakRt rt σ'.tls σ'.thr) S (movedRt σ0 σ σ' [lineBlock line] (lineBlock line)) tb off prog img steps a
          n p
        wp (setUpScratches σ' off line) m1 ∧
      StartKept S σ0 tb (tb + addrOf workerIdDtpoffLabel) [lineBlock line] a m0
        (movedRt σ0 σ σ' [lineBlock line] (lineBlock line)) n p wp (setUpScratches σ' off line) m1 := by
  obtain ⟨d', M⟩ := exists_moved σ0 tb off [lineBlock line] m0 e
  have hS := F.runtime.1.1
  have B := BeforeSetup.of_past hc E.cold F.buildPre hr E.callKept E.callSame h16 hS
  have hsi : ∀ q, scratchRet m Si q → scratchRet m0 S q := fun q hq ↦
    Fragment.callee_scratchRet F.runtime.1 hSi E.callRsp hq
  have hm0 : ∀ q, scratchRet m0 S q → (m0.dmem.get? q).isSome ∧ ¬ σ0.own q ∧ ¬ InRegions [lineBlock line] q :=
      fun q hq ↦ by
    have f := F.firm F.gone_line hreads (q := q) ⟨_, List.mem_cons_self, F.in_frame.mpr (by
      have h1 := F.runtime.1.2.1
      have hx : InRange (rspOf m0 - BitVec.ofNat 64 S) (S + 8) q := hq
      rw [NativeRustcX64.Sym.inRange_iff (by rw [Fragment.sub_toNat hS]; omega), Fragment.sub_toNat hS] at hx
      omega)⟩
    exact ⟨f.mapped, f.own, f.gone⟩
  obtain ⟨W, K⟩ := F.moved F.gone_line hl hreads B E.up E.place M h2 hsi
  have hpre := W.buildPre
  rw [foot_moved F hreads B M] at hpre
  have hf : ∀ o < 2888, d'.get? (rspOf m0 + BitVec.ofNat 64 o) = m0.dmem.get?
      (rspOf m0 + BitVec.ofNat 64 o) := fun o ho ↦
    M.same_firm B (F.firm F.gone_line hreads ⟨_, List.mem_cons_self, F.frame_of (.inr (rsp_frag (inR _ ho)))⟩)
  exact ⟨{ m0 with dmem := d' }, {
    two := h2
    pre := hpre
    past := Along.past hpre (M.along B E.up hsi)
    startRegs := rfl
    startRet := by
      show word d' (rspOf m0) = _
      unfold word
      rw [NativeRustcX64.Sym.loadInt_congr fun i hi ↦ hf i (by omega)]
    pub := by
      refine congrArg (BitVec.ofNat 64) (ProverAsm.Runtime.wordOf_congr fun i hi ↦ ?_)
      show d'.get? (rspOf m0 + 472#64 + _) = m0.dmem.get? (rspOf m0 + 472#64 + _)
      rw [show (472#64 : BitVec 64) = BitVec.ofNat 64 472 from rfl, ProverAsm.Runtime.add_ofNat_add]
      exact hf _ (by omega)
    base := fun g x hx ↦ pb_moved F F.gone_line hreads B M hx
    rsp := E.rsp
    df := E.df
    regs := E.regs
    keep := fun q hq hp h8 ↦ kept_same F F.gone_line B E.up hreads E.callRsp hSi h16 E.callSame hq hp h8
    mapped := fun q hq ↦ kept_some F F.gone_line B E.up hq
    sep := fun x hx h12 q hq ↦ pool_sep F F.gone_line hreads hx h12 hq
    fresh := fun b h1 h0 ↦ by
      have hs : SinceStart σ0 σ [lineBlock line] (lineBlock line) b := ⟨h1, fun h ↦ absurd h h0, fun he ↦
        h0 (he ▸ F.gone_line.live _ (List.mem_singleton_self _) (he ▸ (E.cold.run.2.1.2.2 b h1).2.2.2.2.1))⟩
      exact ⟨E.up.kept.live b h1, fun hx ↦ (mem_movedRt.mp hx).2 hs, fun q hq ↦
        ⟨.inr ⟨b, hs, hq⟩, (Moved.fresh_same B E.up hsi hm0 h1 h0 hq).trans (E.callSame q fun hx ↦ by
          obtain ⟨m2, o2, g2⟩ := hm0 q (below_stack h16 hS hx)
          exact not_loose m2 o2 g2 (B.new b h1 h0 q hq))⟩⟩ }, W, K⟩

end

#guard_axioms foot_moved
#guard_axioms newPool

end ProverAsm.Layout.X64.Build.Disp
