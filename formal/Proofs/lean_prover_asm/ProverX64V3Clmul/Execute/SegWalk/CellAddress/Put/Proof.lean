module

public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Proof
public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Put.Start
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Loop
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `CellAddress` handler (x86-64): the put, and the contract

`putOk`: from the put's entry `putE` (1453), the put as a `PutKit` piece (`Put.put_run`) whose
context is the handler's after `growPow` at the put's entry (`putX`), then the handler's end
(`HandlerEnd.after`) and step (`PutKit.stepped_trans`) at the next hint. `spec`: `Spec` from
`spec_of_put`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open FrameAddress (Out NoH fw)
open LeanVM.Parameters (ofK)

@[expose] public section

/-- **The put's piece**: the handler's context after `growPow` (runtime `σ1`, tables `h1`, `TABLE`
`tb1`) at the put's entry `m`, the cell `p = fp + ptr`, the word `g^c`. -/
def putX (c : HCtx) (ptr cell : Nat) (σ1 : RtState) (h1 : SegHdrs) (tb1 : Option GPowHdr)
    (m : MachineData) : PutKit.PCtx :=
  ⟨c.at σ1 h1 (growPow c.s (c.fp + cell)).2 tb1 m, c.fp + ptr,
    ofK (growPow c.s (c.fp + cell)).1, []⟩

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {ptr cell : Nat}

/-- **A byte of the put's last cut's dirty ranges in the frame is one the handler writes.** -/
theorem put_dirty_fw {X : PutKit.PCtx} (HX : HFrame X.d) (hR : X.d.R = c.R)
    {g : Nat → BitVec 64} (hg : PutKit.Gh X g) {d : MachineData} {p : BitVec 64}
    (h : InLim (Put.exit.envAt k g d) Put.exit.dirty p)
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) : fw c p := by
  by_contra hfw
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [PutKit.regions_eq (k := k) (B := Put.exit) (rest := []) rfl hg, hR] at hb
  have hnwF : NoWrap (c.R - 8#64) 2808 := hR ▸ HX.frame.noWrap
  have hnwS : NoWrap X.d.sa 272 := HX.on.held.disj.1 _ List.mem_cons_self
  have hap : Apart (c.R - 8#64) 2808 X.d.sa 272 := hR ▸ HX.frame.seg _ List.mem_cons_self
  have hpF : (c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + 2808 :=
    (ProverX64V3Clmul.Runtime.inRange_iff hnwF).1 hp
  have hin : ∀ j n, 8 ≤ j → j + n ≤ 2808 → (c.R - 8#64).toNat + j ≤ p.toNat →
      p.toNat < (c.R - 8#64).toNat + j + n → InRange (c.R + BitVec.ofNat 64 (j - 8)) n p := by
    intro j n hj hjn hlo hhi
    have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := c.R - 8#64) (i := j)
      (by unfold NoWrap at hnwF; omega)
    rw [FrameAddress.sub8_add _ _ hj] at e
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; unfold NoWrap at hnwF; omega), e]
    omega
  simp only [Put.exit, Put.mkCut, Put.dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;>
    simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
  · refine hfw (.inl ?_)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]
    omega
  · exact hfw (.inr (.inl (hin 200 errBytes (by decide) (by decide) h1 (by
      simp only [errBytes]; omega))))
  · have hpS : InRange X.d.sa 272 p := by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS]; omega
    exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF hnwS hap hp hpS

omit [Host] in
/-- `growPow` keeps the segment's ranges. -/
theorem growPow_ranges (s : SegMem GPow) (x : Nat) : SegMem.SameRanges s (growPow s x).2 := by
  unfold growPow
  split
  · exact .refl s
  · exact SegMem.abandon_ranges s

/-- **The put**, from its entry `putE`: `put(p, g^c)` after `growPow`, at the next hint, or a stop
entry. -/
theorem putOk (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (H : HandlerPre c) : PutOk ρ k c ptr cell := by
  intro g st hA
  obtain ⟨⟨hg, hdf, -, h41, σ1, h1, tb1, hs1⟩, hpl⟩ := hA.p
  have hb := base_rs (k := k) (B := putE) rfl (g := g) (d := st.data)
  have hr : rspOf st.data = c.R := by
    show st.data.regs.get64 .rsp = _
    rw [hA.m.regs .rsp _ rfl]
    show (putE.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
    rw [hb.1, hg.base]
    exact BitVec.sub_add_cancel _ _
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + 1453) := hA.pc
  subst hpc
  have HX : HFrame (putX c ptr cell σ1 h1 tb1 d).d :=
    HFrame.at H.toHFrame hs1 hr hdf (growPow_own _ _)
  have ht : c.fp + ptr < 2 ^ 28 := by simpa [maxCells] using hpl
  have L : PutKit.LPre (putX c ptr cell σ1 h1 tb1 d) Put.fr [] :=
    { HX with
      ex := fun _ h ↦ by cases h
      tlt := ht
      frIn := PutKit.frIn_of HX (by decide)
      osOk := fun _ h ↦ by cases h }
  have hsa : WordAt d.dmem c.R 8 c.sa.toNat := by
    have := PutKit.cut_word hA (r := 0) (off := 8) (n := 8) (v := .ptr 1 0)
      (by simp [putE, mkCut, frameWords, FrameAddress.frameWords]) (x := c.sa.toNat)
      (by
        show ((putE.envAt k g d).base 1 + BitVec.ofInt 64 0).toNat = _
        rw [hb.2.1, hg.sa, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
      c.sa.isLt
    rwa [hb.1, hg.base, show c.R - 8#64 + BitVec.ofNat 64 8 = c.R from
      BitVec.sub_add_cancel _ _] at this
  have S : Put.StartAt (putX c ptr cell σ1 h1 tb1 d) :=
    { rbx := (hA.m.regs .rbx _ rfl).trans (pSym_eval hg.fp hg.ptr (by omega) (by omega))
      r14 := (hA.m.regs .r14 _ rfl).trans h41
      segW := hsa
      df := hdf
      ex := rfl
      v1 := rfl
      v2 := rfl }
  have E1 : HandlerEnd c (fw c) kept d :=
    exit_endG H.toHFrame hA (exit_conds H rfl rfl hg).1 rfl
      (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; rfl) hdf
      (exit_conds H rfl rfl hg).2
  refine (Put.put_run (hp.at H.sites hs1 (growPow_ranges _ _) (hp.hin.room.uses (n := 1) (r := 1) (j := 0) (growPow_uses _ _))) hO hG hSp L S).monoR fun st' h ↦ h.elim (fun ⟨g', hB⟩ ↦ .inl ⟨hB.pc, ?_⟩)
    .inr
  obtain ⟨hg', hdf', hst⟩ := hB.p
  have E2 : HandlerEnd (putX c ptr cell σ1 h1 tb1 d).d (fw c) kept st'.data :=
    exit_endG HX hB
      (by rw [PutKit.regions_eq (k := k) (B := Put.exit) (rest := []) rfl hg']; rfl)
      rfl (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; rfl) hdf'
      fun _ h hp ↦ put_dirty_fw HX rfl hg' h hp
  exact { HandlerEnd.after E1 (c' := (putX c ptr cell σ1 h1 tb1 d).d) rfl rfl E2 with
    step := PutKit.stepped_trans H.toHFrame (growPow_own _ _) hs1 hr _ rfl
      (PutKit.frIn_of HX (by decide)) hst }

/-- **`CellAddress`'s contract.** -/
theorem spec (hp : On ρ k c) (hE : ExecErrorNewE ρ c.rt c.S) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (H : HandlerPre c)
    (hh : HintAt c.m0.dmem c.q ptr cell) : Spec ρ k c ptr cell :=
  spec_of_put hp hE H hh (putOk hp hO hG hSp H)

end

#guard_axioms spec

end ProverX64V3Clmul.Execute.SegWalk.CellAddress
