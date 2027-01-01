module

public import ProverX64V3Clmul.Execute.ExecOnce.MemNew
public import ProverX64V3Clmul.Execute.ExecOnce.GPowCopy
public import ProverAsm.Runtime.X64.CallRule
import ProverX64V3Clmul.Execute.ExecOnce.Fmt0
import ProverAsm.Runtime.Hole
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `execute_once` (x86-64): `g` moved into `Mem` (1052 to 1070)

`GPow::new` built `g` at 808; `memcpy` moves its 648 bytes to 1544, `Mem`'s field, `Mem` itself at 1496. The leaf before
the call writes `Mem`'s other fields, which the cut's words keep.

- `PGm`: at 1070, `g` in `Mem`; `c1052_step`: the call.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement
open ProverAsm.Statement.TranscriptTier (Region LiveSwap)
open ProverX64V3Clmul.Runtime (AllocAbort SpecOrAbort)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Hints (GPowHdr GPowAt)

@[expose] public section

/-- **At 1070**: `GPow::new(u)` at `base + 1544`, in the blocks `h`. -/
structure PGm [Kraken.Labels] (c : Call) (g0 : Nat → BitVec 64) (bl : List Region) (M : DataMem → Prop) (u : Nat)
    (h : GPowHdr) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends PAft c g0 (h.blocks (ProverAsm.Model.Hints.GPow.new u) ++ bl) M g d where
  gp : GPowAt d.dmem (c.fr.base + BitVec.ofNat 64 1544) h (ProverAsm.Model.Hints.GPow.new u)
  fresh : ∀ b ∈ h.blocks (ProverAsm.Model.Hints.GPow.new u), b ∉ bl
  disj : TranscriptTier.Disjoint (h.blocks (ProverAsm.Model.Hints.GPow.new u))

end

public section

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M : DataMem → Prop}
  {g0 g : Nat → BitVec 64} {st : MachineState} {u : Nat} {h : GPowHdr}

/-- **1052's step**: `memcpy` returns with `g` in `Mem` (1070). -/
theorem c1052_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hcpy : MemcpySpec c.rt c.S) (hM : HeldM c bl M)
    (hA : AtD k c D c1052 (PGp c g0 bl M u h) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ ∃ g', (∀ j, g' j = g j) ∧
      AtD k c D c1070 (PGm c g0 bl M u h) g' st') st := by
  have hP : PGp c g0 bl M u h g st.data := hA.p
  obtain ⟨hok, hcov, hwr⟩ := ok_c1052F
  obtain ⟨rsp, rdi, rsi, rdx⟩ := call_c1052_0
  have hrs : c1052.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  have hMb : HeldM c (h.blocks (ProverAsm.Model.Hints.GPow.new u) ++ bl) M := hM.mono fun X hX ↦
    List.mem_append_right _ hX
  refine At2.walk hp hA wk1052 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hreg0 := region0 hrs hA
  have at0 : ∀ {r : Reg64} {n : Nat}, wk1052.S0.reg r = some (.ptr 0 n) → n < 2 ^ 63 →
      reg st1.data r = c.fr.base + BitVec.ofNat 64 n := fun {r n} hr hn ↦ by
    rw [show reg st1.data r = _ from hm.regs r _ hr]
    show (c1052.envAt k g st.data).base 0 + BitVec.ofInt 64 (n : Int) = _
    rw [Env.base_eq hreg0, BitVec.ofInt_natCast]
  have hdi := at0 (n := 1544) rdi (by decide)
  have hsi := at0 (n := 808) rsi (by decide)
  have hdx : (reg st1.data .rdx).toNat = 648 := congrArg BitVec.toNat (hm.regs .rdx _ rdx)
  -- the leaf keeps `g` at 808 and its blocks
  have hg1 : GPowAt st1.data.dmem (c.fr.base + BitVec.ofNat 64 808) h (ProverAsm.Model.Hints.GPow.new u) := by
    refine ProverX64V3Clmul.Hints.GPowAt.of_agree hP.gp fun p hin ↦ ?_
    rcases hin with hin | hin
    · obtain ⟨j, hj1, hj2, rfl⟩ := win_frame hin
      have hgb : ProverX64V3Clmul.Hints.gpowBytes = 648 := rfl
      have hx := frame_off he (o := j) (show j < 2896 + 8 by omega)
      refine hm.sameOutside_within hA.wf hwr _ ?_
      rintro ⟨q, hq, b, sz, hb, h1, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;>
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hreg0.symm.trans hb))
        rw [hx] at h1 h2
        dsimp only at h1 h2
        omega
    · obtain ⟨σ', hrt⟩ := hP.rt
      obtain ⟨X, hX, hin⟩ := hin
      exact held_leaf he hrs hA hm (callOk2_within hok) hrt (.inl ⟨X, List.mem_append_left _ hX, hin⟩)
  have hspec : SpecOrAbort (Kraken.label! "memcpy") (fun m ↦ MemcpyPre m ∧ StackOk m c.S ∧ DataRule c.rt (CopyMem c.S m) m)
      (fun m m' ↦ UpToScratch c.S MemcpyPost m m' ∧ m'.df = false) :=
    fun m hm ↦ (hcpy m hm).mono fun _ h ↦ .inl h
  refine (frame_call he hl (A := c1052) (B := c1070) (o := 1544) (n := 648) rfl rfl rfl rfl rfl rfl (by decide)
    hok hcov rsp hMb hA hP.toPAft hm hpc (R := fun eb d2 ↦ eb = [] ∧
      GPowAt d2.dmem (c.fr.base + BitVec.ofNat 64 1544) h (ProverAsm.Model.Hints.GPow.new u))
    fun σ' hrt1 hrsp1 hkm hdf1 hmem1 ↦ ⟨_, _, hspec, ?_, fun d2 hq ↦ ?_⟩).mono fun st' hh ↦ ?_
  · -- the precondition
    obtain ⟨w1, w2, -, w4⟩ := win_safe he hrt1 hrsp1 hkm (o := 1544) (n := 648) (by decide) (by decide) (by decide)
    obtain ⟨v1, v2, -, -⟩ := win_safe he hrt1 hrsp1 hkm (o := 808) (n := 648) (by decide) (by decide) (by decide)
    have hpre := he.ok.rtPre_call hrt1 hrsp1 hkm
    have h1 := frame_off he (o := 1544) (by decide)
    have h2 := frame_off he (o := 808) (by decide)
    refine ⟨?_, hpre.1, .of_rt (by call_rule hdf1) hpre fun q hq ↦ (w4 q (by rw [hdi, hdx] at hq; exact hq)).1⟩
    show StackOk st1.data 0 ∧ Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧
      Mapped st1.data.dmem (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧ NoWrap (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
    rw [hdi, hsi, hdx, hrsp1]
    refine ⟨ProverX64V3Clmul.Runtime.StackOk.mono hpre.1 (Nat.zero_le _), w2, v2, w1, v1, ?_, ?_⟩ <;>
    · unfold Apart
      omega
  · -- the return
    obtain ⟨hup, hdf2⟩ := hq
    obtain ⟨-, w2, w3, w4⟩ := win_safe he hrt1 hrsp1 hkm (o := 1544) (n := 648) (by decide) (by decide) (by decide)
    obtain ⟨-, v2, -, -⟩ := win_safe he hrt1 hrsp1 hkm (o := 808) (n := 648) (by decide) (by decide) (by decide)
    have hpre := he.ok.rtPre_call hrt1 hrsp1 hkm
    have hr := memcpy_ret hpre hup (by rw [hsi, hdx]; exact v2)
      (by rw [hdi, hdx]; exact fun a ha ↦ (w4 a ha).1) (by rw [hdi, hdx]; exact w3)
      (by
        rw [hdi, hdx]
        exact fun i hi hs ↦ (w4 _ (ProverX64V3Clmul.Hints.inRange_off0 hi)).2 (scratchRet_of_scratch' hs))
    rw [hdi, hsi, hdx] at hr
    obtain ⟨hpost, hcp, hso⟩ := hr
    refine ⟨hdf2, σ', [], hpost, fun q hq ↦ (w4 q hq).1, fun b ↦ ?_, fun b hb ↦ (by cases hb),
      HoleKept.of_sameOutside hso fun p hp ↦ ?_, rfl, ?_⟩
    · exact ⟨fun hb ↦ .inl ⟨hb, List.not_mem_nil⟩, fun hb ↦ hb.elim And.left fun hb ↦ absurd hb List.not_mem_nil⟩
    · rcases hp with hp | hp
      · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hp
        exact w2 i hi
      · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr (scratchRet_of_scratch' hp)
        exact hpre.1.2.2 i hi
    · refine ProverX64V3Clmul.Hints.GPowAt.of_copy hg1 (fun i hi ↦ ?_) fun p hp ↦ ?_
      · have hi' : i < 648 := by
          simpa only [NativeRustcX64.bytesOf, List.length_map, List.length_range] using hi
        rw [hcp i hi']
        simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (v2 i hi')
        rw [hx]
        rfl
      · obtain ⟨X, hX, hin⟩ := hp
        exact held_gift he hrt1 hrsp1 hkm (by decide) hpost (.inl ⟨X, List.mem_append_left _ hX, hin⟩)
  · rcases hh with hh | ⟨g', eb, hg, hB⟩
    · exact .inl hh
    · obtain ⟨hB1, -, rfl, hgp⟩ := hB.p
      exact .inr ⟨g', hg, { hB with p := { toPAft := hB1, gp := hgp, fresh := hP.fresh, disj := hP.disj } }⟩

#guard_axioms c1052_step

end

end ProverX64V3Clmul.Execute.ExecOnce
