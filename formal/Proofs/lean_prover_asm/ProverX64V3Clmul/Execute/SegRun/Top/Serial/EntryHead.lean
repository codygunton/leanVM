module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.EntryBlocks
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.HeadCut
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PoolRest
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Entry
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.EntrySofar
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PreBack
public import ProverX64V3Clmul.Execute.SegRun.Top.Since
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverAsm.Commit.X64.LeafHash.Basic
public import Elf.X64.Sym.LinSound
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Back
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `segments::run`'s prologue to the loop's head (x86-64)

`segRun_head`: from the entry (`StartPre`), under `Layout`, the runtime's `Contracts` at `S0 ≤ c.S` whose thread block is worker `0`'s, and
the pool's state (`PoolRest`), the machine reaches directive 44 with `Head c c.x0 [] c.bl0 σ c.tb0`. The two blocks and the call leave the
objects alone (`Since`), which gives the precondition (`Since.pre`); each word of `HeadSlots` is a store of `b0` or `b1`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsRun (code b0 b1 b0Offset b1Offset b0_in_code b1_in_code)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre segRunFrame mem_appendRoRegions_tls
  segRunRoRegions_of_append)
open ProverX64V3Clmul.Execute.WalkMem (memBytes)

@[expose] public section

theorem hd_s0 : proS0.reg .rbx = some (.reg .rcx) ∧ proS0.reg .r14 = some (.reg .rdx) ∧
    (∀ w ∈ proS0.mem, w.r = 0 ∧ w.off + w.n ≤ 2448) := by
  decide +kernel

theorem hd_s1 : ∀ w ∈ proS1.mem, w.r = 0 ∧ w.off + w.n ≤ 1000 := by
  decide +kernel

/-! `b0`'s stores (offsets of the frame from `R - 8`) and `b1`'s (from `R`); the words of `b0`'s that `b1` keeps. -/

theorem hd_w0_280 : ∀ i < 8, findWrite 0 (280 + i) proS0.mem = some (.reg .r8, i) := by
  decide +kernel

theorem hd_w0_328 : ∀ i < 8, findWrite 0 (328 + i) proS0.mem = some (.reg .rdi, i) := by
  decide +kernel

theorem hd_w0_448 : ∀ i < 8, findWrite 0 (448 + i) proS0.mem = some (.ptr 1 0, i) := by
  decide +kernel

theorem hd_w0_1024 : ∀ i < 8, findWrite 0 (1024 + i) proS0.mem = some (.load 1 8 8, i) := by
  decide +kernel

theorem hd_w0_768 : ∀ i < 8, findWrite 0 (768 + i) proS0.mem = some (.load 1 16 8, i) := by
  decide +kernel

theorem hd_w0_760 : ∀ i < 8, findWrite 0 (760 + i) proS0.mem = some (.load 1 40 8, i) := by
  decide +kernel

theorem hd_w0_1016 : ∀ i < 8, findWrite 0 (1016 + i) proS0.mem = some (.load 1 32 8, i) := by
  decide +kernel

theorem hd_w0_984 : ∀ i < 8, findWrite 0 (984 + i) proS0.mem = some (.bin .add .W64 (.reg .rdx) (.lit 696), i) := by
  decide +kernel

theorem hd_w0_664 : ∀ i < 8, findWrite 0 (664 + i) proS0.mem = some (.bin .add .W64 (.reg .rdx) (.lit 48), i) := by
  decide +kernel

theorem hd_w0_1008 : ∀ i < 8, findWrite 0 (1008 + i) proS0.mem = some (.bin .add .W64 (.reg .rcx) (.lit 24), i) := by
  decide +kernel

theorem hd_w0_2400 : ∀ i < 8, findWrite 0 (2400 + i) proS0.mem = some (.reg .rbx, i) := by
  decide +kernel

theorem hd_w0_2408 : ∀ i < 8, findWrite 0 (2408 + i) proS0.mem = some (.reg .r12, i) := by
  decide +kernel

theorem hd_w0_2416 : ∀ i < 8, findWrite 0 (2416 + i) proS0.mem = some (.reg .r13, i) := by
  decide +kernel

theorem hd_w0_2424 : ∀ i < 8, findWrite 0 (2424 + i) proS0.mem = some (.reg .r14, i) := by
  decide +kernel

theorem hd_w0_2432 : ∀ i < 8, findWrite 0 (2432 + i) proS0.mem = some (.reg .r15, i) := by
  decide +kernel

theorem hd_w0_2440 : ∀ i < 8, findWrite 0 (2440 + i) proS0.mem = some (.reg .rbp, i) := by
  decide +kernel

theorem hd_w1_8 : ∀ i < 8, findWrite 0 (8 + i) proS1.mem = some (.reg .r14, i) := by
  decide +kernel

theorem hd_w1_120 : ∀ i < 8, findWrite 0 (120 + i) proS1.mem = some (.reg .rbx, i) := by
  decide +kernel

theorem hd_w1_968 : ∀ i < 8, findWrite 0 (968 + i) proS1.mem = some (.bin .add .W64 (.reg .r14) (.lit 728), i) := by
  decide +kernel

theorem hd_w1_992 : ∀ i < 8, findWrite 0 (992 + i) proS1.mem = some (.bin .add .W64 (.reg .rbx) (.lit 48), i) := by
  decide +kernel

theorem hd_w1_744 : ∀ i < 8, findWrite 0 (744 + i) proS1.mem = some (.lit 0, i) := by
  decide +kernel

theorem hd_w1_984 : ∀ i < 8, findWrite 0 (984 + i) proS1.mem = some (.lit 36028797018963966, i) := by
  decide +kernel

theorem hd_w1_432 : ∀ i < 8, findWrite 0 (432 + i) proS1.mem =
    some (.label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.331", i) := by
  decide +kernel

theorem hd_n1_272 : ∀ i < 8, findWrite 0 (272 + i) proS1.mem = none := by
  decide +kernel

theorem hd_n1_320 : ∀ i < 8, findWrite 0 (320 + i) proS1.mem = none := by
  decide +kernel

theorem hd_n1_440 : ∀ i < 8, findWrite 0 (440 + i) proS1.mem = none := by
  decide +kernel

theorem hd_n1_1016 : ∀ i < 8, findWrite 0 (1016 + i) proS1.mem = none := by
  decide +kernel

theorem hd_n1_760 : ∀ i < 8, findWrite 0 (760 + i) proS1.mem = none := by
  decide +kernel

theorem hd_n1_752 : ∀ i < 8, findWrite 0 (752 + i) proS1.mem = none := by
  decide +kernel

theorem hd_n1_1008 : ∀ i < 8, findWrite 0 (1008 + i) proS1.mem = none := by
  decide +kernel

theorem hd_n1_976 : ∀ i < 8, findWrite 0 (976 + i) proS1.mem = none := by
  decide +kernel

theorem hd_n1_656 : ∀ i < 8, findWrite 0 (656 + i) proS1.mem = none := by
  decide +kernel

theorem hd_n1_1000 : ∀ i < 8, findWrite 0 (1000 + i) proS1.mem = none := by
  decide +kernel

theorem hd_n1_2392 : ∀ i < 8, findWrite 0 (2392 + i) proS1.mem = none := by
  decide +kernel

theorem hd_n1_2400 : ∀ i < 8, findWrite 0 (2400 + i) proS1.mem = none := by
  decide +kernel

theorem hd_n1_2408 : ∀ i < 8, findWrite 0 (2408 + i) proS1.mem = none := by
  decide +kernel

theorem hd_n1_2416 : ∀ i < 8, findWrite 0 (2416 + i) proS1.mem = none := by
  decide +kernel

theorem hd_n1_2424 : ∀ i < 8, findWrite 0 (2424 + i) proS1.mem = none := by
  decide +kernel

theorem hd_n1_2432 : ∀ i < 8, findWrite 0 (2432 + i) proS1.mem = none := by
  decide +kernel

section
variable [Host] {c : Ctx}

/-- **`segments::run`'s prologue to the loop's head**, with `IN_TASK`'s word explicit. -/
theorem segRun_head_of_tls (hp : PlacedBut 2006 code c.k)
    (hpre : Leave.StartPre c) (hL : Layout c) {S0 : Nat}
    {tbk : BitVec 64} (htls0 : TlsGetAddrSpec c.rt S0 tbk) (hplt : PltJmp "__tls_get_addr") (hS : S0 ≤ c.S)
    (htb : tbk = c.σ0.tls 0) (hpool : PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ σ, Head c c.x0 [] c.bl0 σ c.tb0 st ∧
      HeadSlots c (tbk + (Kraken.label! inTaskDtpoff).toBitVec) st.data.dmem)
      ⟨c.m0, Host.addrOf c.k⟩ := by
  have htls := htls0.up (show S0 ≤ c.S + WalkMem.walkFrame by omega)
  have so0 : Sofar c c.σ0 c.bl0 c.tb0 c.m0.dmem := Leave.Sofar.entry hpre
  obtain ⟨ho0, hl0, ho1, hl1⟩ := pro_offs
  have hrt := hpre.rt
  obtain ⟨N, hN⟩ : ∃ N, c.S + segRunFrame = N := ⟨_, rfl⟩
  have hNv : N = c.S + 2448 + WalkMem.walkFrame := by
    rw [← hN, show segRunFrame = 2448 + WalkMem.walkFrame from rfl]
    omega
  rw [hN] at hrt
  have hst0 := hrt.1
  have hn0 : N ≤ (rspOf c.m0).toNat := hst0.1
  have hn1 : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := hst0.2.1
  have hR : c.R = rspOf c.m0 - BitVec.ofNat 64 2440 := rfl
  have hRn : c.R.toNat = (rspOf c.m0).toNat - 2440 := by rw [hR, pro_sub_toNat (by omega)]
  have hR8 : c.R - 8#64 = rspOf c.m0 - BitVec.ofNat 64 2448 := by
    apply BitVec.eq_of_toNat_eq
    rw [pro_sub_toNat (by omega), BitVec.toNat_sub, BitVec.toNat_ofNat, hRn]
    omega
  have hFn : (c.R - 8#64).toNat = (rspOf c.m0).toNat - 2448 := by
    rw [hR8, pro_sub_toNat (by omega)]
  -- the regions at the entry
  have hmap0 : Mapped c.m0.dmem (c.R - 8#64) 2456 := hL.mapped _ List.mem_cons_self
  have hnw0 : NoWrap (c.R - 8#64) 2456 := hL.noWrap _ List.mem_cons_self
  have hmap1 : Mapped c.m0.dmem c.pl 48 :=
    hL.mapped _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hnw1 : NoWrap c.pl 48 :=
    hL.noWrap _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hap : Apart (c.R - 8#64) 2456 c.pl 48 := hL.apart 0 2 _ _ (by decide) (by decide) rfl rfl
  -- the frame is the entry's stack
  have hfrRet : ∀ p, InRange (c.R - 8#64) 2456 p → scratchRet c.m0 N p := by
    intro p h
    unfold scratchRet
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw0, hFn] at h
    have hnwS : (rspOf c.m0 - BitVec.ofNat 64 N).toNat + (N + 8) ≤ 2 ^ 64 := by
      rw [pro_sub_toNat hn0]; omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS, pro_sub_toNat hn0]
    omega
  let env0 : Env := { Env.ofMachine c.m0 [(c.R - 8#64, 2456), (c.pl, 48)] (fun _ ↦ 0)
    (Host.addrOf (c.k + b0Offset + b0.length)).toBitVec with roRegions := [1] }
  have hwf0 : env0.WFRo := by
    refine Env.wf_of_ro ⟨⟨hmap0, hnw0⟩, ⟨hmap1, hnw1⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne h1 h2
    have hr : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env0, List.mem_singleton] at hro
    obtain rfl : r = 0 := by omega
    obtain rfl : r' = 1 := by omega
    simp only [env0, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact hap
  have hm0 : Match env0 proS c.m0 := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show rspOf c.m0 = c.R - 8#64 + BitVec.ofInt 64 2448
      rw [show BitVec.ofInt 64 2448 = BitVec.ofNat 64 2448 by decide, hR8, BitVec.sub_add_cancel]
    · show reg c.m0 .rsi = c.pl + BitVec.ofInt 64 0
      exact (BitVec.add_zero _).symm
  have hk0 : b0.IsInfixAt Host.prog (c.k + b0Offset) := hp.infixAt b0_in_code (by decide +kernel)
  have hk1' : b1.IsInfixAt Host.prog (c.k + b1Offset) := hp.infixAt b1_in_code (by decide +kernel)
  rw [show Host.addrOf c.k = Host.addrOf (c.k + b0Offset) from congrArg Host.addrOf (by omega)]
  refine exec_then_ro hk0 pro_exec0 hwf0 (fun _ _ ↦ rfl) hm0 fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hrsp0, hrdi0, hmem0⟩ := pro_s0
  have hrsp1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs _ _ hrsp0]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = addrOf inTaskTlsld := by
    show st1.data.regs.get64 .rdi = _
    rw [hm1.regs _ _ hrdi0]
    rfl
  have hk1 : Kept c.m0.dmem st1.data.dmem := hm1.kept_ro hwf0
  have hso1 : ∀ p, ¬ InRange (c.R - 8#64) 2456 p → st1.data.dmem.get? p = c.m0.dmem.get? p := by
    intro p hp
    refine hm1.get?_mem0_ro hwf0 fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hp ?_
    obtain ⟨hr0, hwn⟩ := hmem0 w hw
    rw [hr0] at hbs
    have hb : env0.regions[0]? = some (c.R - 8#64, 2456) := rfl
    rw [hb] at hbs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbs)
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw0]
    omega
  -- `__tls_get_addr`'s stack, `c.S + walkFrame` bytes below `R - 8`
  have hS' : c.S + WalkMem.walkFrame ≤ (c.R - 8#64).toNat := by rw [hFn]; omega
  have hbase : c.R - 8#64 - BitVec.ofNat 64 (c.S + WalkMem.walkFrame) =
      rspOf c.m0 - BitVec.ofNat 64 N := by
    apply BitVec.eq_of_toNat_eq
    rw [pro_sub_toNat hS', pro_sub_toNat hn0, hFn]
    omega
  have hscr1 : ∀ p, scratchRet st1.data (c.S + WalkMem.walkFrame) p → scratchRet c.m0 N p := by
    intro p h
    unfold scratchRet at h ⊢
    rw [hrsp1, hbase] at h
    unfold InRange at h ⊢
    omega
  have hstk1 : StackOk st1.data (c.S + WalkMem.walkFrame) := by
    refine ⟨by rw [hrsp1]; exact hS', by rw [hrsp1, hFn]; omega, fun i hi ↦ hk1 _ ?_⟩
    rw [hrsp1, hbase]
    exact hst0.2.2 i (by omega)
  have hpreT : RtPre c.rt (c.S + WalkMem.walkFrame) c.σ0 st1.data :=
    ⟨hstk1,
      c.rt.inv_frame c.σ0 _ _ hrt.2.1 fun p hown ↦
        hso1 p fun hin ↦ hrt.2.2.2.1 p (hfrRet p hin) hown,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.2.1 hk1,
      fun p hp ↦ hrt.2.2.2.1 p (hscr1 p hp),
      ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2.2.2.1 (fun p hp ↦ hso1 p hp)
        fun l hl i hi h ↦ hrt.2.2.2.2.2 l hl i hi (hfrRet _ h),
      fun l hl i hi h ↦ hrt.2.2.2.2.2 l hl i hi (hscr1 _ h)⟩
  -- `IN_TASK`'s `tls_index`
  obtain ⟨hmT, hnT, -, hiT⟩ := hpre.segRo.2.1 _ (segRunRoRegions_of_append mem_appendRoRegions_tls)
  rw [hN] at hiT
  have hdf1 : st1.data.df = false := hm1.df.trans hpre.df
  have hspec := ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt c.σ0
  refine call_then hpc1 hspec ⟨hpreT, by rw [hrdi1]; exact fun i hi ↦ hk1 _ (hmT i hi),
    by rw [hrdi1]; exact hnT, .of (by rw [hrsp1]; have := hL.align; omega) hdf1⟩ fun st2 hpc2 hrsp2 hq2 ↦ ?_
  obtain ⟨⟨σ', hpost, hlv', hrax, hhole⟩, hdf2⟩ := hq2
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
  -- `tls_index`'s offset word: `0`
  have hw0 : WordAt c.m0.dmem (addrOf inTaskTlsld + 8#64) 8 0 := hpre.segRo.1.2.2.2.2.2.1.2.2
  have hiT' : ∀ i < 8,
      ¬ InRange (c.R - 8#64) 2456 (addrOf inTaskTlsld + 8#64 + BitVec.ofNat 64 i) := by
    intro i hi h
    have e : addrOf inTaskTlsld + 8#64 + BitVec.ofNat 64 i =
        addrOf inTaskTlsld + BitVec.ofNat 64 (8 + i) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [e] at h
    exact (hiT (8 + i) (show 8 + i < 16 by omega)).1 (hfrRet _ h)
  have hw1 : WordAt st1.data.dmem (addrOf inTaskTlsld + 8#64) 8 0 :=
    hw0.of_agree fun i hi ↦ hso1 _ (hiT' i hi)
  have hrax2 : st2.data.regs.get64 .rax = tbk := by
    show reg st2.data .rax = tbk
    rw [hrax, hrdi1, hw1.2]
    exact BitVec.add_zero _
  -- the frame from `R`, after the call
  have hso2 := hpost.2.2.2.1
  have hnwR : NoWrap c.R 2440 := by
    show c.R.toNat + 2440 ≤ 2 ^ 64
    omega
  have hRi : ∀ i < 2440, (c.R + BitVec.ofNat 64 i).toNat = c.R.toNat + i := fun i hi ↦ by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hinF : ∀ i < 2440, InRange (c.R - 8#64) 2456 (c.R + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw0, hFn, hRi i hi]
    omega
  have hmap2 : Mapped st2.data.dmem c.R 2440 := by
    intro i hi
    have hm1i : (st1.data.dmem.get? (c.R + BitVec.ofNat 64 i)).isSome := by
      have e : c.R - 8#64 + BitVec.ofNat 64 (8 + i) = c.R + BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        rw [hRi i hi, BitVec.toNat_add, BitVec.toNat_ofNat, hFn,
          Nat.mod_eq_of_lt (show 8 + i < 2 ^ 64 by omega)]
        omega
      rw [← e]
      exact hk1 _ (hmap0 (8 + i) (by omega))
    rw [hso2 _ fun h ↦ ?_]
    · exact hm1i
    rcases h with h | h | h | h
    · exact hrt.2.2.2.1 _ (hfrRet _ (hinF i hi)) h
    · unfold scratch at h
      rw [hrsp1, hbase] at h
      unfold InRange at h
      rw [BitVec.toNat_sub, hRi i hi, pro_sub_toNat hn0] at h
      omega
    · exact h
    · rw [Option.isNone_iff_eq_none] at h
      rw [h] at hm1i
      cases hm1i
  let env1 : Env := { Env.ofMachine st2.data [(c.R, 2440)] (fun _ ↦ 0) 0 with roRegions := [] }
  have hwf1 : env1.WFRo := by
    refine Env.wf_of_ro ⟨⟨hmap2, hnwR⟩, trivial⟩ ?_
    intro r r' b b' n n' _ hne h1 h2
    have hr : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have hr' : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    exact absurd (by omega) hne
  have hm2 : Match env1 proB1S st2.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st2.data = c.R + BitVec.ofInt 64 0
    rw [hrsp2']
    exact (BitVec.add_zero _).symm
  obtain ⟨m2, pc2⟩ := st2
  have hpc2' : pc2 = Host.addrOf (c.k + b1Offset) :=
    hpc2.trans (congrArg Host.addrOf (by omega))
  subst hpc2'
  -- the frame's facts
  have hRo : ∀ o i : Nat, c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i = c.R + BitVec.ofNat 64 (o + i) :=
    fun o i ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hRj : ∀ j < 2448, (c.R + BitVec.ofNat 64 j).toNat = c.R.toNat + j := fun j hj ↦ by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hR8o : ∀ o, 8 ≤ o → o < 2456 → c.R - 8#64 + BitVec.ofNat 64 o = c.R + BitVec.ofNat 64 (o - 8) :=
    fun o h1 h2 ↦ by
      apply BitVec.eq_of_toNat_eq
      rw [hRj _ (by omega), BitVec.toNat_add, BitVec.toNat_ofNat, hFn,
        Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]
      omega
  have hnw8 : NoWrap (c.R - 8#64) 2448 := by unfold NoWrap at hnw0 ⊢; omega
  have hso1' : ∀ p, ¬ InRange (c.R - 8#64) 2448 p → st1.data.dmem.get? p = c.m0.dmem.get? p := by
    intro p hp
    refine hm1.get?_mem0_ro hwf0 fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hp ?_
    obtain ⟨hr0, hwn⟩ := hd_s0.2.2 w hw
    rw [hr0] at hbs
    have hb : env0.regions[0]? = some (c.R - 8#64, 2456) := rfl
    rw [hb] at hbs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbs)
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw8]
    omega
  have hscratch : ∀ p, rspOf c.m0 - BitVec.ofNat 64 N ≤ p → p < rspOf c.m0 →
      scratch c.m0 (c.S + segRunFrame) p := by
    intro p h1 h2
    rw [hN]
    unfold scratch
    have hnwS : (rspOf c.m0 - BitVec.ofNat 64 N).toNat + N ≤ 2 ^ 64 := by
      rw [pro_sub_toNat hn0]; omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS, pro_sub_toNat hn0]
    rw [BitVec.le_def, pro_sub_toNat hn0] at h1
    rw [BitVec.lt_def] at h2
    omega
  have hfrS : ∀ p, InRange (c.R - 8#64) 2448 p → scratch c.m0 (c.S + segRunFrame) p := by
    intro p h
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw8, hFn] at h
    refine hscratch p ?_ ?_
    · rw [BitVec.le_def, pro_sub_toNat hn0]; omega
    · rw [BitVec.lt_def]; omega
  have hnwR1 : c.R.toNat + 1000 ≤ 2 ^ 64 := by omega
  have hR1000 : ∀ q, InRange c.R 1000 q → InRange (c.R - 8#64) 2456 q := by
    intro q h
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h
    exact hinF i (by omega)
  have hfrS1 : ∀ p, InRange c.R 1000 p → scratch c.m0 (c.S + segRunFrame) p := by
    intro p h
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwR1, hRn] at h
    refine hscratch p ?_ ?_
    · rw [BitVec.le_def, pro_sub_toNat hn0]; omega
    · rw [BitVec.lt_def]; omega
  have hscS : ∀ p, scratch st1.data (c.S + WalkMem.walkFrame) p → scratch c.m0 (c.S + segRunFrame) p := by
    intro p h
    unfold scratch at h
    rw [hrsp1, hbase] at h
    rw [hN]
    unfold InRange at h
    unfold scratch InRange
    omega
  -- `Sofar` across `b0` and the call
  have so1 : Sofar c c.σ0 c.bl0 c.tb0 st1.data.dmem := so0.write (fun p h ↦ .inl (hfrS p h)) hso1' hk1
  have so2 : Sofar c σ' c.bl0 c.tb0 m2.dmem :=
    so1.call (m := st1.data) (m' := m2) rfl hscS (G := fun _ ↦ False) (fun _ h ↦ h.elim)
      (so1.table _ hpre.table.1).1 hpost
      (fun p hp ↦ (hpost.2.2.2.2.1 p hp).imp_right fun h ↦ h.resolve_right id) hhole
      (nb := []) (fun b hb ↦ by cases hb) (fun x ↦ by rw [hlv']; simp)
  -- the pool's state across `b0` and the call
  have pr1 : PoolRest c c.σ0 c.tb0 c.bl0 st1.data.dmem :=
    hpool.write hL so0 so1 (fun p h ↦ .inl (hfrS p h)) (fun p h hq ↦ (so0.mem_byte hL hq).1.2 (scratchRet_of_scratch (hfrS p h))) hso1' hk1
  have pr2 : PoolRest c σ' c.tb0 c.bl0 m2.dmem := pr1.call (m := st1.data) (m' := m2) hL so1 so2 hscS hpost hlv'
  -- the frame from `R` after the call: as before it
  have agree2 : ∀ j < 2448, m2.dmem.get? (c.R + BitVec.ofNat 64 j) =
      st1.data.dmem.get? (c.R + BitVec.ofNat 64 j) := by
    intro j hj
    have hin : InRange (c.R - 8#64) 2456 (c.R + BitVec.ofNat 64 j) := by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw0, hFn, hRj j (by omega)]
      omega
    have hm1j : (st1.data.dmem.get? (c.R + BitVec.ofNat 64 j)).isSome := by
      have e := hR8o (8 + j) (by omega) (by omega)
      rw [show 8 + j - 8 = j by omega] at e
      rw [← e]
      exact hk1 _ (hmap0 (8 + j) (by omega))
    refine hso2 _ fun h ↦ ?_
    rcases h with h | h | h | h
    · exact hrt.2.2.2.1 _ (hfrRet _ hin) h
    · unfold scratch at h
      rw [hrsp1, hbase] at h
      unfold InRange at h
      rw [BitVec.toNat_sub, hRj j (by omega), pro_sub_toNat hn0] at h
      omega
    · exact h
    · rw [Option.isNone_iff_eq_none] at h
      rw [h] at hm1j
      cases hm1j
  refine exec_then_ro hk1' pro_exec1 hwf1 (fun _ h ↦ by cases h) hm2 fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hrsp3, hw3⟩ := pro_s1
  have hk3 : Kept m2.dmem st3.data.dmem := hm3.kept_ro hwf1
  have hso3 : ∀ p, ¬ InRange c.R 1000 p → st3.data.dmem.get? p = m2.dmem.get? p := by
    intro p hp
    refine hm3.get?_mem0_ro hwf1 fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hp ?_
    obtain ⟨hr0, hwn⟩ := hd_s1 w hw
    rw [hr0] at hbs
    have hb : env1.regions[0]? = some (c.R, 2440) := rfl
    rw [hb] at hbs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbs)
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwR1]
    omega
  have so3 : Sofar c σ' c.bl0 c.tb0 st3.data.dmem := so2.write (fun p h ↦ .inl (hfrS1 p h)) hso3 hk3
  have pr3 : PoolRest c σ' c.tb0 c.bl0 st3.data.dmem :=
    pr2.write hL so2 so3 (fun p h ↦ .inl (hfrS1 p h)) (fun p h hq ↦ (so2.mem_byte hL hq).1.2 (scratchRet_of_scratch (hfrS1 p h))) hso3 hk3
  -- the words: `b0`'s, kept by the call and by `b1`
  have wB0 : ∀ (o : Nat) (v : Sym), o + 16 ≤ 2448 →
      (∀ i < 8, findWrite 0 (o + 8 + i) proS0.mem = some (v, i)) →
      (∀ i < 8, findWrite 0 (o + i) proS1.mem = none) →
      WordAt st3.data.dmem (c.R + BitVec.ofNat 64 o) 8 (v.eval env0).toNat := by
    intro o v ho hw hn
    have hb := hm1.bytesAt_write (r := 0) (b := c.R - 8#64) (sz := 2456) rfl (o := o + 8) (n := 8)
      (by omega) hw
    rw [hR8o (o + 8) (by omega) (by omega), show o + 8 - 8 = o by omega] at hb
    have w1 := ProverX64V3Clmul.DispKit.wordAt_of_bytesAt' hb
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by norm_num))
    have w2 : WordAt m2.dmem (c.R + BitVec.ofNat 64 o) 8 (v.eval env0).toNat :=
      w1.of_agree fun i hi ↦ by rw [hRo]; exact agree2 _ (by omega)
    exact w2.of_agree fun i hi ↦ by
      rw [hRo, hm3.mem 0 c.R 2440 rfl _ (by omega)]
      unfold memByte
      rw [hn i hi]
      rfl
  have wB1 : ∀ (o : Nat) (v : Sym), o + 8 ≤ 2440 →
      (∀ i < 8, findWrite 0 (o + i) proS1.mem = some (v, i)) →
      WordAt st3.data.dmem (c.R + BitVec.ofNat 64 o) 8 (v.eval env1).toNat := fun o v ho hw ↦
    ProverX64V3Clmul.DispKit.wordAt_of_bytesAt'
      (hm3.bytesAt_write (r := 0) (b := c.R) (sz := 2440) rfl (o := o) (n := 8) (by omega) hw)
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by norm_num))
  -- registers after the call: the callee-saved ones of `b0`'s state
  have hr14 : m2.regs.get64 .r14 = c.ma :=
    (hpost.1.1 .r14 rfl).trans (hm1.regs _ _ hd_s0.2.1)
  have hrbx : m2.regs.get64 .rbx = c.ra :=
    (hpost.1.1 .rbx rfl).trans (hm1.regs _ _ hd_s0.1)
  have hload : ∀ o, (Sym.load 1 o 8).eval env0 = env0.load 1 o 8 := fun _ ↦ rfl
  -- the precondition, at once across the three steps: they leave the objects alone (`Since`)
  have hS3 : Since c c.tb0 c.bl0 c.σ0 c.m0.dmem [] σ' st3.data.dmem :=
    (((Since.refl so0).write hk1 hso1' fun p h ↦ .inl (hfrS p h)).call (m := st1.data) (m' := m2) (nb := [])
      hpre.table.1 (G := fun _ ↦ False) hscS (fun _ h ↦ h.elim) hpost
      (fun p hp ↦ (hpost.2.2.2.2.1 p hp).imp_right fun h ↦ h.resolve_right id) hhole List.nodup_nil
      (fun b hb ↦ by cases hb) (fun x ↦ by rw [hlv']; simp)).write hk3 hso3 fun p h ↦ .inl (hfrS1 p h)
  have hpreH : SegRunPre c.K c.E c.rt c.S σ' c.plan c.prog c.threads c.x0 (c.es0 ++ []) c.bl0 c.tb0
      (c.virt st3.data.dmem) := by
    rw [List.append_nil]
    exact hS3.pre (own := []) hpre.entry hL (fun _ ↦ by rw [List.append_nil]) so0 hpre.toSegRunPre
  -- `HeadSlots`
  have hHS : HeadSlots c (tbk + (Kraken.label! inTaskDtpoff).toBitVec) st3.data.dmem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := wB1 8 (.reg .r14) (by omega) hd_w1_8
      rw [show (Sym.reg .r14).eval env1 = c.ma from hr14] at h
      exact h
    · have h := wB1 120 (.reg .rbx) (by omega) hd_w1_120
      rw [show (Sym.reg .rbx).eval env1 = c.ra from hrbx] at h
      exact h
    · exact wB0 272 (.reg .r8) (by omega) hd_w0_280 hd_n1_272
    · exact wB0 320 (.reg .rdi) (by omega) hd_w0_328 hd_n1_320
    · have h := wB0 440 (.ptr 1 0) (by omega) hd_w0_448 hd_n1_440
      rw [show (Sym.ptr 1 0).eval env0 = c.pl from BitVec.add_zero _] at h
      exact h
    · have h := wB0 1016 (.load 1 8 8) (by omega) hd_w0_1024 hd_n1_1016
      rw [hload, ProverAsm.Commit.X64.LeafHash.load_toNat_wordOf env0 1 8 (by decide)] at h
      exact h
    · have h := wB0 760 (.load 1 16 8) (by omega) hd_w0_768 hd_n1_760
      rw [hload, ProverAsm.Commit.X64.LeafHash.load_toNat_wordOf env0 1 16 (by decide)] at h
      exact h
    · have h := wB0 752 (.load 1 40 8) (by omega) hd_w0_760 hd_n1_752
      rw [hload, ProverAsm.Commit.X64.LeafHash.load_toNat_wordOf env0 1 40 (by decide)] at h
      exact h
    · have h := wB0 1008 (.load 1 32 8) (by omega) hd_w0_1016 hd_n1_1008
      rw [hload, ProverAsm.Commit.X64.LeafHash.load_toNat_wordOf env0 1 32 (by decide)] at h
      exact h
    · have h := wB0 976 _ (by omega) hd_w0_984 hd_n1_976
      rw [show (Sym.bin .add .W64 (.reg .rdx) (.lit 696)).eval env0 = c.ma + 696#64 from
        NativeRustcX64.Sym.Lin.add_apply _ _] at h
      exact h
    · have h := wB0 656 _ (by omega) hd_w0_664 hd_n1_656
      rw [show (Sym.bin .add .W64 (.reg .rdx) (.lit 48)).eval env0 = c.ma + 48#64 from
        NativeRustcX64.Sym.Lin.add_apply _ _] at h
      exact h
    · have h := wB1 968 _ (by omega) hd_w1_968
      rw [show (Sym.bin .add .W64 (.reg .r14) (.lit 728)).eval env1 = c.ma + 728#64 by
        rw [← hr14]
        exact NativeRustcX64.Sym.Lin.add_apply _ _] at h
      exact h
    · have h := wB0 1000 _ (by omega) hd_w0_1008 hd_n1_1000
      rw [show (Sym.bin .add .W64 (.reg .rcx) (.lit 24)).eval env0 = c.ra + 24#64 from
        NativeRustcX64.Sym.Lin.add_apply _ _] at h
      exact h
    · have h := wB1 992 _ (by omega) hd_w1_992
      rw [show (Sym.bin .add .W64 (.reg .rbx) (.lit 48)).eval env1 = c.ra + 48#64 by
        rw [← hrbx]
        exact NativeRustcX64.Sym.Lin.add_apply _ _] at h
      exact h
    · have hb := hm3.bytesAt_write (r := 0) (b := c.R) (sz := 2440) rfl (o := 64) (n := 8)
        (by omega) hw3
      have hv : itS.eval env1 = tbk + (Kraken.label! inTaskDtpoff).toBitVec := by
        show BinOp.apply .add .W64 (m2.regs.get64 .rax) (Kraken.Labels.label! inTaskDtpoff).toBitVec = _
        rw [hrax2]
        rfl
      rw [hv] at hb
      exact ProverX64V3Clmul.DispKit.wordAt_of_bytesAt' hb
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by norm_num))
    · exact wB1 744 _ (by omega) hd_w1_744
    · exact wB1 984 _ (by omega) hd_w1_984
    · exact wB1 432 _ (by omega) hd_w1_432
  refine .done _ ⟨σ', ⟨⟨⟨hpc3.trans (congrArg Host.addrOf (by omega)), ?_⟩, hm3.df.trans hdf2, ?_,
    so3⟩, hpreH, ⟨_, hHS⟩, pr3.poolAt (by subst htb; exact hHS.inTask), fun _ h ↦ h, ⟨[], rfl, fun _ _ h ↦ h⟩⟩, hHS⟩
  · show st3.data.regs.get64 .rsp = _
    rw [hm3.regs _ _ hrsp3]
    exact BitVec.add_zero _
  · -- `Saved`: the pushes and the return address
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simp only [savedRegs, List.length_cons, List.length_nil] at hi
      match i, hi with
      | 0, _ => exact wB0 2392 (.reg .rbx) (by omega) hd_w0_2400 hd_n1_2392
      | 1, _ => exact wB0 2400 (.reg .r12) (by omega) hd_w0_2408 hd_n1_2400
      | 2, _ => exact wB0 2408 (.reg .r13) (by omega) hd_w0_2416 hd_n1_2408
      | 3, _ => exact wB0 2416 (.reg .r14) (by omega) hd_w0_2424 hd_n1_2416
      | 4, _ => exact wB0 2424 (.reg .r15) (by omega) hd_w0_2432 hd_n1_2424
      | 5, _ => exact wB0 2432 (.reg .rbp) (by omega) hd_w0_2440 hd_n1_2432
    · have hret : rspOf c.m0 = c.R + BitVec.ofNat 64 2440 := by
        apply BitVec.eq_of_toNat_eq
        rw [hRj 2440 (by omega)]
        omega
      have w0 : WordAt c.m0.dmem (c.R + BitVec.ofNat 64 2440) 8 (wordOf c.m0.dmem (rspOf c.m0) 8) :=
        ⟨fun i hi ↦ by
          have e := hR8o (2440 + i + 8) (by omega) (by omega)
          rw [show 2440 + i + 8 - 8 = 2440 + i by omega] at e
          rw [hRo, ← e]
          exact hmap0 _ (by omega), by rw [hret]⟩
      have w1 : WordAt st1.data.dmem (c.R + BitVec.ofNat 64 2440) 8 (wordOf c.m0.dmem (rspOf c.m0) 8) :=
        w0.of_agree fun i hi ↦ hso1' _ fun h ↦ by
          rw [hRo, ProverX64V3Clmul.Runtime.inRange_iff hnw8, hFn, hRj _ (by omega)] at h
          omega
      have w2 : WordAt m2.dmem (c.R + BitVec.ofNat 64 2440) 8 (wordOf c.m0.dmem (rspOf c.m0) 8) :=
        w1.of_agree fun i hi ↦ by rw [hRo]; exact agree2 _ (by omega)
      exact w2.of_agree fun i hi ↦ by
        refine hm3.outside _ fun r b n h ↦ ?_
        have hr : r < 1 := (List.getElem?_eq_some_iff.mp h).1
        obtain rfl : r = 0 := by omega
        have hb : env1.regions[0]? = some (c.R, 2440) := rfl
        rw [hb] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [hRo, hRj _ (by omega)]
        omega
end

/-- The same from the runtime's contracts. -/
theorem segRun_head [Host] {c : Ctx} (hp : PlacedBut 2006 code c.k) (hpre : Leave.StartPre c) (hL : Layout c) {S0 off : Nat} {tbk cell : BitVec 64} (hc : Contracts c.rt S0 tbk cell off) (hS : S0 ≤ c.S)
    (htb : tbk = c.σ0.tls 0) (hpool : PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ σ, Head c c.x0 [] c.bl0 σ c.tb0 st ∧ HeadSlots c (tbk + (Kraken.label! inTaskDtpoff).toBitVec) st.data.dmem) ⟨c.m0, Host.addrOf c.k⟩ :=
  let ⟨h1, h2⟩ := tls_of_contracts hc (Nat.le_refl S0)
  segRun_head_of_tls hp hpre hL h1 h2 hS htb hpool

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_head
