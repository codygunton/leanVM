module

public import ProverX64V3Clmul.Ntt.Transform.Run
public import ProverX64V3Clmul.Ntt.Transform.ValTpHin
public import ProverX64V3Clmul.Ntt.Transform.ValGaHin
public import ProverX64V3Clmul.Ntt.Transform.ValDpHin
public import ProverX64V3Clmul.Ntt.Transform.ValDpDone

/-!
# `transform` meets its contract, the transpose's and the gathered passes' segments proved

`Call.seg_tp`: the transpose's segment (`c291` to `c427`), from its head (`Call.tp_hin`) and its end
(`Call.tp_hout`). `Call.seg_ga` (`ValGaHin`): a gathered pass's segment (`c602` to `c457`). `with_message`'s
segment is unreachable (`seg_withMessage`). `transform_spec_tp`: `transform_spec` with those three segments
discharged, under the transpose's closure's contract (`TlmSpec`), the gathered pass's (`GatheredRunSpec`), the
pool's for race-free jobs (`DrainSpecRaceFree`) at each job's stack, the futex wake's (`FutexWakeSpec`), their
stacks within `transform`'s below its frame. Worker `0`'s `SCRATCH` cell is apart from the GOT slots by
`TransformPre`'s `TlsScratch` (`TlsScratch.gotApart`). The deep pass's segment (`c1022` to `c1158`) is proved when
the plan does not fuse rows (`Call.seg_dpE` from `Call.dp_hin` and `Call.dp_hout`'s no-sink branch); when it fuses
rows it stays a hypothesis (`hdpF`), as the hand-over's segment (`hho`).

Premise of `transform_spec_tp` for the gathered passes: `hga`, the entry's facts that `TransformPre` does not state
(`Call.GaOk`: the closure's jump table, the message not at address `0`), from `TransformEntry` by
`Call.gaOk_of_entry` (`ValGaEntry`).

Premises of `transform_spec_tp` for the deep pass with no sink (each with its producer):
- `hkd`, `htlsD`, `hset`, `hpr`, `hdk`, `hcxa`, `hpa`, `hpf`, `hpm`, `hcpy`, `hfree`, `hres`, `hrl`: the deep job's
  callees, its allocator and their stacks (`Call.dp_jobSpec`, `Deep.DArgs.jobSpec`). Callee contracts, as
  `transform_spec`'s own `htls`, `hplt`; the allocator's stack bound `hres` from `Deep.deep_budget`'s instance.
- `hdd`: the pool's race-free contract at the deep job's stack `Deep.deepSd S0 Ss`, as `hd` and `hdg`.
- `hSdp`: that stack within `transform`'s below its frame, as `hSd` and `hSg`.
- `hdpF`: the deep pass's segment when the plan fuses rows. OPEN: the sink route (`Call.dp_hout`'s fused
  premises, a fused `KitIn`). Its producer owes, besides, the window's address not `0` (`Call.dp_jobSpec`'s `hw0`,
  asked only when the job defers, which is when the plan fuses rows: `run_layers`' source pointer). `TransformPre`
  does not state it and `TransformSpec` binds the call's arguments inside its conclusion; its discharge route is the
  held trusted draft `docs/ai/prover-fv/drafts/transformpre-wnz-held.diff` (`TransformPre`'s window clause
  `∧ a.w ≠ 0`, pending review), which `transform`'s caller supplies from `commit_keeping`'s allocation null test.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Ntt.Transpose
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)
open ProverAsm.Contract.Commit.TransformJobs (ScratchCellByte CellSame)

@[expose] public section

section
variable [Host] {k : Nat} {c : Call}

/-- **The transpose's segment**, from its head and its end. -/
theorem Call.seg_tp {St Sw : Nat} (hk : Placed code k) (h : Pre c)
    (hd : DrainSpecRaceFree c.rt (tlmStack St) c.cell c.sc.off) (hs : TlmSpec c.rt St (c.sc.tbs 0) c.sc.off)
    (hw : FutexWakeSpec Sw) (hSd : tlmStack St + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S) :
    SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c291 c427 := by
  -- Worker `0`'s `SCRATCH` cell is apart from the GOT slots (`PoolReady`'s `TlsScratch`).
  have hGot : ∀ p, ScratchCellByte (c.sc.tbs 0) c.sc.off p → GotApart p 1 := by
    obtain ⟨-, -, -, ⟨-, -, ⟨w0, -, hw0⟩, hTls, -⟩, -⟩ := h.pre
    exact fun p hp ↦ hTls.gotApart (Nat.lt_of_le_of_lt (Nat.zero_le _) hw0) hp
  exact tp_seg hk (fun g st hA ↦ c.tp_hin h hd hs hw hSd hSw hGot g st hA)
    (fun g st d hA hK ↦ c.tp_hout g st d hA hK)
    (fun _ _ h ↦ by
      unfold Call.heap at h ⊢
      rw [ite_eq_left (by decide)] at h
      rw [ite_eq_right (by decide)]
      unfold InRange at h ⊢
      omega) fun _ h ↦ h

/-- **`transform` meets its contract at the entries that meet `E`**, `transform_spec` with the transpose's, the
gathered passes' and `with_message`'s segments proved. -/
theorem transform_spec_tp (hk : Placed code k) {rt : Runtime} {S Ss : Nat} {cell tb : BitVec 64} {off : Nat}
    {Sr St Sw : Nat} (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") (hSr : Sr + fsz ≤ S)
    (hd : DrainSpecRaceFree rt (tlmStack St) cell off) (hs : TlmSpec rt St tb off) (hw : FutexWakeSpec Sw)
    (hSd : tlmStack St + drainFrame + 8 + fsz ≤ S) (hSw : Sw + 8 + fsz ≤ S)
    {Sg : Nat} (hdg : DrainSpecRaceFree rt Sg cell off)
    (hgr : ∀ tbs : Nat → BitVec 64, tbs 0 = tb →
      ProverAsm.Contract.Commit.TransformJobs.GatheredRunSpec rt Sg cell tbs off)
    (hSg : Sg + drainFrame + 8 + fsz ≤ S)
    {S0 Salloc kd kr ka kf : Nat} (hkd : Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code kd)
    (htlsD : TlsGetAddrSpec rt (Deep.deepSc S0 Ss) tb)
    (hset : MemsetSpec (Deep.deepSc S0 Ss)) (hpr : Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hdk : DfKept) (hcxa : CxaThreadAtexitSpec rt (Deep.deepSrg S0 Ss))
    (hpa : Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hpm : PosixMemalignSpec rt Salloc) (hcpy : MemcpySpec Salloc) (hfree : FreeSpec rt Salloc)
    (hres : Deep.Sres Salloc ProverAsm.Runtime.X64.ReservePcs.Rf ≤ Deep.deepSc S0 Ss)
    (hrl : Deep.RunLayersSpecD (Deep.deepSr S0 Ss))
    (hdd : DrainSpecRaceFree rt (Deep.deepSd S0 Ss) cell off) (hSdp : Deep.deepSd S0 Ss + drainFrame + 8 + fsz ≤ S)
    {E : ProverAsm.Contract.Commit.TransformEntryPred}
    (hga : ∀ c, Pre c → c.Of rt S Ss cell tb off → c.Meets E → c.GaOk)
    (hdpF : ∀ c, Pre c → c.Of rt S Ss cell tb off → c.Meets E → c.plan.fusesRows = true →
      SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1022 c1158)
    (hho : ∀ c, Pre c → c.Of rt S Ss cell tb off → c.Meets E →
      SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1231 c1417)
    (hrep : ProverAsm.Contract.Commit.TransformJobs.ReplicateFnSpec rt (S - fsz) cell tb off) :
    ProverAsm.Contract.Commit.TransformSpecAt E rt S Ss cell tb off := by
  refine transform_spec hk htls hplt hSr hrep (fun c hp hc hE ↦ ⟨?_, ?_,
    seg_withMessage fun _ _ h ↦ baseF_926 h.1, ?_, hho c hp hc hE⟩)
  · obtain ⟨hrt, hS, hcell, htb, hoff, -⟩ := hc
    exact Call.seg_tp hk hp (by rw [hrt, hcell, hoff]; exact hd) (by rw [hrt, htb, hoff]; exact hs) hw
      (by rw [hS]; exact hSd) (by rw [hS]; exact hSw)
  · have hG := hga c hp hc hE
    obtain ⟨hrt, hS, hcell, htb, hoff, -⟩ := hc
    exact Call.seg_ga hk hp hG (by rw [hrt, hcell, hoff]; exact hdg) (by rw [hrt, hcell, hoff]; exact hgr _ htb) hw
      (by rw [hS]; exact hSg) (by rw [hS]; exact hSw)
  · cases hf : c.plan.fusesRows
    · -- no sink: the race-free route
      have hcS := hc.hS
      have hSd' : Deep.deepSd S0 Ss + drainFrame + 8 + fsz ≤ c.S := by rw [hcS]; exact hSdp
      have hSw' : Sw + 8 + fsz ≤ c.S := by rw [hcS]; exact hSw
      have hS8 : fsz + 8 ≤ c.S := by unfold drainFrame at hSd'; omega
      exact Call.seg_dpE (B := fun _ _ ↦ False) (P := fun _ ↦ False) hk
        (fun g st hA ↦ c.dp_hin hp hf hc hkd (by rw [hc.htb]; exact htlsD) hplt hset hpr hdk hcxa hpa hpf hpm hcpy
          hfree hres hrl (by rw [hc.hcell, hc.hoff]; exact hdd) hw hSd' hSw' g st hA)
        hS8 (fun _ _ _ _ _ _ _ _ h' ↦ by rw [hf] at h'; cases h')
        (fun h' ↦ by rw [hf] at h'; cases h') (fun _ _ h' ↦ False.elim h') (fun _ h' ↦ False.elim h')
        (fun _ ↦ hc.composes.1) hc.composes.2 (fun _ _ _ _ _ _ h' ↦ by rw [hf] at h'; cases h')
        (fun _ _ _ _ _ _ _ _ h' ↦ by rw [hf] at h'; cases h')
    · exact hdpF c hp hc hE hf

end

#guard_axioms transform_spec_tp

end

end ProverX64V3Clmul.Ntt.Transform
