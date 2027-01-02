module

public import ProverX64V3Clmul.Shim.ExecuteWithSecond
public import ProverX64V3Clmul.Shim.CpuProveCalls
public import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughSecond
public import ProverX64V3Clmul.Runtime.Witness.Joint.ExecutionEntry
public import ProverX64V3Clmul.Runtime.TraceBack
import ProverX64V3Clmul.Runtime.OnRun
import all ProverX64V3Clmul.Shim.CpuProve
import all ProverX64V3Clmul.Shim.ExecuteWith

/-!
# What `cpu::prove` and `execute_with` write before the first call of `execute_once`

The two functions write only their frames: a byte off the call's stack, off the caller's result and off the GOT slots
is at `execute_once`'s call as at `cpu::prove`'s. The contracts allow more (`SegCall`); here are the two walks themselves.

**`once_reached`**: an execution from `cpu::prove`'s call comes to the one of `execute_once`, with its precondition. The runtime's memory and `TOPOLOGY` are as at the start.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim

public section

variable [Host] {k k' T : Nat} {m0 : MachineData} {w c : MachineState}

omit [Host] in
private theorem in_of {b a : BitVec 64} {n : Nat} (h : b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n) : InRange b n a := by
  unfold InRange
  have := a.isLt
  rw [BitVec.toNat_sub]
  omega

/-- **`cpu::prove`'s frame at its call of `execute_with`**: the stack pointer, the result's slot and the `Vec`. -/
theorem with_regs (h : CpuProve.AtWith k m0 w) : rspOf w.data = CpuProve.base m0 ∧ reg w.data .rdi = CpuProve.base m0 + BitVec.ofNat 64 384 ∧ reg w.data .r9 = CpuProve.base m0 + BitVec.ofNat 64 8 := by
  have hb := CpuProve.base0 (env := CpuProve.entry.envAt k (CpuProve.g0 m0) m0) (CpuProve.entry_regions m0)
  refine ⟨?_, ?_, ?_⟩
  · show w.data.regs.get64 .rsp = _
    rw [h.1.regs .rsp (.ptr 0 0) (by decide +kernel), Sym.eval, hb]
    exact BitVec.add_zero _
  · show w.data.regs.get64 .rdi = _
    rw [h.1.regs .rdi (.ptr 0 384) (by decide +kernel), Sym.eval, hb]
    rfl
  · show w.data.regs.get64 .r9 = _
    rw [h.1.regs .r9 (.ptr 0 8) (by decide +kernel), Sym.eval, hb]
    rfl

/-- `execute_with`'s stack pointer at its first call of `execute_once`. -/
theorem once_rsp (h : ExecuteWith.AtFirstOnce k w.data c) : rspOf c.data = ExecuteWith.base w.data := by
  have hb := ExecuteWith.base0 (env := ExecuteWith.entry.envAt k (ExecuteWith.g0 w.data) w.data) (ExecuteWith.entry_regions w.data)
  show c.data.regs.get64 .rsp = _
  rw [h.1.regs .rsp (.ptr 0 0) (by decide +kernel), Sym.eval, hb]
  exact BitVec.add_zero _

/-- **The stack pointer at the call of `execute_once`.** -/
theorem once_stack (h : CpuProve.AtWith k m0 w) (h' : ExecuteWith.AtFirstOnce k' w.data c) (hT : 1696 ≤ (rspOf m0).toNat) : (rspOf c.data).toNat = (rspOf m0).toNat - 1696 := by
  have := (rspOf m0).isLt
  rw [once_rsp h', ExecuteWith.base, (with_regs h).1, CpuProve.base, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  show (2 ^ 64 - 672 % 2 ^ 64 + (2 ^ 64 - 1024 % 2 ^ 64 + (rspOf m0).toNat) % 2 ^ 64) % 2 ^ 64 = _
  omega

/-- **A byte off the two frames** is at `execute_once`'s call as at `cpu::prove`'s. -/
theorem once_same (h : CpuProve.AtWith k m0 w) (h' : ExecuteWith.AtFirstOnce k' w.data c) (hT : 1696 ≤ T) (hR : T ≤ (rspOf m0).toNat) (hR' : (rspOf m0).toNat + 8 ≤ 2 ^ 64) {a : BitVec 64}
    (h1 : ¬ scratchRet m0 T a) (h2 : ¬ InRange (reg m0 .rdi) 296 a) (h3 : ∀ l ∈ runtimeSyms, ¬ InRange (gotAddr l) 8 a) : c.data.dmem.get? a = m0.dmem.get? a := by
  have hs : ¬ ((rspOf m0).toNat - 1696 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8) := fun h ↦ h1 (by
    unfold scratchRet InRange
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega)
  have key : ∀ lo n, (rspOf m0).toNat - 1696 ≤ lo → lo + n ≤ (rspOf m0).toNat + 8 → ¬ (lo ≤ a.toNat ∧ a.toNat < lo + n) := fun lo n h1 h2 h3 ↦ hs ⟨by omega, by omega⟩
  have k1 := key ((rspOf m0).toNat - 1696) 680 (by omega) (by omega)
  have k2 := key ((rspOf m0).toNat - 640) 296 (by omega) (by omega)
  have k3 := key ((rspOf m0).toNat - 1016) 24 (by omega) (by omega)
  have k4 := key ((rspOf m0).toNat - 1024) 1032 (by omega) (by omega)
  obtain ⟨g1, g2, g3⟩ := with_regs h
  have b1 : (CpuProve.base m0).toNat = (rspOf m0).toNat - 1024 := by
    rw [CpuProve.base, BitVec.toNat_sub, BitVec.toNat_ofNat]
    show (2 ^ 64 - 1024 % 2 ^ 64 + (rspOf m0).toNat) % 2 ^ 64 = _
    omega
  have b2 : (ExecuteWith.base w.data).toNat = (rspOf m0).toNat - 1696 := by
    rw [← once_rsp h']
    exact once_stack h h' (by omega)
  have b3 : (reg w.data .rdi).toNat = (rspOf m0).toNat - 640 := by
    rw [g2, BitVec.toNat_add, b1, BitVec.toNat_ofNat]
    omega
  have b4 : (reg w.data .r9).toNat = (rspOf m0).toNat - 1016 := by
    rw [g3, BitVec.toNat_add, b1, BitVec.toNat_ofNat]
    omega
  refine (h'.1.outside a fun r b n hr ↦ ?_).trans (h.1.outside a fun r b n hr ↦ ?_)
  · have hr : (ExecuteWith.frameRs w.data)[r]? = some (b, n) := by rw [← ExecuteWith.entry_regions]; exact hr
    match r, hr with
    | 0, hr =>
      cases hr
      rw [b2]
      exact k1
    | 1, hr => cases hr; rw [b3]; exact k2
    | 2, hr => cases hr; rw [b4]; exact k3
  · have hr : (CpuProve.frameRs m0)[r]? = some (b, n) := by rw [← CpuProve.entry_regions]; exact hr
    match r, hr with
    | 0, hr =>
      cases hr
      rw [b1]
      exact k4
    | 1, hr => cases hr; exact fun h ↦ h2 (in_of h)
    | 2, hr => cases hr; exact fun h ↦ h3 "memcpy" (by decide) (in_of h)
    | 3, hr => cases hr; exact fun h ↦ h3 "free" (by decide) (in_of h)

open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Layout in
open ProverAsm.Model.End.Repr (CallShape callRepr) in
/-- **From the call of `cpu::prove` to that of `execute_once`**, for a runtime `rt` and a stack of `So` bytes at the second call. -/
theorem once_reached [CallShape] {kp kw S So Th off : Nat} {rt : Runtime} {tb : BitVec 64} {σs σ : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
    {bl : List ProverAsm.Model.End.HeapBlock} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kw) (hst : PublishStart rt tb off S x program bl x.rho σ H m0)
    (hsh : SharedCall callRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H S σ program bl m0) (hb : TablesBuilt m0.dmem) (hmc : MemcpySpec rt (S - 1024)) (hSo : So + 1696 ≤ S) (hT : TopologyAt Th m0.dmem)
    (hnl : ∀ a, ¬ Host.library.entry a) (hbase : m0.fsBase = Host.tp) :
    ∃ (t : Nat → MachineState) (j : Nat), ProverX64V3Clmul.DispKit.Trace t ∧ t 0 = ⟨m0, Kraken.label! cpuProveLabel⟩ ∧ (t j).pc = Kraken.label! executeOnceLabel ∧
      ExecuteOncePre (publishVocab tb off σ m0 m0.dmem) (fun q ↦ callMine S m0 q ∨ HeldMem σ H q) σ m0 callRepr rt So σ H x program bl true (t j).data ∧
      (∀ p, σ.own p → (t j).data.dmem.get? p = m0.dmem.get? p) ∧ (rspOf (t j).data).toNat = (rspOf m0).toNat - 1696 ∧ TopologyAt Th (t j).data.dmem ∧
      ∀ {a : BitVec 64}, ¬ scratchRet m0 S a → ¬ InRange (reg m0 .rdi) 296 a → (∀ l ∈ runtimeSyms, ¬ InRange (gotAddr l) 8 a) → (t j).data.dmem.get? a = m0.dmem.get? a := by
  obtain ⟨t, ht, h0⟩ := ProverX64V3Clmul.DispKit.trace_exists (fun _ h ↦ absurd h (hnl _)) ⟨m0, Kraken.label! cpuProveLabel⟩
  obtain ⟨j, -, w, g1, g2, g3, -⟩ := (publish_through_second (Sc := S - 1024) (So := So) (Block := Unit) (N := fun _ _ ↦ True) (e := ProverAsm.Witness.ExecutionEntry.run0 Unit) (ks := ProverAsm.Witness.ExecutionEntry.lanes0) hp hw hst hsh hb hmc
    (by omega) (by omega)).along_trace ht (by rw [h0]; exact hbase) h0
  obtain ⟨p1, -, -, -, -, -, -, -, -, -, p2, -⟩ := hst.pre
  have hr : S ≤ (rspOf m0).toNat := p1.1.1
  have hr' : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := p1.1.2.1
  have same : ∀ {a : BitVec 64}, ¬ scratchRet m0 S a → ¬ InRange (reg m0 .rdi) 296 a → (∀ l ∈ runtimeSyms, ¬ InRange (gotAddr l) 8 a) → (t j).data.dmem.get? a = m0.dmem.get? a :=
    once_same g1 g2 (by omega) hr hr'
  have h1 := hst.shared
  refine ⟨t, j, ht, h0, g2.2.1, { g3 with prog := (ProverAsm.Model.End.programAt_only.1 g3.prog).1, inputs := g3.inputs }, fun p hp ↦ same (fun hx ↦ p1.2.2.2.1 p hx hp) (fun hx ↦ ?_) fun l hl hx ↦ ?_,
    once_stack g1 g2 (by omega), ProverX64V3Clmul.Runtime.TopologyAt.of_agree hT fun i hi ↦ ?_, same⟩
  · obtain ⟨i, hi, rfl⟩ := range_exists hx
    exact ((p2 _ (List.mem_cons_self ..)).2.2 i hi).1 hp
  · obtain ⟨i, hi, rfl⟩ := range_exists hx
    exact (p1.2.2.2.2.1.1 l hl).2.2 i hi hp
  · have hH := (readyVocab tb (tb + addrOf workerIdDtpoffLabel) off σ m0).topology h1.1 _ (show InRange (addrOf topologyLabel) 24 _ from inRange_offset (Nat.lt_of_lt_of_le hi (by decide : topoBytes ≤ 24)))
    refine same (h1.2 _ (.inl hH)).1 ((h1.2 _ (.inl hH)).2 _ (List.mem_cons_self ..)) fun l hl hx ↦ ?_
    obtain ⟨n, hn, he⟩ := range_exists hx
    exact ((readyVocab tb (tb + addrOf workerIdDtpoffLabel) off σ m0).Sh.off h1.1 _ hH).2.2 l hl n hn (by rw [← he]; unfold InRange; simp)

end

#guard_axioms once_reached

end ProverX64V3Clmul.Runtime.Witness.Joint
