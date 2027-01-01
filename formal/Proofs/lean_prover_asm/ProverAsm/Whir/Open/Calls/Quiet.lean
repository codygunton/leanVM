module

public import ProverAsm.Whir.Open.Walk
import ProverAsm.Whir.Open.Free
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# Calls of the body that take and give no block (x86-64)

- `rt_quiet`: what a cut keeps across a call into the runtime that writes nothing of the program's and leaves the live blocks.
- `tls_step`: `__tls_get_addr`, through its procedure linkage table entry.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit

public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m m' : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {F n : Nat}
  (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n)
include H hAr

/-- **A call into the runtime that only changes the runtime's own memory**: the cut after it, and the bytes that stay. -/
theorem rt_quiet (hSr : Sr + (F + 8) ≤ S) (hF : 48 ≤ F) (h : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines' own m) (hp : RtPost rt Sr σ' σ'' (fun _ ↦ False) m m')
    (hl : σ''.live = σ'.live) (hsp : rspOf m' = rspOf m + 8#64) (hdf : m'.df = false) :
    CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines' own m' ∧ FrSame m0 F (F + 8 + n) [] m.dmem m'.dmem ∧ OwnSame own m.dmem m'.dmem ∧
      ∀ q, InRange ps proverStateBytes q → m'.dmem.get? q = m.dmem.get? q := by
  have hsp' : rspOf m' = rspOf m0 - BitVec.ofNat 64 F := by
    rw [hsp, h.rsp, BitVec.ofNat_add, ← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  refine ⟨h.rtCall H (by omega) hSr hp hsp' hdf (old := []) (new := []) (own' := own) (fun b ↦ by rw [hl]; simp) (fun _ hb ↦ absurd hb List.not_mem_nil) (fun _ hx ↦ hx.elim) (fun _ hx ↦ hx.elim)
      (fun _ hx ↦ hx.elim) (fun _ hb ↦ absurd hb List.not_mem_nil) (fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩) (own_nodup h), frSame_rt H hAr h hSr hp fun _ _ hx ↦ hx.elim,
    ownSame_rt H h (by omega) hSr hp (fun _ hb ↦ hb) fun _ _ _ _ hx ↦ hx.elim, fun q hq ↦ hp.2.2.2.1 q fun hx ↦ ?_⟩
  obtain ⟨-, b2, -⟩ := h.mine H (by omega) (.inr (.inl hq))
  rcases hx with hx | hx | hx | hx
  · exact b2 (.inl hx)
  · exact H.stk_blocks (H.stkR.mpr (by have := (h.callee_stk H hSr).mp hx; have := H.rsp; omega)) ⟨_, List.mem_cons_self, hq⟩
  · exact hx
  · exact b2 (.inr (.inl hx))

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {F n : Nat} {st : MachineState} {ts : List (BitVec 64 × Nat)}
  (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n)
include H hAr

/-- **`__tls_get_addr`** with a `tls_index` of the read-only data, whose offset is `0`: RAX is the thread's block. -/
theorem tls_step (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") (hSr : Sr + (F + 8) ≤ S) (hF : 48 ≤ F) (h16 : (F + 8) % 16 = 0)
    (h : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! "__tls_get_addr@PLT")
    {t : BitVec 64} (R : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) (ht : (t, 16) ∈ ts) (h0 : TlsIndexAt m0.dmem t) (hdi : reg st.data .rdi = t) {Q : MachineState → Prop}
    (cont : ∀ st' σ'', st'.pc = retOf st.data → reg st'.data .rax = tb → CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines' own st'.data →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → FrSame m0 F (F + 8 + n) [] st.data.dmem st'.data.dmem → OwnSame own st.data.dmem st'.data.dmem →
      (∀ q, InRange ps proverStateBytes q → st'.data.dmem.get? q = st.data.dmem.get? q) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have h1 := H.rsp
  obtain ⟨i1, i2, i3⟩ := R.tlsIndexAt H h ht h0
  obtain ⟨m, pc⟩ := st
  obtain rfl : pc = Kraken.label! ("__tls_get_addr" ++ "@PLT") := hpc
  refine (hplt m ((got_at h).1 _ (by simp [runtimeSyms])).1).bind fun st2 e ↦ ?_
  subst e
  refine (htls σ' m ⟨h.rtPre H (by omega) hSr, by rw [hdi]; exact i1, by rw [hdi]; exact i2, h.rule H h16 (by omega)⟩).bind fun st' ⟨hpc', hsp, ⟨σ'', hpost, hl, hax, _⟩, hdf⟩ ↦ ?_
  obtain ⟨k1, k2, k3, k4⟩ := rt_quiet H hAr hSr hF h hpost hl hsp hdf
  refine cont st' σ'' hpc' ?_ k1 hpost.1.1 k2 k3 k4
  rw [hax, hdi, i3.2]
  exact BitVec.add_zero _

end

#guard_axioms rt_quiet
#guard_axioms tls_step

end

end ProverAsm.Whir.Open
