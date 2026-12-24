module

public import Bridge.ProverAsm.Statement.Runtime.Basic
public import ProverAsm.Runtime.Hole
public import Elf.X64.Sym.Cfg.NoNew

/-!
# The hole, across `cpu::hints`' functions

Each contract of `Contract.lean` states `HoleKept` from its entry to its return. A function's run
chains it (`HoleKept.trans`) from its steps: each call's post, and between the calls its own
writes, which are to data memory: a walk's regions (`holeKept_of_match`), its stack
(`holeKept_of_writes`) or a mapped region (`HoleKept.of_sameOutside`).
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- **The caller's writes on its own stack leave the hole alone**: the stack its runtime
precondition maps (`StackOk`), the arguments of `KeccakGkr.Frame.of_writes`. -/
theorem holeKept_of_writes [Kraken.Labels] {rt : Runtime} {T : Nat} {σ : RtState}
    {m m' : MachineData} {W : BitVec 64 → Prop} (h : RtPre rt T σ m)
    (hw : SameOutside m.dmem m'.dmem W) (hW : ∀ p, W p → scratchRet m T p) : HoleKept m m' :=
  HoleKept.of_sameOutside hw fun p hp ↦ h.1.2.2.isSome_of_inRange (hW p hp)

/-- **A walk leaves the hole alone**: outside its regions, which are data memory of `d`, memory is
`d`'s (as `Sym.Cfg.NoNew.of_match`). -/
theorem holeKept_of_match [Kraken.Labels] {d m : MachineData} {env : Env} {S : SState}
    (hwf : env.WFRo) (hmem : env.mem0 = d.dmem) (hm : Match env S m) : HoleKept d m :=
  fun a _ ha ↦ by
    have hout : m.dmem.get? a = env.mem0.get? a := hm.outside a fun r b n hr ⟨h1, h2⟩ ↦ by
      have hmap := hwf.mapped r b n hr (a.toNat - b.toNat) (by omega)
      rw [← Env.addr_in_ro hwf hr h1, hmem, Option.isNone_iff_eq_none.mp ha] at hmap
      exact absurd hmap (by decide)
    rw [hout, hmem]
    exact ha

end

end ProverX64V3Clmul.Hints
