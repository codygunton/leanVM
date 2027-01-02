module

public import ProverX64V3Clmul.KeccakGkr.Prove.Facts

/-!
# The result's address at `Witness::prove`'s call of `prove_layer` (x86-64)

`layer_out`: RDI is byte 592 of the frame's region, so a multiple of 8, which `LayerEntry.out` asks for.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64

public section

/-- **The result's address is a multiple of 8**: RSP at the entry is 8 above a multiple of 16, and the frame's region is 2008 bytes below it. -/
theorem layer_out [Host] {c : Call} (he : Entry c) {m : MachineData} (h : reg m .rdi = c.base + BitVec.ofNat 64 592) : (reg m .rdi).toNat % 8 = 0 := by
  have h16 := he.rsp16
  obtain ⟨h1, h2, -, h4, h5⟩ := he.rsp_toNat
  rw [h, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), h4]
  omega

end

end ProverX64V3Clmul.KeccakGkr.Prove

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.layer_out
