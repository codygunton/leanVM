module

public import Elf.X64.Sym.Cfg.At
public import ProverAsm.Runtime.Hole
import ProverAsm.Heavy

/-!
# A walk leaves the hole alone

A walk writes only the regions of its cut, which are data memory where it starts. So it maps no byte of the hole
(`hole_walk`).
-/

namespace ProverAsm.Commit.X64

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

public section

/-- **The hole left alone from `m0` to `d` is so to the end `d'` of a walk from `d`.** -/
theorem hole_walk [Kraken.Labels] {m0 d d' : MachineData} {env : Env} {S' : SState} (hh : HoleKept m0 d)
    (hwf : env.WFRo) (h0 : env.mem0 = d.dmem) (hm : Match env S' d') : HoleKept m0 d' := fun p hp hn => by
  have hnd := hh p hp hn
  rw [hm.outside p fun r b n hr ⟨h1, h2⟩ => ?_, h0]
  · exact hnd
  · have hb := hwf.noWrap r b n hr
    have := hwf.mapped r b n hr (p.toNat - b.toNat) (by omega)
    have e : b + BitVec.ofNat 64 (p.toNat - b.toNat) = p := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p.toNat - b.toNat < 2 ^ 64),
        show b.toNat + (p.toNat - b.toNat) = p.toNat by omega]
      exact Nat.mod_eq_of_lt p.isLt
    rw [h0, e, Option.isNone_iff_eq_none.mp hnd] at this
    cases this

/-- **A change of bytes that were data memory at `m0`** leaves the hole alone. -/
theorem hole_same {m0 d d' : MachineData} {W : BitVec 64 → Prop} (hh : HoleKept m0 d)
    (hs : SameOutside d.dmem d'.dmem W) (hW : ∀ q, W q → (m0.dmem.get? q).isSome) : HoleKept m0 d' := fun p hp hn => by
  rw [hs p fun hw => by
    have := hW p hw
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this]
  exact hh p hp hn

end

end ProverAsm.Commit.X64
