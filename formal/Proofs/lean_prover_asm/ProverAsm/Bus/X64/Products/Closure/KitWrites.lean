module

public import ProverAsm.Bus.X64.Products.Closure.KitKinds
public import ProverAsm.Runtime.X64.WriteConf

/-!
# The closures' kit: what a walk writes

A region of a written kind (the frame, a band of the stack below it, an output) lies in the bytes that the task's run may
write (`TaskW`).
-/

namespace ProverAsm.Bus.X64.Products.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products

@[expose] public section

/-- The kinds of the regions that the task writes. -/
def Kd.wr : Kd → Bool
  | .rd => false
  | _ => true

/-- **What a walk of a block writes** from the facts `Q` of its cuts: the writable regions of its cut `c0`. -/
class BlkW [Host] (C : WConf) (c0 : Cut) (m0 : MachineData) (fsz : Nat) (Q : (Nat → BitVec 64) → MachineData → Prop) : Prop where
  wr : ∀ g d, Fixed m0 fsz g → Q g d → c0.WIn C.Wr g

end

public section
variable [Host] {C : WConf} {S : Nat} {inp : BitVec 64 → Prop} {P : DataMem → Prop} {outs labs : List (BitVec 64 × Nat)}
  {m0 : MachineData}

omit [Host] in
/-- Two cuts with the same regions, the same of them read-only. -/
theorem wIn_congr {Wr : BitVec 64 → Prop} {c c' : Cut} (hr : c'.rs = c.rs) (ho : c'.ro = c.ro) {g : Nat → BitVec 64} (h : c.WIn Wr g) : c'.WIn Wr g := by
  intro r b n hb hro
  rw [Cut.regions_get, hr, ← Cut.regions_get] at hb
  rw [ho] at hro
  exact h r b n hb hro

/-- A range of the task's stack. -/
theorem wIn_rng [hW : WIn C (TaskW S outs m0)] (hst : StackOk m0 S) {b : BitVec 64} {n : Nat} (h1 : (rspOf m0).toNat - S ≤ b.toNat)
    (h2 : b.toNat + n ≤ (rspOf m0).toNat + 8) {q : BitVec 64} (hq : InRange b n q) : C.Wr q := by
  have := hst.2.1
  rw [inRange_iff (by omega)] at hq
  exact hW.sub _ (.inl ((Products.scratchRet_iff hst).mpr (by omega)))

/-- A callee's stack from a return slot in the task's. -/
theorem wIn_below [hW : WIn C (TaskW S outs m0)] (hst : StackOk m0 S) {d : MachineData} {n : Nat} (h1 : (rspOf m0).toNat - S + n ≤ (rspOf d).toNat)
    (h2 : (rspOf d).toNat ≤ (rspOf m0).toNat) {q : BitVec 64} (hq : scratchRet d n q) : C.Wr q := by
  have e : (rspOf d - BitVec.ofNat 64 n).toNat = (rspOf d).toNat - n := ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  exact wIn_rng (S := S) (outs := outs) hst (by rw [e]; omega) (by rw [e]; omega) hq

/-- A region of a written kind is within what the run may write. -/
theorem wIn_kind [hW : WIn C (TaskW S outs m0)] (h : TaskPre S inp P outs m0) (hS : 48 ≤ S) {kd : Kd} (hk : kd.wr = true) {b : BitVec 64}
    {n : Nat} (hb : InK S inp outs labs m0 kd b n) : ∀ i < n, C.Wr (b + BitVec.ofNat 64 i) := by
  intro i hi
  refine hW.sub _ ?_
  have hst := h.2.1
  have h1 := hst.1
  have h2 := hst.2.1
  have hkb := hb.2.2 i hi
  cases kd with
  | rd => cases hk
  | out j =>
    obtain ⟨q, hq, h3, h4⟩ := hkb
    exact .inr ⟨q, List.mem_of_getElem? hq, by
      show (b + BitVec.ofNat 64 i - q.1).toNat < q.2
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h3)]; omega⟩
  | frm => exact .inl ((Products.scratchRet_iff hst).mpr (by simp only [KB] at hkb; omega))
  | stk lo hi => exact .inl ((Products.scratchRet_iff hst).mpr (by simp only [KB] at hkb; omega))
  | loc lo hi => exact .inl ((Products.scratchRet_iff hst).mpr (by simp only [KB, locTop] at hkb; omega))

end

end ProverAsm.Bus.X64.Products.Closure
