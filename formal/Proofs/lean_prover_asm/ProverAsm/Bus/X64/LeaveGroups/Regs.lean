module

public import ProverAsm.Bus.X64.LeaveGroups.Noop

/-!
# `leave_groups`: the regions every cut has

A cut after the entry (`StdL`: its first six regions `baseRs`, its labels `labs`) has the frame, the state, the GOT
slots of `malloc`, `free`, `memset` and `F192::ONE` at the entry's addresses (`base_eq`, `region_eq`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables

set_option Elab.async false

@[expose] public section

/-- A cut after the entry: its first six regions and its labels the common ones. -/
def StdL (c : Cut2) : Bool := c.rs.take 6 == baseRs && c.labels == labs

section
variable [Host] {m0 : MachineData} {k : Nat} {c : Cut2} {O : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

set_option linter.deprecated false in
omit [Host] in
theorem stdL_rs (hc : StdL c = true) {i : Nat} (hi : i < 6) : c.rs[i]? = baseRs[i]? := by
  simp only [StdL, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1, List.getElem?_take, if_pos hi]

theorem stdL_region (hc : StdL c = true) {d : MachineData} {i : Nat} (hi : i < 6) :
    (c.envAt k g d).regions[i]? = (baseRs[i]?).map fun p ↦ (g p.1, p.2) := by
  show (c.regions g)[i]? = _
  rw [Cut.regions_get, stdL_rs hc hi]

/-- **The bases of the regions every cut has.** -/
theorem stdL_base {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 256 O H c P g st rel) (hc : StdL c = true) :
    g 17 = rspOf m0 - BitVec.ofNat 64 256 ∧ g 5 = reg m0 .rdi ∧ g 18 = gotAddr "malloc" ∧
      g 19 = gotAddr "free" ∧ g 20 = gotAddr "memset" ∧ g 21 = oneAddr := by
  have hl : c.labels = labs := by simp only [StdL, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
  have hlab : ∀ l j, labs.lookup l = some j → (c.envAt k g st.data).base j = (Kraken.Labels.label! l).toBitVec :=
    fun l j h ↦ hA.m.labels l j (by show c.S.labels.lookup l = _; simp only [Cut2.S, init]; rw [hl]; exact h)
  have h2 := hlab (gotLabel "malloc") 2 rfl
  have h3 := hlab (gotLabel "free") 3 rfl
  have h4 := hlab (gotLabel "memset") 4 rfl
  have h5 := hlab oneLabel 5 rfl
  rw [Env.base_eq (stdL_region (k := k) hc (g := g) (d := st.data) (i := 2) (by decide))] at h2
  rw [Env.base_eq (stdL_region (k := k) hc (g := g) (d := st.data) (i := 3) (by decide))] at h3
  rw [Env.base_eq (stdL_region (k := k) hc (g := g) (d := st.data) (i := 4) (by decide))] at h4
  rw [Env.base_eq (stdL_region (k := k) hc (g := g) (d := st.data) (i := 5) (by decide))] at h5
  exact ⟨by rw [← hA.fixed.base, BitVec.add_sub_cancel], hA.fixed.regs .rdi, h2, h3, h4, h5⟩

/-- **The regions every cut has** are the entry's. -/
theorem stdL_region_eq {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 256 O H c P g st rel) (hc : StdL c = true) {d : MachineData} {i : Nat}
    (hi : i < 6) : (c.envAt k g d).regions[i]? = (baseRegs m0)[i]? := by
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := stdL_base hA hc
  rw [stdL_region hc hi]
  match i, hi with
  | 0, _ => simp [baseRs, baseRegs, h17]
  | 1, _ => simp [baseRs, baseRegs, h5]
  | 2, _ => simp [baseRs, baseRegs, h18]
  | 3, _ => simp [baseRs, baseRegs, h19]
  | 4, _ => simp [baseRs, baseRegs, h20]
  | 5, _ => simp [baseRs, baseRegs, h21]

end

end

end ProverAsm.Bus.X64.LeaveGroups
