module

public import ProverX64V3Clmul.Shim.ProgramNew.Kit

/-!
# `Program::new`'s `mk` cuts: their regions, and the bytes a call may touch

Shared by the phases' steps (lifted from the IV phase's proof; the names keep its namespace).
Every cut of a phase is one of `Cuts.lean`'s `mk` cuts (`BaseOk`): its first eleven regions
are the frame (region `0`) and bytes the function only reads (`Mine`: the slot, the compiled
program, the GOT slots, `TABLES`, the jump tables; `base_cases`). A region past them is a block
the function holds (born). A byte handed out during the call (`Fresh`: the runtime's at the entry or
not data memory then) is none of the frame's, none the function only reads, none of the stack's.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Iv

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

/-- A byte handed out since the entry: the runtime's then, or not data memory then. -/
def Fresh (σ0 : RtState) (m0 : MachineData) (a : BitVec 64) : Prop := σ0.own a ∨ Unm m0 a

/-- A cut built by `mk`: the base regions first, the label regions placed, born regions past
them. -/
def BaseOk (c : Cut2) : Bool :=
  c.rs.take 11 == baseRs && c.labels == labsIdx && c.born.all (11 ≤ ·)

/-- A fresh byte is none the function only reads. -/
theorem Fresh.not_mine {σ0 : RtState} {S : Nat} {m0 : MachineData} {a : BitVec 64}
    (h : Fresh σ0 m0 a) (hm : Mine σ0 S m0 a) : False :=
  h.elim hm.2.1 hm.not_unm

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8} {prog : List Op}
  {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m0 : MachineData}

/-- A fresh byte is not on the call's stack. -/
theorem Fresh.not_stack (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {a : BitVec 64}
    (h : Fresh σ0 m0 a) : ¬scratchRet m0 S a := fun hs => by
  obtain ⟨hm, ho⟩ := stack_ok hpre hs
  rcases h with h | h
  · exact ho h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- A label region's base, at a `mk` cut. -/
theorem label_base (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : BaseOk c = true)
    {l : Label} {r : Nat} (hl : labsIdx.lookup l = some r) {b : BitVec 64} {n : Nat}
    (hb : (c.regions g)[r]? = some (b, n)) : b = (Kraken.label! l).toBitVec := by
  simp only [BaseOk, Bool.and_eq_true, beq_iff_eq] at hc
  have h := hA.m.labels l r (by simp only [Cut2.S, init]; rw [hc.1.2]; exact hl)
  rwa [Env.base_eq (env := c.envAt k g st.data) hb] at h

/-- **The first eleven regions of a `mk` cut**: the frame, or bytes the function only reads. -/
theorem base_cases (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : BaseOk c = true) {r : Nat}
    (hr : r < 11) {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 fsz ∧ n = fsz + 8) ∨
      ∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  have hrs : c.rs[r]? = baseRs[r]? := by
    simp only [BaseOk, Bool.and_eq_true, beq_iff_eq] at hc
    rw [← hc.1.1, List.getElem?_take_of_lt hr]
  have hb' := hb
  rw [Cut.regions_get, hrs] at hb'
  match r, hr with
  | 0, _ =>
    simp only [baseRs, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact .inl ⟨rfl, base17 hA, rfl⟩
  | 1, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hA.fixed.regs .rdi]
    exact .inr fun i hi => res_mine hpre hi
  | 2, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [hA.fixed.regs .rsi]
    exact .inr fun i hi => cp_mine hpre hi
  | 3, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    rw [label_base hA hc (l := gotLabel "calloc") (by decide) hb]
    exact .inr fun i hi => got_mine hpre (l := "calloc") (by decide) hi
  | 4, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    rw [label_base hA hc (l := gotLabel "malloc") (by decide) hb]
    exact .inr fun i hi => got_mine hpre (l := "malloc") (by decide) hi
  | 5, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    rw [label_base hA hc (l := gotLabel "free") (by decide) hb]
    exact .inr fun i hi => got_mine hpre (l := "free") (by decide) hi
  | 6, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    rw [label_base hA hc (l := gotLabel "memcpy") (by decide) hb]
    exact .inr fun i hi => got_mine hpre (l := "memcpy") (by decide) hi
  | 7, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    rw [label_base hA hc (l := gotLabel "memmove") (by decide) hb]
    exact .inr fun i hi => got_mine hpre (l := "memmove") (by decide) hi
  | 8, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    rw [label_base hA hc (l := gPowTablesLabel) (by decide) hb]
    exact .inr fun i hi => (tables_safe hpre hi).1
  | 9, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    rw [label_base hA hc (l := ".LJTI188_0") (by decide) hb]
    exact .inr fun i hi => (jt_safe hpre (t := jumpTables[0]) (by simp [jumpTables])
      (by simpa [jumpTables] using hi)).1
  | 10, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    rw [label_base hA hc (l := ".LJTI188_1") (by decide) hb]
    exact .inr fun i hi => (jt_safe hpre (t := jumpTables[1]) (by simp [jumpTables])
      (by simpa [jumpTables] using hi)).1

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Iv
