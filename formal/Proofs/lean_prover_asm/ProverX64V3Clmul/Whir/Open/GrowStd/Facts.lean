module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
public import ProverX64V3Clmul.Whir.Open.GrowStd.Checks
import all ProverX64V3Clmul.Whir.Open.GrowStd.Checks
public import ProverX64V3Clmul.Whir.Open.GrowStd.Contract
import ProverAsm.Heavy

/-!
# The standard library's `finish_grow`: the facts of the cuts, and the edges' checks
-/

namespace ProverX64V3Clmul.Whir.Open.GrowStd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverAsm.Statement.Commit.X64 (InRegions)

set_option Elab.async false

@[expose] public section

/-- **What the call finds.** -/
structure Ok' [Host] (x : Fx) (v : Cx) (r : BitVec 64) : Prop where
  ok : Ok x
  F : x.F = 80
  gv : x.gv = v.old
  got : In x.Rd (gotAddr "malloc") 8
  got' : In x.Rd (gotAddr "realloc") 8
  r : In x.Wr r 24
  al : 0 < v.al ∧ v.al ≤ 8
  n : v.al ≤ v.n ∧ v.n + v.al ≤ 2 ^ 63 ∧ v.n0 ≤ v.n

/-- The old blocks' bytes are as at the entry. -/
def OldB (x : Fx) (v : Cx) (d : MachineData) : Prop := ∀ q, InRegions v.old q → d.dmem.get? q = x.m0.dmem.get? q

section
variable [Kraken.Labels]

/-- What holds at every cut after the entry. -/
structure Base (v : Cx) (r : BitVec 64) (g : Nat → BitVec 64) : Prop where
  g5 : g 5 = r
  g8 : g 8 = BitVec.ofNat 64 v.al
  g18 : g 18 = gotAddr "malloc"
  g34 : g 34 = gotAddr "realloc"
  g20 : g 20 = BitVec.ofNat 64 v.n

/-- The layout is right. -/
structure F25 (x : Fx) (v : Cx) (r : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base v r g where
  old : (g 4 = 0 ∧ v.old = [] ∧ v.n0 = 0) ∨ (g 4 ≠ 0 ∧ g 3 = v.p ∧ v.old = [(v.p, v.n0)])
  same : OldB x v d

/-- There is no old block. -/
structure F56 (v : Cx) (r : BitVec 64) (g : Nat → BitVec 64) : Prop extends Base v r g where
  none : v.old = [] ∧ v.n0 = 0

/-- The new block holds the old one's bytes. -/
def NewB (x : Fx) (v : Cx) (q : BitVec 64) (d : MachineData) : Prop := ∀ i < v.n0, d.dmem.get? (q + BitVec.ofNat 64 i) = x.m0.dmem.get? (v.p + BitVec.ofNat 64 i)

/-- The allocator's answer. -/
def Ans (x : Fx) (v : Cx) (new : List (BitVec 64 × Nat)) (q : BitVec 64) (d : MachineData) : Prop :=
  (q = 0 ∧ Host.refuses ∧ new = v.old ∧ OldB x v d) ∨ (q ≠ 0 ∧ MallocAligned v.n q ∧ new = [(q, v.n)] ∧ NewB x v q d)

structure F79 (x : Fx) (v : Cx) (r : BitVec 64) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base v r g where
  ans : Ans x v new (g 21) d

end

theorem e0 : edgeC 80 [(20, .bin .mul .W64 (.var 9) (.var 2))] c0 c25 w0.S0 = true := by decide +kernel
theorem e25a : edgeC 80 [] c25 c56 w25.S0 = true := by decide +kernel
theorem e25b : callC 80 [] [(.rax, 21)] c25 c79 w25.S1 [] [] = true := by decide +kernel
theorem r25a : w25.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem r25b : w25.S1.reg .rdi = some (.var 3) := by decide +kernel
theorem r25c : w25.S1.reg .rsi = some (.var 20) := by decide +kernel
theorem e56 : callC 80 [] [(.rax, 21)] c56 c88 w56.S1 [] [] = true := by decide +kernel
theorem r56a : w56.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem r56b : w56.S1.reg .rdi = some (.var 20) := by decide +kernel
theorem e79a : edgeC 80 [] c79 c90 w79.S0 = true := by decide +kernel
theorem e79b : edgeC 80 [] c79 c95 w79.S0 = true := by decide +kernel
theorem e88a : edgeC 80 [] c88 c95 w88.S0 = true := by decide +kernel
theorem e88b : edgeC 80 [] c88 c90 w88.S0 = true := by decide +kernel
theorem e90 : exitOk 80 c90.toCut w90.S0 (.var 16) [(0, 0, 80), (3, 0, 24)] = true := by decide +kernel
theorem e95 : exitOk 80 c95.toCut w95.S0 (.var 16) [(0, 0, 80), (3, 0, 24)] = true := by decide +kernel
theorem f90a : ∀ t < 8, findWrite 3 (0 + t) w90.S0.mem = some (.lit 0, t) := by decide +kernel
theorem f90b : ∀ t < 8, findWrite 3 (8 + t) w90.S0.mem = some (.var 21, t) := by decide +kernel
theorem f95a : ∀ t < 8, findWrite 3 (0 + t) w95.S0.mem = some (.lit 1, t) := by decide +kernel
theorem f95b : ∀ t < 8, findWrite 3 (8 + t) w95.S0.mem = some (.var 8, t) := by decide +kernel

end

public section

section
variable [Host] {x : Fx} {v : Cx} {r : BitVec 64} {k : Nat} {new : List (BitVec 64 × Nat)}

theorem Base.gots {g : Nat → BitVec 64} (h : Base v r g) (hv : Ok' x v r) : AllOf (fun p : Nat × Nat ↦ In x.Rd (g p.1) p.2) [(18, 8), (34, 8)] :=
  ⟨by show In x.Rd (g 18) 8; rw [h.g18]; exact hv.got, by show In x.Rd (g 34) 8; rw [h.g34]; exact hv.got', trivial⟩

theorem F25.good (hv : Ok' x v r) : Good x k c25 new (F25 x v r) := fun _ _ h hp ↦
  ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (h.gots hv) trivial trivial .nil trivial, aliasOk trivial⟩

theorem F56.good (hv : Ok' x v r) : Good x k c56 new fun g _ ↦ F56 v r g := fun _ _ h hp ↦
  ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (h.gots hv) trivial trivial .nil trivial, aliasOk trivial⟩

theorem F79.good (hv : Ok' x v r) : Good x k c79 new (F79 x v r new) := fun _ _ h hp ↦
  ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (h.gots hv) trivial trivial .nil trivial, aliasOk trivial⟩

theorem F88.good (hv : Ok' x v r) : Good x k c88 new (F79 x v r new) := fun _ _ h hp ↦
  ⟨(L.cut_shape 88 _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (h.gots hv) trivial trivial .nil trivial, aliasOk trivial⟩

theorem F90.good (hv : Ok' x v r) : Good x k c90 new (F79 x v r new) := fun g _ h hp ↦ by
  have h0 : g 5 = at8 r 0 := h.g5.trans (at8_zero _)
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (h.gots hv) trivial ⟨.inl (by show In x.Wr (g 5) 24; rw [h.g5]; exact hv.r), trivial⟩ (List.pairwise_singleton _ _)
    ⟨trivial, trivial⟩, aliasOk ⟨al (i := 0) rfl h0 h0 (by simp only; omega), trivial⟩⟩

theorem F95.good (hv : Ok' x v r) : Good x k c95 new (F79 x v r new) := fun g _ h hp ↦ by
  have h0 : g 5 = at8 r 0 := h.g5.trans (at8_zero _)
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (h.gots hv) trivial ⟨.inl (by show In x.Wr (g 5) 24; rw [h.g5]; exact hv.r), trivial⟩ (List.pairwise_singleton _ _)
    ⟨trivial, trivial⟩, aliasOk ⟨al (i := 0) rfl h0 h0 (by simp only; omega), trivial⟩⟩

end

end

end ProverX64V3Clmul.Whir.Open.GrowStd
