module

public import ProverAsm.Commit.X64.RunLayers.Layout
public import ProverAsm.Commit.X64.RunLayers.Rows
public import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public import ProverAsm.Commit.X64.RunLayers.Oct.Contract

/-!
# What the radix-8 closure's cut proofs share

The closures' common stack and lemmas (`RunLayers/Kit.lean`, `RunLayers/Layout.lean`), with a frame
of 1384 bytes (`Frame 1600 1384`, `Slots 1384 slots`) and `OctPre`'s layout (`Layout OctPre …`):
region `4`, from `fBase 1384`, 1384 bytes below `fTop`; below it the outer memory `Out 1384`, down
to `r0 - S`.

`OctBase`: the facts every cut carries: the direction flag clear and memory as at the entry outside
the block and the `S` bytes below the entry RSP.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit

set_option Elab.async false

@[expose] public section

/-- The facts every cut carries. -/
abbrev OctBase (S : Nat) (a : OctArgs) (m0 d : MachineData) : Prop := CutBase S a.blk (8 * a.be) m0 d

/-- The table `.LCPI635_0`'s address. -/
abbrev tabAddr [Kraken.Labels] : BitVec 64 := (Kraken.Labels.label! ".LCPI635_0").toBitVec

/-- The ghosts from `c10` on: the label regions' bases, the frame's base, the captures' pointers. -/
def G10 [Kraken.Labels] (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 18 = gotAddr "memcpy" ∧ g 19 = tabAddr ∧ g 20 = fBase 1384 m0 ∧ g 21 = a.pLayer ∧
    g 22 = a.pGlobal ∧ g 25 = a.pBe ∧ g 26 = a.pSrc ∧ g 27 = a.pE ∧ g 28 = a.pN

/-- The ghosts from `c11` on: also `sub`'s and `num_blocks`' pointers and `self`. -/
def G11 [Kraken.Labels] (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  G10 a m0 g ∧ g 23 = a.pSub ∧ g 24 = a.pNb ∧ g 29 = a.self

/-- The regions of `c10`. -/
def R10 [Kraken.Labels] (a : OctArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m0 - BitVec.ofNat 64 48, 56), (a.env, 72), (gotAddr "memcpy", 8), (tabAddr, 32),
    (fBase 1384 m0, 1384), (a.pLayer, 8), (a.pGlobal, 16), (a.pBe, 8), (a.pSrc, 16), (a.pE, 8),
    (a.pN, 8)]

/-- The regions of `c11` and the cuts after it, before the loops' rows. -/
def R14 [Kraken.Labels] (a : OctArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  R10 a m0 ++ [(a.pSub, 8), (a.pNb, 8), (a.self, 48)]

/-- The read-only regions off the stack: the captures, `memcpy`'s slot, the table, the words the
captures point to, the table of `standard(N)`. -/
def offs [Kraken.Labels] (a : OctArgs) : List (BitVec 64 × Nat) :=
  [(a.env, 72), (gotAddr "memcpy", 8), (tabAddr, 32), (a.pLayer, 8), (a.pGlobal, 16), (a.pBe, 8),
    (a.pSrc, 16), (a.pE, 8), (a.pN, 8), (a.pSub, 8), (a.pNb, 8), (a.self, 48)]

instance : Frame 1600 1384 := ⟨by decide⟩
instance : Slots 1384 slots := ⟨by decide⟩

instance [Kraken.Labels] : Layout OctPre ".LCPI635_0" OctArgs.env OctArgs.self OctArgs.blk
    OctArgs.N OctArgs.be OctArgs.b OctArgs.cells OctArgs.cellRegions offs where
  parts h := by
    obtain ⟨h1, -, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -, -, -, -, -, -, -, -, h21, h22, -⟩ := h
    exact ⟨h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h21, h22⟩
  env_mem a := by simp [OctArgs.cellRegions]
  tab_al := by decide
  offs_mem a x hx := by
    simp only [offs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [OctArgs.cellRegions]

/-- `R14`'s regions: the pushes' frame, the frame, the others off the stack. -/
theorem R14_ok [Kraken.Labels] {a : OctArgs} {m0 : MachineData} :
    RegOk 1384 m0 (offs a) (R14 a m0) :=
  regOk_of (by unfold offs; simp) (by unfold offs; simp) (by unfold offs; simp) fun x hx => by
    simp only [List.append_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [offs]

/-- **A step relation the closure's run goes under** (`Under`), its accesses those of its precondition. -/
abbrev OctRun [Host] (tr : StepRel) (S : Nat) (a : OctArgs) (m0 : MachineData) : Type :=
  Under tr S a.blk (8 * a.be) a.self a.N (offs a) (a.src.map fun p => a.shape.srcBlk p.1) m0

/-- **The closure's contract as a call of a run under `tr`**, where `Rd` and `Wr` hold what it accesses. -/
def OctIn [Host] (tr : StepRel) (Rd Wr : BitVec 64 → Prop) (label : Label) (S : Nat) : Prop :=
  ∀ (a : OctArgs) (m : MachineData), OctPre S a m →
    Foot S a.blk (8 * a.be) a.self a.N (offs a) (a.src.map fun p => a.shape.srcBlk p.1) m Rd Wr →
    Eventually tr (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ OctPost S a m st.data) ∨ AtStop st)
      ⟨m, Kraken.label! label⟩

/-- The closure's contract, for the machine's step. -/
theorem OctIn.of [Host] {Rd Wr : BitVec 64 → Prop} {label : Label} {S : Nat} (h : OctSpec label S) :
    OctIn (step1 Host.exe) Rd Wr label S := fun a m hm _ => h a m hm

/-- The regions `R14`: off the stack, the pushes' frame or the frame. -/
theorem R14_cases [Kraken.Labels] {a : OctArgs} {m0 : MachineData} {r : Nat} {x : BitVec 64 × Nat}
    (h : (R14 a m0)[r]? = some x) :
    x ∈ offs a ∨ x = (rspOf m0 - BitVec.ofNat 64 48, 56) ∨ x = (fBase 1384 m0, 1384) :=
  R14_ok.cases h

end

end ProverAsm.Commit.X64.RunLayers.Oct
