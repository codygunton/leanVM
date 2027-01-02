module

public import ProverAsm.Bus.X64.LeaveGroups.CpStep
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LeaveGroups.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.QuaternaryLayerStateLeaveGroups

/-!
# `leave_groups`' frees: walks, edges, what their cuts carry

From `fr` the code frees the state's three blocks, each unless its capacity is `0` (`fr` the rows' old buffer,
`f2` the groups', `f3` the spare's), storing the new rows' `Vec` (`f2`) and two empty `Vec`s (`f3`, `f3r`). The
frees hand the state's blocks to the runtime, so from `fr` on they are outer memory (`OutF`, `At2.relax`).

At a free's cut (`PF s w`): the runtime at some `σ`, owning only what it owned at the entry, what was not data
memory then and the state's blocks; the rows' block live with every row written; the blocks from `s` of `fb`
not yet freed live; the state's first `w` words stored (`wv`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups

set_option Elab.async false

@[expose] public section

sym_walk wFr := run code (jumpTable code) cuts fr.i fr.S
sym_walk wF1 := run code (jumpTable code) cuts f1.i f1.S
sym_walk wF2 := run code (jumpTable code) cuts f2.i f2.S
sym_walk wF2r := run code (jumpTable code) cuts f2r.i f2r.S
sym_walk wF3 := run code (jumpTable code) cuts f3.i f3.S
sym_walk wF3r := run code (jumpTable code) cuts f3r.i f3r.S

theorem fr_f2 : edgeOk2 [] fr f2 6 wFr.S0 [] = true := by decide +kernel
theorem fr_call : callOk2 [] [] [] fr f1 6 wFr.S1 [(0, 0, 256)] [] [] = true := by decide +kernel
theorem f1_f2 : edgeOk2 [] f1 f2 6 wF1.S0 [] = true := by decide +kernel
theorem f2_f3 : edgeOk2 [] f2 f3 6 wF2.S0 [(1, 0, 24)] = true := by decide +kernel
theorem f2_call : callOk2 [] [] [] f2 f2r 6 wF2.S1 [(0, 0, 256), (1, 0, 24)] [] [] = true := by decide +kernel
theorem f2r_f3 : edgeOk2 [] f2r f3 6 wF2r.S0 [] = true := by decide +kernel
theorem f3_exit : exitOk 256 f3.toCut wF3.S0 (.var 16) [(0, 0, 256), (1, 24, 72)] = true := by decide +kernel
theorem f3_call : callOk2 [] [] [] f3 f3r 6 wF3.S1 [(0, 0, 256), (1, 24, 48)] [] [] = true := by decide +kernel
theorem f3r_exit : exitOk 256 f3r.toCut wF3r.S0 (.var 16) [(0, 0, 256), (1, 48, 72)] = true := by decide +kernel

/-- The state's word `u` (at `8 u`, `u < 9`) as the frees store it: the new rows' `Vec` (`64 n` scalars at the
block `p`), then two empty `Vec`s (dangling `64`). -/
def wv (n : Nat) (p : BitVec 64) : Nat → Nat
  | 0 => 64 * n
  | 1 => p.toNat
  | 2 => 64 * n
  | 4 => 64
  | 7 => 64
  | _ => 0

/-- The state's word `u` as the code forms it. -/
def wS : Nat → Sym
  | 0 => .var 29
  | 1 => .var 26
  | 2 => .var 29
  | 4 => .lit 64
  | 7 => .lit 64
  | _ => .lit 0

/-- A leaf stored the state's words `i` to `j` (region 1). -/
def stored (Sy : SState) (i j : Nat) : Bool := (List.range' i (j - i)).all fun u ↦ wrote Sy 1 (8 * u) (wS u)

theorem stored_nil (Sy : SState) (w : Nat) : stored Sy w w = true := by simp [stored]

theorem fr_rdi : wFr.S1.reg .rdi = some (.load 1 8 8) := by decide +kernel
theorem fr_rsp : wFr.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem f2_rdi : wF2.S1.reg .rdi = some (.var 23) := by decide +kernel
theorem f2_rsp : wF2.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem f3_rdi : wF3.S1.reg .rdi = some (.load 1 56 8) := by decide +kernel
theorem f3_rsp : wF3.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel

theorem f2_st0 : stored wF2.S0 0 3 = true := by decide +kernel
theorem f2_st1 : stored wF2.S1 0 3 = true := by decide +kernel
theorem f3_st0 : stored wF3.S0 3 9 = true := by decide +kernel
theorem f3_st1 : stored wF3.S1 3 6 = true := by decide +kernel
theorem f3r_st0 : stored wF3r.S0 6 9 = true := by decide +kernel

/-- A byte of the frame below the return address. -/
abbrev FrB (m0 : MachineData) (a : BitVec 64) : Prop := InRange (rspOf m0 - BitVec.ofNat 64 256) 256 a

/-- The state's blocks in the order the code frees them, each a block unless its capacity is `0`. -/
def fb (b : LayerBufs) : List (BitVec 64 × Nat) :=
  [(b.vp, 24 * b.vcap), (b.gp, 1536 * b.gcap), (b.sp, 1536 * b.scap)]

/-- The frees' outer memory: `Out` and the state's blocks. -/
def OutF (σ0 : RtState) (S : Nat) (m0 : MachineData) (b : LayerBufs) (a : BitVec 64) : Prop :=
  Out σ0 S m0 a ∨ InRegions b.blocks a

/-- What the frees may have unmapped: the runtime's pages and the state's blocks. -/
def RelF (σ0 : RtState) (b : LayerBufs) (a : BitVec 64) : Prop := σ0.own a ∨ InRegions b.blocks a

/-- At a free's cut. -/
abbrev AtF [Host] (k S : Nat) (σ0 : RtState) (m0 : MachineData) (b : LayerBufs) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 256 (OutF σ0 S m0 b) (Hp σ0 m0) c P g st (rtRel (RelF σ0 b))

/-- At a free's cut: the blocks from `s` of `fb` not yet freed, the state's first `w` words stored. -/
def PF [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ly : Layer) (b : LayerBufs) (s w : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Konst ly b g ∧ (g 26 ≠ 0 ∧ (g 26).toNat % 16 = 0) ∧
    (∃ σ, (ProverAsm.Runtime.RtAt rt σ d.dmem ∧ HoleKept m0 d ∧ SameThreads σ0 σ) ∧ (∀ a, σ.own a → σ0.own a ∨ Unm m0 a ∨ InRegions b.blocks a) ∧
      (g 26, 1536 * nG ly) ∈ σ.live ∧ ((∀ x ∈ σ0.live, x ∉ b.blocks → x ∈ σ.live) ∧ ∀ x ∈ σ.live, x = (g 26, 1536 * nG ly) ∨ x ∈ σ0.live) ∧
      (∀ x ∈ ((fb b).drop s).filter (0 < ·.2), x ∈ σ.live) ∧ NewBlk σ0 m0 σ d (g 26) (1536 * nG ly)) ∧
    RowsBelow ly d.dmem (g 26) (64 * nG ly) ∧
    ∀ u < w, UsizeAt d.dmem (off (reg m0 .rdi) (8 * u)) (wv (nG ly) (g 26) u)

end

public section

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out Out' : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {rel rel' : Option (BitVec 64 → Prop)}

/-- **A cut with more outer memory**, none of it a region that is not born, and other facts. -/
theorem _root_.NativeRustcX64.Sym.Cfg.At2.relax (hA : At2 k m0 fsz Out H c P g st rel)
    (hrel : ∀ d d', KeptRel rel d d' → KeptRel rel' d d') (hO : ∀ a, Out a → Out' a)
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) → r ∉ c.born →
      ∀ i < n, ¬Out' (b + BitVec.ofNat 64 i))
    (hP : P' g st.data) : At2 k m0 fsz Out' H c P' g st rel' :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hrel _ _ hA.kept,
    hA.frame.mono fun a h ↦ h.imp_right (Or.imp_right (Or.imp_left (hO a))), hout,
    fun r hr b n h i hi ↦ (hA.born r hr b n h i hi).imp_left (hO _), hP⟩

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}
  {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
variable (I : Inp rt S σ0 ly b m0)
include I

/-- The state is no block of its own. -/
theorem Inp.state_not_block : (reg m0 .rdi, 104) ∉ b.blocks := fun h ↦ by
  have := (I.apart_blocks h).2.1
  unfold Apart at this
  have := (I.region (state_mem m0 ly b)).1.1
  unfold NoWrap at this
  simp only at *
  omega

/-- `F192::ONE` is no block of the state's. -/
theorem Inp.one_not_block : (oneAddr, 24) ∉ b.blocks := fun h ↦ by
  have := (I.apart_blocks h).1
  unfold Apart at this
  have := (I.region (one_mem m0 ly b)).1.1
  unfold NoWrap at this
  simp only at *
  omega

/-- **A byte of the regions every cut has is in no block of the state's.** -/
theorem Inp.base_not_blocks (hS : 256 ≤ S) {x : BitVec 64 × Nat} (hx : x ∈ baseRegs m0) {i : Nat} (hi : i < x.2) :
    ¬InRegions b.blocks (x.1 + BitVec.ofNat 64 i) := by
  simp only [baseRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (I.stack_facts (I.frame_scr hS hi)).2.2.1
  · exact I.not_blocks (state_mem m0 ly b) I.state_not_block hi
  · exact (I.got_facts (gots_sub (l := "malloc") (by simp [gots])) hi).2.2.2
  · exact (I.got_facts (gots_sub (l := "free") (by simp [gots])) hi).2.2.2
  · exact (I.got_facts (gots_sub (l := "memset") (by simp [gots])) hi).2.2.2
  · exact I.not_blocks (one_mem m0 ly b) I.one_not_block hi

/-- A cut with only the regions every cut has, carried to the frees' outer memory. -/
theorem Inp.to_outF (hS : 256 ≤ S) {c : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtL k S σ0 m0 c P g st) (hstd : StdL c = true) (hlen : c.rs.length = 6) (hP : P' g st.data) :
    AtF k S σ0 m0 b c P' g st :=
  hA.relax (fun _ _ h ↦ h.mono_rt fun _ h ↦ .inl h) (fun a h ↦ .inl h) (fun r x n hr hb i hi h ↦ h.elim (hA.outer r x n hr hb i hi) fun h ↦ by
    have hr6 : r < 6 := by
      rcases Nat.lt_or_ge r 6 with h6 | h6
      · exact h6
      · rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hr; cases hr
    have := stdL_region_eq hA hstd (d := st.data) hr6
    rw [show (c.envAt k g st.data).regions = c.regions g from rfl, hr] at this
    exact I.base_not_blocks hS (List.mem_of_getElem? this.symm) hi h) hP

/-- **Into the frees**: every row written, the rows' block live, none of the state's blocks freed. -/
theorem Inp.fr_at (hS : 256 ≤ S) (hA : AtL k S σ0 m0 fr (PFr rt σ0 m0 ly b) g st) :
    AtF k S σ0 m0 b fr (PF rt σ0 m0 ly b 0 0) g st := by
  obtain ⟨⟨hd, hK, -, ⟨σ, hrt, hl, hB, hn0, hal⟩, -⟩, hrows⟩ := hA.p
  refine I.to_outF hS hA (by decide) rfl ⟨hd, hK, ⟨hn0, hal⟩, ⟨σ, ⟨hrt.1, hrt.hole, hrt.threads⟩,
    fun a h ↦ (hrt.2 a h).elim .inl (fun h ↦ .inr (.inl h)), by rw [hl]; exact List.mem_cons_self,
    ⟨fun x hx _ ↦ by rw [hl]; exact List.mem_cons_of_mem _ hx, fun x hx ↦ by rw [hl] at hx; exact List.mem_cons.mp hx⟩,
    fun x hx ↦ by rw [hl]; exact List.mem_cons_of_mem _ (I.live x hx), hB⟩, hrows, fun u hu ↦ absurd hu (Nat.not_lt_zero _)⟩

end

end

end ProverAsm.Bus.X64.LeaveGroups
