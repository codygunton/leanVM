module

public import ProverAsm.Bus.X64.LeaveGroups.Step0

/-!
# `leave_groups`: after `malloc`, the walks and facts

The edges' ghosts from `pm` and `ms`, the facts after `memset` (`PMs`) and at a group's head
(`PH`). A byte of the regions every cut has is data memory at the entry and none of the runtime's (`Inp.cut_base`);
a byte of the rows' block was the runtime's or not data memory (`NewBlk`): the two are apart (`old_new`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups
open ProverAsm.Bus.X64.LayoutTables.Tables (Safe RtOk.write safe_live)

set_option Elab.async false

@[expose] public section

/-- The block's last 24 bytes, `ms`' region 6. -/
def lastS : Sym := .bin .add .W64 (.bin .add .W64 (.var 26) (.var 28)) (.lit 18446744073709551592)

/-- The call of `memset`'s edge to `ms`: the rows' scalars, the block's last 24 bytes. -/
def σMs : List (Nat × Sym) := [(29, .bin .shl .W64 (.var 22) (.lit 6)), (30, lastS)]

/-- The first group's ghosts. -/
def σH : List (Nat × Sym) :=
  [(27, .lit 0), (31, .var 23), (32, .bin .add .W64 (.lit 1360) (.var 26)), (33, .lit 0), (34, .var 26),
    (35, .bin .add .W64 (.var 23) (.var 28))]

/-- After `memset`: the ghosts, the rows' block, the groups' bytes as at the entry. -/
def PMs [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ly : Layer) (b : LayerBufs)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Konst ly b g ∧ g 30 = g 26 + BitVec.ofNat 64 (1536 * nG ly - 24) ∧ BlkInv rt σ0 m0 ly g d ∧
    GrpKept m0 b d

/-- At group `gi`'s head: `Base`, the group's ghosts, the rows below `64 gi` written. -/
def PH [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ly : Layer) (b : LayerBufs)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ0 m0 ly b g d ∧ ∃ gi, gi < nG ly ∧ Loop b gi g ∧ RowsBelow ly d.dmem (g 26) (64 * gi)

end

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {ly : Layer} {b : LayerBufs} {m0 d : MachineData}
  {k : Nat} {c : Cut2} {O : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
/-- A sum of words, as the code forms it. -/
theorem add_eval [Kraken.Labels] {env : Env} (x y : Sym) :
    (Sym.bin .add .W64 x y).eval env = x.eval env + y.eval env := by
  simp [Sym.eval, BinOp.apply, low, ext]

omit [Host] in
/-- `a - 24`, as the code adds `-24`. -/
theorem add_m24 {a : Nat} (h : 24 ≤ a) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 18446744073709551592 = BitVec.ofNat 64 (a - 24) := by
  rw [show BitVec.ofNat 64 18446744073709551592 = -BitVec.ofNat 64 24 from rfl, ← BitVec.sub_eq_add_neg, eq_comm,
    eq_sub_iff_add_eq, ← BitVec.ofNat_add, Nat.sub_add_cancel h]

omit [Host] in
/-- A byte of data memory at the entry, none of the runtime's, is no byte of a block it handed out. -/
theorem old_new {p : BitVec 64} {n : Nat} (h : NewBlk σ0 m0 σ d p n) {i : Nat} (hi : i < n) {a : BitVec 64}
    (hm : (m0.dmem.get? a).isSome) (ho : ¬σ0.own a) : a ≠ p + BitVec.ofNat 64 i := fun he ↦ by
  rcases (h.2.2 i hi).1 with h' | h'
  · exact ho (he ▸ h')
  · unfold Unm at h'; rw [he, Option.isNone_iff_eq_none.mp h'] at hm; cases hm

variable (I : Inp rt S σ0 ly b m0)
include I

/-- **A byte of the regions every cut has**, at a cut: data memory at the entry, not the runtime's, a frame byte or
not the stack's. -/
theorem Inp.cut_base (hS : 256 ≤ S) {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 256 O H c P g st rel) (hc : StdL c = true) {d' : MachineData}
    {r : Nat} {x : BitVec 64} {n : Nat} (hr : (c.envAt k g d').regions[r]? = some (x, n)) (hr6 : r < 6)
    {i : Nat} (hi : i < n) :
    (m0.dmem.get? (x + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (x + BitVec.ofNat 64 i) ∧
      ((rspOf m0).toNat - 256 ≤ (x + BitVec.ofNat 64 i).toNat ∨ ¬scratchRet m0 S (x + BitVec.ofNat 64 i)) := by
  rw [stdL_region_eq hA hc hr6] at hr
  exact I.base_facts hS (x := (x, n)) (List.mem_of_getElem? hr) hi

/-- A byte of the frame's first 256 is the stack's. -/
theorem Inp.frame_lim (hS : 256 ≤ S) {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 256 O H c P g st rel) (hc : StdL c = true) {d' : MachineData}
    {a : BitVec 64} (h : InLim (c.envAt k g d') [(0, 0, 256)] a) : scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := I.stack
  have h256 := rsp_sub (x := rspOf m0) (n := 256) (by omega)
  have hb0 : (c.envAt k g d').regions[0]? = some (rspOf m0 - BitVec.ofNat 64 256, 264) := by
    rw [stdL_region_eq hA hc (by decide)]; rfl
  have hnw : NoWrap (rspOf m0 - BitVec.ofNat 64 256) 256 := by unfold NoWrap; rw [h256]; omega
  have h' := inLim_single hb0 hnw h
  rw [inRange_iff hnw, h256] at h'
  exact I.frame_stack hS (by omega) (by omega)

/-- The groups' bytes across a change of memory only where the entry's runtime owned it, where there was no data
memory or on the stack. -/
theorem Inp.grp_frame (h : GrpKept m0 b d) {d' : MachineData} {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hR : ∀ a, R a → σ0.own a ∨ Unm m0 a ∨ scratchRet m0 S a) :
    GrpKept m0 b d' := by
  intro i hi
  have hx : (b.gp, 1536 * b.gcap) ∈ b.blocks := by
    simp only [LayerBufs.blocks, List.mem_filter]
    exact ⟨by simp, by simp only [decide_eq_true_eq]; omega⟩
  obtain ⟨hm0, hn0, hs0⟩ := I.blk_facts hx hi
  refine (hs _ fun hr ↦ ?_).trans (h i hi)
  rcases hR _ hr with h' | h' | h'
  · exact hn0 h'
  · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm0; cases hm0
  · exact hs0 h'

omit [Host] I in
/-- A byte of ranges among two is in one of them. -/
theorem inLim_two {env : Env} {L : List (Nat × Nat × Nat)} {x y : Nat × Nat × Nat}
    (hL : ∀ q ∈ L, q = x ∨ q = y) {a : BitVec 64} (h : InLim env L a) : InLim env [x] a ∨ InLim env [y] a := by
  obtain ⟨q, hq, rest⟩ := h
  rcases hL q hq with rfl | rfl
  · exact .inl ⟨q, List.mem_singleton_self _, rest⟩
  · exact .inr ⟨q, List.mem_singleton_self _, rest⟩

/-- A callee entered at the frame's base does not take a frame byte or a byte off the stack. -/
theorem Inp.scratch_miss (hSr : Sr + 256 ≤ S) (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 256) {a : BitVec 64}
    (hs : (rspOf m0).toNat - 256 ≤ a.toNat ∨ ¬scratchRet m0 S a) : ¬scratch d Sr a := fun h ↦ by
  obtain ⟨-, h2, h3⟩ := rtPre_callee_scratch I.rt hSr hd h
  rcases hs with hs | hs
  · omega
  · exact hs h2

end

end

end ProverAsm.Bus.X64.LeaveGroups
