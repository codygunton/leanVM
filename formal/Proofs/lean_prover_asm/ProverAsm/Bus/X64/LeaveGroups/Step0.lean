module

public import ProverAsm.Bus.X64.LeaveGroups.Regs
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LeaveGroups.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.QuaternaryLayerStateLeaveGroups

/-!
# `leave_groups`: from the entry

The entry's walk (`wEntry`): with no groups, the return (`noop_post`); else `malloc(1536 n)` through its GOT slot,
returning to `pm` (`entry_step`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups
open ProverAsm.Bus.X64.LayoutTables.Tables (Safe RtOk.write)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- The rows' bytes, `1536 n`, as the code forms them. -/
def bytesS (n : Sym) : Sym :=
  .bin .add .W64 (.bin .shl .W64 n (.lit 9)) (.bin .mul .W64 (.bin .shl .W64 n (.lit 9)) (.lit 2))

/-- The edge to `pm`: `n`, the groups' buffer, the `ones`' buffer and length, the rows' bytes and scalars. -/
def σPm : List (Nat × Sym) :=
  [(22, .load 1 40 8), (23, .load 1 32 8), (24, .load 1 80 8), (25, .load 1 88 8), (28, bytesS (.load 1 40 8)),
    (29, .bin .shl .W64 (.load 1 40 8) (.lit 6))]

theorem entry_exit : exitOk 256 entry.toCut wEntry.S0 (.var 16) [(0, 0, 256)] = true := by decide +kernel

theorem entry_call : callOk2 σPm [(.rax, 26)] [] entry pm 6 wEntry.S1 [(0, 0, 256)] [] [] = true := by
  decide +kernel

/-- Where a run of `leave_groups` ends: its return with the contract's postcondition, or a refused allocation. -/
def Done [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (ly : Layer) (b : LayerBufs) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ LeaveGroupsPost rt S σ0 ly b m0 st.data) ∨ AllocStop st

/-- After `malloc`: the ghosts, the groups' bytes as at the entry; RAX (ghost 26) null with the live blocks as
they were, or a new live block of `1536 n` bytes. -/
def PPm [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ly : Layer) (b : LayerBufs)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Konst ly b g ∧ g 22 = BitVec.ofNat 64 (nG ly) ∧ GrpKept m0 b d ∧
    ∃ σ1, RtOk rt σ0 m0 σ1 d ∧ ((g 26 = 0 ∧ σ1.live = σ0.live) ∨
      (g 26 ≠ 0 ∧ σ1.live = (g 26, 1536 * nG ly) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 26) (1536 * nG ly) ∧
        MallocAligned (1536 * nG ly) (g 26)))

end

public section

/-- `x << 6`, as the code forms `64 x`. -/
theorem shl6_eval [Kraken.Labels] {env : Env} {n : Sym} {v : Nat} (hv : n.eval env = BitVec.ofNat 64 v)
    (h : 64 * v < 2 ^ 64) : (Sym.bin .shl .W64 n (.lit 6)).eval env = BitVec.ofNat 64 (64 * v) := by
  have shl : ∀ x : BitVec 64, BinOp.apply .shl .W64 x (BitVec.ofNat 64 6) = x <<< 6 := fun x ↦ by
    simp [BinOp.apply, low, ext, shiftCount, shiftMask]
  simp only [Sym.eval, hv, shl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)]
  congr 1
  omega

theorem bytesS_eval [Kraken.Labels] {env : Env} {n : Sym} {v : Nat} (hv : n.eval env = BitVec.ofNat 64 v)
    (h : 1536 * v < 2 ^ 64) : (bytesS n).eval env = BitVec.ofNat 64 (1536 * v) := by
  have shl : ∀ x : BitVec 64, BinOp.apply .shl .W64 x (BitVec.ofNat 64 9) = x <<< 9 := fun x ↦ by
    simp [BinOp.apply, low, ext, shiftCount, shiftMask]
  have mul : ∀ x y : BitVec 64, BinOp.apply .mul .W64 x y = x * y := fun x y ↦ by
    simp [BinOp.apply, low, ext]
  have add : ∀ x y : BitVec 64, BinOp.apply .add .W64 x y = x + y := fun x y ↦ by
    simp [BinOp.apply, low, ext]
  simp only [bytesS, Sym.eval, hv, shl, mul, add]
  have e : BitVec.ofNat 64 v <<< 9 = BitVec.ofNat 64 (512 * v) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega)]
    congr 1
    omega
  rw [e, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}
  {k : Nat}
variable (I : Inp rt S σ0 ly b m0)
include I

omit I in
/-- A word of the state's, loaded at the entry. -/
theorem entry_load {o v : Nat} (hu : UsizeAt m0.dmem (off (reg m0 .rdi) o) v) :
    (entry.envAt k (g0 m0) m0).load 1 o 8 = BitVec.ofNat 64 v := by
  have hb : (entry.envAt k (g0 m0) m0).regions[1]? = some (reg m0 .rdi, 104) := by rw [entry_regions]; rfl
  have hbase := Env.base_eq hb
  rw [load_word (fun i hi ↦ ?_), hbase]
  · exact word_of_usizeAt hu
  · show (m0.dmem.get? _).isSome = true
    rw [hbase, bytes_of_usizeAt hu i hi]
    rfl

/-- The state's words the entry loads: the groups' count, buffer, the `ones`' buffer and count. -/
theorem Inp.entry_loads :
    (entry.envAt k (g0 m0) m0).load 1 40 8 = BitVec.ofNat 64 (nG ly) ∧
      (entry.envAt k (g0 m0) m0).load 1 32 8 = b.gp ∧ (entry.envAt k (g0 m0) m0).load 1 80 8 = b.op ∧
      (entry.envAt k (g0 m0) m0).load 1 88 8 = BitVec.ofNat 64 ly.ones.length := by
  obtain ⟨-, -, ⟨gp, ⟨cap, -, -, h16, -⟩, -⟩, ⟨op, ⟨cap', -, -, h16', -⟩, -⟩, -⟩ := I.lay
  rw [off, off, addr_add] at h16 h16'
  refine ⟨entry_load h16, ?_, ?_, entry_load h16'⟩
  · rw [entry_load I.bufs.2.2.2.1]; simp
  · rw [entry_load I.bufs.2.2.2.2.2.2]; simp

/-- **A byte of the regions every cut has**: data memory at the entry, not the runtime's, and a frame byte or not
the stack's. -/
theorem Inp.base_facts (hS : 256 ≤ S) {x : BitVec 64 × Nat} (hx : x ∈ baseRegs m0) {i : Nat} (hi : i < x.2) :
    (m0.dmem.get? (x.1 + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (x.1 + BitVec.ofNat 64 i) ∧
      ((rspOf m0).toNat - 256 ≤ (x.1 + BitVec.ofNat 64 i).toNat ∨ ¬scratchRet m0 S (x.1 + BitVec.ofNat 64 i)) := by
  simp only [baseRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hm, hn⟩ := I.stack_ok (I.frame_scr hS hi)
    exact ⟨hm, hn, .inl (by rw [I.frame_toNat hS hi]; omega)⟩
  · obtain ⟨hn, hs, -⟩ := I.reg_facts (state_mem m0 ly b) hi
    exact ⟨I.mapped i hi, hn, .inr hs⟩
  all_goals first
    | obtain ⟨hm, hn, hs, -⟩ := I.got_facts (gots_sub (l := "malloc") (by simp [gots])) hi
      exact ⟨hm, hn, .inr hs⟩
    | obtain ⟨hm, hn, hs, -⟩ := I.got_facts (gots_sub (l := "free") (by simp [gots])) hi
      exact ⟨hm, hn, .inr hs⟩
    | obtain ⟨hm, hn, hs, -⟩ := I.got_facts (gots_sub (l := "memset") (by simp [gots])) hi
      exact ⟨hm, hn, .inr hs⟩
    | obtain ⟨hn, hs, -⟩ := I.reg_facts (one_mem m0 ly b) hi
      exact ⟨I.one_bytes.2 i hi, hn, .inr hs⟩

/-- A byte of the state's blocks: data memory at the entry, not the runtime's, not the stack's. -/
theorem Inp.blk_facts {x : BitVec 64 × Nat} (hx : x ∈ b.blocks) {i : Nat} (hi : i < x.2) :
    (m0.dmem.get? (x.1 + BitVec.ofNat 64 i)).isSome ∧ ¬σ0.own (x.1 + BitVec.ofNat 64 i) ∧
      ¬scratchRet m0 S (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hn, hs, -⟩ := I.reg_facts (blocks_regs (m0 := m0) (ly := ly) hx) hi
  exact ⟨(I.rt.2.2.1.2.2 x (I.live x hx)).1 i hi, hn, hs⟩

/-- A callee's footprint, entered at the frame's base, misses a byte of data memory at the entry that is not the
runtime's and is a frame byte or not the stack's. -/
theorem Inp.callee_miss (hSr : Sr + 256 ≤ S) {σ : RtState} {d : MachineData} (hrt : RtOk rt σ0 m0 σ d)
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 256) {a : BitVec 64} (hm : (m0.dmem.get? a).isSome)
    (hn : ¬σ0.own a) (hs : (rspOf m0).toNat - 256 ≤ a.toNat ∨ ¬scratchRet m0 S a) :
    ¬(σ.own a ∨ scratch d Sr a ∨ False) := by
  rintro (h | h | h)
  · rcases hrt.2 a h with h | h
    · exact hn h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · obtain ⟨-, h2, h3⟩ := rtPre_callee_scratch I.rt hSr hd h
    rcases hs with hs | hs
    · omega
    · exact hs h2
  · exact h

/-- The runtime at the entry. -/
theorem Inp.rtOk0 : RtOk rt σ0 m0 σ0 m0 := rtOk_entry I.rt

/-- **From the entry**: with no groups the return; else `malloc(1536 n)`, to `pm`. -/
theorem Inp.entry_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 256 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ Done rt S σ0 ly b m0 st ∨
      ∃ g, AtL k S σ0 m0 pm (PPm rt σ0 m0 ly b) g st) ⟨m0, Host.addrOf k⟩ := by
  have hS : 256 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := I.stack
  have hA := I.entry_at (k := k) hS
  set E := entry.envAt k (g0 m0) m0 with hE
  obtain ⟨hl40, hl32, hl80, hl88⟩ := I.entry_loads (k := k)
  have hsz := I.size
  have hb0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 256, 264) := by rw [hE, entry_regions]; rfl
  have h256 := rsp_sub (x := rspOf m0) (n := 256) (by omega)
  have hsz' : 1536 * nG ly < 2 ^ 63 := hsz
  have hnw0 : NoWrap (rspOf m0 - BitVec.ofNat 64 256) 256 := by unfold NoWrap; rw [h256]; omega
  -- a byte of the frame's first 256 is the stack's
  have hfr : ∀ a, InLim E [(0, 0, 256)] a → scratchRet m0 S a := fun a h ↦ by
    have h' := inLim_single hb0 hnw0 h
    rw [inRange_iff hnw0, h256] at h'
    exact I.frame_stack hS (by omega) (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no groups: the return
    have h0 : E.load 1 40 8 = 0 := (zero_test (.load 1 40 8) hc.1).mp rfl
    rw [hl40] at h0
    have hn0 : nG ly = 0 := by
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this.trans rfl
    obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc entry_exit
    have hs := hm.sameOutside_within hA.wf (exitOk_within entry_exit)
    exact .done _ (.inl (.inl ⟨e1, e2, I.noop_post hS e3 (hm.df.trans I.df)
      (hs.mono fun a h ↦ inLim_single hb0 hnw0 h) (hm.kept_ro hA.wf) (holeKept_of_match hm hA.wf rfl) hn0⟩))
  · -- `malloc(1536 n)`
    have h0 : E.load 1 40 8 ≠ 0 := fun h ↦ by
      have := (zero_test (.load 1 40 8) hc.1).mpr h
      cases this
    rw [hl40] at h0
    have hpos : 0 < nG ly := Nat.pos_of_ne_zero fun h ↦ h0 (by rw [h]; rfl)
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hs1 := hm.sameOutside_within hA.wf (callOk2_within entry_call)
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 256 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show E.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0]
      exact BitVec.add_zero _
    have hrt1 : RtOk rt σ0 m0 σ0 st1.data :=
      RtOk.write I.rtOk0 hs1 hk1 (holeKept_of_match hm hA.wf rfl) fun a h ↦ I.safe_stack I.rtOk0 (hfr a h)
    have hrdi : (reg st1.data .rdi).toNat = 1536 * nG ly := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (bytesS (.load 1 40 8)) rfl, bytesS_eval (n := .load 1 40 8) hl40 (by omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hdf1 : st1.data.df = false := hm.df.trans I.df
    have hkr : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := Kept.toRel hk1
    have hPc := rtPre_callee_rtPre I.rt hSr hrsp hk1 hrt1
    refine Eventually.mono (At2.call hA hm hpc (hmal σ0) ⟨hPc, by rw [hrdi]; omega, I.call_rule hS hrsp hdf1⟩ rfl
      (σ := σPm) (res := [(.rax, 26)]) (resM := []) (p := 6) (lim := [(0, 0, 256)]) (clim := []) (cp := [])
      (Rc := fun a ↦ σ0.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
      entry_call ?_) fun st2 h ↦ .inr ⟨_, h⟩
    intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
    have hpost := hal.1
    rw [hrdi] at hal
    refine ⟨CallEff.of_rt hpost hkr (fun a h ↦ .inl h) (fun a h ↦ .inl (.inl h))
        (fun a h ↦ .inl (.inr (rtPre_callee_scratch I.rt hSr hrsp h).1)) (fun a h ↦ h.elim)
        (fun r x n hr i hi ↦ hk1 _ (hA.wf.mapped r x n hr i hi)) (fun r x n hr i hi ↦ ?_),
      (fun c hc ↦ by cases hc), fresh2_none (by decide), (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
      fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := exOf [(.rax, 26)] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) h)) (fun h ↦ .inr (.inl h)), hdf2, ⟨hpos, ?_, ?_, ?_, ?_, ?_⟩, hl40, ?_, σ1,
      RtOk.of_post hk1 hpost hal.2.2 hrt1, ?_⟩
    · -- the callee's footprint misses the entry's regions
      have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (x, n) := hr
      rw [entry_regions] at hr'
      obtain ⟨hm0, hn0, hs0⟩ := I.base_facts hS (List.mem_of_getElem? hr') hi
      exact I.callee_miss hSr hrt1 hrsp hm0 hn0 hs0
    · exact hl32
    · exact hl80
    · exact hl88
    · exact bytesS_eval (n := .load 1 40 8) hl40 (by omega)
    · exact shl6_eval (n := .load 1 40 8) hl40 (by omega)
    · -- the groups' bytes, as at the entry
      intro i hi
      have hx : (b.gp, 1536 * b.gcap) ∈ b.blocks := by
        simp only [LayerBufs.blocks, List.mem_filter]
        exact ⟨by simp, by simp only [decide_eq_true_eq]; omega⟩
      obtain ⟨hm0, hn0, hs0⟩ := I.blk_facts hx hi
      refine (hpost.2.2.2.1 _ fun h ↦ ?_).trans (hs1 _ fun h ↦ hs0 (hfr _ h))
      rcases h with h | h | h | h
      · exact hn0 h
      · exact hs0 (rtPre_callee_scratch I.rt hSr hrsp h).2.1
      · exact h
      · have := hk1 _ hm0
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    · -- the block
      rcases hal.2.1 with ⟨h0, hl⟩ | ⟨h0, hH, hal16, hl⟩
      · exact .inl ⟨h0, hl⟩
      · refine .inr ⟨h0, hl, ⟨hH.1, hH.2.1, fun i hi ↦ ⟨?_, (hH.2.2 i hi).2.1⟩⟩, hal16⟩
        rcases (hH.2.2 i hi).1 with h | h | h
        · exact .inl h
        · exact .inr (unm_of_kept hk1 h)
        · exact h.elim

end

end

end ProverAsm.Bus.X64.LeaveGroups
