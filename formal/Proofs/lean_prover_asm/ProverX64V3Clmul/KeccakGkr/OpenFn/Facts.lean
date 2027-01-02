module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Run
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# `open`'s entry facts, by name (x86-64)

Each clause of `OEntry` under its own name. `OCall.objs` are the objects that the call is given and does not take; the blocks that it takes (`OCall.takes`) are the runtime's to hand out again.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (PsHeap psSize InRegions Region ProverStateAt rcAddr rcSize)
open ProverX64V3Clmul.KeccakGkr.Prove
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- The frame's region's base: `48` below the entry's RSP. -/
abbrev OCall.base (c : OCall) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 48

/-- The call's stack's lowest byte. -/
abbrev OCall.lo (c : OCall) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 c.N

end

public section

variable [Kraken.Labels] {c : OCall}

omit [Kraken.Labels] in
/-- The regions of the precondition are the objects and the moved blocks. -/
theorem rs_perm : c.rs = c.objs ++ c.mv.taken := rfl

omit [Kraken.Labels] in
theorem objs_rs {r : Region} (h : r ∈ c.objs) : r ∈ c.rs := by rw [rs_perm]; exact List.mem_append_left _ h

omit [Kraken.Labels] in
theorem taken_rs {r : Region} (h : r ∈ c.mv.taken) : r ∈ c.rs := by rw [rs_perm]; exact List.mem_append_right _ h

omit [Kraken.Labels] in
theorem inObjs_rs {p : BitVec 64} (h : InRegions c.objs p) : InRegions c.rs p := h.imp fun _ h ↦ ⟨objs_rs h.1, h.2⟩

namespace OEntry

variable (he : OEntry c)
include he

theorem link : ProverAsm.Contract.Prove.EntryImage.LinkOk ProverAsm.Contract.Prove.EntryImage.proveImageAll := he.facts.link

theorem rt : RtPre c.rt c.N c.σ c.m0 := he.pre.1.1

theorem df : c.m0.df = false := he.pre.1.2.1

theorem rsp16 : (rspOf c.m0).toNat % 16 = 8 := he.pre.1.2.2.1

theorem psAt : ProverStateAt c.σ c.m0.dmem c.ps c.sp c.pf c.os c.h := he.pre.1.2.2.2.1

theorem rsAll : ∀ r ∈ c.rs, NoWrap r.1 r.2 ∧ Mapped c.m0.dmem r.1 r.2 := he.pre.1.2.2.2.2.2.1

theorem rsOk : ∀ r ∈ c.objs, NoWrap r.1 r.2 ∧ Mapped c.m0.dmem r.1 r.2 := fun r h ↦ he.rsAll r (objs_rs h)

theorem rsPair : c.rs.Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) := he.pre.1.2.2.2.2.2.2.1

theorem rsOffAll : ∀ p, InRegions c.rs p → ¬scratchRet c.m0 c.N p ∧ ¬InRange rcAddr rcSize p ∧ ¬InRange c.ps psSize p ∧ ¬InRegions c.h.blocks p ∧ ¬c.σ.own p ∧ GotApart p 1 :=
  he.pre.1.2.2.2.2.2.2.2.1

theorem rsOff : ∀ p, InRegions c.objs p → ¬scratchRet c.m0 c.N p ∧ ¬InRange rcAddr rcSize p ∧ ¬InRange c.ps psSize p ∧ ¬InRegions c.h.blocks p ∧ ¬c.σ.own p ∧ GotApart p 1 :=
  fun p h ↦ he.rsOffAll p (inObjs_rs h)

theorem psOff : ∀ p, InRange c.ps psSize p ∨ InRegions c.h.blocks p → ¬scratchRet c.m0 c.N p ∧ ¬InRange rcAddr rcSize p := he.pre.1.2.2.2.2.2.2.2.2.1

theorem psNoWrap : NoWrap c.ps psSize := he.pre.1.2.2.2.2.2.2.2.2.2.2.1

theorem rcPsOff : ∀ p, InRange rcAddr rcSize p ∨ InRange c.ps psSize p → ¬scratchRet c.m0 c.N p ∧ ¬c.σ.own p := he.pre.1.2.2.2.2.2.2.2.2.2.2.2.1

theorem psGot : GotApart c.ps psSize := he.pre.1.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem disp : ProverX64V3Clmul.Mle.FillTab.DispAt c.X c.σ c.lines c.m0.dmem := he.pre.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem sharedAll : ∀ q, scratchRet c.m0 c.N q ∨ InRange rcAddr rcSize q ∨ InRange c.ps psSize q ∨ InRegions c.rs q ∨ InRegions c.h.blocks q → ¬c.X.Shared c.lines c.m0.dmem q :=
  he.pre.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem shared : ∀ q, scratchRet c.m0 c.N q ∨ InRange rcAddr rcSize q ∨ InRange c.ps psSize q ∨ InRegions c.objs q ∨ InRegions c.h.blocks q → ¬c.X.Shared c.lines c.m0.dmem q :=
  fun q h ↦ he.sharedAll q (h.imp_right fun h ↦ h.imp_right fun h ↦ h.imp_right fun h ↦ h.imp_left inObjs_rs)

theorem rsApart : c.objs.Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) := by
  have h := he.rsPair
  rw [rs_perm] at h
  exact (List.pairwise_append.mp h).1

theorem there : 2 ≤ c.X.T → c.X.There c.σ c.lines c.m0.dmem := he.pre.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem rd : ∀ p, c.Rd p → ¬c.σ.own p ∧ ¬scratchRet c.m0 c.N p ∧ ¬InRegions c.rs p ∧ ¬InRange c.ps psSize p ∧ ¬InRegions c.h.blocks p ∧ ¬c.X.Shared c.lines c.m0.dmem p ∧ GotApart p 1 :=
  he.pre.2.2.2.2.2.2.2.2.1

theorem colAt : ProverAsm.Statement.SliceAt 8 8 (ProverAsm.Statement.KAt c.Rd) c.m0.dmem c.colP.toNat c.col.toList := he.pre.2.2.2.2.2.2.2.1

theorem claimAt : ClaimAt (fun _ ↦ True) c.m0.dmem c.ca c.pb c.wb c.cl := he.pre.2.2.2.2.2.2.2.2.2.2.1

theorem live : ∀ b ∈ claimBlocks c.pb c.wb ++ c.mv.taken, b ∈ c.σ.live := he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem takenPos : ∀ b ∈ c.mv.taken, 0 < b.2 := fun b hb ↦ by
  have h := he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [OpenMoved.taken, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact Nat.mul_pos (by decide) (h c.mv.eb (by simp))
  · exact Nat.mul_pos (by decide) (h c.mv.sb (by simp))
  · exact Nat.mul_pos (by decide) (h c.mv.cb (by simp))
  · exact Nat.mul_pos (by decide) (h c.mv.bb (by simp))

/-- The stack: `N` bytes below RSP, mapped, apart from the runtime's memory. -/
theorem stack : StackOk c.m0 c.N := he.rt.1

/-- The call's stack's bounds. -/
theorem rsp_toNat : c.N ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧ c.lo.toNat = (rspOf c.m0).toNat - c.N ∧ c.base.toNat = (rspOf c.m0).toNat - 48 ∧ 888 + 4096 ≤ c.N := by
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hN := he.facts.room
  refine ⟨h1, h2, ?_, ?_, by omega⟩
  · show (rspOf c.m0 - BitVec.ofNat 64 c.N).toNat = _
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · show (rspOf c.m0 - BitVec.ofNat 64 48).toNat = _
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]

/-- A byte of the call's stack, by its address. -/
theorem stack_iff {p : BitVec 64} : scratchRet c.m0 c.N p ↔ c.lo.toNat ≤ p.toNat ∧ p.toNat < c.lo.toNat + (c.N + 8) := by
  obtain ⟨h1, h2, h3, -⟩ := he.rsp_toNat
  exact inRange_iff (x := c.lo) (by omega)

/-- A byte on the call's stack is data memory. -/
theorem stack_mapped {p : BitVec 64} (hp : scratchRet c.m0 c.N p) : (c.m0.dmem.get? p).isSome := by
  unfold scratchRet InRange at hp
  have := he.stack.2.2 _ hp
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

end OEntry

end

end ProverX64V3Clmul.KeccakGkr.OpenFn
