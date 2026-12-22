module

public import ProverAsm.Witness.X64.Glue.Announce.Kit

/-!
# The announce fragment's precondition, piece by piece

`AnnouncePre`'s conjuncts at `proveAnnounceLoc` (`Ok.rcAt`, `Ok.ivAt`, `Ok.piAt`, ...), and the bytes it reads
beyond the frame (the IV, the public input, the round constants): far (`Ok.read_far`), so as at the entry at every
step (`far_keep`).
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Fragment
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue ProverAsm.Statement.TranscriptTier
open ProverAsm.Transcript.X64Tier (not_inRange_of_apart Disjoint.head_apart)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol

@[expose] public section

section
variable [Kraken.Labels] {x : Ctx}

theorem Ok.df (hx : Ok x) : x.m0.df = false := hx.pre.1

theorem Ok.poolReady (hx : Ok x) : PoolReady x.σ x.T x.pool x.wp x.cell x.sc x.m0.dmem := hx.pre.2.2.2.2.1

theorem Ok.rcAt (hx : Ok x) : RcAt x.m0.dmem := hx.pre.2.2.2.2.2.2.2.1

theorem Ok.ivAt (hx : Ok x) : IvAt x.m0.dmem (reg x.m0 .rbp + 184#64) x.iv := hx.pre.2.2.2.2.2.2.2.2.1

theorem Ok.piAt (hx : Ok x) : PublicInputAt x.m0.dmem (BitVec.ofNat 64 (x.fw0 472)) x.pi :=
  hx.pre.2.2.2.2.2.2.2.2.2.1

theorem Ok.disj (hx : Ok x) :
    ProverAsm.Statement.TranscriptTier.Disjoint ((x.r0 - BitVec.ofNat 64 x.S, x.S + 2888) ::
      proveAnnounceLoc.reads x.m0 ++ ProverAsm.Statement.tableRegions announceTables) :=
  hx.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Ok.notOwned (hx : Ok x) : NotOwned x.σ (proveAnnounceLoc.reads x.m0) :=
  hx.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Ok.readsMapped (hx : Ok x) : ∀ r ∈ proveAnnounceLoc.reads x.m0, Mapped x.m0.dmem r.1 r.2 ∧ NoWrap r.1 r.2 :=
  hx.pre.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **The bytes the fragment reads beyond the frame are far.** -/
theorem Ok.read_far (hx : Ok x) {r : BitVec 64 × Nat} (hr : r ∈ proveAnnounceLoc.reads x.m0) {i : Nat}
    (hi : i < r.2) : Far x (r.1 + BitVec.ofNat 64 i) := by
  have hm := hx.readsMapped r hr
  have hap := Disjoint.head_apart hx.disj r (List.mem_append_left _ hr)
  have hnw := hx.disj.1 _ List.mem_cons_self
  refine ⟨not_inRange_of_apart hap.symm hm.2 hnw hi, fun ho ↦ hx.notOwned _ ⟨r, hr, ?_⟩ ho, hm.1 i hi⟩
  exact ProverAsm.Transcript.X64Tier.inRange_add _ hi

theorem Ok.rc_mem (_hx : Ok x) : (ProverAsm.Statement.TranscriptTier.rcAddr, rcSize) ∈ proveAnnounceLoc.reads x.m0 := by
  simp [AnnounceLoc.reads]

theorem Ok.pi_mem (_hx : Ok x) : (BitVec.ofNat 64 (x.fw0 472), 48) ∈ proveAnnounceLoc.reads x.m0 := by
  simp [AnnounceLoc.reads, proveAnnounceLoc]

theorem Ok.iv_mem (_hx : Ok x) : (reg x.m0 .rbp + 184#64, 32) ∈ proveAnnounceLoc.reads x.m0 := by
  simp [AnnounceLoc.reads, proveAnnounceLoc]

/-- The round constants are apart from the stack and the frame. -/
theorem Ok.rc_apart (hx : Ok x) : Apart (x.r0 - BitVec.ofNat 64 x.S) (x.S + 2888) ProverAsm.Statement.TranscriptTier.rcAddr rcSize :=
  Disjoint.head_apart hx.disj _ (List.mem_append_left _ hx.rc_mem)

end

end

end ProverAsm.Witness.X64.Glue.Announce
