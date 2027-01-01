module

public import ProverX64V3Clmul.Shim.ProveExec.Sites.PadLoop
import ProverAsm.Heavy

/-!
# The pad tail zero on the build's own run

`TailLen`: the length of `q`'s rest, as the model carves it. `cut_zero`: a build's run to 1038 goes on to 1552 with the rest of `q` zero, on the inline
route or with no word; or to the publication (1066), which the pool's job continues; or to a stop.
-/

namespace ProverX64V3Clmul.Shim.ProveExec.Sites

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Columns (Win carve placedOrder committedLen)
open ProverAsm.Layout.X64.Build (AtB PE Past c1038)

@[expose] public section

/-- **`q`'s rest has `n` words**: `q`'s length less the slots that `carve` places. -/
def TailLen (a : BuildArgs) (n : Nat) : Prop :=
  ∃ len wins placed, committedLen a.stackLayout.mu a.stackLayout.nLanes = some len ∧
    carve len (placedOrder a.stackLayout.placements) (Array.replicate a.stackLayout.placements.length Win.empty) 0 = some (wins, placed) ∧
    n = len - placed

/-- **The ends of the pad tail** for the build's arguments `a`: at 1552 `q`'s rest is zero (`PadAt`: its address and length are the words at 1344 and
1360 of the frame), with at most one chunk or one thread; or the publication's start, with more. -/
def TailEnd [Host] (k : Nat) (rt : Runtime) (S T : Nat) (tb : BitVec 64) (a : BuildArgs) (m0 : MachineData) (s : MachineState) : Prop :=
  ∃ base n σ, TailLen a n ∧
    ((s.pc = Host.addrOf (k + 1552) ∧ (n ≤ 65536 ∨ T = 1) ∧ rspOf s.data = rspOf m0 ∧ PadAt rt S σ base n s.data ∧
        BytesAt s.data.dmem base (List.replicate (8 * n) 0)) ∨
      (s.pc = Host.addrOf (k + 1066) ∧ 65536 < n ∧ 2 ≤ T ∧ ∃ m1, rspOf m1 = rspOf m0 ∧ PadDone k rt S tb base n σ m1 σ T s))

end

public section

variable [Host] {rt : Runtime} {S T k n t : Nat} {σs σ : RtState} {pool wp cell tb base : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {st : MachineState} {Stp : MachineState → Prop}

/-- **1050 to 1552 on the inline route**, or with no word: the slice is zero; or the publication's start. -/
theorem PadReady.zero (h : PadReady k rt S T tb base n σ st) (hp : NativeRustcX64.Placed pe k) (hl : ImageLink proveImage tb) (hset : MemsetSpec rt S) :
    Eventually (step1 Host.exe) (fun s =>
      (s.pc = Host.addrOf (k + 1552) ∧ (n ≤ 65536 ∨ T = 1) ∧ rspOf s.data = rspOf st.data ∧ PadAt rt S σ base n s.data ∧
        BytesAt s.data.dmem base (List.replicate (8 * n) 0)) ∨
      (s.pc = Host.addrOf (k + 1066) ∧ 65536 < n ∧ 2 ≤ T ∧ PadDone k rt S tb base n σ st.data σ T s)) st :=
  (h.done hp hl setup_sub_prove).bind fun s hD => by
    rcases hD.pc with ⟨pc, h0, hn, hbx⟩ | ⟨pc, hn, hT, -⟩ | ⟨pc, rfl⟩
    · refine (pad_all hp pc hD.pad ⟨h.sliceOff.1, by rw [hD.rsp]; exact h.sliceOff.2⟩ h0 hbx hset).mono fun e ⟨p, Z⟩ => ?_
      exact .inl ⟨p, hn, Z.rsp.trans hD.rsp, Z.pad, Z.zero⟩
    · exact .done _ (.inr ⟨pc, hn, hT, hD⟩)
    · exact .done _ (.inl ⟨pc, .inl (by decide), hD.rsp, hD.pad, fun i hi => absurd hi (by simp)⟩)

/-- **1050 to 1186 before each chunk `t`** on the inline route: all that `pad_zero` asks there. -/
theorem PadReady.each (h : PadReady k rt S T tb base n σ st) (hp : NativeRustcX64.Placed pe k) (hl : ImageLink proveImage tb) (hset : MemsetSpec rt S)
    (hn : n ≤ 65536 ∨ T = 1) (ht : 65536 * t < n) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 1186) ∧ rspOf s.data = rspOf st.data ∧ PadAt rt S σ base n s.data ∧
      (reg s.data .rbx).toNat = (n + 65535) / 65536 ∧ reg s.data .r14 = rspOf s.data + 2192#64 ∧ (reg s.data .r15).toNat = t ∧
      reg s.data .rbp = addrOf "memset") st :=
  (h.done hp hl setup_sub_prove).bind fun s hD => by
    rcases hD.pc with ⟨pc, h0, _, hbx⟩ | ⟨pc, hn', hT, -⟩ | ⟨pc, rfl⟩
    · exact (pad_reach hp pc hD.pad ⟨h.sliceOff.1, by rw [hD.rsp]; exact h.sliceOff.2⟩ hbx hset ht).mono fun e ⟨p, r, hh⟩ => ⟨p, r.trans hD.rsp, hh⟩
    · omega
    · omega

/-- **A build's run to 1038 goes on to the pad tail's end**, `q`'s rest zero on the inline route. -/
theorem cut_zero (hp : NativeRustcX64.Placed pe k) (h : BuildPre rt (S + 8) σs T pool wp cell tb sc proveBuildLoc a m0) (hO : ObjsOff σs tb m0)
    (hl : ImageLink proveImage tb) (hset : MemsetSpec rt S)
    (hcut : Eventually (step1 Host.exe) (fun e => (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c1038
      (PE rt (S + 8) σs T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨ Stp e) st) :
    Eventually (step1 Host.exe) (fun s => TailEnd k rt S T tb a m0 s ∨ Stp s) st :=
  hcut.bind fun e he => by
    rcases he with ⟨g, hA⟩ | he
    · obtain ⟨hB, wins, placed, hc, -, hn, -⟩ := id hA.p
      have hlen : TailLen a (g 183).toNat := ⟨_, wins, placed, hB.qlen, hc, hn⟩
      refine (tail_ready hp h hO hA).bind fun s1 ⟨r, σ, hR, _⟩ => (hR.zero hp hl hset).mono fun s hs => .inl ⟨g 182, (g 183).toNat, σ, hlen, ?_⟩
      rcases hs with ⟨p, hn, r', hP, hz⟩ | ⟨p, hn, hT, hD⟩
      · exact .inl ⟨p, hn, r'.trans r, hP, hz⟩
      · exact .inr ⟨p, hn, hT, s1.data, r, hD⟩
    · exact .done _ (.inr he)

end

#guard_axioms PadReady.zero
#guard_axioms PadReady.each
#guard_axioms cut_zero

end ProverX64V3Clmul.Shim.ProveExec.Sites
