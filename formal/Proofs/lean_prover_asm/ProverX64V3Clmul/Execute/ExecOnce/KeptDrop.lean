module

public import ProverX64V3Clmul.Execute.ExecOnce.KeptStep
public import ProverAsm.Contract.Prove.Handoff.PastDrop
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Contract.Prove.LeftBuild
import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Heavy

/-!
# What the pieces after the trace's drop (2658) need of the state there (x86-64)

- `KeptState.base`: `StepBase`, from `KeptState`, the image off the stack and the frame, and the heap off them;
- `DropAt.image`, `DropAt.live_off_code`, `DropAt.warm_off_code`, `DropAt.tables_off`: at 2658 the stack and the frame are off the image, the live blocks, the kept memory and the
  statics that a call reads; and the buffers of `TABLES` are off the pool;
- **`DropAt.base`**: so `StepBase` at 2658. Its one premise beside the run's facts is that the stack and the frame are off the executor's objects.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem tableLabel tableBytes)
open ProverAsm.Statement.Build.X64 (gPowBlocks)

public section

/-- **`StepBase` from `KeptState`.** `W`: the image, off the stack and the frame. `hex`, `hlv`: so are the executor's objects and the heap. -/
theorem KeptState.base [Host] {rt : Runtime} {S off : Nat} {tb : BitVec 64} {σ : RtState} {M : BitVec 64 → Prop} {t : Option GPowHdr} {m : MachineData} (K : KeptState σ tb off M t m)
    (W : WideImage S σ tb off m) (hrt : RtPre rt S σ m) (h8 : 8 ≤ S) (hnw : NoWrap (rspOf m) 2888) (hex : ∀ q, CodeByte S m q → ¬ InRegions execOnly.readOnly q)
    (hlv : ∀ q, CodeByte S m q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) : StepBase S tb t σ m := by
  have hI := W.callImage hrt.1 h8 hnw
  have himg : ∀ q, CodeByte S m q → ¬ InRegions (imageList tb) q := fun q hq hx ↦ W.imageOffFrame q hx ⟨_, List.mem_singleton_self _, code_region hrt.1 h8 hnw hq⟩
  have hti : (addrOf tableLabel, tableBytes) ∈ imageList tb :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(tableLabel, tableBytes), by decide +kernel, rfl⟩))
  have hblk : ∀ g, t = some g → ∀ b ∈ g.blocks ProverAsm.Model.Hints.babyTable, b ∈ σ.live := by
    rintro g rfl b hb
    obtain ⟨-, -, -, -, -, hT⟩ := id K.table
    exact (hT.2.2.1 b hb).1
  refine ⟨hrt.2.2.1, fun q hq ↦ ⟨fun ⟨r, hr, hx⟩ ↦ ?_, ?_⟩, ?_, fun q hq hs ↦ stat_table hI K.table hs hq⟩
  · rcases List.mem_append.1 hr with hr | hr
    · exact himg q hq ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hx⟩
    · exact hex q hq ⟨r, hr, hx⟩
  · rintro (hx | ⟨g, hg, b, hb, hx⟩)
    · exact himg q hq ⟨_, hti, hx⟩
    · exact hlv q hq b (hblk g hg b hb) hx
  · rintro q (hx | ⟨g, hg, b, hb, hx⟩)
    · obtain ⟨h1, -, -, h4, -⟩ := id K.table
      refine ⟨BarFix.mapped h1 hx, ((K.image _ hti).2 q hx).1, fun l hl i hi hin ↦ ?_⟩
      rw [← BarFix.one hin] at hx
      exact h4 l hl i hi hx
    · exact live_off ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩ (hblk g hg b hb) hx

section
variable [Host] {rt : Runtime} {S : Nat} {σ σd : RtState} {M : BitVec 64 → Prop} {tb : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m cut d : MachineData} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness} (D : DropAt rt S σ M tb tlsOff x pi hold a m cut σd T pool wp sc w d)
include D

/-- The clauses of the packet at 2658 that are used here. -/
private theorem packet_parts : rspOf d = rspOf m ∧ RtPre rt S σd d ∧ sc.tbs 0 = tb ∧ sc.off = tlsOff ∧ PoolReady σd T pool wp (tb + addrOf workerIdDtpoffLabel) sc d.dmem ∧
    FragmentFrame σd pool wp (tb + addrOf workerIdDtpoffLabel) T sc S 2888 [] d [] ∧ TablesApart S T wp sc [] d := by
  have P := D.packet
  unfold PacketAt at P
  dsimp only at P
  obtain ⟨h1, -, h2, -, h3, h4, -, h5, -, -, h6, -, -, -, -, -, -, -, h7, -⟩ := P
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **`g_pow`'s `TABLES` are off the pool** at 2658. -/
theorem DropAt.tables_off : ∀ q, InRegions (gPowBlocks d.dmem) q → PoolOff σd T pool wp sc d.dmem q := by
  obtain ⟨-, -, -, -, hP, -, hG⟩ := packet_parts D
  exact tables_poolOff hP D.retained.ready.toReadyOff hG

variable (F : Handoff.Entry rt S σ tb tlsOff x pi img steps hold a m)
include F

/-- **No live block at 2658 has a byte of the stack or of the frame.** -/
theorem DropAt.live_off_code : ∀ q, CodeByte S d q → ∀ b ∈ σd.live, ¬ InRange b.1 b.2 q := fun q hq b hb hx ↦ by
  obtain ⟨hrsp, hrt, -, -, -, hF, -⟩ := packet_parts D
  rcases hq with hq | hq
  · unfold scratchRet at hq
    rw [hrsp] at hq
    rcases D.retained.back q (.inr (.inr ⟨b, hb, hx⟩)) with hs | hs | ⟨c, hc, hs⟩
    · exact F.runtime.2.2.2.1 q hq hs
    · exact isNone_not_some hs (BarFix.mapped F.runtime.1.2.2 hq)
    · exact Fragment.not_scratchRet_of_offStack F.runtime.1 ⟨(F.runtime.2.2.1.2.2 c hc).2.1, F.stackOffLive c hc⟩ hs hq
  · exact Fragment.not_apart (hrt.2.2.1.2.2 b hb).2.1 hF.noWrap hx hq (hF.stackOffLive b hb)

variable (R : BuildRest S σ tb tlsOff a m)
include R

omit F in
/-- **The stack and the frame are off the image** at 2658. -/
theorem DropAt.image : ∀ q, CodeByte S d q → ¬ InRegions (imageList tb) q := fun q hq hx ↦ by
  obtain ⟨hrsp, hrt, -, -, -, hF, -⟩ := packet_parts D
  have h1 := code_region hrt.1 D.late.state.eight hF.2.1 hq
  rw [hrsp] at h1
  exact R.image.imageOffFrame q hx ⟨_, List.mem_singleton_self _, h1⟩

/-- **The stack and the frame are off the kept memory and the statics that a call reads** at 2658. -/
theorem DropAt.warm_off_code : ∀ q, WarmMem σd T pool wp sc (tb + addrOf workerIdDtpoffLabel) d.dmem q ∨ ReadyByte q → ¬ CodeByte S d q := by
  obtain ⟨-, hrt, htb, -, hP, hF, -⟩ := packet_parts D
  have hi := DropAt.image D R
  have hcell : ∀ l ∈ proveImageAll.locals, ∀ q, InRange (sc.tbs 0 + addrOf l.1) l.2 q → ¬ CodeByte S d q := fun l hl q hx hc ↦
    hi q hc ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩), by rw [← htb]; exact hx⟩
  rintro q (hq | ⟨l, hl, hq⟩) hc
  swap
  · exact hi q hc ⟨_, static_image (proveImageAll_statics.statics l hl), hq⟩
  rcases warmMem_split hP hq with hq | hq | hq | hq | ⟨b, hb, hq⟩
  · obtain ⟨h1, -, -, h4⟩ := hF.2.2.2.2.1.2.2.2.1 q hq
    exact hc.elim h1 fun hx ↦ h4 ⟨_, List.mem_append_right _ List.mem_cons_self, hx⟩
  · rcases hc with hx | hx
    · exact hF.2.2.2.2.2.2.1 q hx hq
    · obtain ⟨i, hi, rfl⟩ := range_offset hx
      exact (hF.2.2.2.1 i hi).2 hq
  · exact hcell _ proveImageAll_statics.inTask q hq hc
  · exact hcell _ proveImageAll_statics.hooks q hq hc
  · exact DropAt.live_off_code D F q hc b (gPow_live D.retained.ready.ready.tables hb) hq

/-- **`StepBase` at 2658.** `hex`: the stack and the frame are off the executor's objects. -/
theorem DropAt.base {N : BitVec 64 → Prop} {t : Option GPowHdr} (K : KeptState σd tb tlsOff N t d) (hex : ∀ q, CodeByte S d q → ¬ InRegions execOnly.readOnly q) : StepBase S tb t σd d := by
  obtain ⟨hrsp, hrt, -, -, -, hF, -⟩ := packet_parts D
  refine K.base ⟨R.image.link, K.file, K.loader, K.image, ?_⟩ hrt D.late.state.eight hF.2.1 hex (DropAt.live_off_code D F)
  rw [hrsp]
  exact R.image.imageOffFrame

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.KeptState.base
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.DropAt.warm_off_code
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.DropAt.base
