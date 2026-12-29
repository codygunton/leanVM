module

public import ProverAsm.Commit.X64.Ood.Entry.DropStep
import ProverAsm.Contract.Prove.ReadyState
import ProverAsm.Heavy

/-!
# What the drop of the trace leaves as it was

`drop_quiet_live` says that the call at 2656 is quiet for the state `lend σ bs`, in which the runtime already has the
blocks `bs` that the call frees. Here are its consequences for `σ` itself, for any such step (`Freed`):

- `Freed.same`, `Freed.byte`: a byte of data memory that is not the runtime's and in no block of `bs` stays so. Off the
  stack it keeps its value. A live block at the end that has the byte was live before.
- `Freed.block`: a live block that is not in `bs` and is off the stack stays live, with its bytes.
- `Freed.frame`, `Freed.word`, `Freed.vec`: the frame above the callees' return address.
- `Freed.rtPre`: the runtime's precondition.
- `Freed.tables`: `TABLES`, its state and its buffers.

Nothing here speaks of the pool or of the start of the build.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Contract.Layout (vecBlock TablesBuilt)
open ProverAsm.Contract.Prove.EntryImage (gPowBlocks_built gPowBlocks_none gPowBlocks_same gPowTables_same)
open ProverAsm.Transcript.X64Tier (inRange_add)

set_option Elab.async false

public section

/-- **A step that frees the live blocks `bs`**, from `m` with the runtime at `σ` to `m'` with the runtime at `σ'`: it is
quiet for the state in which the runtime already has them. -/
structure Freed [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (bs : List (BitVec 64 × Nat)) (m : MachineData)
    (σ' : RtState) (m' : MachineData) : Prop where
  quiet : Quiet (lendRt rt bs) S (lend σ bs) [] noVec m σ' m'
  liveApart : LiveApart σ m.dmem
  freed : ∀ b ∈ bs, b ∈ σ.live

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {bs : List (BitVec 64 × Nat)} {m m' : MachineData}
  {q : BitVec 64}

/-- **A byte that the step does not write.** -/
theorem Freed.same (h : Freed rt S σ bs m σ' m') (hm : (m.dmem.get? q).isSome) (ho : ¬ σ.own q)
    (hb : ¬ InRegions bs q) (hs : ¬ scratchRet m S q) : m'.dmem.get? q = m.dmem.get? q :=
  h.quiet.same q fun hx ↦ by
    rcases hx with (hx | hx) | hx | hx | ⟨_, hr, _⟩
    · exact ho hx
    · exact hb hx
    · exact not_none_of_some hm hx
    · exact hs hx
    · cases hr

/-- **A byte of data memory that is not the runtime's and in no freed block** stays both. A live block at the end that
has it was live before. -/
theorem Freed.byte (h : Freed rt S σ bs m σ' m') (hm : (m.dmem.get? q).isSome) (ho : ¬ σ.own q)
    (hb : ¬ InRegions bs q) :
    (m'.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ ∀ b ∈ σ'.live, InRange b.1 b.2 q → b ∈ σ.live := by
  obtain ⟨h1, h2⟩ := h.quiet.byte (q := q) ⟨hm, fun hx ↦ hx.elim ho hb⟩
  exact ⟨h1.1, h1.2, fun b hl hq ↦ (h.quiet.newLive b hl).elim (fun hl ↦ (mem_lend.mp hl).1) fun hl ↦
    absurd ⟨b, hl, hq⟩ h2⟩

/-- A byte of a live block is data memory, not the runtime's, and in no other block of `bs`. -/
theorem Freed.live_byte (h : Freed rt S σ bs m σ' m') {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hn : b ∉ bs)
    (hq : InRange b.1 b.2 q) : (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InRegions bs q := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  exact ⟨(h.liveApart.2.2 b hb).1 i hi, h.liveApart.1 b hb i hi, fun ⟨c, hc, hx⟩ ↦
    live_not_both h.liveApart hb (h.freed c hc) (fun e ↦ hn (e ▸ hc)) hq hx⟩

/-- **A live block that the step does not free**, off the stack, stays live, with its bytes. -/
theorem Freed.block (h : Freed rt S σ bs m σ' m') {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hn : b ∉ bs)
    (hs : ∀ q, InRange b.1 b.2 q → ¬ scratchRet m S q) :
    b ∈ σ'.live ∧ ∀ q, InRange b.1 b.2 q → m'.dmem.get? q = m.dmem.get? q :=
  ⟨h.quiet.live b (mem_lend.mpr ⟨hb, hn⟩), fun q hq ↦ by
    obtain ⟨h1, h2, h3⟩ := h.live_byte hb hn hq
    exact h.same h1 h2 h3 (hs q hq)⟩

/-- **The runtime's precondition**, if its invariant holds at the end and the freed blocks are off the stack. -/
theorem Freed.rtPre (h : Freed rt S σ bs m σ' m') (hp : RtPre rt S σ m) (hi : rt.Inv σ' m'.dmem)
    (hs : ∀ q, InRegions bs q → ¬ scratchRet m S q) : RtPre rt S σ' m' := by
  obtain ⟨hstk, -, -, hno, -, hoff⟩ := hp
  have hst : ∀ q, scratchRet m S q → (m'.dmem.get? q).isSome ∧ ¬ σ'.own q := fun q hq ↦ by
    have hm : (m.dmem.get? q).isSome := by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact hstk.2.2 i hi
    obtain ⟨h1, h2, -⟩ := h.byte hm (hno q hq) fun hx ↦ hs q hx hq
    exact ⟨h1, h2⟩
  have hr := h.quiet.rsp
  refine ⟨⟨by rw [hr]; exact hstk.1, by rw [hr]; exact hstk.2.1, fun i hi ↦ ?_⟩, hi, h.quiet.liveApart, fun q hq ↦ ?_,
    h.quiet.got, fun l hl i hi hq ↦ hoff l hl i hi ?_⟩
  · rw [hr]
    exact (hst _ (inRange_add _ hi)).1
  · unfold scratchRet at hq
    rw [hr] at hq
    exact (hst q hq).2
  · unfold scratchRet at hq ⊢
    rwa [hr] at hq

/-! ## The frame -/

variable {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {rs ro : List (BitVec 64 × Nat)}

/-- **A byte of the frame above the callees' return address** is as before, and not the runtime's. -/
theorem Freed.frame (h : Freed rt S σ bs m σ' m') (hstk : StackOk m S) (hS : 8 ≤ S)
    (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) {k : Nat} (h1 : 8 ≤ k) (h2 : k < 2888) :
    m'.dmem.get? (frameAt m k) = m.dmem.get? (frameAt m k) ∧ (m'.dmem.get? (frameAt m k)).isSome ∧
      ¬ σ'.own (frameAt m k) := by
  have hnw : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hN : (frameAt m k).toNat = (rspOf m).toNat + k := toNat_add_ofNat _ _ (by omega)
  have hf : Fragment.InFrag m 2888 (frameAt m k) := by
    have h3 := inRange_add (Fragment.fragBase m) (show k + 8 < 2888 + 8 by omega)
    rwa [Fragment.fragBase_add m (by omega), Nat.add_sub_cancel] at h3
  have hm := hF.isSome hstk hS hf
  have ho := (hF.byte hf).1
  have hb : ¬ InRegions bs (frameAt m k) := fun ⟨b, hb, hx⟩ ↦
    Fragment.not_apart (h.liveApart.2.2 b (h.freed b hb)).2.1 hF.noWrap hx hf (hF.stackOffLive b (h.freed b hb))
  have hs : ¬ scratchRet m S (frameAt m k) := fun hx ↦ by
    have h4 := hstk.1
    have e1 := Fragment.sub_toNat h4
    unfold scratchRet at hx
    rw [inRange_iff (by omega), e1, hN] at hx
    omega
  obtain ⟨h5, h6, -⟩ := h.byte hm ho hb
  exact ⟨h.same hm ho hb hs, h5, h6⟩

/-- `n` bytes of the frame read as before. -/
theorem Freed.wordOf (h : Freed rt S σ bs m σ' m') (hstk : StackOk m S) (hS : 8 ≤ S)
    (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) {k n : Nat} (h1 : 8 ≤ k) (h2 : k + n ≤ 2888) :
    ProverAsm.Runtime.wordOf m'.dmem (frameAt m k) n = ProverAsm.Runtime.wordOf m.dmem (frameAt m k) n :=
  ProverAsm.Runtime.wordOf_congr fun i hi ↦ by
    rw [show frameAt m k + BitVec.ofNat 64 i = frameAt m (k + i) from addr_add _ _ _]
    exact (h.frame hstk hS hF (Nat.le_trans h1 (Nat.le_add_right k i)) (by omega)).1

/-- **A word of the frame.** -/
theorem Freed.word (h : Freed rt S σ bs m σ' m') (hstk : StackOk m S) (hS : 8 ≤ S)
    (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) {k : Nat} (h1 : 8 ≤ k) (h2 : k + 8 ≤ 2888) :
    frameWord m' k = frameWord m k := by
  show ProverAsm.Runtime.wordOf m'.dmem (off (rspOf m') k) 8 = _
  rw [h.quiet.rsp]
  exact h.wordOf hstk hS hF h1 h2

/-- **The block of a `Vec` in the frame.** -/
theorem Freed.vec (h : Freed rt S σ bs m σ' m') (hstk : StackOk m S) (hS : 8 ≤ S)
    (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro) {k e : Nat} (h1 : 8 ≤ k) (h2 : k + 16 ≤ 2888) :
    vecBlock m'.dmem (frameAt m k) e = vecBlock m.dmem (frameAt m k) e := by
  unfold vecBlock
  rw [show off (frameAt m k) 8 = frameAt m (k + 8) from addr_add _ _ _,
    h.wordOf hstk hS hF (Nat.le_trans h1 (Nat.le_add_right k 8)) (by omega), h.wordOf hstk hS hF h1 (by omega)]

/-! ## `TABLES` -/

/-- `TABLES`' buffers are live. -/
theorem gPowBlocks_live {d : DataMem} (h : GPowTablesAt σ d) : ∀ b ∈ gPowBlocks d, b ∈ σ.live := fun b hb ↦ by
  by_cases h0 : ProverAsm.Runtime.wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0
  · rcases h.2.2.2.2 with h3 | ⟨-, hv⟩
    · exact absurd (h3.2.symm.trans h0) (by decide)
    rw [gPowBlocks_built h0] at hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
    obtain ⟨buf, cap, hc, hp, -, -, hl, -⟩ := hv k (List.mem_range.mp hk)
    rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
    exact hl
  · rw [gPowBlocks_none h0] at hb
    cases hb

/-- **`TABLES` stays as it was**: its 56 bytes, its state, its buffers and their bytes. `hl`: its 56 bytes are in no
freed block. `hs`: they are off the stack. `hb`: so are its buffers, and the step does not free them. -/
theorem Freed.tables (h : Freed rt S σ bs m σ' m') (ht : GPowTablesAt σ m.dmem)
    (hl : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → ¬ InRegions bs q)
    (hs : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → ¬ scratchRet m S q)
    (hb : ∀ b ∈ gPowBlocks m.dmem, b ∉ bs ∧ ∀ q, InRange b.1 b.2 q → ¬ scratchRet m S q) :
    GPowTablesAt σ' m'.dmem ∧ gPowBlocks m'.dmem = gPowBlocks m.dmem ∧
      (TablesBuilt m.dmem → TablesBuilt m'.dmem) ∧
      ∀ q, InRegions ((addrOf gPowTablesLabel, 56) :: gPowBlocks m.dmem) q → m'.dmem.get? q = m.dmem.get? q := by
  have hin : ∀ i < 56, InRange (addrOf gPowTablesLabel) 56 (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi ↦
    inRange_add _ hi
  have hhead : ∀ i < 56, m'.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      m.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi ↦
    h.same (ht.2.1 i hi) (ht.1 i hi) (hl _ (hin i hi)) (hs _ (hin i hi))
  have hblk : ∀ b ∈ gPowBlocks m.dmem, b ∈ σ'.live ∧ ∀ q, InRange b.1 b.2 q → m'.dmem.get? q = m.dmem.get? q :=
    fun b hx ↦ h.block (gPowBlocks_live ht b hx) (hb b hx).1 (hb b hx).2
  have h1 : GPowTablesAt σ' m.dmem := by
    obtain ⟨h0, h2, h3, h4, h5⟩ := ht
    refine ⟨fun i hi ↦ (h.byte (h2 i hi) (h0 i hi) (hl _ (hin i hi))).2.1, h2, h3, h4, h5.imp_right ?_⟩
    refine fun ⟨h0, hv⟩ ↦ ⟨h0, fun k hk ↦ ?_⟩
    obtain ⟨buf, cap, hc, hp, hn, hle, -, hks⟩ := hv k hk
    refine ⟨buf, cap, hc, hp, hn, hle, (hblk _ ?_).1, hks⟩
    rw [gPowBlocks_built h0.2]
    refine List.mem_map.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
    rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  refine ⟨gPowTables_same h1 hhead fun q ⟨b, hx, hq⟩ ↦ (hblk b hx).2 q hq, gPowBlocks_same hhead, fun h0 ↦ ?_,
    fun q ⟨r, hr, hq⟩ ↦ ?_⟩
  · refine Eq.trans (ProverAsm.Runtime.wordOf_congr fun i hi ↦ ?_) h0
    rw [show addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i = addrOf gPowTablesLabel + BitVec.ofNat 64 (48 + i) from
      addr_add _ 48 i]
    exact hhead _ (by omega)
  · rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact hhead i hi
    · exact (hblk r hr).2 q hq

end

end

#guard_axioms Freed.byte
#guard_axioms Freed.block
#guard_axioms Freed.rtPre
#guard_axioms Freed.frame
#guard_axioms Freed.vec
#guard_axioms Freed.tables

end ProverAsm.Commit.X64.Ood.Entry
