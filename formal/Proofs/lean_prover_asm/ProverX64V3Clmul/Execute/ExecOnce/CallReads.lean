module

public import ProverX64V3Clmul.Execute.ExecOnce.CallRo
import ProverX64V3Clmul.Execute.ExecOnce.LoopMove
import ProverAsm.Heavy

/-!
# The walk's shared reads at 1229 (x86-64)

`eoReads c pb`: the bytes that the walk reads and does not write: the `Program` and its heap's blocks, the witness's
elements' blocks, the plan's words `8` to `80` in the frame, and the plan's buffers `pb`. `reads_call` is the clause
`reads` of `CallRest` for them: data memory, none of the runtime's, off the call's stack, not written by the run, no GOT
slot's byte, none of the read-only regions. `EntryReads`: what it asks of the entry. `eoReadsOf` and `EntryReadsOf` take
the witness's blocks as an argument.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.End (programBlocks elemsBlocks)
open ProverX64V3Clmul.Execute.SegRun (Fr walkResBytes runBytes)
open ProverX64V3Clmul.Execute.WalkMem (WalkW memBytes)

@[expose] public section

/-- **The caller's blocks the walk reads**: the program's and the witness's elements'. -/
def callerBlks (c : Call) : List Region :=
  programBlocks c.m0.dmem c.prog ++ elemsBlocks c.m0.dmem c.wit 0 c.n

/-- **The walk's shared reads**, the plan's buffers `pb`. -/
def eoReads (c : Call) (pb : List Region) (q : BitVec 64) : Prop :=
  InRange c.prog 216 q ∨ InRegions (callerBlks c) q ∨ InRange (c.fr.base + BitVec.ofNat 64 608) 72 q ∨ InRegions pb q

/-- **What the shared reads ask of the entry**: the caller's blocks live, none of them the lanes' buffers `L`; the
program's 216 bytes off the GOT slots, the read-only regions and `L`. -/
structure EntryReads [Host] (c : Call) (L : List Region) : Prop where
  live : ∀ b ∈ callerBlks c, b ∈ c.σ.live ∧ b ∉ L
  got : GotApart c.prog 216
  image : ∀ p, InRegions segRunImageRegions p → ¬ InRange c.prog 216 p
  lanes : ∀ b ∈ L, ∀ p, InRange c.prog 216 p → ¬ InRange b.1 b.2 p

/-! ## With the witness's blocks as an argument -/

/-- **The caller's blocks the walk reads**: the program's and the witness's `wb`. -/
def callerBlksOf (c : Call) (wb : List Region) : List Region := programBlocks c.m0.dmem c.prog ++ wb

/-- **The walk's shared reads**, the plan's buffers `pb`. -/
def eoReadsOf (c : Call) (wb pb : List Region) (q : BitVec 64) : Prop :=
  InRange c.prog 216 q ∨ InRegions (callerBlksOf c wb) q ∨ InRange (c.fr.base + BitVec.ofNat 64 608) 72 q ∨
    InRegions pb q

/-- **What the shared reads ask of the entry**: the caller's blocks live, none of them the lanes' buffers `L`; the
program's 216 bytes off the GOT slots, the read-only regions and `L`. -/
structure EntryReadsOf [Host] (c : Call) (wb L : List Region) : Prop where
  live : ∀ b ∈ callerBlksOf c wb, b ∈ c.σ.live ∧ b ∉ L
  got : GotApart c.prog 216
  image : ∀ p, InRegions segRunImageRegions p → ¬ InRange c.prog 216 p
  lanes : ∀ b ∈ L, ∀ p, InRange c.prog 216 p → ¬ InRange b.1 b.2 p

end

public section

/-- `eoReads` is the form with the elements' blocks at the entry. -/
theorem eoReads_eq (c : Call) (pb : List Region) :
    eoReads c pb = eoReadsOf c (elemsBlocks c.m0.dmem c.wit 0 c.n) pb := rfl

/-- `EntryReads` is the form with the elements' blocks at the entry. -/
theorem EntryReads.of [Host] {c : Call} {L : List Region} (h : EntryReads c L) :
    EntryReadsOf c (elemsBlocks c.m0.dmem c.wit 0 c.n) L := ⟨h.live, h.got, h.image, h.lanes⟩

/-- The program's bytes are among the shared reads. -/
theorem eoReads_program {c : Call} {pb : List Region} {q : BitVec 64} (h : ProgIn c q) : eoReads c pb q :=
  h.imp id fun ⟨b, hb, hq⟩ ↦ .inl ⟨b, List.mem_append_left _ hb, hq⟩

/-- The program's bytes are among the shared reads. -/
theorem eoReadsOf_program {c : Call} {wb pb : List Region} {q : BitVec 64} (h : ProgIn c q) :
    eoReadsOf c wb pb q :=
  h.imp id fun ⟨b, hb, hq⟩ ↦ .inl ⟨b, List.mem_append_left _ hb, hq⟩

variable [Host] {c : Call} {d0 d : MachineData} {σ' : RtState} {B F L wb pb : List Region}

omit [Host] in
/-- Two windows of the frame share no byte. -/
private theorem win_apart {o n o' n' : Nat} (h1 : o + n ≤ 2904) (h2 : o' + n' ≤ 2904)
    (hap : o + n ≤ o' ∨ o' + n' ≤ o) {p : BitVec 64} (hp : InRange (c.fr.base + BitVec.ofNat 64 o) n p) :
    ¬ InRange (c.fr.base + BitVec.ofNat 64 o') n' p := by
  intro hq
  obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hp
  obtain ⟨j, hj, e⟩ := SegRun.inRange_addr hq
  rw [addr_add, addr_add] at e
  have e' := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp e)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e'
  omega

omit [Host] in
/-- The plan's words lie in the frame. -/
private theorem frame_win {p : BitVec 64} (h : InRange (c.fr.base + BitVec.ofNat 64 608) 72 p) :
    InRange c.fr.base (frameSize + 8) p := by
  obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr h
  rw [addr_add]
  exact ProverAsm.Runtime.inRange_add (by show 608 + i < 2904; omega)

/-- A live block not the objects': data memory, none of the runtime's, off the call's stack, not written by the run,
off the GOT slots. -/
private theorem live_reads (he : Entry c) (hE : EntryLive c) (hrt : c.fr.RtNow σ' B d) (hd : SegIn c d0 d)
    (hb : CallBlks c B F L) {X : Region} (hX : X ∈ σ'.live) (hn : X ∉ F ++ L) {p : BitVec 64}
    (hp : InRange X.1 X.2 p) : (d.dmem.get? p).isSome ∧ ¬ σ'.own p ∧ ¬ scratchRet d c.S p ∧
      ¬ WalkW d (F ++ L) p ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := by
  have hm := hrt.at'.2.1.2.2 X hX
  obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hp
  refine ⟨hm.1 i hi, hrt.at'.2.1.1 X hX i hi, fun hs ↦ ?_, fun hw ↦ (wOwn_call he hE hrt hd hb _ hw).2.2 X hX hn hp,
    fun l hl j hj e ↦ hrt.at'.2.2.2.1 X hX l hl j hj (e ▸ hp)⟩
  exact Apart.not_inRange (live_stack he hE hrt hX) hm.2.1 (stack_noWrap he) hi (he.ok.scratch_sub hd.rsp hs)

/-- A block of the function's was not live at the entry. -/
theorem block_not_entry (he : Entry c) (hrt : c.fr.RtNow σ' B d) {X : Region} (hm : X ∈ B) : X ∉ c.σ.live := by
  intro hX
  obtain ⟨hmp, -, -, -, hpos, -⟩ := he.ok.2.2.1.2.2 X hX
  rcases hrt.heapish hm 0 hpos with h | h
  · exact he.ok.2.2.1.1 X hX 0 hpos h
  · have h1 := hmp 0 hpos
    have h2 : (c.m0.dmem.get? (X.1 + BitVec.ofNat 64 0)).isNone := h
    rw [Option.isNone_iff_eq_none.mp h2] at h1
    cases h1

/-- **The shared reads at the call**: `CallRest`'s clause `reads`. `hpb`: the plan's buffers are the function's blocks,
none of the objects'. -/
theorem reads_call (he : Entry c) (hE : EntryLive c) (hO : EntryRo c) (hQ : EntryReadsOf c wb L)
    (hrt : c.fr.RtNow σ' B d) (hd : SegIn c d0 d) (hb : CallBlks c B F L) (hpb : ∀ b ∈ pb, b ∈ B ∧ b ∉ F ++ L)
    {n : Nat} (hn : n = c.S) : ∀ p, eoReadsOf c wb pb p → (d.dmem.get? p).isSome ∧ ¬ σ'.own p ∧ ¬ scratchRet d n p ∧
      ¬ WalkW d (F ++ L) p ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i) ∧
      ¬ InRegions segRunImageRegions p := by
  subst hn
  -- A read-only region's byte is in no block that is live now.
  have hro : ∀ X ∈ σ'.live, ∀ p, InRange X.1 X.2 p → ¬ InRegions segRunImageRegions p := by
    rintro X hX p hp ⟨g, hg, hq⟩
    rcases (hrt.live X).mp hX with h | h
    · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hp
      obtain ⟨j, hj, e⟩ := SegRun.inRange_addr hq
      exact Fr.heapish_not_clean (hrt.heapish h i hi) (he.ok.clean_of_area (hO.area g hg)) hj e
    · exact hO.live p ⟨g, hg, hq⟩ X h hp
  have hF : ∀ X ∈ c.σ.live, X ∉ F := fun X hX hm ↦ block_not_entry he hrt (hb.sub X hm) hX
  rintro p (h | ⟨X, hX, h⟩ | h | ⟨X, hX, h⟩)
  · obtain ⟨i, hi, e⟩ := SegRun.inRange_addr h
    have hcl := he.ok.clean_of_area he.prog
    obtain ⟨-, -, h3⟩ := readOk_area he hd.rsp hd.keeps he.prog (Nat.le_refl _)
    refine ⟨e ▸ he.prog.mapped hd.keeps i hi, e ▸ Fr.not_own_clean hrt.own hcl hi, e ▸ (h3 i hi).2.1, fun hw ↦ ?_,
      fun l hl j hj e' ↦ hQ.got l hl j hj (e' ▸ h), fun hq ↦ hQ.image p hq h⟩
    rcases walkW_cases hd hw with hw | hw | ⟨b, hbm, hin⟩
    · exact frame_area he he.prog h hw
    · exact Apart.not_inRange he.args.2.2.2.1 he.prog.2.1 he.vec.2.1 hi (e ▸ hw)
    · rcases List.mem_append.mp hbm with hbm | hbm
      · obtain ⟨j, hj, e'⟩ := SegRun.inRange_addr hin
        exact Fr.heapish_not_clean (hrt.heapish (hb.sub b hbm) j hj) hcl hi (e'.symm.trans e)
      · exact hQ.lanes b hbm p h hin
  · obtain ⟨h1, h2⟩ := hQ.live X hX
    have hl := (hrt.live X).mpr (.inr h1)
    obtain ⟨a1, a2, a3, a4, a5⟩ := live_reads he hE hrt hd hb hl
      (fun hm ↦ (List.mem_append.mp hm).elim (hF X h1) h2) h
    exact ⟨a1, a2, a3, a4, a5, hro X hl p h⟩
  · obtain ⟨-, b2, b3, b4⟩ := win_safe he hrt hd.rsp hd.keeps (o := 608) (n := 72) (by decide) (by decide) (by decide)
    have h3 : ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := by
      intro l hl j hj e
      subst e
      exact b3 l hl j hj h
    refine ⟨?_, (b4 p h).1, (b4 p h).2, fun ⟨X, hX, hin⟩ ↦ ?_, h3, fun ⟨g, hg, hq⟩ ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr h
      exact b2 i hi
    · rcases List.mem_append.mp hX with hX | hX
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
        rw [hd.rdi, hd.rdx, hd.rcx, hd.r8] at hX
        rcases hX with rfl | rfl | rfl | rfl
        · exact win_apart (o' := 216) (n' := 104) (by decide) (by decide) (by decide) h hin
        · exact win_apart (o' := 1496) (n' := 768) (by decide) (by decide) (by decide) h hin
        · exact win_apart (o' := 808) (n' := 288) (by decide) (by decide) (by decide) h hin
        · exact frame_area he he.vec hin (frame_win h)
      · obtain ⟨g1, -, g3⟩ := live_call hrt hb X hX
        obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
        exact Apart.not_inRange (live_frame he hE hrt g1) g3 (frame_noWrap he) hi (frame_win h)
    · exact frame_area he (hO.area g hg) hq (frame_win h)
  · obtain ⟨h1, h2⟩ := hpb X hX
    have hl := (hrt.live X).mpr (.inl h1)
    obtain ⟨a1, a2, a3, a4, a5⟩ := live_reads he hE hrt hd hb hl h2 h
    exact ⟨a1, a2, a3, a4, a5, hro X hl p h⟩

#guard_axioms EntryReads.of
#guard_axioms reads_call

end

end ProverX64V3Clmul.Execute.ExecOnce
