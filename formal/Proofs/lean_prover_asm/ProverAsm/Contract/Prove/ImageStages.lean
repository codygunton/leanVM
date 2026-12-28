module

public import ProverAsm.Contract.Prove.ImageCommit
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Contract.Prove.TranscriptAnnounce
public import ProverAsm.Layout.X64.Build.Size.Spec
public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.Cfg.RtKeep
import ProverAsm.Heavy

/-!
# What each stage before the commitment keeps

`RunTo.seg` is a chain of `RunSeg`s, one for each stage of the run from Prove's entry to the commitment's start. Here
are the stages whose contract gives its piece. `Z` is the memory that the prover's own code writes (`CallZ`).

| stage | directives | theorem | what it asks besides the contract |
| --- | --- | --- | --- |
| `layout_of` and the `mu` check | 69 to 118 | `layoutOf_seg` | `NewLiveFrom`, `HoleKept` |
| `layout::build` | 118 to 2656 | `build_seg` | `HoleKept`; the pool's memory is `HeapByte`, the workers' lines
`SrcByte` |
| `drop_glue::<Trace>` | 2656 to 2657 | `dropTrace_seg` | nothing |
| `Witness::committed_size` | 2658 to 2950 | `size_seg` | nothing |
| the transcript's start | 2950 to 3267 | `start_seg` | `HoleKept` |

`RunSeg.of_same` is for code that calls no runtime, `RunSeg.of_post` for a call into the runtime, `RunSeg.of_at2` for a
state at a cut of a function's proof (`leanvm_prover_prove`, `cpu::prove`). `inTask_*`: the dispatcher's `IN_TASK` is
still clear after the last two stages.

**Open.** `NewLiveFrom`: a heap block that a call leaves live is one that was live, or its bytes were the runtime's,
unmapped or in a live block. `StartPostM`, `ExecuteWithPostM` and `LayoutOfFragOk` do not say it. `HoleKept`:
`StartPostM`, `ExecuteWithPostM`, `FragRt`, `BuildPost` and `AnnouncePost` do not say that the hole stays unmapped,
while each contract of the C library does.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions Scratches DispatchMem frameAt)
open ProverAsm.Contract.Layout

@[expose] public section

/-- **Where the live heap blocks after a call come from**: each was live, or its bytes are `SrcByte`s of the start. -/
def NewLiveFrom (σ : RtState) (m : MachineData) (σ' : RtState) : Prop :=
  ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ q, InRange b.1 b.2 q → SrcByte σ m q

section
variable {Z W : BitVec 64 → Prop} {σ σ' : RtState} {m m' : MachineData}

theorem NewLiveFrom.live (h : NewLiveFrom σ m σ') : ∀ b ∈ σ'.live, ∀ q, InRange b.1 b.2 q → SrcByte σ m q :=
  fun b hb q hq => (h b hb).elim (fun hl => .inr (.inr ⟨b, hl, hq⟩)) fun hn => hn q hq

/-- **Code that calls no runtime**, and writes only `W`, which is data memory. -/
theorem RunSeg.of_same (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem W)
    (hm : ∀ q, W q → (m.dmem.get? q).isSome) (hW : ∀ q, W q → HeapByte Z σ m q) : RunSeg Z σ m σ m' where
  own _ h := .inl h
  live b hb _ h := .inr (.inr ⟨b, hb, h⟩)
  gone q hq := by
    by_cases h : (m.dmem.get? q).isSome
    · have := hk q h
      rw [Option.isNone_iff_eq_none.mp hq] at this
      cases this
    · exact .inr (.inl (by simpa using h))
  same := hs.mono hW
  hole q _ hq := by
    rw [hs q fun hx => by
      have := hm q hx
      rw [Option.isNone_iff_eq_none.mp hq] at this
      cases this]
    exact hq

/-- **What a piece's memory and ownership clauses give**, in the forms of the contracts. `W` is what
the piece gives the runtime. -/
theorem RunSeg.of_clauses {K : BitVec 64 → Prop} (hown : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone ∨ W q)
    (hlive : NewLiveFrom σ m σ') (hkept : KeptOff K m.dmem m'.dmem) (hK : ∀ q, K q → SrcByte σ m q)
    (hs : SameOutside m.dmem m'.dmem (HeapByte Z σ m)) (hW : ∀ q, W q → SrcByte σ m q) (hh : HoleKept m m') :
    RunSeg Z σ m σ' m' where
  own q hq := (hown q hq).elim .inl fun h => h.elim (fun h => .inr (.inl h)) (hW q)
  live := hlive.live
  gone q hq := by
    by_cases hx : K q
    · exact hK q hx
    · by_cases h : (m.dmem.get? q).isSome
      · have := hkept q hx h
        rw [Option.isNone_iff_eq_none.mp hq] at this
        cases this
      · exact .inr (.inl (by simpa using h))
  same := hs
  hole := hh
end

section
variable [Kraken.Labels] {Z : BitVec 64 → Prop} {rt : Runtime} {S : Nat} {σ σ' : RtState} {m m' : MachineData}

/-- **A call into the runtime** that gets the bytes `G` and may release `Rel`. -/
theorem RunSeg.of_post {G Rel : BitVec 64 → Prop} (h : RtPostRel rt S σ σ' G Rel m m')
    (hS : ∀ q, scratch m S q → Z q) (hG : ∀ q, G q → SrcByte σ m q) (hR : ∀ q, Rel q → SrcByte σ m q)
    (hl : NewLiveFrom σ m σ') (hh : HoleKept m m') : RunSeg Z σ m σ' m' := by
  obtain ⟨⟨-, hk⟩, -, -, hs, ho, -⟩ := h
  refine .of_clauses ho hl hk (fun q hq => hq.elim .inl (hR q)) (hs.mono fun q hq => ?_) hG hh
  rcases hq with hq | hq | hq | hq
  · exact .inl hq
  · exact .inr (.inr (.inr (hS q hq)))
  · exact (hG q hq).heap
  · exact .inr (.inl hq)

omit [Kraken.Labels] in
theorem mem_of_foldl_erase {α : Type} [BEq α] {a : α} : ∀ (bs l : List α), a ∈ bs.foldl List.erase l → a ∈ l
  | [], _, h => h
  | b :: bs, l, h => List.mem_of_mem_erase (mem_of_foldl_erase bs (l.erase b) h)

/-- **`drop_glue::<Trace>`** keeps what `RunSeg` asks: it frees blocks that were live. -/
theorem dropTrace_seg (hpre : DropTracePre rt S σ m) (h : DropTracePost rt S σ m m')
    (hS : ∀ q, scratch m S q → Z q) : ∃ σ', RunSeg Z σ m σ' m' ∧ m'.df = false ∧
      RtPostRel rt S σ σ' (InRegions (traceBlocks m.dmem (reg m .rdi)))
        (InRegions (traceBlocks m.dmem (reg m .rdi))) m m' := by
  obtain ⟨-, -, -, -, -, hbs⟩ := hpre
  obtain ⟨σ', hrt, hlive, hdf, hh⟩ := h
  have hB : ∀ q, InRegions (traceBlocks m.dmem (reg m .rdi)) q → SrcByte σ m q := fun q ⟨b, hb, hin⟩ =>
    .inr (.inr ⟨b, (hbs b hb).1, hin⟩)
  exact ⟨σ', .of_post hrt hS hB hB (fun b hb => .inl (mem_of_foldl_erase _ _ (hlive ▸ hb))) hh, hdf, hrt⟩

omit [Kraken.Labels] in
/-- **A state at a cut of a function's proof** (`At2`), the runtime from `σ` at the entry to `σ'`: from the cut's frame.
The cut's facts have `hown` (`CpuProve.RtAt`). They do not have `hl` and `hh`. -/
theorem RunSeg.of_at2 [Host] {k fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {c : NativeRustcX64.Sym.Cfg.Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : NativeRustcX64.Sym.Cfg.At2 k m fsz Out H c P g st (NativeRustcX64.Sym.Cfg.rtRel σ.own))
    (hown : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone) (hl : NewLiveFrom σ m σ') (hh : HoleKept m st.data)
    (hW : ∀ q, NativeRustcX64.Sym.Cfg.InLim (c.envAt k g st.data) c.dirty q ∨ H g q ∨ Out q → HeapByte Z σ m q) :
    RunSeg Z σ m σ' st.data where
  own q hq := (hown q hq).elim .inl fun h => .inr (.inl h)
  live := hl.live
  gone q hq := by
    rcases hA.kept.isNone hq with ⟨R, hR, hx⟩ | h
    · rcases NativeRustcX64.Sym.Cfg.rtRel_cases with h0 | h0 <;> rw [h0] at hR <;> cases hR
      exact .inl hx
    · exact .inr (.inl h)
  same := hA.frame.mono fun q hq => by
    rcases hq with hq | hq | hq | hq
    · exact hW q (.inl hq)
    · exact hW q (.inr (.inl hq))
    · exact hW q (.inr (.inr hq))
    · exact .inr (.inl hq)
  hole := hh

/-- **`layout_of` and the `mu` check** (`FragRt`, both exits), if the new live blocks have the place `NewLiveFrom`. It
gives the runtime nothing (`NoGift`). -/
theorem layoutOf_seg {W : BitVec 64 → Prop} (h : FragRt rt S σ σ' W m m') (hg : NoGift σ σ' m)
    (hS : ∀ q, scratch m S q → Z q) (hW : ∀ q, W q → Z q) (hl : NewLiveFrom σ m σ')
    (hh : HoleKept m m') : RunSeg Z σ m σ' m' := by
  obtain ⟨-, -, -, hk, -, hs⟩ := h
  refine .of_clauses (W := fun _ => False) (fun q hq => (hg q hq).imp_right .inl) hl hk (fun q hq => .inl hq)
    (hs.mono fun q hq => ?_) (fun q hq => hq.elim) hh
  rcases hq with hq | hq | hq | hq
  · exact .inl hq
  · exact .inr (.inr (.inr (hS q hq)))
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inr (hW q hq)))

/-- **The transcript's start** (`StartPost`), from 2950 to 3267: the one new live block is the proof's. -/
theorem start_seg {iv pi : LeanVM.Protocol.Digest256} {pv : ProverAsm.Statement.TranscriptTier.VecHdr}
    (h : ProverAsm.Contract.Transcript.StartPost rt S σ iv pi m m' σ' pv) (hS : ∀ q, scratch m S q → Z q)
    (hF : ∀ q, InRange (rspOf m) 2888 q → Z q) (hn : NoWrap (rspOf m) 2888) (hh : HoleKept m m') :
    RunSeg Z σ m σ' m' := by
  have hp := h.post
  refine .of_clauses (W := fun _ => False) (fun q hq => (hp.own q hq).imp_right .inl) (fun b hb => ?_) hp.kept
    (fun q hq => .inl hq) (hp.same.mono fun q hq => ?_) (fun q hq => hq.elim) hh
  · refine (hp.newLive b hb).imp_right fun hb q hq => ?_
    have he := (hp.block b hb) (q - b.1).toNat hq
    rw [show b.1 + BitVec.ofNat 64 (q - b.1).toNat = q by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at he
    exact he.elim .inl fun he => .inr (.inl he)
  · rcases hq with hq | hq | hq | ⟨r, hr, hq⟩
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inr (hS q hq)))
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      have hall : ∀ s ∈ ProverAsm.Contract.Transcript.initSlots ++ ProverAsm.Contract.Transcript.announceSlots,
          s.1 + s.2 ≤ 2888 := by decide
      have := hall s hs
      refine .inr (.inr (.inr (hF q ?_)))
      unfold NoWrap at hn
      have h1 : (frameAt m s.1).toNat = (rspOf m).toNat + s.1 := by
        show (rspOf m + BitVec.ofNat 64 s.1).toNat = _
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have : 0 < s.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
        omega
      simp only at hq
      rw [NativeRustcX64.Sym.inRange_iff (by omega), h1] at hq
      rw [NativeRustcX64.Sym.inRange_iff (by omega)]
      omega

/-- **`layout::build`**, from its contract. `hpool`: what a dispatch may write is `HeapByte` of the start. `hold`: the
workers' old lines are `SrcByte`. `hframe`, `hstat`: the frame's slots, the dispatcher's `IN_TASK` and `g_pow`'s table
are in `Z`. The blocks that the stage frees are live by `BuildPre`. -/
theorem build_seg {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} {loc : BuildLoc} {a : BuildArgs}
    (hlive : ∀ b ∈ a.taken, b ∈ σ.live) (hh : HoleKept m m') (h : BuildPostRt rt S σ T pool wp cell tb sc loc a m m')
    (hpool : ∀ q, DispatchMem S σ pool wp T sc m q → HeapByte Z σ m q)
    (hold : ∀ q, RtMem σ T sc.lines m.dmem q → SrcByte σ m q) (hframe : ∀ q, InRegions (loc.frame m) q → Z q)
    (hstat : ∀ q, InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨
      InRange (addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel) 56 q → Z q) :
    ∃ σ', RunSeg Z σ m σ' m' ∧ ∃ lines', ProverAsm.Statement.Commit.X64.DispatchRt rt σ σ' pool wp cell T sc a.taken
      lines' m m' := by
  obtain ⟨σ', _, _, -, -, -, -, ⟨lines', hrt, -⟩, hk, -, -, hs, -⟩ := h
  have hF : ∀ q, InRegions a.taken q → SrcByte σ m q := fun q ⟨b, hb, hin⟩ =>
    .inr (.inr ⟨b, hlive b hb, hin⟩)
  refine ⟨σ', ⟨⟨fun q hq => ?_, fun b hb q hq => ?_, fun q hq => ?_, hs.mono fun q hq => ?_⟩, hh⟩, lines', hrt⟩
  · rcases hrt.2.2.2.2.2.2.1 q hq with hq | hq | ⟨b, hb, hin⟩
    · exact .inl hq
    · exact .inr (.inl hq)
    · rcases List.mem_append.mp hb with hb | hb
      · exact hF q ⟨b, hb, hin⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        exact hold q (.inr (.inr ⟨i, List.mem_range.mp hi, hin⟩))
  · by_cases hbl : b ∈ σ.live
    · exact .inr (.inr ⟨b, hbl, hq⟩)
    · exact (hrt.2.2.2.2.2.1 b hb hbl q hq).elim (hold q) (hF q)
  · by_cases hx : (m.dmem.get? q).isSome
    · by_cases hr : RtMem σ T sc.lines m.dmem q ∨ InRegions a.taken q
      · exact hr.elim (hold q) (hF q)
      · have := hk q hr hx
        rw [Option.isNone_iff_eq_none.mp hq] at this
        cases this
    · exact .inr (.inl (by simpa using hx))
  · rcases hq with hq | hq | hq | hq | hq
    · exact hpool q hq
    · exact .inr (.inr (.inr (hstat q (.inl hq))))
    · exact .inr (.inr (.inr (hframe q hq)))
    · exact (hF q hq).heap
    · exact .inr (.inr (.inr (hstat q (.inr hq))))

end

section
variable {Z : BitVec 64 → Prop} {σ : RtState} {m d : MachineData}

/-- **`Witness::committed_size`** calls nothing, and writes 32 bytes of the frame. -/
theorem size_seg (h : ProverAsm.Layout.X64.Committed.Keep m d)
    (hm : ∀ q, InRange (frameAt m 192) 32 q → (m.dmem.get? q).isSome) (hZ : ∀ q, InRange (frameAt m 192) 32 q → Z q) :
    RunSeg Z σ m σ d :=
  .of_same h.saved.2 h.same hm fun q hq => .inr (.inr (.inr (hZ q hq)))

/-- The dispatcher's `IN_TASK` is as it was, if its byte is off the frame. -/
theorem inTask_size {it : BitVec 64} (h : ProverAsm.Layout.X64.Committed.Keep m d) (ht : WordAt m.dmem it 1 0)
    (hoff : ¬ InRange (frameAt m 192) 32 it) : WordAt d.dmem it 1 0 :=
  ht.of_sameOutside h.same fun i hi _ => by
    obtain rfl : i = 0 := by omega
    simpa using hoff

end

/-- The dispatcher's `IN_TASK` is as it was after `drop_glue::<Trace>`, if its byte is none of the runtime's, on no
stack of the call and in no block of the trace. -/
theorem inTask_drop [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {m m' : MachineData}
    {G Rel : BitVec 64 → Prop} {it : BitVec 64} (h : RtPostRel rt S σ σ' G Rel m m') (ht : WordAt m.dmem it 1 0)
    (hoff : ¬ σ.own it ∧ ¬ scratch m S it ∧ ¬ G it) : WordAt m'.dmem it 1 0 :=
  ht.of_sameOutside h.2.2.2.1 fun i hi hmap => by
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hmap ⊢
    rintro (hq | hq | hq | hq)
    · exact hoff.1 hq
    · exact hoff.2.1 hq
    · exact hoff.2.2 hq
    · rw [Option.isNone_iff_eq_none.mp hq] at hmap
      cases hmap

end

#guard_axioms RunSeg.of_post
#guard_axioms RunSeg.of_at2
#guard_axioms dropTrace_seg
#guard_axioms layoutOf_seg
#guard_axioms build_seg
#guard_axioms start_seg
#guard_axioms size_seg
#guard_axioms inTask_drop
#guard_axioms inTask_size

end ProverAsm.Contract.Prove.EntryImage
