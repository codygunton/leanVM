module

public import ProverX64V3Clmul.Execute.ExecOnce.Steps1
public import ProverX64V3Clmul.Execute.ExecOnce.Statics

/-!
# `execute_once` (x86-64): the entry's facts from the contract's precondition (part of the glue)

The glue from `ExecuteOncePre` (`ProverAsm/Contract/Prove/ExecuteOnce.lean`) to the facts the walk
takes (`Entry`, `Entry1`), for the pieces that have a source:

- `Entry1.of_program`: `Entry1` from the program's laws (`ProgramLaws`, of `PR.programAt`) and its
  live blocks: the ops' length at `16` (`VecIn`'s header) with `4 n` below `2^64` (the ops' buffer
  does not wrap), and the hint map's items at `96` with `32 h` at most `2^63 - 8` (the map's table is
  a live block, of fewer than `2^63` bytes: `LiveMapped`);
- `Entry.errBytes_of_statics`, `Entry.errAreas_of_statics`: `Entry.errBytes` and `Entry.errAreas`
  from `ExecOnceStatics` at the call's stack (the strings `ExecError::new` reads are among
  `segRunImageRegions`);
- `Entry.tmpl_of_statics`: `Entry.tmpl` from `ExecOnceStatics`' own read-only data (`ExecOnceRo`);
- `Entry.sites_of_program`: `Entry.sites`' first half, the sites (`ProgramIn`).

`Entry`'s other fields, with `c` the call `⟨rt, S - frameSize, σ, witness names, main_frame, m⟩`:
`ok`, `df`, `len` are `ExecuteOncePre`'s (`RtPre` at `S`, the flag, RCX); `align` is
`ProveFrame`'s first conjunct; `res`, `vec`, `prog`, `pub` follow from `CallerObjs` (mapped, not
wrapping, none of the runtime's, off `scratchRet m S`); `mf` from `ProgramIn`; `witNw`, `wit` and
`names` from `SliceAt`, `ElemIn` and `WitnessIn`'s blocks. These have no source in
`ExecuteOncePre` and stay open (producer: `execute_with`'s glue, from `prove`'s entry):
`resGot`/`vecGot` (the slot and the `Vec` apart from the GOT slots), `disj` (the four objects
pairwise apart) and `nameLen` (each witness name below `2^63` bytes: `ValidInput`'s encoding
bounds it by `nameBytes`' length, below `2^32`, through `Shim.start_okOr`'s `witness = x.adv.streams`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.End (ProgramIn ProgramLaws ProgramRepr HeapBlock)
open ProverX64V3Clmul.Execute.SegRun (Fr)

public section

/-! ## The program's lengths -/

/-- **`Entry1` from the program's laws**, the program's blocks live: a live block has fewer than
`2^63` bytes (`LiveMapped`), and the hint map's table has `33 h + 16` at least
(`ProgramLaws.hints`), so `32 h` passes `Layout::array`'s test. -/
theorem Entry1.of_program [Kraken.Labels] {PR : ProgramRepr} (L : ProgramLaws PR) {c : Call}
    {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}
    (hpa : PR.programAt c.m0.dmem c.prog p bl) (hok : c.fr.Ok) (hbl : ∀ b ∈ bl, b ∈ c.σ.live)
    (hnwa : NoWrap c.prog 216) : Entry1 c p.decoded.prog.length p.decoded.hints.length := by
  have hlm : LiveMapped c.σ c.m0.dmem := hok.2.2.1.2.2
  obtain ⟨⟨hv, hhdr, -, hnw, -⟩, ⟨ctrl, n, -, hh, -⟩, -⟩ :=
    L.program hpa hnwa fun b hb => (hlm b (hbl b hb)).2.1
  refine ⟨hhdr.2.2.1, ?_, hh, ?_⟩
  · unfold NoWrap at hnw
    rcases Nat.eq_zero_or_pos p.decoded.prog.length with h0 | h0
    · rw [h0]; simp
    · omega
  · by_cases h0 : p.decoded.hints = []
    · rw [h0]; simp
    · obtain ⟨b, hb, hle⟩ := L.hints hpa h0
      have hlt := (hlm b (hbl b hb)).2.2.2.1
      omega

/-! ## The strings `ExecError::new` reads, from the image's statics -/

theorem errConstRegions_sub [Kraken.Labels] {r : Region} (hr : r ∈ errConstRegions) :
    r ∈ segRunImageRegions := by
  unfold segRunImageRegions
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))

/-- `Entry.errBytes`. -/
theorem Entry.errBytes_of_statics [Host] {c : Call} {stk : Region} {objs : List Region}
    (h : ExecOnceStatics c.σ c.m0.dmem stk objs) : ErrBytesAt c.m0.dmem :=
  h.image.errBytes

/-- `Entry.errAreas`, from the statics at the contract's stack (`c.S + frameSize` bytes). -/
theorem Entry.errAreas_of_statics [Host] {c : Call} {objs : List Region}
    (h : ExecOnceStatics c.σ c.m0.dmem (stackRegion c.m0 (c.S + frameSize)) objs) :
    ∀ r ∈ errConstRegions, c.fr.Area r.1 r.2 := fun r hr => by
  have hs := errConstRegions_sub hr
  exact ⟨h.mapped r hs, h.noWrap r hs, Apart.symm' (h.offStack r hs),
    fun i hi => h.notOwned _ ⟨r, hs, inRange_of_lt (h.noWrap r hs) hi⟩⟩

/-- `Entry.tmpl`, from the statics' own read-only data at the contract's stack. -/
theorem Entry.tmpl_of_statics [Host] {c : Call} {objs : List Region}
    (h : ExecOnceStatics c.σ c.m0.dmem (stackRegion c.m0 (c.S + frameSize)) objs) :
    c.fr.Area (addrOf twiceTemplateLabel) twiceTemplateBytes.length ∧
      BytesAt c.m0.dmem (addrOf twiceTemplateLabel) twiceTemplateBytes := by
  have hr : (addrOf twiceTemplateLabel, twiceTemplateBytes.length) ∈ execOnceRoRegions :=
    List.mem_cons_self
  have hnw := h.ro.noWrap _ hr
  refine ⟨⟨fun i hi => ?_, hnw, Apart.symm' (h.ro.offStack _ hr),
    fun i hi => h.ro.notOwned _ ⟨_, hr, inRange_of_lt hnw hi⟩⟩, h.ro.tmpl⟩
  rw [h.ro.tmpl i hi]
  rfl

/-- `Entry.sites`' first half. -/
theorem Entry.sites_of_program [Kraken.Labels] {c : Call} {R : BitVec 64 → Prop}
    {p : ProverAsm.Model.Shim.Program} (hP : ProgramIn R c.m0.dmem c.prog p) :
    SegWalk.SitesAt c.m0.dmem c.prog ∧ ∀ q, SegWalk.sitesFoot c.m0.dmem c.prog q → R q :=
  ⟨hP.2.2.2.2.1, hP.2.2.2.2.2⟩

end

end ProverX64V3Clmul.Execute.ExecOnce
