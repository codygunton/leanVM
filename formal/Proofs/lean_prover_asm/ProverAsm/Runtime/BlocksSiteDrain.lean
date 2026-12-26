module

public import ProverAsm.Runtime.BlocksSite
public import ProverAsm.Runtime.ClaimIn

/-!
# The block dispatches on the machine

- `LocalClaims`: the claims of a job write their own bytes and leave there what their effect says, whatever blocks they allocate and
  free between (a `LocalJob`), and leave their worker's scratch alone;
- `LocalClaims.site`: a dispatch of such a job under the pool's one contract, from its opening to the end of the site's wait (`SiteEnd`);
- `blocks_site`: with the effect `blocksEff` it leaves the tasks' bytes (`BlocksPost`); `bufs_site`: the same over buffers
  (`BufsPost`);
- `run_site`, `fromCommitted_site`: the dispatches of the witness's `run` and `from_committed`.

A site shows `DispatchAt` of its call (its opening `QuietOpen` and its wait `QuietWait` are in it) and `LocalClaims` of its trampoline.
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open Classical

@[expose] public section

/-- What claim `c` leaves in memory `M`, from memory `d` at `drain`'s call: its bytes as its effect writes them, and no block. -/
def EffKept (W : Claim → BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (d : DataMem) (c : Claim) (bs : List (BitVec 64 × Nat))
    (M : DataMem) : Prop :=
  bs = [] ∧ ∀ q, W c q → M.get? q = (eff c d).get? q

/-- **The claims write only their own bytes `W c`**, as `eff c` does, beside blocks that they allocate and free, and read nothing
that another claim writes. They leave their worker's scratch alone; `A` says whether no call of theirs unmaps memory; claim `c`
runs in at most `N c` segments. -/
def LocalClaims [Host] (D : Disp) (A : Prop) (R W : Claim → BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (N : Claim → Nat) :
    Prop :=
  ∃ B, LocalJob D False A R W (EffKept W eff D.m.dmem) N B

/-- **Where a dispatch of such claims ends**: a stop, or the end `out` of the site's wait in a state of `I`, with what the claims left
(`LocalReal`) and `Post`, from the sequential view of the call of `drain` to the memory there. -/
def SiteEnd [Kraken.Labels] (D : Disp) (A : Prop) (W : Claim → BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (out : Int64)
    (I : MachineState → Prop) (Post : MachineData → MachineData → Prop) (st : MachineState) : Prop :=
  D.stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg D.m .rdi) j st.data.dmem) ∧
    (∃ γ, LocalReal D False A W (EffKept W eff D.m.dmem) γ st.data.dmem) ∧ Post D.m { D.m with dmem := st.data.dmem }

end

public section

/-- **Memory after such claims**: outside `drain`'s frame and what the pool's threads may write, the effects of the claims of a tiling, one
after the other; no byte is unmapped but of the memory the runtime may change. -/
theorem effKept_mem [Kraken.Labels] {D : Disp} {A : Prop} {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
    {γ : Ghost} {d : DataMem} (hc : Confined eff W R D.cell)
    (hap : ∀ c c', ClaimOf D.T D.job.tasks c → ClaimOf D.T D.job.tasks c' → RangesApart c c' → ∀ q, W c q →
      ¬ W c' q ∧ ¬ R c' q)
    (h : LocalReal D False A W (EffKept W eff D.m.dmem) γ d) :
    ∃ cs, Tiles D.T D.first D.job.tasks cs ∧
      (∀ q, ¬ DrainFrame D.S D.σ D.T D.lines D.m q → ¬ LateFree D.σ D.wp D.T D.tbs q →
        d.get? q = (runClaims eff cs D.m.dmem).get? q) ∧
      KeptOff (RtMem D.σ D.T D.lines D.m.dmem) D.m.dmem d := by
  obtain ⟨⟨cs, gs, lines', h1, h2, -, hU, -, -, -, hk, -, h7⟩, -⟩ := h
  obtain ⟨r1, r2⟩ := runClaims_local hc hap D.m.dmem cs h1.claimOf h1.pairwise D.m.dmem fun _ _ _ _ ↦ rfl
  refine ⟨cs, h1, fun q hq hl ↦ ?_, hk⟩
  by_cases hw : ∃ c ∈ cs, W c q
  · obtain ⟨c, hcs, hw⟩ := hw
    rw [r2 c hcs q hw]
    exact (h2 c hcs).1.2 q hw
  · rw [r1 q fun c hcs h ↦ hw ⟨c, hcs, h⟩]
    by_cases hs : ∃ w < D.T, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
    · obtain ⟨w, hwT, hs⟩ := hs
      exact (hU id).2 w hwT q hs
    refine h7 q ?_
    rintro ((h | h | h | h) | h | h | h)
    · exact hq (.inl h)
    · exact hq (.inr (.inl (.inl h)))
    · exact hq (.inr (.inl (.inr h)))
    · exact hl h
    · exact hq (.inr (.inr h))
    · exact hs h
    · exact hw h

/-- **A dispatch of such claims from the pool's one contract**, from the opening of the dispatch to the end of the site's wait. -/
theorem LocalClaims.site [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64}
    (hd : DrainSpecMachine rt S cell off) {σ : RtState} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData}
    {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    {A : Prop} {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {N : Claim → Nat}
    (hjob : ∀ stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
      LocalClaims (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) A R W
        eff N) :
    Eventually (step1 Host.exe)
      (SiteEnd (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) A W
        eff out I
        (fun _ _ ↦ True)) o := by
  have e := there_wp hA.there
  subst e
  obtain ⟨μ, hopen⟩ := hA.opened
  refine (hd T job 0 σ tbs lines (fun γ d ↦ LocalReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem)
    False A W (EffKept W eff m.dmem) γ d) slot out priv J₀ I stop μ _ o m hA.pre hA.cellEq hA.rtAt hA.tls hA.cells
    hA.loc hA.there hA.room hA.entry0 hA.exited0 hopen hA.quiet hA.stops fun stk mem P ↦ ⟨hA.slots stk mem, ?_⟩).mono fun st h ↦ h.imp_right ?_
  · obtain ⟨B, hB⟩ := hjob stk mem P
    exact LocalJob.dispatch (hA.entry stk mem) P hB
  · rintro ⟨hpc, hi, ⟨j, -, hw⟩, γ, hγ⟩
    exact ⟨hpc, hi, ⟨j, hw⟩, ⟨γ, hγ⟩, trivial⟩

variable {rg : Nat → List (BitVec 64 × Nat)} {I₀ : Type} {decode : DataMem → I₀} {val : I₀ → BitVec 64 → UInt8}

/-- **A block dispatch on the machine**: under the pool's contract, what the site shows of its call (`DispatchAt`) and the
trampoline's claims (`LocalClaims` with the effect `blocksEff`), the machine goes from the opening `o` of the dispatch to the end
of the site's wait, where the tasks' bytes are written (`BlocksPost`). -/
theorem blocks_site [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64}
    (hd : DrainSpecMachine rt S cell off) {σ : RtState} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData}
    {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    {Rd : BitVec 64 → Prop} (h : BlocksOk rg decode Rd cell) {A : Prop} {R : Claim → BitVec 64 → Prop} {N : Claim → Nat}
    (hjob : ∀ stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
      LocalClaims (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) A R (blocksW rg)
        (blocksEff rg decode val) N) :
    Eventually (step1 Host.exe)
      (SiteEnd (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) A (blocksW rg)
        (blocksEff rg decode val) out I
        (BlocksPost rg decode val job.tasks S (LateFree σ wp T tbs) σ T lines)) o := by
  have e := there_wp hA.there
  subst e
  refine (LocalClaims.site hd hA hjob).mono fun st h' ↦ h'.imp_right fun ⟨h1, h2, h3, ⟨γ, hγ⟩, _⟩ ↦ ⟨h1, h2, h3, ⟨γ, hγ⟩, ?_⟩
  obtain ⟨cs, ht, hmem, hk⟩ := effKept_mem (blocks_confined h) (fun c c' _ _ hra q hw ↦
    have hc : Concurrent ⟨c.start, c.stop, 0⟩ ⟨c'.start, c'.stop, 1⟩ := ⟨Nat.zero_ne_one, hra⟩
    ⟨fun hw' ↦ blocks_raceFree h _ _ hc q hw (.inr hw'), fun hr ↦ blocks_raceFree h _ _ hc q hw (.inl hr)⟩) hγ
  exact ⟨fun p hp hl ↦ (hmem p hp hl).trans (by rw [runClaims_blocks h ht, get?_blocksLoop h.ok]),
    ⟨fun _ _ ↦ rfl, hk⟩, hA.pre.2.2.2.2.2.2.2.2⟩

/-- **A block dispatch over buffers on the machine**: a job of `n` tasks, each buffer of at most `n` blocks, leaves every buffer
byte as `val x p`. -/
theorem bufs_site [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64}
    (hd : DrainSpecMachine rt S cell off) {σ : RtState} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData}
    {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    {bs : List Buf} (hb : BufsOk bs) {Rd : BitVec 64 → Prop} (hR : ∀ b ∈ bs, ∀ p, InRange b.base b.size p → ¬ Rd p)
    (hdec : ∀ d d', (∀ p, Rd p → d.get? p = d'.get? p) → decode d = decode d')
    (hcell : ∀ b ∈ bs, ∀ i < 8, ¬ InRange b.base b.size (cell + BitVec.ofNat 64 i))
    (hcellR : ∀ i < 8, ¬ Rd (cell + BitVec.ofNat 64 i)) (hn : ∀ b ∈ bs, b.G ≤ job.tasks)
    {A : Prop} {R : Claim → BitVec 64 → Prop} {N : Claim → Nat}
    (hjob : ∀ stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
      LocalClaims (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) A R (blocksW (bufsRanges bs))
        (blocksEff (bufsRanges bs) decode val) N) :
    Eventually (step1 Host.exe)
      (SiteEnd (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) A (blocksW (bufsRanges bs))
        (blocksEff (bufsRanges bs) decode val) out I
        (BufsPost bs decode val S (LateFree σ wp T tbs) σ T lines)) o := by
  refine (blocks_site hd hA (blocksOk_bufs hb hR hdec hcell hcellR) hjob).mono fun st h' ↦
    h'.imp_right fun ⟨h1, h2, h3, h4, hpost, hsv⟩ ↦ ⟨h1, h2, h3, h4, fun p hp hpH ↦ ?_, hsv⟩
  rw [hpost p hp hpH]
  by_cases hc : ∃ b ∈ bs, InRange b.base b.size p
  · rw [ite_eq_left ((bufs_cover hb hn).2 hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h' ↦ hc ((bufs_cover hb hn).1 h')), ite_eq_right hc]

/-- **`witness::run`'s dispatch**: a dispatch of `run`'s job of `nBlocks` tasks leaves every byte of the column's states (and of the
extent's blocks) as `val x p`, `x` the inputs at the start, and every other byte as it was, outside `drain`'s frame and what the
pool's threads may write. The hypotheses: the pool's contract, the site's `DispatchAt`, the buffers apart and within memory, the
inputs `Rd` apart from them, the written blocks at most `nBlocks`, and the trampoline's claims with the effect `blocksEff`
(`LocalClaims`; each task allocates and frees). -/
theorem run_site [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {cell wp : BitVec 64}
    (hd : DrainSpecMachine rt S cell off) {σ : RtState} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData}
    {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop} {data vt : BitVec 64} {col : BitVec 64} {slots nBlocks : Nat} {extent : Option (BitVec 64 × Nat)}
    (hA : DispatchAt rt S T tbs off (forEachJob runTrampoline data vt nBlocks) cell σ lines wp o m slot priv out J₀ I stop)
    (hb : BufsOk (runBufs col slots nBlocks extent)) (hw : ∀ e, extent = some e → e.2 ≤ nBlocks)
    {Rd : BitVec 64 → Prop} (hR : ∀ b ∈ runBufs col slots nBlocks extent, ∀ p, InRange b.base b.size p → ¬ Rd p)
    (hdec : ∀ d d', (∀ p, Rd p → d.get? p = d'.get? p) → decode d = decode d')
    (hcell : ∀ b ∈ runBufs col slots nBlocks extent, ∀ i < 8, ¬ InRange b.base b.size (cell + BitVec.ofNat 64 i))
    (hcellR : ∀ i < 8, ¬ Rd (cell + BitVec.ofNat 64 i))
    {A : Prop} {R : Claim → BitVec 64 → Prop} {N : Claim → Nat}
    (hjob : ∀ stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
      LocalClaims (dispOf rt S T tbs off (forEachJob runTrampoline data vt nBlocks) cell σ lines 0 m slot priv stop stk mem) A R (blocksW (bufsRanges (runBufs col slots nBlocks extent)))
        (blocksEff (bufsRanges (runBufs col slots nBlocks extent)) decode val) N) :
    Eventually (step1 Host.exe)
      (SiteEnd (dispOf rt S T tbs off (forEachJob runTrampoline data vt nBlocks) cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) A (blocksW (bufsRanges (runBufs col slots nBlocks extent)))
        (blocksEff (bufsRanges (runBufs col slots nBlocks extent)) decode val) out I
        (BufsPost (runBufs col slots nBlocks extent) decode val S (LateFree σ wp T tbs) σ T lines)) o := by
  refine bufs_site hd hA hb hR hdec hcell hcellR (fun b hb' ↦ ?_) hjob
  cases extent with
  | none =>
    simp only [runBufs, List.mem_singleton] at hb'
    subst hb'; exact Nat.le_refl _
  | some e =>
    simp only [runBufs, List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl
    · exact Nat.le_refl _
    · exact hw e rfl

/-- **`Witness::from_committed`'s dispatch**: a dispatch of its job of `written` tasks leaves every byte of the extent's blocks as
`val x p`, `x` the committed column's words at the start, and every other byte as it was, outside `drain`'s frame and what the
pool's threads may write (each task allocates and frees its inputs and its block's state). -/
theorem fromCommitted_site [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {cell wp : BitVec 64}
    (hd : DrainSpecMachine rt S cell off) {σ : RtState} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData}
    {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop} {data vt : BitVec 64} {ext : BitVec 64} {written : Nat}
    (hA : DispatchAt rt S T tbs off (forEachJob fromCommittedTrampoline data vt written) cell σ lines wp o m slot priv out J₀ I stop)
    (hb : BufsOk [extBuf ext written]) {Rd : BitVec 64 → Prop} (hR : ∀ p, InRange ext (extBuf ext written).size p → ¬ Rd p)
    (hdec : ∀ d d', (∀ p, Rd p → d.get? p = d'.get? p) → decode d = decode d')
    (hcell : ∀ i < 8, ¬ InRange ext (extBuf ext written).size (cell + BitVec.ofNat 64 i))
    (hcellR : ∀ i < 8, ¬ Rd (cell + BitVec.ofNat 64 i))
    {A : Prop} {R : Claim → BitVec 64 → Prop} {N : Claim → Nat}
    (hjob : ∀ stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
      LocalClaims (dispOf rt S T tbs off (forEachJob fromCommittedTrampoline data vt written) cell σ lines 0 m slot priv stop stk mem) A R (blocksW (bufsRanges [extBuf ext written]))
        (blocksEff (bufsRanges [extBuf ext written]) decode val) N) :
    Eventually (step1 Host.exe)
      (SiteEnd (dispOf rt S T tbs off (forEachJob fromCommittedTrampoline data vt written) cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) A (blocksW (bufsRanges [extBuf ext written]))
        (blocksEff (bufsRanges [extBuf ext written]) decode val) out I
        (BufsPost [extBuf ext written] decode val S (LateFree σ wp T tbs) σ T lines)) o := by
  refine bufs_site hd hA hb (fun b hb' ↦ ?_) hdec (fun b hb' ↦ ?_) hcellR (fun b hb' ↦ ?_) hjob
  all_goals (simp only [List.mem_singleton] at hb'; subst hb')
  · exact hR
  · exact hcell
  · exact Nat.le_refl _

#guard_axioms blocks_site

end

end ProverAsm.Runtime
