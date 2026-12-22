module

public import ProverAsm.Whir.X64.Ring.Draw

/-!
# The ring switch's samples, step by step

The cut facts: `PD j` at `dC j`, the claims phase's facts (`PC`), the sponge after `j` draws at the
`ProverState`, nothing grounding, and challenges `0` to `j - 1` in ghosts `40 + 3 i` to `42 + 3 i`; `PR j` at
`rC j`, `PD (j + 1)` and the `ground`'s tag (ghost `90 + j`) `0`.

The samples write the frame below the slices' copy at `10280(%rsp)`, the sponge and the callees' stack, all of
which miss what `PC` holds (`PC.keep`), and none of the round constants (`rc_off`). `dC_call` is one sample's
`duplex`, for every `j`; `rC_step` its store and the next sample's entry.
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir
open ProverAsm.Commit.X64.Keep (inRange_add)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked
open Statement.TranscriptTier (FsAt RcAt rcSize duplexStack duplexed DuplexSpec DuplexPre)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **The facts at `dC j`**: `PC`; the sponge after `j` draws, nothing grounding; the challenges drawn. -/
def PD (rt : Runtime) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (sponge : Sponge) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PC rt σ0 T sc m0 sHat point g d ∧ FsAt d.dmem (openRingLoc.ps m0) (sampledN sponge j).2 ∧
    (sampledN sponge j).2.ground = none ∧ ∀ i < j, LimbsAt ((sampledN sponge j).1.getD i 0) g (40 + 3 * i)

/-- **The facts at `rC j`**: `PD (j + 1)`, the `ground`'s tag `0`. -/
def PR (rt : Runtime) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (sponge : Sponge) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PD rt σ0 T sc m0 sHat point sponge (j + 1) g d ∧ g (90 + j) = 0

omit [Kraken.Labels] in
/-- The challenges drawn before draw `n` are kept by it. -/
theorem getD_sampledN_succ (sp : Sponge) {n i : Nat} (hi : i < n) :
    (sampledN sp (n + 1)).1.getD i 0 = (sampledN sp n).1.getD i 0 := by
  rw [sampledN_succ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [length_sampledN]; exact hi)]

omit [Kraken.Labels] in
/-- The last challenge of `n + 1` draws. -/
theorem getD_sampledN_last (sp : Sponge) (n : Nat) :
    (sampledN sp (n + 1)).1.getD n 0 = (Statement.Transcript.sampled (sampledN sp n).2).1 := by
  rw [sampledN_succ, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [length_sampledN]),
    length_sampledN, Nat.sub_self]
  rfl

/-- `PC` with other ghosts from `40` on. -/
theorem PC.congr {rt : Runtime} {σ0 : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {sHat point : List E}
    {g g' : Nat → BitVec 64} {d : MachineData} (h : PC rt σ0 T sc m0 sHat point g d) (he : ∀ i < 40, g' i = g i) :
    PC rt σ0 T sc m0 sHat point g' d := by
  obtain ⟨⟨⟨⟨hdf, ⟨h18, h19, h20, h28, hj⟩, h0, hal, σ, hrt, hfr, hxs⟩, hcp⟩, hcase⟩, hst⟩ := h
  have e26 := he 26 (by decide)
  have e27 := he 27 (by decide)
  have hc : copyB point.length g' = copyB point.length g := by simp only [copyB, e27]
  refine ⟨⟨⟨⟨hdf, ⟨(he 18 (by decide)).trans h18, (he 19 (by decide)).trans h19, (he 20 (by decide)).trans h20,
    (he 28 (by decide)).trans h28, fun i hi => (he i ?_).trans (hj i hi)⟩, e26 ▸ h0, e26 ▸ hal, σ, hrt,
    e26 ▸ hfr, hc ▸ hxs⟩, hcp⟩, ?_⟩, e26 ▸ hst⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  · simp only [CopyAt, e26, e27]
    exact hcase

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex : BitVec 64} {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat}
  {point sHat : List E} {m0 : MachineData}

/-- **The `ProverState`'s sponge is apart from the frame**, its 240 bytes. -/
theorem ps_apart (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) :
    ((rspOf m0).toNat + 18008 ≤ (openRingLoc.ps m0).toNat ∨
      (openRingLoc.ps m0).toNat + 240 ≤ (rspOf m0).toNat - 8) ∧ (openRingLoc.ps m0).toNat + 240 ≤ 2 ^ 64 := by
  have hx : (openRingLoc.ps m0, proverStateBytes) ∈ openRingLoc.args b point sHat m0 ++ ringRodata :=
    List.mem_append_left _ (by simp [RingLoc.args])
  have h1 := arg_apart h hS hx (show 0 < proverStateBytes by decide)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := h
  have h2 := (hreg.1 _ ((List.mem_append.mp hx).elim
    (fun h => List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _))).1.1
  unfold NoWrap at h2
  simp only [proverStateBytes] at h1 h2
  omega

/-- **The round constants are off the frame, the sponge and the stack below the frame**, at the start. -/
theorem rc_apart (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) :
    ((rspOf m0).toNat + 18008 ≤ Statement.TranscriptTier.rcAddr.toNat ∨ Statement.TranscriptTier.rcAddr.toNat + 192 ≤ (rspOf m0).toNat - 8) ∧
      Apart Statement.TranscriptTier.rcAddr 192 (openRingLoc.ps m0) proverStateBytes ∧ Statement.TranscriptTier.rcAddr.toNat + 192 ≤ 2 ^ 64 ∧
      (Statement.TranscriptTier.rcAddr.toNat + 192 ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ Statement.TranscriptTier.rcAddr.toNat) := by
  have hro : ((Statement.TranscriptTier.rcAddr, rcSize) : BitVec 64 × Nat) ∈ ringRodata := List.mem_append_right _ (List.mem_singleton_self _)
  have h1 := arg_apart h hS (List.mem_append_right _ hro) (show 0 < rcSize by decide)
  obtain ⟨hRt, -, -, -, -, -, -, -, -, -, -, ⟨hreg, hpw⟩, -⟩ := h
  have hps : (openRingLoc.ps m0, proverStateBytes) ∈ openRingLoc.regions b point sHat m0 :=
    by simp [RingLoc.regions, RingLoc.args]
  have h2 := (hreg _ (List.mem_append_right _ hro)).1
  have h3 := (List.pairwise_append.mp hpw).2.2 _ hps _ hro
  obtain ⟨hnw, hap⟩ := h2
  unfold NoWrap at hnw
  unfold Apart at hap h3
  rw [Fragment.sub_toNat hRt.1.1] at hap
  simp only [rcSize] at h1 hnw hap h3
  refine ⟨h1, ?_, hnw, by omega⟩
  unfold Apart
  omega

/-- **A byte the samples may write**: of the frame below the slices' copy, of the sponge, or of the stack below
the frame. -/
def SampleW (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (InFrag m0 18008 a ∧ a.toNat < (rspOf m0).toNat + 10280) ∨ InRange (openRingLoc.ps m0) 240 a ∨
    InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) a

/-- **A block handed out along the fragment misses the samples' writes.** -/
theorem fresh_not_sampleW (hRt : RtPre rt S σ0 m0) {n : Nat} (hoff : RegionsOff σ0 S m0 (ringOut b n m0))
    {σ : RtState} {d : MachineData} {x : BitVec 64 × Nat} (h : FreshF σ0 σ m0 x d) {p : BitVec 64}
    (hp : InRange x.1 x.2 p) : ¬ SampleW S m0 p := by
  rintro (⟨hf, -⟩ | hs | hb)
  · exact fresh_not_out hoff h hp (inFrag_out hf)
  · exact fresh_not_out hoff h hp (inRegions_out ⟨(openRingLoc.ps m0, 240), by simp [ringRegions], hs⟩)
  · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange h.2.2.2.1 hp
    have hS0 := hRt.1.1
    have hsub := Fragment.sub_toNat hS0
    have hr : scratchRet m0 S (x.1 + BitVec.ofNat 64 i) := by
      unfold scratchRet
      rw [inRange_iff (by rw [hsub]; have := hRt.1.2.1; omega), hsub]
      rw [inRange_iff (x := rspOf m0 - BitVec.ofNat 64 S) (n := S - 8) (by rw [hsub]; omega), hsub] at hb
      omega
    rcases h.2.2.2.2 i hi with ho | hu
    · exact hRt.2.2.2.1 _ hr ho
    · unfold scratchRet at hr
      have hm := hRt.1.2.2
      rw [inRange_iff (by rw [hsub]; have := hRt.1.2.1; omega), hsub] at hr
      obtain ⟨j, hj, he⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := x.1 + BitVec.ofNat 64 i)
        (n := S + 8) (by rw [hsub]; omega) (by rw [hsub]; omega)
      have := hm j hj
      rw [← he] at this
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this

/-- **`PC` is kept by the samples' writes**: a change of memory in `SampleW` that keeps the runtime along the
fragment. -/
theorem PC.keep (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {g : Nat → BitVec 64}
    {d d' : MachineData} (hP : PC rt σ0 T sc m0 sHat point g d) (hdf : d'.df = false)
    (hs : SameOutside d.dmem d'.dmem (SampleW S m0))
    (hrtW : ∀ σ, RtF rt σ0 T sc m0 σ d → RtF rt σ0 T sc m0 σ d') : PC rt σ0 T sc m0 sHat point g d' := by
  have hpsA := ps_apart h hS
  obtain ⟨hRt, -, -, -, -, -, -, -, hlen, -, -, -, hF, -⟩ := h
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 _ m0 := hF
  obtain ⟨⟨⟨⟨-, hbase, h0, hal, σ1, hrt, hfr, hxs⟩, hcp⟩, hcase⟩, hst⟩ := hP
  have hrt' := hrtW σ1 hrt
  have hlenB : (sHat.flatMap E.toBytes).length = 1536 := by
    rw [ProverAsm.Bus.X64.LayoutTables.esBytes_length, hlen]
  have hR8 : 8 ≤ (rspOf m0).toNat := hF.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := hF.2.1
  refine ⟨⟨⟨⟨hdf, hbase, h0, hal, σ1, hrt', hfr.post hrt'.2.1 fun _ h => h,
    fun x hx => (hxs x hx).post hrt'.2.1 fun _ h => h⟩, fun i hi => (hs _ ?_).trans (hcp i hi)⟩,
    CopyAt.frame hcase fun hne h27 _ i hi => hs _ ?_⟩, fun i hi => (hs _ ?_).trans (hst i hi)⟩
  · have hi' : i < 1536 := hlenB ▸ hi
    have ha : (off (rspOf m0) 10280 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + 10280 + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rintro (⟨-, hlt⟩ | hps | hb)
    · omega
    · rw [inRange_iff hpsA.2, ha] at hps
      omega
    · have hS0 := hRt.1.1
      have hsub := Fragment.sub_toNat hS0
      rw [inRange_iff (x := rspOf m0 - BitVec.ofNat 64 S) (n := S - 8) (by rw [hsub]; omega), hsub, ha] at hb
      omega
  · exact fresh_not_sampleW hRt hoff (copy_fresh hxs hne h27)
      (inRange_add _ hi (by have := (copy_fresh hxs hne h27).2.2.2.1; unfold NoWrap at this; omega))
  · have hi' : i < 1536 := hlenB ▸ hi
    refine fresh_not_sampleW hRt hoff hfr (show InRange (g 26) 1560 _ from ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_add _ (by omega) (by have := hfr.2.2.2.1; unfold NoWrap at this; omega)

end

end

end ProverAsm.Whir.X64.Ring
