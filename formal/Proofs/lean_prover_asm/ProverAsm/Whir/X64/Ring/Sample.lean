module

public import ProverAsm.Whir.X64.Ring.Draw
public import ProverAsm.Transcript.X64Tier.Common
public import ProverAsm.Runtime.X64.CallRule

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
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked
open ProverAsm.Transcript.X64Tier (sampled_none sampledN_succ length_sampledN sampledN_ground sampledN_duplex
  LimbsAt limbsAt_of)
open Statement.TranscriptTier (FsAt RcAt rcSize duplexStack duplexed DuplexSpec DuplexPre)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **The facts at `dC j`**: `PC`; the sponge after `j` draws, nothing grounding; the challenges drawn; the round
constants. -/
def PD (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (sponge : Sponge) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PC rt σ0 sc m0 sHat point g d ∧ FsAt d.dmem (openRingLoc.ps m0) (sampledN sponge j).2 ∧
    (sampledN sponge j).2.ground = none ∧ (∀ i < j, LimbsAt ((sampledN sponge j).1.getD i 0) g (40 + 3 * i)) ∧
    RcAt d.dmem

/-- **The facts after the challenges' copy** (`cA`): `PC`; the sponge after the sixteen draws; their challenges
at `9888(%rsp)`. -/
def PA (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (sponge : Sponge) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PC rt σ0 sc m0 sHat point g d ∧ FsAt d.dmem (openRingLoc.ps m0) (sampledN sponge 16).2 ∧
    BytesAt d.dmem (off (rspOf m0) 9888) ((sampledN sponge 16).1.flatMap E.toBytes)

/-- **The facts at `rC j`**: `PD (j + 1)`, the `ground`'s tag `0`. -/
def PR (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (sponge : Sponge) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PD rt σ0 sc m0 sHat point sponge (j + 1) g d ∧ g (90 + j) = 0

omit [Kraken.Labels] in
/-- **Scalars' bytes**, scalar `j` at `a + 24 j`, are their concatenation at `a`. -/
theorem bytesAt_scalars {d : DataMem} :
    ∀ (L : List E) (a : BitVec 64), (∀ j (hj : j < L.length), BytesAt d (a + BitVec.ofNat 64 (24 * j)) L[j].toBytes) →
      BytesAt d a (L.flatMap E.toBytes)
  | [], _, _ => fun i hi => by simp at hi
  | x :: L, a, h => by
    have h0 := h 0 (by simp)
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    rw [List.flatMap_cons]
    refine ProverAsm.Transcript.X64Tier.BytesAt.append h0 ?_
    rw [NativeProver.Transcript.length_toBytes]
    refine bytesAt_scalars L _ fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show Statement.Transcript.scalarSize + 24 * j = 24 * (j + 1) by
      simp only [Statement.Transcript.scalarSize]; omega]
    exact h (j + 1) (by simp; omega)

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
theorem PC.congr {rt : Runtime} {σ0 : RtState} {sc : Scratches} {m0 : MachineData} {sHat point : List E}
    {g g' : Nat → BitVec 64} {d : MachineData} (h : PC rt σ0 sc m0 sHat point g d) (he : ∀ i < 40, g' i = g i) :
    PC rt σ0 sc m0 sHat point g' d := by
  obtain ⟨⟨⟨⟨hdf, ⟨h18, h19, h20, h28, hj⟩, h0, hal, σ, hgr, hrt, hfr, hxs⟩, hcp⟩, hcase⟩, hst⟩ := h
  have e26 := he 26 (by decide)
  have e27 := he 27 (by decide)
  have hc : copyB point.length g' = copyB point.length g := by simp only [copyB, e27]
  refine ⟨⟨⟨⟨hdf, ⟨(he 18 (by decide)).trans h18, (he 19 (by decide)).trans h19, (he 20 (by decide)).trans h20,
    (he 28 (by decide)).trans h28, fun i hi => (he i ?_).trans (hj i hi)⟩, e26 ▸ h0, e26 ▸ hal, σ, hgr, hrt,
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

/-- **The `ProverState`'s sponge is apart from the frame**, its 240 bytes, from the stack below the frame and
from the runtime's GOT slots. -/
theorem ps_apart (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) :
    ((rspOf m0).toNat + 18008 ≤ (openRingLoc.ps m0).toNat ∨
      (openRingLoc.ps m0).toNat + 240 ≤ (rspOf m0).toNat - 8) ∧ (openRingLoc.ps m0).toNat + 240 ≤ 2 ^ 64 ∧
      ((openRingLoc.ps m0).toNat + 240 ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ (openRingLoc.ps m0).toNat) ∧
      GotApart (openRingLoc.ps m0) 240 := by
  have hx : (openRingLoc.ps m0, proverStateBytes) ∈ openRingLoc.args b point sHat m0 ++ ringRodata :=
    List.mem_append_left _ (by simp [RingLoc.args])
  have h1 := arg_apart h hS hx (show 0 < proverStateBytes by decide)
  obtain ⟨hRt, -, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, -⟩ := h
  obtain ⟨⟨h2, h3⟩, -, h4⟩ := hreg.1 (openRingLoc.ps m0, proverStateBytes)
    (List.mem_append_left _ (by simp [RingLoc.args]))
  unfold NoWrap at h2
  unfold Apart at h3
  rw [Fragment.sub_toNat hRt.1.1] at h3
  simp only [proverStateBytes] at h1 h2 h3
  exact ⟨by omega, by omega, by omega,
    fun l hl i hi hin => h4 l hl i hi (ProverAsm.Transcript.X64Tier.InRange.mono hin
      (show 240 ≤ proverStateBytes by decide))⟩

/-- **The round constants are off the frame, the sponge and the stack below the frame**, at the start. -/
theorem rc_apart (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) :
    ((rspOf m0).toNat + 18008 ≤ Statement.TranscriptTier.rcAddr.toNat ∨ Statement.TranscriptTier.rcAddr.toNat + 192 ≤
      (rspOf m0).toNat - 8) ∧
      Apart Statement.TranscriptTier.rcAddr 192 (openRingLoc.ps m0) proverStateBytes ∧
          Statement.TranscriptTier.rcAddr.toNat + 192 ≤ 2 ^ 64 ∧
      (Statement.TranscriptTier.rcAddr.toNat + 192 ≤ (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤
        Statement.TranscriptTier.rcAddr.toNat) := by
  have hro : ((Statement.TranscriptTier.rcAddr, rcSize) : BitVec 64 × Nat) ∈ ringRodata := List.mem_append_right _
      (List.mem_singleton_self _)
  have h1 := arg_apart h hS (List.mem_append_right _ hro) (show 0 < rcSize by decide)
  obtain ⟨hRt, -, -, -, -, -, -, -, -, -, -, ⟨-, hro'⟩, -⟩ := h
  have hps : (openRingLoc.ps m0, proverStateBytes) ∈ openRingLoc.regions b point sHat m0 :=
    by simp [RingLoc.regions, RingLoc.args]
  have h2 := (hro' _ hro).1
  have h3 := (hro' _ hro).2 _ hps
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
    {d d' : MachineData} (hP : PC rt σ0 sc m0 sHat point g d) (hdf : d'.df = false)
    (hs : SameOutside d.dmem d'.dmem (SampleW S m0))
    (hrtW : ∀ σ, RtF rt σ0 0 sc m0 σ d → RtF rt σ0 0 sc m0 σ d') : PC rt σ0 sc m0 sHat point g d' := by
  have hpsA := ps_apart h hS
  obtain ⟨hRt, -, -, -, -, -, -, -, hlen, -, -, -, hF, -⟩ := h
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 _ m0 ringRodata := hF
  obtain ⟨⟨⟨⟨-, hbase, h0, hal, σ1, hgr, hrt, hfr, hxs⟩, hcp⟩, hcase⟩, hst⟩ := hP
  have hrt' := hrtW σ1 hrt
  have hlenB : (sHat.flatMap E.toBytes).length = 1536 := by
    rw [ProverAsm.Bus.X64.LayoutTables.esBytes_length, hlen]
  have hR8 : 8 ≤ (rspOf m0).toNat := hF.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := hF.2.1
  refine ⟨⟨⟨⟨hdf, hbase, h0, hal, σ1, hgr, hrt', hfr.post hrt'.2.1 fun _ h => h,
    fun x hx => (hxs x hx).post hrt'.2.1 fun _ h => h⟩, fun i hi => (hs _ ?_).trans (hcp i hi)⟩,
    CopyAt.frame hcase fun hne h27 _ i hi => hs _ ?_⟩, fun i hi => (hs _ ?_).trans (hst i hi)⟩
  · have hi' : i < 1536 := hlenB ▸ hi
    have ha : (off (rspOf m0) 10280 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + 10280 + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rintro (⟨-, hlt⟩ | hps | hb)
    · omega
    · rw [inRange_iff hpsA.2.1, ha] at hps
      omega
    · have hS0 := hRt.1.1
      have hsub := Fragment.sub_toNat hS0
      rw [inRange_iff (x := rspOf m0 - BitVec.ofNat 64 S) (n := S - 8) (by rw [hsub]; omega), hsub, ha] at hb
      omega
  · exact fresh_not_sampleW hRt hoff (copy_fresh hxs hne h27)
      (inRange_add hi)
  · have hi' : i < 1536 := hlenB ▸ hi
    refine fresh_not_sampleW hRt hoff hfr (show InRange (g 26) 1560 _ from ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_add (by omega)

/-- **The sponge's bytes are no frame bytes.** -/
theorem ps_not_frag (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) : ∀ i < 240, ¬ InFrag m0 18008 (openRingLoc.ps m0 + BitVec.ofNat 64 i) := fun i hi hf => by
  have hpsA := ps_apart h hS
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hF, -⟩ := h
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 _ m0 ringRodata := hF
  rw [hF.inFrag_iff, toNat_add_ofNat _ _ (by have := hpsA.2.1; omega)] at hf
  have := hpsA.1
  omega

/-- **The round constants miss the frame, the sponge and the stack below the frame.** -/
theorem rc_off (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) {p : BitVec 64} (hp : InRange Statement.TranscriptTier.rcAddr 192 p) :
    ¬ InFrag m0 18008 p ∧ ¬ InRange (openRingLoc.ps m0) 240 p ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p := by
  obtain ⟨hF', hP, hN, hB⟩ := rc_apart h hS
  have hpsA := ps_apart h hS
  obtain ⟨hRt, -, -, -, -, -, -, -, -, -, -, -, hF, -⟩ := h
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 _ m0 ringRodata := hF
  have hS0 := hRt.1.1
  have hsub := Fragment.sub_toNat hS0
  have hR8 : 8 ≤ (rspOf m0).toNat := hF.1
  rw [inRange_iff hN] at hp
  unfold Apart at hP
  simp only [proverStateBytes] at hP
  refine ⟨fun hf => ?_, fun hq => ?_, fun hq => ?_⟩
  · rw [hF.inFrag_iff] at hf
    omega
  · rw [inRange_iff hpsA.2.1] at hq
    omega
  · rw [inRange_iff (x := rspOf m0 - BitVec.ofNat 64 S) (n := S - 8) (by rw [hsub]; omega), hsub] at hq
    omega

/-- **A write of the samples' walks** in a cut from `cN` on, to region 0 below `10288` or to the sponge
(region 4), is a frame byte below the slices' copy or a sponge byte. -/
theorem inLim_fp (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st (rtRel σ0.own)) (hrs : A.rs = rsB) (hbase : BaseR m0 g) {lim :
      List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 10288) ∨ (q.1 = 4 ∧ q.2.2 ≤ 240)) {d : MachineData} {a : BitVec 64}
    (ha : InLim (A.envAt k g d) lim a) :
    (InFrag m0 18008 a ∧ a.toNat < (rspOf m0).toNat + 10280) ∨ InRange (openRingLoc.ps m0) 240 a := by
  have hpsA := ps_apart h hS
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hF, -⟩ := h
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 _ m0 ringRodata := hF
  have hR8 : 8 ≤ (rspOf m0).toNat := hF.1
  obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := ha
  rcases hl q hq with ⟨h0, hle⟩ | ⟨h4, hle⟩
  · rw [h0, region0 hA (size := 18008) (by rw [hrs]; rfl) d, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [fragBase_toNat hR8] at h1 h2
    refine .inl ⟨?_, by omega⟩
    rw [hF.inFrag_iff]
    omega
  · have e : (A.envAt k g d).regions[4]? = some (openRingLoc.ps m0, 240) := by
      show (A.regions g)[4]? = _
      rw [region_lt5 (X := [(26, 1560)]) hrs (base17 hA) hbase (by decide)]
      rfl
    rw [h4, e, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact .inr ((inRange_iff hpsA.2.1).mpr ⟨by omega, by omega⟩)

/-- **A frame or sponge byte is none of the runtime's nor a GOT slot's**, at a runtime state owning only what the
start's owned or what was not data memory then. -/
theorem sampleW_rt (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {σ : RtState}
    (hσ : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a) {a : BitVec 64}
    (ha : InFrag m0 18008 a ∨ InRange (openRingLoc.ps m0) 240 a) :
    ¬ σ.own a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i := by
  have hpsA := ps_apart h hS
  obtain ⟨hRt, -, -, -, -, -, -, -, -, -, -, -, hF, -⟩ := h
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 _ m0 ringRodata := hF
  rcases ha with hf | hp
  · exact ⟨hF.not_own hRt.1 hS (X := fun _ => False) (fun _ h => h.elim)
      (fun a h => (hσ a h).elim .inl fun u => .inr (.inl u)) hf,
      fun l hl i hi he => hF.gotApart l hl i hi (he ▸ hf)⟩
  · have hin : InRegions (ringOut b point.length m0) a :=
      inRegions_out ⟨(openRingLoc.ps m0, 240), by simp [ringRegions], hp⟩
    obtain ⟨hno, hsome, -⟩ := hoff a hin
    refine ⟨fun ho => (hσ a ho).elim hno fun hu => ?_, fun l hl i hi he => hpsA.2.2.2 l hl i hi (he ▸ hp)⟩
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at hsome
    cases hsome

/-- `duplex`'s results' ghosts are past `40 + 3 j`: the others are the cut's. -/
theorem gC_resD_lt {j i : Nat} (hj : j < 16) (hi : i < 40 + 3 * j) (env : Env) (d : MachineData) :
    gC [] [] (resD j) env d i = env.vars i := by
  have h1 : (resD j).find? (fun q => q.2.2 == i) = none :=
    List.find?_eq_none.mpr fun q hq => by
      simp only [resD, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> intro h <;> simp only [beq_iff_eq] at h <;> omega
  simp only [gC, List.find?_nil, h1]
  rfl

/-- `duplex`'s challenge's limbs' ghosts: the words at `640(%rsp)`. -/
theorem gC_resD_limb {j t : Nat} (ht : t < 3) (env : Env) (d : MachineData) :
    gC [] [] (resD j) env d (40 + 3 * j + t) = word d.dmem (env.base 0 + BitVec.ofNat 64 (648 + 8 * t)) := by
  have f0 : ∀ u, 0 < u → (40 + 3 * j == 40 + 3 * j + u) = false := fun u hu => by
    simp only [beq_eq_false_iff_ne]; omega
  have f1 : (41 + 3 * j == 40 + 3 * j + 2) = false := by simp only [beq_eq_false_iff_ne]; omega
  have t1 : (41 + 3 * j == 40 + 3 * j + 1) = true := by simp only [beq_iff_eq]; omega
  have t2 : (42 + 3 * j == 40 + 3 * j + 2) = true := by simp only [beq_iff_eq]; omega
  match t, ht with
  | 0, _ => simp [gC, resD]
  | 1, _ => simp only [gC, resD, List.find?_nil, List.find?_cons, f0 1 (by decide), t1]
  | 2, _ => simp only [gC, resD, List.find?_nil, List.find?_cons, f0 2 (by decide), f1, t2]

/-- `duplex`'s tag's ghost: the sponge's first word. -/
theorem gC_resD_tag {j : Nat} (hj : j < 16) (env : Env) (d : MachineData) :
    gC [] [] (resD j) env d (90 + j) = word d.dmem (env.base 4 + BitVec.ofNat 64 0) := by
  have e1 : (40 + 3 * j == 90 + j) = false := by simp only [beq_eq_false_iff_ne]; omega
  have e2 : (41 + 3 * j == 90 + j) = false := by simp only [beq_eq_false_iff_ne]; omega
  have e3 : (42 + 3 * j == 90 + j) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp [gC, resD, List.find?, e1, e2, e3]

/-- **One sample's `duplex`**, from `dC j` to `rC j` with `duplexStack + 8 ≤ S` bytes of stack: its challenge at
`640(%rsp)` in ghosts `40 + 3 j` to `42 + 3 j`, the sponge after `j + 1` draws. -/
theorem dC_call (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hDS : duplexStack + 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) (hDup : DuplexSpec)
    {j : Nat} (hj : j < 16) {cs : List (SBool × Bool)} {S' : SState}
    (hw : run code jtS cutsS (dC j).i (dC j).S =
      some [⟨cs, S', .call Statement.TranscriptTier.duplexSym (rIdx j)⟩])
    (hok : dOk j S' = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) (dC j)
      (PD rt σ0 sc m0 sHat point sponge j) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0)
      (fun _ _ => False) (rC j) (PR rt σ0 sc m0 sHat point sponge j) g' st' (rtRel σ0.own)) st := by
  have hS8 : 8 ≤ S := by simp only [duplexStack] at hDS; omega
  have hpsA := ps_apart h hS8
  have hrcA := rc_apart h hS8
  obtain ⟨hRt, h16, -, -, -, -, -, -, -, -, -, -, hF, -⟩ := id h
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 _ m0 ringRodata := hF
  have hstk : StackOk m0 S := hRt.1
  have hS0 := hstk.1
  have hR8 : 8 ≤ (rspOf m0).toNat := hF.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := hF.2.1
  obtain ⟨hPC, hfs, hgr, hlimbs, hrc⟩ := hA.p
  obtain ⟨⟨⟨⟨hdf, hbase, -, -, σ1, -, hrt, hfresh, -⟩, -⟩, -⟩, -⟩ := hPC
  simp only [dOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hok, hcov⟩, hwr⟩, hrspS⟩, hrdiS⟩, hrsiS⟩ := hok
  have h17 : g 17 = fragBase m0 := base17 hA
  have hb0 : ((dC j).envAt k g st.data).base 0 = fragBase m0 := h17
  have hb4 : ((dC j).envAt k g st.data).base 4 = openRingLoc.ps m0 := hbase.2.2.2.1
  have hr4 : ((dC j).envAt k g st.data).regions[4]? = some (openRingLoc.ps m0, 240) := by
    show ((dC j).regions g)[4]? = _
    rw [region_lt5 (X := [(26, 1560)]) rfl h17 hbase (by decide)]
    rfl
  have hrcl : Statement.Keccak.rcBytes.length = 192 := by rfl
  refine At2.walk (cuts := cutsS) (jt := jtS) hp hA hw ⟨rfl, trivial⟩ ⟨fun st1 hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hrsp : rspOf st1.data = fragBase m0 := by
    have := hm.regs _ _ hrspS
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (BitVec.add_zero _)
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrt1 := RtF.walk hF hstk hS8 hA rfl hrt hm (by decide) hwr
  have hPc : RtPre rt duplexStack σ1 st1.data :=
    callee_rtPre_rt hRt hDS hrsp hk1 hrt1.1 hrt1.2.1 hrt1.2.2.1 hrt1.2.2.2.1
  have hrdi : reg st1.data .rdi = off (rspOf m0) 640 := by
    have := hm.regs _ _ hrdiS
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (Fragment.fragBase_add m0 (j := 648) (by omega))
  have hrsi : reg st1.data .rsi = openRingLoc.ps m0 := by
    have := hm.regs _ _ hrsiS
    simp only [Sym.eval] at this
    rw [hb4] at this
    exact this.trans (BitVec.add_zero _)
  -- the walk writes the return slot only
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InLim ((dC j).envAt k g st.data) [(0, 0, 8)]) :=
    hm.sameOutside_within hA.wf hwr
  have hW1 : ∀ a, InLim ((dC j).envAt k g st.data) [(0, 0, 8)] a → SampleW S m0 a := fun a ha =>
    (inLim_fp h hS8 hA rfl hbase (fun q hq => by
      rw [List.mem_singleton] at hq
      subst hq
      exact .inl ⟨rfl, by decide⟩) ha).imp_right .inl
  have hfr1 : ∀ a, InLim ((dC j).envAt k g st.data) [(0, 0, 8)] a → InFrag m0 18008 a := fun a hl =>
    inFrag_of_inLim (region0 hA (size := 18008) rfl st.data) hF.noWrap (by decide) hl
  have hps_nf := ps_not_frag h hS8
  have hfs1 : FsAt st1.data.dmem (openRingLoc.ps m0) (sampledN sponge j).2 :=
    ProverAsm.Transcript.X64Tier.FsAt.keep hfs hs1 fun i hi hl => hps_nf i hi (hfr1 _ hl)
  have hrcIn : ∀ i < 192, InRange Statement.TranscriptTier.rcAddr 192
      (Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) := fun i hi => inRange_add hi
  have hrc1 : RcAt st1.data.dmem := fun i hi =>
    (hs1 _ fun hl => (rc_off h hS8 (hrcIn i (hrcl ▸ hi))).1 (hfr1 _ hl)).trans (hrc i hi)
  -- `duplex`'s precondition
  have hpre : DuplexPre (sampledN sponge j).2 st1.data := by
    refine ⟨hm.df.trans hdf, hPc.1, hrc1, by rw [hrsi]; exact hfs1, ?_, ?_⟩
    · rw [hrdi]
      intro i hi
      exact hk1.getRt (hF.byte (hF.inFrag_slot (o := 640) (n := 24) (by omega) (inRange_add hi))).1
        ((hF.2.2.1.shift (o := 640) (n' := 24) (by omega)) i hi)
    · rw [hrdi, hrsi]
      have hstkN : (rspOf st1.data - BitVec.ofNat 64 duplexStack).toNat = (rspOf m0).toNat - 8 - 296 := by
        rw [hrsp, Fragment.sub_toNat (by rw [fragBase_toNat hR8]; simp only [duplexStack] at hDS ⊢; omega),
          fragBase_toNat hR8]
      have h640 : (off (rspOf m0) 640).toNat = (rspOf m0).toNat + 640 := toNat_add_ofNat _ _ (by omega)
      obtain ⟨hrcF, hrcP, hrcN, hrcB⟩ := hrcA
      obtain ⟨hpsF, hpsN, hpsB, -⟩ := hpsA
      unfold Apart at hrcP
      simp only [proverStateBytes] at hrcP
      simp only [duplexStack] at hDS
      refine ⟨fun r hr => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> unfold NoWrap
        · show (rspOf st1.data - BitVec.ofNat 64 duplexStack).toNat + (duplexStack + 8) ≤ _
          rw [hstkN]
          simp only [duplexStack]
          omega
        · exact hrcN
        · simp only [Statement.Transcript.stateSize]
          omega
        · rw [h640]
          simp only [Statement.Transcript.scalarSize]
          omega
      · simp only [Statement.TranscriptTier.stackRegion, Statement.Transcript.stateSize, rcSize,
          Statement.Transcript.scalarSize, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
        unfold Apart
        rw [hstkN, h640]
        simp only [duplexStack]
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega
  have hregs : ((dC j).envAt k g st.data).regions[0]? = some (fragBase m0, 18016) := region0 hA rfl st.data
  refine Eventually.mono (At2.call (B := rC j) (H' := fun _ _ => False)
    (P' := PR rt σ0 sc m0 sHat point sponge j) hA hm hpc (hDup (sampledN sponge j).2) hpre rfl (σ := [])
    (res := []) (resM := resD j) (p := 6) (lim := [(0, 0, 8)]) (clim := climD) (cp := [])
    (Rc := scratch st1.data duplexStack) hok ?_) fun st2 h => ⟨_, h⟩
  rintro st2 ⟨hbytes2, hfs2, hso2, hsv2, hdf2⟩
  rw [hrdi] at hbytes2
  rw [hrsi] at hfs2
  -- `duplex`'s writes: the sponge, the challenge's slot and its own stack
  have hW2 : ∀ a, (InRange (reg st1.data .rsi) Statement.Transcript.stateSize a ∨
      InRange (reg st1.data .rdi) Statement.Transcript.scalarSize a ∨ scratch st1.data duplexStack a) →
      (InRange (openRingLoc.ps m0) 240 a ∨ InRange (off (rspOf m0) 640) 24 a ∨ scratch st1.data duplexStack a) :=
    fun a ha => by rw [hrsi, hrdi] at ha; exact ha
  have h640in : ∀ a, InRange (off (rspOf m0) 640) 24 a → InFrag m0 18008 a ∧ a.toNat < (rspOf m0).toNat + 10280 ∧
      (rspOf m0).toNat + 640 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 664 := fun a ha => by
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at ha
    refine ⟨by rw [hF.inFrag_iff]; omega, by omega, by omega, by omega⟩
  have hcallW : ∀ a, (InRange (openRingLoc.ps m0) 240 a ∨ InRange (off (rspOf m0) 640) 24 a ∨
      scratch st1.data duplexStack a) → SampleW S m0 a := fun a ha => by
    rcases ha with ha | ha | ha
    · exact .inr (.inl ha)
    · exact .inl ⟨(h640in a ha).1, (h640in a ha).2.1⟩
    · exact .inr (.inr (callee_scratch hstk hDS hrsp ha).1)
  have hso2' : SameOutside st1.data.dmem st2.data.dmem (fun a => InRange (openRingLoc.ps m0) 240 a ∨
      InRange (off (rspOf m0) 640) 24 a ∨ scratch st1.data duplexStack a) := hso2.mono hW2
  have hsW : SameOutside st.data.dmem st2.data.dmem (SampleW S m0) := fun a ha =>
    (hso2' a fun h => ha (hcallW a h)).trans (hs1 a fun h => ha (hW1 a h))
  have hgr1 : (sampledN sponge (j + 1)).2.ground = none := sampledN_ground (.inr (Nat.succ_pos j))
  have hfs2' : FsAt st2.data.dmem (openRingLoc.ps m0) (sampledN sponge (j + 1)).2 := by
    rw [sampledN_duplex hgr]
    exact hfs2
  refine ⟨⟨hso2'.mono fun a ha => ?_, fun a ha => .inl (outO_below hoff (callee_scratch hstk hDS hrsp ha).1),
      fun r a n hr i hi hsc => (rsB_off hRt hDS hoff hA rfl hbase hrt1 hfresh hrsp r a n hr i hi).2 hsc,
      Kept.toRel hsv2.2, hsv2.1⟩,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (Nat.le_refl _), fun q hq => by simp [rC, dC] at hq,
    alignS_ok h16 hR8 hRnw ((gC_resD_lt hj (by omega) _ _).trans h17),
    fun a ha => .inl (covered_all (gC_gok [] [] (resD j) ((dC j).envAt k g st.data) st2.data) hcov
      (ha.resolve_right fun h => h)), ⟨⟨?_, hfs2', hgr1, fun i hi => ?_, fun i hi => ?_⟩, ?_⟩⟩
  · -- `duplex`'s writes in its ranges
    rcases ha with ha | ha | ha
    · rw [inRange_iff hpsA.2.1] at ha
      exact .inl ⟨(4, 0, 240), by simp [climD], _, _, hr4, by dsimp only; omega, by dsimp only; omega⟩
    · obtain ⟨-, -, h1, h2⟩ := h640in a ha
      exact .inl ⟨(0, 648, 672), by simp [climD], _, _, hregs, by dsimp only; rw [fragBase_toNat hR8]; omega,
        by dsimp only; rw [fragBase_toNat hR8]; omega⟩
    · exact .inr (.inl ha)
  · -- `PC`, kept and its ghosts the cut's
    refine (PC.keep h hS8 hoff ?_ hdf2 hsW fun σ hσ => ?_).congr fun i hi => (gC_resD_lt hj (by omega) _ _)
    · exact hA.p.1
    have hσ1 := RtF.walk hF hstk hS8 hA rfl hσ hm (by decide) hwr
    refine hσ1.upTo (callee_rtPre_rt hRt hDS hrsp hk1 hσ1.1 hσ1.2.1 hσ1.2.2.1 hσ1.2.2.2.1) hsv2.2
      (W := fun a => InRange (openRingLoc.ps m0) 240 a ∨ InRange (off (rspOf m0) 640) 24 a) (hso2'.mono fun a h =>
        h.elim (fun h => .inl (.inl h)) fun h => h.elim (fun h => .inl (.inr h)) .inr)
      fun a ha => sampleW_rt h hS8 hoff hσ1.2.2.2.1 (ha.elim .inr fun h => .inl (h640in a h).1)
  · -- the challenges
    by_cases hij : i < j
    · rw [getD_sampledN_succ _ hij]
      intro t ht u hu
      rw [show 40 + 3 * i + t = 40 + 3 * i + t from rfl, gC_resD_lt hj (by omega)]
      exact hlimbs i hij t ht u hu
    · obtain rfl : i = j := by omega
      rw [getD_sampledN_last, sampled_none hgr]
      refine limbsAt_of (d := st2.data.dmem) (a := off (rspOf m0) 640) (fun i hi => ?_) fun t ht => ?_
      · rw [hbytes2 i (by rw [NativeProver.Transcript.length_toBytes]; exact hi), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [NativeProver.Transcript.length_toBytes]; exact hi), Option.getD_some]
      · rw [gC_resD_limb ht, hb0, Fragment.fragBase_add m0 (by omega), off, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 3
        omega
  · -- the round constants
    refine (hso2' _ fun hw => ?_).trans (hrc1 i hi)
    obtain ⟨hf, hq, hb⟩ := rc_off h hS8 (hrcIn i (hrcl ▸ hi))
    rcases hw with hw | hw | hw
    · exact hq hw
    · exact hf (h640in _ hw).1
    · exact hb (callee_scratch hstk hDS hrsp hw).1
  · -- the tag
    rw [gC_resD_tag hj, hb4, BitVec.add_zero]
    exact word_tag hfs2' hgr1

omit [Host] in
/-- A sponge with nothing grounding is itself with nothing grounding. -/
theorem sponge_none {s : Sponge} (h : s.ground = none) : ({ s with ground := none } : Sponge) = s := by
  obtain ⟨a, b, c⟩ := s
  cases h
  rfl

/-- **The `ground`'s tag cleared by a walk** (`tagOk`) that writes no other sponge byte but the tag's: a state of
`s` with nothing grounding. -/
theorem fsAt_tag {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st (rtRel σ0.own))
    (hr4 : (A.envAt k g st.data).regions[4]? = some (openRingLoc.ps m0, 240))
    {S' : SState} {d : MachineData}
    (hm : Match (A.envAt k g st.data) S' d) (htg : tagOk S' = true) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S' lim = true)
    (hl : ∀ i, 8 ≤ i → i < 240 → ¬ InLim (A.envAt k g st.data) lim (openRingLoc.ps m0 + BitVec.ofNat 64 i))
    {s : Sponge} (hfs : FsAt st.data.dmem (openRingLoc.ps m0) s) :
    FsAt d.dmem (openRingLoc.ps m0) { s with ground := none } := by
  simp only [tagOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at htg
  have hb := hm.bytesAt_write hr4 (o := 0) (n := 8) (by decide) (v := .lit 0) fun t ht => by
    rw [Nat.zero_add]
    exact htg t ht
  refine fsAt_untag hfs (fun i hi => ?_) fun i hi hi' => hm.sameOutside_within hA.wf hw _ (hl i hi hi')
  have := hb i (by simp only [List.length_map, List.length_range]; exact hi)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, List.getElem_map, List.getElem_range] at this
  rw [this]
  simp [Sym.eval, Sym.byteOf]

/-- **From sample `j`'s return to sample `j + 1`'s `duplex`** (`j < 15`): the tag cleared, challenge `j` stored at
`5248 + 24 j`. The walk's other leaf, a challenge grounding, is refuted by the tag `0`. -/
theorem rC_step (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS8 : 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {j : Nat} (hj : j < 15)
    {cs0 : List (SBool × Bool)} {S0 S1 : SState} {i1 : Nat}
    (hw : run code jtS cutsS (rC j).i (rC j).S =
      some [⟨cs0, S0, .at (dIdx (j + 1))⟩, ⟨[(.not (.cmp .eq .W64 (.var (90 + j)) (.lit 1)), false)], S1, .at i1⟩])
    (hok : rOk j S0 = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) (rC j)
      (PR rt σ0 sc m0 sHat point sponge j) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0)
      (fun _ _ => False) (dC (j + 1)) (PD rt σ0 sc m0 sHat point sponge (j + 1)) g' st' (rtRel σ0.own)) st := by
  have hpsA := ps_apart h hS8
  obtain ⟨hRt, h16, -, -, -, -, -, -, -, -, -, -, hF, -⟩ := id h
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 _ m0 ringRodata := hF
  have hR8 : 8 ≤ (rspOf m0).toNat := hF.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := hF.2.1
  obtain ⟨⟨hPC, hfs, hgr, hlimbs, hrc⟩, htag⟩ := hA.p
  have hbase : BaseR m0 g := hPC.1.1.1.2.1
  have hdf : st.data.df = false := hPC.1.1.1.1
  simp only [rOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hok, hcov⟩, hwr⟩, -⟩, htg⟩ := hok
  have h17 : g 17 = fragBase m0 := base17 hA
  have hr4 : ((rC j).envAt k g st.data).regions[4]? = some (openRingLoc.ps m0, 240) := by
    show ((rC j).regions g)[4]? = _
    rw [region_lt5 (X := [(26, 1560)]) rfl h17 hbase (by decide)]
    rfl
  have hrcl : Statement.Keccak.rcBytes.length = 192 := by rfl
  refine At2.walk (cuts := cutsS) (jt := jtS) hp hA hw ⟨trivial, trivial, trivial⟩
    ⟨fun st' hh => ?_, fun st' hh => ?_, trivial⟩
  · obtain ⟨hm, -, hpc⟩ := hh
    have hs := hm.sameOutside_within hA.wf hwr
    have hfp : ∀ a, InLim ((rC j).envAt k g st.data) (limR j) a →
        (InFrag m0 18008 a ∧ a.toNat < (rspOf m0).toNat + 10280) ∨ InRange (openRingLoc.ps m0) 240 a :=
      fun a ha => inLim_fp h hS8 hA rfl hbase (fun q hq => by
        simp only [limR, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact .inr ⟨rfl, by decide⟩
        · exact .inl ⟨rfl, by dsimp only; omega⟩) ha
    have hP : PD rt σ0 sc m0 sHat point sponge (j + 1) g st'.data := by
      refine ⟨PC.keep h hS8 hoff hPC (hm.df.trans hdf) (hs.mono fun a ha => (hfp a ha).imp_right .inl)
        fun σ hσ => hσ.frame (hm.kept_ro hA.wf) hs fun a ha =>
          sampleW_rt h hS8 hoff hσ.2.2.2.1 ((hfp a ha).imp_left And.left), ?_, hgr, hlimbs, fun i hi => ?_⟩
      · rw [← sponge_none hgr]
        refine fsAt_tag hA hr4 hm htg hwr (fun i hi hi' hl => ?_) hfs
        obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := hl
        simp only [limR, List.mem_cons, List.not_mem_nil, or_false] at hq
        rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
        rcases hq with rfl | rfl
        · rw [hr4, Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          dsimp only at h2
          omega
        · rw [region0 hA (size := 18008) rfl st.data, Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          dsimp only at h1 h2
          rw [fragBase_toNat hR8] at h1 h2
          have := hpsA.1
          omega
      · have hin : InRange Statement.TranscriptTier.rcAddr 192
            (Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) := inRange_add (hrcl ▸ hi)
        obtain ⟨hf, hq, -⟩ := rc_off h hS8 hin
        exact (hs _ fun hl => (hfp _ hl).elim (fun h => hf h.1) hq).trans (hrc i hi)
    exact .done _ ⟨_, hA.next (B := dC (j + 1)) hm hpc (σ := []) (p := 6) (lim := limR j) hok
      (fresh2_none (Nat.le_refl _)) (fun q hq => by simp [dC] at hq) (alignS_ok h16 hR8 hRnw h17)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) (fun h => h.elim))
      hP⟩
  · obtain ⟨-, hc, -⟩ := hh
    exfalso
    have h1 : (SBool.cmp .eq .W64 (.var (90 + j)) (.lit 1)).eval ((rC j).envAt k g st.data) = true := by
      have := hc.1
      simpa [SBool.eval] using this
    have := (ProverAsm.Bus.X64.LayoutTables.eq_test (.var (90 + j)) 1 h1).mp rfl
    rw [show (Sym.var (90 + j)).eval ((rC j).envAt k g st.data) = g (90 + j) from rfl, htag] at this
    exact absurd this (by decide)

/-- **The sponge and the round constants at the samples' entry** are the start's: the claims phase writes
neither. -/
theorem entry_mem (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS8 : 8 ≤ S) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cE P g st (rtRel σ0.own)) :
    FsAt st.data.dmem (openRingLoc.ps m0) sponge ∧ RcAt st.data.dmem := by
  have hps_nf := ps_not_frag h hS8
  have hpsA := ps_apart h hS8
  have hrcN := (rc_apart h hS8).2.2.1
  have hrcl : Statement.Keccak.rcBytes.length = 192 := by rfl
  obtain ⟨-, -, -, hrc0, -, -, hst0, -⟩ := id h
  have hfr : ∀ a, InLim (cE.envAt k g st.data) cE.dirty a → InFrag m0 18008 a := fun a hl =>
    dirty_inFrag hA (by decide) hl
  obtain ⟨B, hB, hat⟩ := hst0
  refine ⟨⟨B, hB, fun i hi => (hA.frame _ ?_).trans (hat i hi)⟩, fun i hi => (hA.frame _ ?_).trans (hrc0 i hi)⟩
  · have hi' : i < 240 := by rwa [NativeProver.Transcript.length_stateBytes hB] at hi
    rintro (hl | hH | hO | hU)
    · exact hps_nf i hi' (hfr _ hl)
    · exact hH
    · exact hO.2 (inRegions_out ⟨(openRingLoc.ps m0, 240), by simp [ringRegions], inRange_add hi'⟩)
    · unfold Unm at hU
      rw [hat i hi] at hU
      simp at hU
  · have hin : InRange Statement.TranscriptTier.rcAddr 192 (Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) :=
      inRange_add (hrcl ▸ hi)
    obtain ⟨hf, -, -⟩ := rc_off h hS8 hin
    rintro (hl | hH | hO | hU)
    · exact hf (hfr _ hl)
    · exact hH
    · exact hO.2 ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)), hin⟩
    · unfold Unm at hU
      rw [hrc0 i hi] at hU
      simp at hU

/-- **The samples' entry**: with nothing grounding, to the first sample's `duplex` (`dC 0`), the tag cleared; with
a grind's challenge grounding, it is challenge `0`, stored at `640(%rsp)` and `5248(%rsp)`, to `dC 1`. -/
theorem cE_step (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS8 : 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cE
      (PC rt σ0 sc m0 sHat point) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) (dC 0)
        (PD rt σ0 sc m0 sHat point sponge 0) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) (dC 1)
        (PD rt σ0 sc m0 sHat point sponge 1) g' st' (rtRel σ0.own)) st := by
  have hpsA := ps_apart h hS8
  obtain ⟨hfs, hrc⟩ := entry_mem h hS8 hA
  obtain ⟨hRt, h16, -, -, -, -, hst0, -, -, -, -, -, hF, -⟩ := id h
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 _ m0 ringRodata := hF
  have hR8 : 8 ≤ (rspOf m0).toNat := hF.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := hF.2.1
  have hPC := hA.p
  have hbase : BaseR m0 g := hPC.1.1.1.2.1
  have hdf : st.data.df = false := hPC.1.1.1.1
  obtain ⟨hok0, hcov0, hwr0, hok1, hcov1, hwr1, hch1, htg0, htg1⟩ := wE_ok
  have h17 : g 17 = fragBase m0 := base17 hA
  have hr4 : (cE.envAt k g st.data).regions[4]? = some (openRingLoc.ps m0, 240) := by
    show (cE.regions g)[4]? = _
    rw [region_lt5 (X := [(26, 1560)]) rfl h17 hbase (by decide)]
    rfl
  have h29 : g 29 = word m0.dmem (openRingLoc.ps m0) := hbase.2.2.2.2 29 (by simp)
  have hrcl : Statement.Keccak.rcBytes.length = 192 := by rfl
  have hrcN := (rc_apart h hS8).2.2.1
  -- a walk's writes in the frame below the slices' copy and the sponge keep `PC` and the round constants
  have keep : ∀ {lim : List (Nat × Nat × Nat)} {S' : SState} {d : MachineData},
      Match (cE.envAt k g st.data) S' d → writesWithin S' lim = true →
      (∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 10288) ∨ (q.1 = 4 ∧ q.2.2 ≤ 240)) →
      PC rt σ0 sc m0 sHat point g d ∧ RcAt d.dmem := fun {lim S' d} hm hwr hl => by
    have hs := hm.sameOutside_within hA.wf hwr
    have hfp := fun a (ha : InLim (cE.envAt k g st.data) lim a) => inLim_fp h hS8 hA rfl hbase hl ha
    refine ⟨PC.keep h hS8 hoff hPC (hm.df.trans hdf) (hs.mono fun a ha => (hfp a ha).imp_right .inl)
      fun σ hσ => hσ.frame (hm.kept_ro hA.wf) hs fun a ha =>
        sampleW_rt h hS8 hoff hσ.2.2.2.1 ((hfp a ha).imp_left And.left), fun i hi => ?_⟩
    obtain ⟨hf, hq, -⟩ := rc_off h hS8 (inRange_add (hrcl ▸ hi))
    exact (hs _ fun hl => (hfp _ hl).elim (fun h => hf h.1) hq).trans (hrc i hi)
  -- the sponge's bytes past the tag miss the walk's writes
  have hpast : ∀ {lim : List (Nat × Nat × Nat)}, (∀ q ∈ lim, q = (4, 0, 8) ∨ (q.1 = 0 ∧ q.2.2 ≤ 10288)) →
      ∀ i, 8 ≤ i → i < 240 → ¬ InLim (cE.envAt k g st.data) lim (openRingLoc.ps m0 + BitVec.ofNat 64 i) :=
    fun {lim} hl i hi hi' hin => by
      obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := hin
      rw [toNat_add_ofNat _ _ (by have := hpsA.2.1; omega)] at h1 h2
      rcases hl q hq with rfl | ⟨h0, hle⟩
      · rw [hr4, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        dsimp only at h2
        omega
      · rw [h0, region0 hA (size := 18008) rfl st.data, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        rw [fragBase_toNat hR8] at h1 h2
        have := hpsA.1
        omega
  refine At2.walk (cuts := cutsS) (jt := jtS) hp hA wE ⟨trivial, trivial, trivial⟩
    ⟨fun st' hh => ?_, fun st' hh => ?_, trivial⟩
  · -- nothing grounding: to `dC 0`
    obtain ⟨hm, hc, hpc⟩ := hh
    have hne : (SBool.cmp .eq .W64 (.var 29) (.lit 1)).eval (cE.envAt k g st.data) = false := by
      have := hc.1
      simpa [SBool.eval] using this
    cases hgs : sponge.ground with
    | some c =>
      exfalso
      have h1 : g 29 = BitVec.ofNat 64 1 := by rw [h29, (bytes_ground hst0 hgs).1]; rfl
      exact Bool.false_ne_true ((ProverAsm.Bus.X64.LayoutTables.eq_test (.var 29) 1 hne).mpr h1)
    | none =>
      obtain ⟨hPC', hrc'⟩ := keep hm hwr0 fun q hq => by
        rw [List.mem_singleton] at hq
        subst hq
        exact .inr ⟨rfl, by decide⟩
      refine .done _ (.inl ⟨_, hA.next (B := dC 0) hm hpc (σ := []) (p := 6) (lim := [(4, 0, 8)]) hok0
        (fresh2_none (by decide)) (fun q hq => by simp [dC] at hq) (alignS_ok h16 hR8 hRnw h17)
        (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov0 h)) (fun h => h.elim))
        ⟨hPC', ?_, hgs, fun i hi => absurd hi (Nat.not_lt_zero _), hrc'⟩⟩)
      show FsAt _ _ sponge
      rw [← sponge_none hgs]
      exact fsAt_tag hA hr4 hm htg0 hwr0 (hpast fun q hq => .inl (List.mem_singleton.mp hq)) hfs
  · -- a challenge grounding: it is challenge `0`, to `dC 1`
    obtain ⟨hm, hc, hpc⟩ := hh
    have heq : (SBool.cmp .eq .W64 (.var 29) (.lit 1)).eval (cE.envAt k g st.data) = true := by
      have := hc.1
      simpa [SBool.eval] using this
    have h1 : g 29 = BitVec.ofNat 64 1 := (ProverAsm.Bus.X64.LayoutTables.eq_test (.var 29) 1 heq).mp rfl
    cases hgs : sponge.ground with
    | none =>
      exfalso
      rw [h29, word_tag hst0 hgs] at h1
      exact absurd h1 (by decide)
    | some c =>
      have e1 : sampledN sponge 1 = ([c], { sponge with ground := none }) := by
        show ([(Statement.Transcript.sampled sponge).1], (Statement.Transcript.sampled sponge).2) = _
        rw [sampled_some hgs]
      have hl1 : ∀ q ∈ ([(4, 0, 8), (0, 648, 672), (0, 5256, 5280)] : List (Nat × Nat × Nat)),
          q = (4, 0, 8) ∨ (q.1 = 0 ∧ q.2.2 ≤ 10288) := fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr ⟨rfl, by decide⟩
        · exact .inr ⟨rfl, by decide⟩
      obtain ⟨hPC', hrc'⟩ := keep hm hwr1 fun q hq => (hl1 q hq).elim (fun e => .inr ⟨by rw [e], by rw [e]; decide⟩)
          .inl
      have hgl : ∀ i < 40, gOf [(40, .var 30), (41, .var 31), (42, .var 32)] (cE.envAt k g st.data) i = g i :=
        fun i hi => by
          have e : ∀ v, 40 ≤ v → (i == v) = false := fun v hv => by simp only [beq_eq_false_iff_ne]; omega
          simp only [gOf, sv, List.lookup, e 40 (by omega), e 41 (by omega), e 42 (by omega), Option.getD_none]
          rfl
      refine .done _ (.inr ⟨_, hA.next (B := dC 1) hm hpc (σ := [(40, .var 30), (41, .var 31), (42, .var 32)])
        (p := 6) (lim := [(4, 0, 8), (0, 648, 672), (0, 5256, 5280)]) hok1
        (fresh2_none (by decide)) (fun q hq => by simp [dC] at hq) (alignS_ok h16 hR8 hRnw ((hgl 17 (by decide)).trans
          h17))
        (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov1 h)) (fun h => h.elim))
        ⟨hPC'.congr hgl, ?_, by rw [e1], fun i hi => ?_, hrc'⟩⟩)
      · rw [e1]
        exact fsAt_tag hA hr4 hm htg1 hwr1 (hpast hl1) hfs
      · obtain rfl : i = 0 := by omega
        rw [e1]
        have hb := (bytes_ground hst0 hgs).2
        refine limbsAt_of (d := m0.dmem) (a := openRingLoc.ps m0 + BitVec.ofNat 64 8) (fun i hi => ?_) fun t ht => ?_
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hb i hi
        · have e : ∀ u, gOf [(40, .var 30), (41, .var 31), (42, .var 32)] (cE.envAt k g st.data) (40 + u) =
              g (30 + u) → u < 3 → g (30 + u) = word m0.dmem (off (openRingLoc.ps m0) (8 + 8 * u)) →
              gOf [(40, .var 30), (41, .var 31), (42, .var 32)] (cE.envAt k g st.data) (40 + 3 * 0 + u) =
                word m0.dmem (openRingLoc.ps m0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * u)) :=
            fun u h1 _ h2 => by rw [Nat.mul_zero, Nat.add_zero, h1, h2, off, BitVec.add_assoc, ← BitVec.ofNat_add]
          match t, ht with
          | 0, _ => exact e 0 rfl (by decide) (hbase.2.2.2.2 30 (by simp))
          | 1, _ => exact e 1 rfl (by decide) (hbase.2.2.2.2 31 (by simp))
          | 2, _ => exact e 2 rfl (by decide) (hbase.2.2.2.2 32 (by simp))

omit [Host] in
/-- **The samples' `duplex` walks**, each to its call with its edge check. -/
theorem wD_all : ∀ j < 16, ∃ (cs : List (SBool × Bool)) (S' : SState),
    run code jtS cutsS (dC j).i (dC j).S =
      some [⟨cs, S', .call Statement.TranscriptTier.duplexSym (rIdx j)⟩] ∧ dOk j S' = true
  | 0, _ => ⟨_, _, wD0, wD_ok.1⟩
  | 1, _ => ⟨_, _, wD1, wD_ok.2.1⟩
  | 2, _ => ⟨_, _, wD2, wD_ok.2.2.1⟩
  | 3, _ => ⟨_, _, wD3, wD_ok.2.2.2.1⟩
  | 4, _ => ⟨_, _, wD4, wD_ok.2.2.2.2.1⟩
  | 5, _ => ⟨_, _, wD5, wD_ok.2.2.2.2.2.1⟩
  | 6, _ => ⟨_, _, wD6, wD_ok.2.2.2.2.2.2.1⟩
  | 7, _ => ⟨_, _, wD7, wD_ok.2.2.2.2.2.2.2.1⟩
  | 8, _ => ⟨_, _, wD8, wD_ok.2.2.2.2.2.2.2.2.1⟩
  | 9, _ => ⟨_, _, wD9, wD_ok.2.2.2.2.2.2.2.2.2.1⟩
  | 10, _ => ⟨_, _, wD10, wD_ok.2.2.2.2.2.2.2.2.2.2.1⟩
  | 11, _ => ⟨_, _, wD11, wD_ok.2.2.2.2.2.2.2.2.2.2.2.1⟩
  | 12, _ => ⟨_, _, wD12, wD_ok.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  | 13, _ => ⟨_, _, wD13, wD_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  | 14, _ => ⟨_, _, wD14, wD_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  | 15, _ => ⟨_, _, wD15, wD_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  | _ + 16, h => absurd h (by omega)

omit [Host] in
/-- **The samples' return walks**, each to the next sample with its edge check, and to a grounding challenge. -/
theorem wR_all : ∀ j < 15, ∃ (cs0 : List (SBool × Bool)) (S0 S1 : SState) (i1 : Nat),
    run code jtS cutsS (rC j).i (rC j).S =
      some [⟨cs0, S0, .at (dIdx (j + 1))⟩, ⟨[(.not (.cmp .eq .W64 (.var (90 + j)) (.lit 1)), false)], S1, .at i1⟩] ∧
      rOk j S0 = true
  | 0, _ => ⟨_, _, _, _, wR0, wR_ok.1⟩
  | 1, _ => ⟨_, _, _, _, wR1, wR_ok.2.1⟩
  | 2, _ => ⟨_, _, _, _, wR2, wR_ok.2.2.1⟩
  | 3, _ => ⟨_, _, _, _, wR3, wR_ok.2.2.2.1⟩
  | 4, _ => ⟨_, _, _, _, wR4, wR_ok.2.2.2.2.1⟩
  | 5, _ => ⟨_, _, _, _, wR5, wR_ok.2.2.2.2.2.1⟩
  | 6, _ => ⟨_, _, _, _, wR6, wR_ok.2.2.2.2.2.2.1⟩
  | 7, _ => ⟨_, _, _, _, wR7, wR_ok.2.2.2.2.2.2.2.1⟩
  | 8, _ => ⟨_, _, _, _, wR8, wR_ok.2.2.2.2.2.2.2.2.1⟩
  | 9, _ => ⟨_, _, _, _, wR9, wR_ok.2.2.2.2.2.2.2.2.2.1⟩
  | 10, _ => ⟨_, _, _, _, wR10, wR_ok.2.2.2.2.2.2.2.2.2.2.1⟩
  | 11, _ => ⟨_, _, _, _, wR11, wR_ok.2.2.2.2.2.2.2.2.2.2.2.1⟩
  | 12, _ => ⟨_, _, _, _, wR12, wR_ok.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  | 13, _ => ⟨_, _, _, _, wR13, wR_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  | 14, _ => ⟨_, _, _, _, wR14, wR_ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  | _ + 15, h => absurd h (by omega)

/-- **From sample `15 - n`'s `duplex` to the last sample's return.** -/
theorem draws_from (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hDS : duplexStack + 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) (hDup : DuplexSpec) :
    ∀ n ≤ 15, ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) (dC (15 - n))
        (PD rt σ0 sc m0 sHat point sponge (15 - n)) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0)
        (fun _ _ => False) (rC 15) (PR rt σ0 sc m0 sHat point sponge 15) g' st' (rtRel σ0.own)) st
  | 0, _, _, _, hA => by
    obtain ⟨cs, S', hw, hok⟩ := wD_all 15 (by decide)
    exact dC_call hp h hDS hoff hDup (by decide) hw hok hA
  | n + 1, hn, _, _, hA => by
    have hS8 : 8 ≤ S := by simp only [duplexStack] at hDS; omega
    have hj : 15 - (n + 1) < 15 := by omega
    obtain ⟨cs, S', hw, hok⟩ := wD_all (15 - (n + 1)) (by omega)
    refine Eventually.bind (dC_call hp h hDS hoff hDup (by omega) hw hok hA) fun st1 ⟨g1, hA1⟩ => ?_
    obtain ⟨cs0, S0, S1, i1, hw', hok'⟩ := wR_all (15 - (n + 1)) hj
    refine Eventually.bind (rC_step hp h hS8 hoff hj hw' hok' hA1) fun st2 ⟨g2, hA2⟩ => ?_
    have e : 15 - (n + 1) + 1 = 15 - n := by omega
    rw [e] at hA2
    exact draws_from hp h hDS hoff hDup n (by omega) hA2

/-- **The samples**: from their entry, sixteen challenges drawn, to the last sample's return. -/
theorem draws (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hDS : duplexStack + 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) (hDup : DuplexSpec)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cE
      (PC rt σ0 sc m0 sHat point) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0)
      (fun _ _ => False) (rC 15) (PR rt σ0 sc m0 sHat point sponge 15) g' st' (rtRel σ0.own)) st := by
  have hS8 : 8 ≤ S := by simp only [duplexStack] at hDS; omega
  refine Eventually.bind (cE_step (sponge := sponge) hp h hS8 hoff hA) fun st1 h1 => ?_
  rcases h1 with ⟨g1, hA1⟩ | ⟨g1, hA1⟩
  · exact draws_from hp h hDS hoff hDup 15 (le_refl _) hA1
  · exact draws_from hp h hDS hoff hDup 14 (by decide) hA1

/-- **The sponge's bytes are off the stack below the frame.** -/
theorem ps_not_stack (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) : ∀ i < 240,
      ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) (openRingLoc.ps m0 + BitVec.ofNat 64 i) := fun i hi hb => by
  have hpsA := ps_apart h hS
  obtain ⟨hRt, -⟩ := h
  have hS0 := hRt.1.1
  have hsub := Fragment.sub_toNat hS0
  rw [inRange_iff (x := rspOf m0 - BitVec.ofNat 64 S) (n := S - 8) (by rw [hsub]; omega), hsub,
    toNat_add_ofNat _ _ (by have := hpsA.2.1; omega)] at hb
  have := hpsA.2.2.1
  omega

/-- **The challenges' copy**: `memcpy` of the sixteen challenges from `5248(%rsp)` to `9888(%rsp)`, from the last
sample's return to `cA` with `Sr + 8 ≤ S` bytes of stack. -/
theorem rC15_call (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hSr : Sr + 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) (hmc : MemcpySpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) (rC 15)
      (PR rt σ0 sc m0 sHat point sponge 15) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0)
      (fun _ _ => False) cA (PA rt σ0 sc m0 sHat point sponge) g' st' (rtRel σ0.own)) st := by
  have hS8 : 8 ≤ S := by omega
  have hpsA := ps_apart h hS8
  have hps_nf := ps_not_frag h hS8
  have hps_ns := ps_not_stack h hS8
  obtain ⟨hRt, h16, -, -, -, -, -, -, -, -, -, -, hF, -⟩ := id h
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 _ m0 ringRodata := hF
  have hstk : StackOk m0 S := hRt.1
  have hR8 : 8 ≤ (rspOf m0).toNat := hF.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := hF.2.1
  obtain ⟨⟨hPC, hfs, -, hlimbs, -⟩, -⟩ := hA.p
  obtain ⟨⟨⟨⟨hdf, hbase, -, -, σ1, -, hrt, hfresh, -⟩, -⟩, -⟩, -⟩ := hPC
  obtain ⟨hok, hcov, hwr, hrspS, hrdiS, hrsiS, hrdxS, hch⟩ := wR15_ok
  have h17 : g 17 = fragBase m0 := base17 hA
  have hb0 : ((rC 15).envAt k g st.data).base 0 = fragBase m0 := h17
  have hr0 := region0 hA (size := 18008) rfl st.data
  have hlenC : ((sampledN sponge 16).1.flatMap E.toBytes).length = 384 := by
    rw [ProverAsm.Bus.X64.LayoutTables.esBytes_length, length_sampledN]
  refine At2.walk (cuts := cutsS) (jt := jtS) hp hA wR15 ⟨rfl, trivial⟩ ⟨fun st1 hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hrsp : rspOf st1.data = fragBase m0 := by
    have := hm.regs _ _ hrspS
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (BitVec.add_zero _)
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrt1 := RtF.walk hF hstk hS8 hA rfl hrt hm (by decide) hwr
  have hPc : RtPre rt Sr σ1 st1.data := callee_rtPre_rt hRt hSr hrsp hk1 hrt1.1 hrt1.2.1 hrt1.2.2.1 hrt1.2.2.2.1
  have hrdi : reg st1.data .rdi = off (rspOf m0) 9888 := by
    have := hm.regs _ _ hrdiS
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (Fragment.fragBase_add m0 (j := 9896) (by omega))
  have hrsi : reg st1.data .rsi = off (rspOf m0) 5248 := by
    have := hm.regs _ _ hrsiS
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (Fragment.fragBase_add m0 (j := 5256) (by omega))
  have hrdx : (reg st1.data .rdx).toNat = 384 := by
    rw [show reg st1.data .rdx = _ from hm.regs _ _ hrdxS]
    rfl
  have hdN : (off (rspOf m0) 9888).toNat = (rspOf m0).toNat + 9888 := toNat_add_ofNat _ _ (by omega)
  have hsN : (off (rspOf m0) 5248).toNat = (rspOf m0).toNat + 5248 := toNat_add_ofNat _ _ (by omega)
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InLim ((rC 15).envAt k g st.data) limA) :=
    hm.sameOutside_within hA.wf hwr
  have hfp : ∀ a, InLim ((rC 15).envAt k g st.data) limA a →
      (InFrag m0 18008 a ∧ a.toNat < (rspOf m0).toNat + 10280) ∨ InRange (openRingLoc.ps m0) 240 a :=
    fun a ha => inLim_fp h hS8 hA rfl hbase (fun q hq => by
      simp only [limA, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl ⟨rfl, by decide⟩
      · exact .inl ⟨rfl, by decide⟩) ha
  -- the challenges at `5248(%rsp)`: the first fifteen the cut's words, the last the walk's
  have hcs : ∀ j < 16, BytesAt st1.data.dmem (off (rspOf m0) 5248 + BitVec.ofNat 64 (24 * j))
      ((sampledN sponge 16).1.getD j 0).toBytes := by
    intro j hj
    have hoff' : ∀ o, o + 24 ≤ 18008 → off (rspOf m0) 5248 + BitVec.ofNat 64 (24 * j) = off (rspOf m0) (5248 + 24 * j)
        :=
      fun _ _ => by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hoff' 0 (by omega)]
    by_cases h15 : j < 15
    · intro n hn
      have hn' : n < 24 := by rwa [NativeProver.Transcript.length_toBytes] at hn
      have hw : (⟨0, 5256 + 24 * j + 8 * (n / 8), 8, .var (40 + 3 * j + n / 8)⟩ : Write) ∈ (rC 15).words :=
        List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨j, List.mem_range.mpr h15, List.mem_map.mpr ⟨n / 8, List.mem_range.mpr (by omega), rfl⟩⟩)))
      have hk := hA.m.known _ hw (n % 8) (by show n % 8 < 8; omega)
      have e1 : ((rC 15).envAt k g st.data).base 0 + BitVec.ofNat 64 (5256 + 24 * j + 8 * (n / 8) + n % 8) =
          off (rspOf m0) (5248 + 24 * j) + BitVec.ofNat 64 n := by
        rw [hb0, Fragment.fragBase_add m0 (by omega), off, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 5256 + 24 * j + 8 * (n / 8) + n % 8 - 8 = 5248 + 24 * j + n by omega]
      have hnl : ¬ InLim ((rC 15).envAt k g st.data) limA (off (rspOf m0) (5248 + 24 * j) + BitVec.ofNat 64 n) :=
        fun hl => by
          obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := hl
          rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
            at h1 h2
          simp only [limA, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;>
          · rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb'
            obtain ⟨rfl, rfl⟩ := hb'
            dsimp only at h1 h2
            rw [fragBase_toNat hR8] at h1 h2
            omega
      rw [hs1 _ hnl, ← e1]
      refine hk.trans ?_
      rw [show (Sym.var (40 + 3 * j + n / 8)).eval ((rC 15).envAt k g st.data) = g (40 + 3 * j + n / 8) from rfl,
        hlimbs j (by omega) (n / 8) (by omega) (n % 8) (by omega), show 8 * (n / 8) + n % 8 = n by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
      rfl
    · obtain rfl : j = 15 := by omega
      have := bytesAt_of_limbs hm hr0 (o := 5616) (by decide) hch (x := (sampledN sponge 16).1.getD 15 0)
        (hlimbs 15 (by decide))
      rwa [Fragment.fragBase_add m0 (by decide)] at this
  have hsrc : BytesAt st1.data.dmem (off (rspOf m0) 5248) ((sampledN sponge 16).1.flatMap E.toBytes) :=
    bytesAt_scalars _ _ fun j hj => by
      have hj' : j < 16 := by rwa [length_sampledN] at hj
      have := hcs j hj'
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
  have hcopy : bytesOf st1.data.dmem (off (rspOf m0) 5248) 384 = (sampledN sponge 16).1.flatMap E.toBytes := by
    have := ProverAsm.Commit.X64.bytesOf_of_bytesAt hsrc
    rwa [hlenC] at this
  have hPm : MemcpyPre st1.data := by
    show StackOk st1.data 0 ∧ Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧
      Mapped st1.data.dmem (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧ NoWrap (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
    rw [hrdi, hrsi, hrdx, hrsp]
    refine ⟨ProverAsm.Runtime.LibcWitness.stackOk_zero hPc.1,
      fun i hi => hk1.getRt (hF.byte (hF.inFrag_slot (o := 9888) (n := 384) (by omega) (inRange_add hi))).1
        ((hF.2.2.1.shift (o := 9888) (n' := 384) (by omega)) i hi),
      fun i hi => hk1.getRt (hF.byte (hF.inFrag_slot (o := 5248) (n := 384) (by omega) (inRange_add hi))).1
        ((hF.2.2.1.shift (o := 5248) (n' := 384) (by omega)) i hi), ?_, ?_, ?_, ?_⟩
    · unfold NoWrap; rw [hdN]; omega
    · unfold NoWrap; rw [hsN]; omega
    · unfold Apart; rw [hdN, hsN]; omega
    · unfold Apart; rw [hdN, Fragment.fragBase_toNat hR8]; omega
  refine Eventually.mono (At2.call hA hm hpc hmc ⟨hPm, hPc.1, .of_rt (.of (by
      rw [hrsp, Fragment.fragBase_toNat hF.1]; have : (rspOf m0).toNat % 16 = 0 := h16; have := hF.1; omega) (hm.df.trans hdf)) hPc
      fun q hq => hF.not_own hstk hS8 (X := fun _ => False) (fun _ h => h.elim)
        (fun a h => (hrt1.2.2.2.1 a h).imp_right .inl) (hF.inFrag_slot (o := 9888) (n := 384) (by omega) (by rwa [hrdi, hrdx] at hq))⟩ rfl (σ := []) (res := [])
    (resM := []) (p := 6) (lim := limA) (clim := [(0, 9896, 10280)]) (cp := [])
    (Rc := fun a => False ∨ scratch st1.data Sr a) hok ?_) fun st2 h => ⟨_, h⟩
  rintro st2 ⟨⟨⟨d, ⟨-, hbytes, hsod, hsvd⟩, hsc⟩, hk2⟩, hdf2⟩
  simp only [hrdi, hrsi, hrdx, hcopy] at hbytes hsod
  have hsoS : SameOutside st1.data.dmem st2.data.dmem
      (fun a => InRange (off (rspOf m0) 9888) 384 a ∨ scratch st1.data Sr a) :=
    fun a ha => (hsc a fun h => ha (.inr h)).trans (hsod a fun h => ha (.inl h))
  have hdst : ∀ a, InRange (off (rspOf m0) 9888) 384 a → InFrag m0 18008 a ∧ a.toNat < (rspOf m0).toNat + 10280 :=
    fun a ha => by
      refine ⟨hF.inFrag_slot (o := 9888) (n := 384) (by omega) ha, ?_⟩
      rw [inRange_iff (by rw [hdN]; omega), hdN] at ha
      omega
  have hsW : SameOutside st.data.dmem st2.data.dmem (SampleW S m0) := fun a ha =>
    (hsoS a fun h => ha (h.elim (fun h => .inl (hdst a h)) fun h => .inr (.inr (callee_scratch hstk hSr hrsp
      h).1))).trans
      (hs1 a fun h => ha ((hfp a h).imp_right .inl))
  have hfs2 : FsAt st2.data.dmem (openRingLoc.ps m0) (sampledN sponge 16).2 :=
    ProverAsm.Transcript.X64Tier.FsAt.keep
      (ProverAsm.Transcript.X64Tier.FsAt.keep hfs hs1 fun i hi hl => (hfp _ hl).elim
        (fun h' => hps_nf i hi h'.1) fun h' => by
          have hi' : i < 240 := hi
          obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := hl
          simp only [limA, List.mem_cons, List.not_mem_nil, or_false] at hq
          rw [toNat_add_ofNat _ _ (by have := hpsA.2.1; omega)] at h1 h2
          rcases hq with rfl | rfl <;>
          · rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb'
            obtain ⟨rfl, rfl⟩ := hb'
            dsimp only at h1 h2
            rw [fragBase_toNat hR8] at h1 h2
            have := hpsA.1
            omega)
      hsoS fun i hi hw => hw.elim (fun h' => hps_nf i hi (hdst _ h').1)
        fun h' => hps_ns i hi (callee_scratch hstk hSr hrsp h').1
  refine ⟨(upTo_effOf (outO_below hoff) hstk hSr hrsp (fun r a n hr i hi => ⟨id, (rsB_off hRt hSr hoff hA rfl hbase
      hrt1 hfresh
      hrsp r a n hr i hi).2⟩) (X := fun _ => False) (W := InRange (off (rspOf m0) 9888) 384) (fun a ha => ?_)
          (fun _ h => h.elim)
      (hsoS.mono fun a h => h.elim .inl fun h => .inr (.inr h)) hk2 hsvd.1).toRel,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (Nat.le_refl _), fun q hq => by simp [cA, dC] at hq,
    alignS_ok h16 hR8 hRnw h17, fun a ha => .inl (covered_all (gC_gok [] [] [] ((rC 15).envAt k g st.data) st2.data)
      hcov (ha.resolve_right fun h => h)),
    ⟨PC.keep h hS8 hoff hA.p.1.1 hdf2 hsW fun σ hσ => ?_, hfs2,
      slot_call hF hstk hSr hrsp (W := fun _ => False) (by rw [hlenC]; decide) (fun _ _ h => h)
        (hsc.mono fun _ h => .inr h) hbytes⟩⟩
  · obtain ⟨x1, x2⟩ := (inRange_iff (by rw [hdN]; omega)).mp ha
    rw [hdN] at x1 x2
    refine ⟨(0, 9896, 10280), List.mem_singleton_self _, fragBase m0, _, hr0, ?_, ?_⟩ <;>
      dsimp only <;> rw [Fragment.fragBase_toNat hR8] <;> omega
  · have hσ1 := RtF.walk hF hstk hS8 hA rfl hσ hm (by decide) hwr
    exact hσ1.upTo (callee_rtPre_rt hRt hSr hrsp hk1 hσ1.1 hσ1.2.1 hσ1.2.2.1 hσ1.2.2.2.1) hk2 hsoS
      fun a ha => sampleW_rt h hS8 hoff hσ1.2.2.2.1 (.inl (hdst a ha).1)

end

end

end ProverAsm.Whir.X64.Ring
