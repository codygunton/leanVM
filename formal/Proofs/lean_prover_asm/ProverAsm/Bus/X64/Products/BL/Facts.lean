module

public import ProverAsm.Bus.X64.Products.R.Facts
public import ProverAsm.Bus.X64.Products.BL.Cuts

/-!
# `gkr::prove_products_with`: what `BL`'s cuts carry

- `PB t X`: what every cut of tree `t` carries, from its head on, in `R.PR`'s terms: `E`'s exit
  (`E.PBl`) but the `Leaves` of the trees before `t`, which their `build_layers` consumed, and the
  live blocks those take (`freedB`), with those trees' layers built (`LayersAt`, the `Vec`s at
  `672 + 24 t'`, ghosts `111 + 3 t'` on, as `build_layers` leaves them: `LayersOf`), the transcript
  as at the entry (`R.PsAt`), and the cut's own facts `X` at the runtime's state; `PsAt.ofPre`: the
  entry's transcript (`PsPre`) as `PsAt`; the runtime's part of it `RtB`, with `RtB.stack`; both for
  any state of the pool (`PBP`, `RtBP`: between a publication and its join, `PoolMid`), whose frame
  lemmas (`RtBP.frameF`, `PBP.frameF`, `RtBP.rtCallF`) take the pool's state after the change;
- writes into the heap: `RtW` (the bytes a write may change under `RtBP`: none of the runtime's, no
  GOT slot's, not the `ProverState`'s or the `Leaves`', in no live block `RtBP` reads, `RtRd`),
  `RtBP.frameW`, `PBP.frameW`, `PB.frameW`; `RtBP.rtW`: the stack's bytes, those off the heap and
  those of live blocks handed out during the call apart from `RtRd`'s are `RtW`'s;
- the levels' loop: `Built` (the layers up to a level in `layers`' block), `XSep` (`layers`' block
  and its layers' buffers apart from each other and from `RtRd`'s blocks), `XL` (at `c641`), `XN`
  (from `next`'s `malloc` on: the current level, `next`'s block `NextBlk`);
- `LvG t`: from `c339` on, ghosts 90 to 100 are tree `t`'s `Leaves`' words; `LvG.cap4`: the
  `fours`' capacity (ghost 93) is below `2^63`, so `stop536` refutes directive 536;
- `capS_toNat`: `next`'s capacity, `⌈(⌊|cur| / 4⌋ + tail) / 4⌉ · 4` (`and_mask`).
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64

@[expose] public section

/-- **The entry's transcript** (`PsPre`) is `PsAt` with no bytes sent. -/
theorem PsAt.ofPre [Kraken.Labels] {S : Nat} {σ0 : RtState} {m0 : MachineData} {T : Nat} {sc : Scratches}
    {a : ProductsArgs} {σ : RtState} {ps : BitVec 64} {d : MachineData} (h : PsPre σ ps a.ps d.dmem) :
    R.PsAt S σ0 m0 T sc a σ ps a.ps.sponge [] d :=
  ⟨a.ps.heap.proof, by rw [List.append_nil]; exact h.1, .inl rfl, h.2.2⟩

/-- **The proof's `Vec` header** (`240(ps)`: capacity, pointer) as at the entry: `build_layers` does
not grow the proof, so its block is the entry's (`PHdr.block`), live while `BL` allocates. -/
def PHdr (m0 : MachineData) (a : ProductsArgs) (d : MachineData) : Prop :=
  WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240) 8 a.ps.heap.proof.cap.toNat ∧
    WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240 + 8#64) 8 a.ps.heap.proof.ptr.toNat

/-- **The runtime's facts at a cut of `BL` for tree `t`**, the runtime at `σ`, the pool's state
`Pl` (`RtB`: ready now; between a dispatch's publication and its join, `PoolMid`): `RtAtM`, the live
blocks kept but those the call may take (`R.PR`'s), the later trees' `Leaves`' blocks live (`BL`
frees only tree `t`'s), the pool's state with the scratches' lines now
(`Pl`), the three clones done, the `Leaves` of the trees after `t` as at the entry and none of
their bytes the runtime's (a `free` of tree `t`'s `fours` or `sixteens` gives it only those), the
transcript as at the entry (`R.PsAt`), the layers of the trees before `t` (ghosts `111 + 3 t'` on:
cap, pointer, length) stored as `build_layers` leaves them (`LayersOf`). -/
structure RtBP [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (sc : Scratches) (a : ProductsArgs) (t : Nat) (Pl : RtState → DataMem → Prop) (σ : RtState)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d
  live : ∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live
  later : ∀ t' : Fin 3, t < t'.val → ∀ b ∈ (a.bufs t').blocks, b ∈ σ.live
  pool : Pl σ d.dmem
  clones : ∀ t' : Fin 3, E.CloneOk σ0 m0 σ d (g (E.blkG t')) (a.leaves t').ones
  leaves : ∀ t' : Fin 3, t < t'.val →
    LeavesAt d.dmem (off (reg m0 .rsi) (leavesBytes * t'.val)) (a.bufs t') (a.leaves t')
  own : ∀ t' : Fin 3, t < t'.val → ∀ x,
    InRegions (leavesFoot (off (reg m0 .rsi) (leavesBytes * t'.val)) (a.bufs t') (a.leaves t')) x → ¬σ.own x
  ps : R.PsAt S σ0 m0 T sc a σ (reg m0 .rdx) a.ps.sponge [] d
  phdr : PHdr m0 a d
  layers : ∀ t' : Fin 3, t'.val < t →
    ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g (111 + 3 * t'.val)) (g (112 + 3 * t'.val)) (g (113 + 3 * t'.val))
      ls ∧ LayersOf a.D (a.P t') ls

/-- **The workers' array as at the entry**: nothing writes it, so a worker's `Once` word and thread
read off it now are the entry's, and its parker word the entry's (`ParkerW`, outer memory). -/
def ArrKept (m0 : MachineData) (wp : BitVec 64) (T : Nat) (d : DataMem) : Prop :=
  ∀ q, InRange wp (workerBytes * T) q → d.get? q = m0.dmem.get? q

/-- **The pool ready now** (`PoolNow`), the workers' array as at the entry (`ArrKept`). -/
abbrev PoolNowA [Kraken.Labels] (σ0 : RtState) (m0 : MachineData) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (σ : RtState) (d : DataMem) : Prop :=
  PoolNow σ0 m0 σ T pool wp cell sc (freedB a) d ∧ ArrKept m0 wp T d

/-- **The runtime's facts at a cut of `BL`**, the pool ready now (`PoolNowA`): between two
dispatches. -/
abbrev RtB [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : ProductsArgs) (t : Nat) (σ : RtState)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RtBP rt S σ0 m0 T sc a t (PoolNowA σ0 m0 T pool wp cell sc a) σ g d

/-- **At a cut of `BL` for tree `t`**, the pool's state `Pl`, its own facts `X` at the runtime's
state: `Base`, the `Leaves`' ghosts, `D` below `64`, `IN_TASK`'s address (ghost `taskG`, its byte
the cut's region 24), and at some runtime state `σ` the runtime's facts (`RtBP`) and `X σ`. -/
structure PBP [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (t : Nat) (Pl : RtState → DataMem → Prop)
    (X : RtState → (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base m0 g d
  ones : OnesG a g
  D : (g 26).toNat = a.D
  D64 : a.D < 64
  task : g taskG = sc.tbs 0 + dtpoff
  rt : ∃ σ, RtBP rt S σ0 m0 T sc a t Pl σ g d ∧ X σ g d

/-- **At a cut of `BL` for tree `t`** between two dispatches (`PBP`, the pool ready now: `RtB`). -/
abbrev PB [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (t : Nat)
    (X : RtState → (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PBP rt S σ0 m0 T dtpoff sc a t (PoolNowA σ0 m0 T pool wp cell sc a) X g d

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- `ArrKept` across writes that miss `PoolReady`'s bytes. -/
theorem ArrKept.keep {d d' : DataMem} (h : ArrKept m0 wp T d) {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ q, R q → ¬PoolFoot T pool wp cell sc q) : ArrKept m0 wp T d' :=
  fun q hq => (hs q fun hr => hR q hr (.inr (.inl hq))).trans (h q hq)

/-- **The pool ready now with the array as at the entry, across writes** that miss `PoolReady`'s
bytes (`R.PoolNow.keep`, `ArrKept.keep`). -/
theorem PoolNowA.keep {σ : RtState} {d d' : DataMem} (h : PoolNowA σ0 m0 T pool wp cell sc a σ d) (hk : Kept d d')
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W) (hR : ∀ q, W q → ¬PoolFoot T pool wp cell sc q) :
    PoolNowA σ0 m0 T pool wp cell sc a σ d' :=
  ⟨R.PoolNow.keep h.1 hk hs hR, ArrKept.keep h.2 hs hR⟩

/-- **`PoolNowA` across a runtime call** (`PoolNow.rtCall`; the array off the call's footprint,
`foot_not_pool`, and the bytes it is given, `hGp`). -/
theorem PoolNowA.rtCall (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d1 d2 : MachineData} (hd : rspOf d1 = l - 8#64)
    {σ σ' : RtState} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1)
    (h : PoolNowA σ0 m0 T pool wp cell sc a σ d1.dmem)
    {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G d1 d2) {F : BitVec 64 × Nat → Prop}
    (hkl : ∀ b ∈ σ.live, F b → b ∈ σ'.live)
    (hFl : ∀ lines, PoolReady σ T pool wp cell { sc with lines := lines } d1.dmem → ∀ i < T,
      0 < (lines i).2 → F (lineBlock (lines i)))
    (hGp : ∀ x, G x → ¬PoolFoot T pool wp cell sc x) :
    PoolNowA σ0 m0 T pool wp cell sc a σ' d2.dmem := by
  obtain ⟨lines, hpr, -⟩ := h.1
  refine ⟨PoolNow.rtCall hpre hSr hl hd hrt h.1 hpost hkl hFl hGp, ArrKept.keep (pool := pool) (cell := cell) (sc := sc) h.2 hpost.2.2.2.1 fun q hx hf => ?_⟩
  rcases hx with hx | hx | hx | hx
  · exact foot_not_pool hpre hSr hl hd hrt hpr hf (.inl hx)
  · exact foot_not_pool hpre hSr hl hd hrt hpr hf (.inr (.inl hx))
  · exact hGp q hx hf
  · exact foot_not_pool hpre hSr hl hd hrt hpr hf (.inr (.inr hx))

/-! ### The proof's block -/

omit [Host] in
/-- **A header holding `PHdr`'s words** owns the entry's proof block. -/
theorem PHdr.block {d : MachineData} (h : PHdr m0 a d) {hv : TranscriptTier.VecHdr}
    (h0 : WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240) 8 hv.cap.toNat)
    (h8 : WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240 + 8#64) 8 hv.ptr.toNat) :
    hv.block 1 = a.ps.proofBlock := by
  have ec : hv.cap = a.ps.heap.proof.cap := BitVec.eq_of_toNat_eq (h0.2.symm.trans h.1.2)
  have ep : hv.ptr = a.ps.heap.proof.ptr := BitVec.eq_of_toNat_eq (h8.2.symm.trans h.2.2)
  simp only [PsArgs.proofBlock, TranscriptTier.VecHdr.block, ec, ep]

/-- **The proof's block is live** (`PsAt`'s, by `PHdr.block`). -/
theorem PHdr.live {σ : RtState} {d : MachineData} {bytes : List UInt8}
    (h : PHdr m0 a d) (hps : R.PsAt S σ0 m0 T sc a σ (reg m0 .rdx) a.ps.sponge bytes d) :
    ∀ c ∈ a.ps.proofBlock, c ∈ σ.live := by
  obtain ⟨pv, hP, -, -⟩ := hps
  obtain ⟨⟨hv0, hv8, -, -⟩, hbl, -⟩ := hP.2.1
  rw [← h.block hv0 hv8]
  exact fun c hc => (hbl c hc).1

/-- **A byte of the proof's block** is an argument's: no memory a call may change at the entry, none
of the `Leaves`' blocks'. -/
theorem proof_byte (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : InRegions a.ps.proofBlock x) : ¬RtMem σ0 T sc.lines m0.dmem x ∧ ¬InRegions a.taken x := by
  obtain ⟨c, hc, hxc⟩ := hx
  have hcf : c ∈ freedB a := List.mem_append_right _ hc
  refine ⟨R.regions_not_rtMem hpre ⟨c, freed_mem hcf, hxc⟩, fun ⟨b, hb, hxb⟩ => ?_⟩
  have hP := (List.pairwise_append.mp (List.pairwise_append.mp
    (List.pairwise_append.mp hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2).1).1).1
  simp only [ProductsArgs.regions] at hP
  have hap := (List.pairwise_append.mp hP).2.2 c
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hc)))) b hb
  exact not_both (region_ok hpre (freed_mem hcf)).1 (region_ok hpre (freed_mem (List.mem_append_left _ hb))).1
    hap hxc hxb

/-- **The runtime's memory along `BL`** is memory a call may change at the entry or a `Leaves`'
block's: the proof's block, live, is none of the runtime's. -/
theorem own_taken {σ : RtState} {d : MachineData} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d)
    (hh : PHdr m0 a d) {bytes : List UInt8}
    (hps : R.PsAt S σ0 m0 T sc a σ (reg m0 .rdx) a.ps.sponge bytes d) {x : BitVec 64} (ho : σ.own x) :
    RtMem σ0 T sc.lines m0.dmem x ∨ InRegions a.taken x := by
  rcases hrt.2.2 x ho with h | ⟨r, hr, hxr⟩
  · exact .inl h
  rcases List.mem_append.mp hr with hr | hr
  · exact .inr ⟨r, hr, hxr⟩
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hxr
    exact absurd ho (hrt.2.1.1.1 r (PHdr.live hh hps r hr) i hi)

omit [Host] in
/-- **`PHdr` across writes** that miss the proof's header (`hhdr`, `R.psHdr_not`). -/
theorem PHdr.keep {d d' : MachineData} (h : PHdr m0 a d) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W) (hhdr : ∀ i < 16, ¬W (reg m0 .rdx + BitVec.ofNat 64 (240 + i))) :
    PHdr m0 a d' :=
  ⟨ProverAsm.Transcript.X64Tier.WordAt.keep h.1 hs fun i hi => by rw [addr_add]; exact hhdr i (by omega),
    ProverAsm.Transcript.X64Tier.WordAt.keep h.2 hs fun i hi => by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, addr_add]; exact hhdr _ (by omega)⟩

/-- **The proof's header off a runtime call's footprint**, the call given nothing. -/
theorem psHdr_rtCall (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {σ : RtState} {d1 : MachineData}
    (hd : rspOf d1 = l - 8#64) (hk0 : Kept m0.dmem d1.dmem) (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1) :
    ∀ i < 16, ¬(σ.own (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) ∨
      scratch d1 Sr (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) ∨ False ∨
      (d1.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 (240 + i))).isNone) := fun i hi hr => by
  have hin : InRange (reg m0 .rdx) 288 (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) := inRange_add_self (by omega)
  have hrc : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])
      (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) := ⟨_, List.mem_append_left _ R.ps_mem, hin⟩
  rcases hr with hr | hr | hr | hr
  · exact R.psRc_not_own hpre hrt (.inl hin) hr
  · exact regionsRc_not_stack hpre hrc
      (callee_stack hpre hSr hl hd (Nat.lt_of_lt_of_le hr (Nat.le_add_right _ _))).1
  · exact hr
  · have := hk0 _ (regionsRc_mapped hpre hrc)
    rw [Option.isNone_iff_eq_none.mp hr] at this
    cases this

/-- **The proof's block is none of `R`'s call blocks** (`R.ProofApart`) given the three trees' layers
and the clones: their blocks' bytes are memory a call may change at the entry or a `Leaves`' block's,
or were the runtime's or not data memory at the entry; the proof block's are none of these; and given
that no worker's current lines are the proof's block (`hln`). -/
theorem proofApart_of (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {g : Nat → BitVec 64} {d : MachineData} (hh : PHdr m0 a d)
    (hly : ∀ t : Fin 3, ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g (120 + 3 * t.val)) (g (121 + 3 * t.val))
      (g (122 + 3 * t.val)) ls)
    (hcl : ∀ t : Fin 3, E.CloneOk σ0 m0 σ d (g (E.blkG t)) (a.leaves t).ones)
    (hln : ∀ i < T, ∀ cap q, WordAt d.dmem (scratchCell (sc.tbs i) sc.off + 8#64) 8 cap →
      WordAt d.dmem (scratchCell (sc.tbs i) sc.off + 16#64) 8 q.toNat → 0 < cap → lineBlock (q, cap) ∉ a.ps.proofBlock) : R.ProofApart m0 T sc a g d := by
  intro hv w0 w8 c hc hcb
  rw [hh.block w0 w8] at hc
  rcases hcb with hcb | ⟨i, hi, cap, q, h8, h16, hcap, rfl⟩
  swap
  · exact hln i hi cap q h8 h16 hcap hc
  have hpos : 0 < c.2 := by
    simp only [PsArgs.proofBlock, TranscriptTier.VecHdr.block] at hc
    split at hc
    · cases hc
    · next hne =>
      obtain rfl := List.mem_singleton.mp hc
      have : a.ps.heap.proof.cap.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
      simp only; omega
  have hx : InRegions a.ps.proofBlock (c.1 + BitVec.ofNat 64 0) := ⟨c, hc, inRange_add_self hpos⟩
  obtain ⟨hnR, hnT⟩ := proof_byte hpre hx
  have newM : ∀ {n}, NewBlkM σ0 m0 T sc.lines a.taken σ d c.1 n → 0 < n → False := fun hn hn0 =>
    (hn.2.2 0 hn0).1.elim hnR hnT
  obtain ⟨t, hcb⟩ := hcb
  obtain ⟨ls, hlen, -, -, hnew, hj⟩ := hly t
  rcases hcb with rfl | ⟨j, hjl, cap, q, h0, h8, rfl⟩ | ⟨hne, rfl⟩
  · exact newM hnew hpos
  · rw [hlen] at hjl
    obtain ⟨cap', q', u0, u8, -, -, -, hblk⟩ := hj j hjl
    obtain rfl := UsizeAt.unique h0 u0
    obtain rfl : q = q' := BitVec.eq_of_toNat_eq (UsizeAt.unique h8 u8)
    rcases hblk with h0' | ⟨-, hn | ht⟩
    · subst h0'; exact absurd hpos (by omega)
    · exact newM hn hpos
    · exact hnT ⟨_, ht, inRange_add_self hpos⟩
  · rcases hcl t with ⟨h1, -⟩ | ⟨-, -, hnb, -⟩
    · exact hne h1
    · rcases (hnb.2.2 0 hpos).1 with h | h
      · exact hnR (.inl h)
      · exact hnR (.inr (.inl h))

omit [Host] in
/-- **A byte off the heap but for `PoolReady`'s**: none of the runtime's at the entry, data memory
then, no argument's or round constant's, in no entry line, no GOT slot's. -/
def HeapFree [Kraken.Labels] (σ0 : RtState) (m0 : MachineData) (T : Nat) (sc : Scratches) (a : ProductsArgs)
    (x : BitVec 64) : Prop :=
  ¬σ0.own x ∧ ¬Unm m0 x ∧ ¬InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) x ∧
    ¬InRegions (sc.blocks T) x ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ x

omit [Host] in
/-- **A byte off the heap**: none of the runtime's at the entry, data memory then, no argument's or
round constant's, in no entry line, none of `PoolReady`'s, no GOT slot's (`IN_TASK`'s byte). -/
def OffHeap [Kraken.Labels] (σ0 : RtState) (m0 : MachineData) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : ProductsArgs) (x : BitVec 64) : Prop :=
  ¬σ0.own x ∧ ¬Unm m0 x ∧ ¬InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) x ∧
    ¬InRegions (sc.blocks T) x ∧ ¬PoolFoot T pool wp cell sc x ∧
    ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ x

/-- A byte off the heap is off it but for the pool's. -/
theorem OffHeap.free {x : BitVec 64} (h : OffHeap σ0 m0 T pool wp cell sc a x) : HeapFree σ0 m0 T sc a x :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- A byte off the heap is no memory a call may change at the entry, no block it may free. -/
theorem HeapFree.not_heap {x : BitVec 64} (h : HeapFree σ0 m0 T sc a x) :
    ¬(RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) := by
  rintro ((hx | hx | hx) | hx)
  · exact h.1 hx
  · exact h.2.1 hx
  · exact h.2.2.2.1 (line_blocks hx)
  · obtain ⟨r, hr, hxr⟩ := freed_regions (m0 := m0) hx
    exact h.2.2.1 ⟨r, List.mem_append_left _ hr, hxr⟩

/-- A byte off the heap is no argument's. -/
theorem HeapFree.not_regions {x : BitVec 64} (h : HeapFree σ0 m0 T sc a x) :
    ¬InRegions (a.regions m0) x := fun ⟨r, hr, hxr⟩ => h.2.2.1 ⟨r, List.mem_append_left _ hr, hxr⟩

/-- A byte off the heap is no memory a call may change at the entry, no block it may free. -/
theorem OffHeap.not_heap {x : BitVec 64} (h : OffHeap σ0 m0 T pool wp cell sc a x) :
    ¬(RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) :=
  h.free.not_heap

/-- A byte off the heap is no argument's. -/
theorem OffHeap.not_regions {x : BitVec 64} (h : OffHeap σ0 m0 T pool wp cell sc a x) :
    ¬InRegions (a.regions m0) x :=
  h.free.not_regions

/-! ### Writes into the heap -/

omit [Host] in
/-- **The blocks `RtBP` reads** at a cut of tree `t`: the later trees' `Leaves`' blocks, the
transcript's, the clones', the earlier trees' layers' (`R.LayBlk`). -/
abbrev RtRd (a : ProductsArgs) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) (b : BitVec 64 × Nat) : Prop :=
  (∃ t' : Fin 3, t < t'.val ∧ b ∈ (a.bufs t').blocks) ∨ b ∈ a.ps.heap.blocks ∨
    (∃ t' : Fin 3, (a.leaves t').ones ≠ [] ∧ b = (g (E.blkG t'), 16 * (a.leaves t').ones.length)) ∨
    ∃ t' : Fin 3, t'.val < t ∧
      R.LayBlk d (g (111 + 3 * t'.val)) (g (112 + 3 * t'.val)) (g (113 + 3 * t'.val)) b

omit [Host] in
/-- **A byte a write may change under `RtBP`** (`RtBP.frameW`): none of the runtime's, no GOT
slot's, not the `ProverState`'s, the round constants' or the `Leaves`', in no live block `RtBP`
reads (`RtRd`). -/
def RtW [Kraken.Labels] (m0 : MachineData) (a : ProductsArgs) (t : Nat) (σ : RtState) (g : Nat → BitVec 64)
    (d : MachineData) (x : BitVec 64) : Prop :=
  ¬σ.own x ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ x) ∧
    ¬(InRange (reg m0 .rdx) 288 x ∨ InRange TranscriptTier.rcAddr TranscriptTier.rcSize x) ∧
    ¬InRange (reg m0 .rsi) (3 * leavesBytes) x ∧ ∀ b ∈ σ.live, RtRd a t g d b → ¬InRange b.1 b.2 x

omit [Host] in
/-- **Two different live blocks share no byte** (`LiveDisjoint`). -/
theorem apart_live {σ : RtState} {d : DataMem} (hla : LiveApart σ d) {b c : BitVec 64 × Nat} (hb : b ∈ σ.live)
    (hc : c ∈ σ.live) (hne : b ≠ c) {x : BitVec 64} (h1 : InRange b.1 b.2 x) (h2 : InRange c.1 c.2 x) : False :=
  haveI : Std.Symm fun b b' : BitVec 64 × Nat => Apart b.1 b.2 b'.1 b'.2 :=
    ⟨fun _ _ h => ProverAsm.Transcript.X64Tier.Apart.symm h⟩
  not_both (hla.2.2 b hb).2.1 (hla.2.2 c hc).2.1 (hla.2.1.forall hb hc hne) h1 h2

/-- **The `Leaves`' 288 bytes** are in no block the call may free. -/
theorem leaves_not_freed (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {x : BitVec 64}
    (hx : InRange (reg m0 .rsi) (3 * leavesBytes) x) : ¬InRegions (freedB a) x := by
  rintro ⟨y, hy, hxy⟩
  have hP := (List.pairwise_append.mp (List.pairwise_append.mp
    (List.pairwise_append.mp hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2).1).1).1
  simp only [ProductsArgs.regions] at hP
  have hPa := List.pairwise_append.mp hP
  have hPb := List.pairwise_append.mp hPa.1
  have hsi : (reg m0 .rsi, 3 * leavesBytes) ∈ a.regions m0 := by simp [ProductsArgs.regions]
  have hap : Apart (reg m0 .rsi) (3 * leavesBytes) y.1 y.2 := by
    simp only [freedB, List.mem_append] at hy
    rcases hy with hy | hy
    · exact hPa.2.2 (reg m0 .rsi, 3 * leavesBytes) (List.mem_append_left _ (by simp)) y hy
    · exact hPb.2.2 (reg m0 .rsi, 3 * leavesBytes) (by simp) y (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hy)))
  exact not_both (region_ok hpre hsi).1 (region_ok hpre (freed_mem hy)).1 hap hx hxy

/-- **A block `RtBP` reads** (`RtRd`): its bytes memory a call may change at the entry, a block it
may free, or an argument's. -/
theorem RtRd.heapy {t : Nat} {Pl : RtState → DataMem → Prop} {σ : RtState} {g : Nat → BitVec 64}
    {d : MachineData} (hB : RtBP rt S σ0 m0 T sc a t Pl σ g d) {b : BitVec 64 × Nat} (h : RtRd a t g d b)
    {x : BitVec 64} (hx : InRange b.1 b.2 x) :
    (RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) ∨ InRegions (a.regions m0) x := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hx
  rcases h with ⟨t', -, hb⟩ | hb | ⟨t', hne, rfl⟩ | ⟨t', ht, hb⟩
  · exact .inl (.inr (taken_freed ⟨b, List.mem_flatMap.mpr ⟨t', List.mem_finRange _, hb⟩, hx⟩))
  · exact .inr ⟨b, by simp [ProductsArgs.regions, PsArgs.regions, hb], hx⟩
  · rcases hB.clones t' with ⟨h1, -⟩ | ⟨-, -, ⟨-, -, hn⟩, -⟩
    · exact absurd h1 hne
    · exact .inl (.inl ((hn i hi).1.elim (fun h => .inl h) fun h => .inr (.inl h)))
  · obtain ⟨ls, hL, -⟩ := hB.layers t' ht
    exact .inl (R.LayersAt.blk hL hb hi).1

omit [Host] in
/-- **The `ProverState` across writes** that miss its 288 bytes, the round constants and its live
blocks (`F`'s, `hF`). -/
theorem PsAt.frameW [Kraken.Labels] {σ : RtState} {d d' : MachineData} {sp} {bytes : List UInt8}
    (h : R.PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp bytes d) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem) {F : BitVec 64 × Nat → Prop}
    (hF : ∀ pv : TranscriptTier.VecHdr, WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240) 8 pv.cap.toNat →
      WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240 + 8#64) 8 pv.ptr.toNat →
      ∀ b ∈ ({ a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks, F b)
    (hW : ∀ x, W x → ¬(InRange (reg m0 .rdx) 288 x ∨ InRange TranscriptTier.rcAddr TranscriptTier.rcSize x) ∧
      ∀ b ∈ σ.live, F b → ¬InRange b.1 b.2 x) :
    R.PsAt S σ0 m0 T sc a σ (reg m0 .rdx) sp bytes d' := by
  obtain ⟨pv, hP, hprov, hrcAt⟩ := h
  have hFb := hF pv hP.2.1.1.1 hP.2.1.1.2.1
  have hbl := ProverAsm.Transcript.X64Tier.ProverStateAt.live hP
  refine ⟨pv, ProverAsm.Transcript.X64Tier.ProverStateAt.keepF hP (fun _ _ h => h) hk hs fun p ⟨b, hb, hp⟩ hr => ?_,
    hprov.imp_right fun hh b hb => ⟨fun i hi => hk _ ((hh b hb).1 i hi), (hh b hb).2.1, (hh b hb).2.2⟩,
    ProverAsm.Transcript.X64Tier.BytesAt.keep hrcAt hs fun i hi hr => ?_⟩
  · rcases List.mem_cons.mp hb with rfl | hb'
    · exact (hW p hr).1 (.inl hp)
    · exact (hW p hr).2 b (hbl b hb') (hFb b hb') hp
  · have hlen : ProverAsm.Statement.Keccak.rcBytes.length = TranscriptTier.rcSize :=
      ProverAsm.Keccak.X64.Scalar.rcBytes_length
    exact (hW _ hr).1 (.inr (inRange_add_self (hlen ▸ hi)))

/-- **`RtBP` across writes** to bytes `RtW` allows, under ghosts `g'` that keep the clones' and the
earlier trees' layers', the pool's state after them `Pl'` given (`hpl`). -/
theorem RtBP.frameW (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Nat} {σ : RtState}
    {Pl Pl' : RtState → DataMem → Prop} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : RtBP rt S σ0 m0 T sc a t Pl σ g d)
    (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (111 ≤ j ∧ j < 120)) → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hW : ∀ x, W x → RtW m0 a t σ g d x) (hpl : Pl' σ d'.dmem) :
    RtBP rt S σ0 m0 T sc a t Pl' σ g' d' := by
  have hrt' : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d' :=
    h.rt.frame hs hk (fun x hx => (hW x hx).1) fun l hl i hi hw => (hW _ hw).2.1 l hl i hi rfl
  refine ⟨hrt', h.live, h.later, hpl, fun t' => ?_,
    fun t' ht' => LeavesAt.keep (h.leaves t' ht') hs fun x hx _ hr => ?_, h.own,
    PsAt.frameW h.ps hs hk (F := RtRd a t g d) (fun pv w0 w8 b hb => ?_)
      (fun x hx => ⟨(hW x hx).2.2.1, (hW x hx).2.2.2.2⟩),
    h.phdr.keep hs fun i hi hr => (hW _ hr).2.2.1 (.inl (inRange_add_self (by omega))), fun t' ht' => ?_⟩
  · rw [hg _ (.inl ⟨t', rfl⟩)]
    exact (h.clones t').keepF hk hs (fun hne hlv i hi hr =>
      (hW _ hr).2.2.2.2 _ hlv (.inr (.inr (.inl ⟨t', hne, rfl⟩))) (inRange_add_self hi)) (fun _ h => h) hrt'.2.1.1.1
  · rcases leaves_bytes hpre t' hx with h3 | ⟨b, hb, hin⟩
    · exact (hW x hr).2.2.2.1 h3
    · exact (hW x hr).2.2.2.2 b (h.later t' ht' b hb) (.inl ⟨t', ht', hb⟩) hin
  · refine .inr (.inl ?_)
    simp only [TranscriptTier.PsHeap.blocks, List.mem_append] at hb ⊢
    rw [h.phdr.block w0 w8] at hb
    exact hb
  · have ht := t'.isLt
    rw [hg (111 + 3 * t'.val) (.inr ⟨by omega, by omega⟩), hg (112 + 3 * t'.val) (.inr ⟨by omega, by omega⟩),
      hg (113 + 3 * t'.val) (.inr ⟨by omega, by omega⟩)]
    obtain ⟨ls, hL, hof⟩ := h.layers t' ht'
    exact ⟨ls, R.LayersAt.keepF hL hs hk fun b hb hlv i hi hr =>
      (hW _ hr).2.2.2.2 b hlv (.inr (.inr (.inr ⟨t', ht', hb⟩))) (inRange_add_self hi), hof⟩

/-- **The bytes `RtW` allows**: the stack's, those off the heap but for the pool's (`HeapFree`), and
those of the live blocks `Bs` handed out during the call (`NewBlkM`), none of them a block `RtBP`
reads (`hBs`). -/
theorem RtBP.rtW (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Nat}
    {Pl : RtState → DataMem → Prop} {σ : RtState} {g : Nat → BitVec 64} {d : MachineData}
    (h : RtBP rt S σ0 m0 T sc a t Pl σ g d) {Bs : BitVec 64 × Nat → Prop} (hBl : ∀ c, Bs c → c ∈ σ.live)
    (hBn : ∀ c, Bs c → NewBlkM σ0 m0 T sc.lines a.taken σ d c.1 c.2)
    (hBs : ∀ c, Bs c → ∀ b, RtRd a t g d b → 0 < b.2 → b ≠ c) {x : BitVec 64}
    (hx : scratchRet m0 S x ∨ HeapFree σ0 m0 T sc a x ∨ ∃ c, Bs c ∧ InRange c.1 c.2 x) :
    RtW m0 a t σ g d x := by
  unfold RtW
  have hla : LiveApart σ d.dmem := h.rt.2.1.1
  have hsi : InRange (reg m0 .rsi) (3 * leavesBytes) x → InRegions (a.regions m0) x := fun h' =>
    ⟨(reg m0 .rsi, 3 * leavesBytes), by simp [ProductsArgs.regions], h'⟩
  have hpr : InRange (reg m0 .rdx) 288 x ∨ InRange TranscriptTier.rcAddr TranscriptTier.rcSize x →
      InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) x := fun h' =>
    h'.elim (fun h' => ⟨_, List.mem_append_left _ R.ps_mem, h'⟩)
      fun h' => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h'⟩
  rcases hx with hst | ho | ⟨c, hc, hin⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact fun hown => rtMemT_not_stack hpre (h.rt.2.2 x hown) hst
    · intro l hl i hi e
      subst e
      exact (pre_rt hpre).2.2.2.2.2 l hl i hi hst
    · exact fun h' => regionsRc_not_stack hpre (hpr h') hst
    · exact fun h' => regions_not_stack hpre (hsi h') hst
    · intro b _ hR hb
      rcases RtRd.heapy h hR hb with h' | h'
      · exact rtMemT_not_stack hpre h' hst
      · exact regions_not_stack hpre h' hst
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact fun hown => ho.not_heap (h.rt.2.2 x hown)
    · exact ho.2.2.2.2
    · exact fun h' => ho.2.2.1 (hpr h')
    · exact fun h' => ho.not_regions (hsi h')
    · intro b _ hR hb
      rcases RtRd.heapy h hR hb with h' | h'
      · exact ho.not_heap h'
      · exact ho.not_regions h'
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hin
    have hn := (hBn c hc).2.2 i hi
    have hcl := hBl c hc
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hn.2
    · intro l hl j hj e
      exact h.rt.2.1.2.2.1 c hcl l hl j hj (by rw [e]; exact hin)
    · exact fun h' => R.psRc_not_heap hpre h' (hn.1.imp_right taken_freed)
    · intro h'
      rcases hn.1 with hm | ht
      · exact R.regions_not_rtMem hpre (hsi h') hm
      · exact leaves_not_freed hpre h' (taken_freed ht)
    · intro b hb hR hb'
      have hpos : 0 < b.2 := by unfold InRange at hb'; omega
      exact apart_live hla hb hcl (hBs c hc b hR hpos) hb' hin

/-- **`RtBP` across writes to the stack and off the heap but for the pool's** (`HeapFree`), under
ghosts `g'` that keep the clones' and the earlier trees' layers', the pool's state after them `Pl'`
given (`hpl`): `RtBP.frameW`. -/
theorem RtBP.frameF (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Nat} {σ : RtState}
    {Pl Pl' : RtState → DataMem → Prop} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : RtBP rt S σ0 m0 T sc a t Pl σ g d)
    (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (111 ≤ j ∧ j < 120)) → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, W x → scratchRet m0 S x ∨ HeapFree σ0 m0 T sc a x) (hpl : Pl' σ d'.dmem) :
    RtBP rt S σ0 m0 T sc a t Pl' σ g' d' :=
  h.frameW hpre hg hs hk (fun x hx => h.rtW hpre (Bs := fun _ => False) (fun _ h => h.elim) (fun _ h => h.elim)
    (fun _ h => h.elim) ((hR x hx).elim .inl fun h => .inr (.inl h))) hpl

/-- **`RtB` across writes to the stack and off the heap** (`OffHeap`, `RtBP.frameF`: the pool kept,
`R.PoolNow.keep`), under ghosts `g'` that keep the clones' and the earlier trees' layers'. -/
theorem RtB.frameT (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Nat} {σ : RtState}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (h : RtB rt S σ0 m0 T pool wp cell sc a t σ g d)
    (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (111 ≤ j ∧ j < 120)) → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, W x → scratchRet m0 S x ∨ OffHeap σ0 m0 T pool wp cell sc a x) :
    RtB rt S σ0 m0 T pool wp cell sc a t σ g' d' :=
  RtBP.frameF hpre h hg hs hk (fun x hx => (hR x hx).imp_right OffHeap.free)
    (PoolNowA.keep h.pool hk hs fun q hq hf =>
      (hR q hq).elim (fun hst => PoolFoot.not_stack hpre hst hf) fun ho => ho.2.2.2.2.1 hf)

/-- **`RtB` across writes to the stack** (`RtB.frameT`). -/
theorem RtB.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Nat} {σ : RtState}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (h : RtB rt S σ0 m0 T pool wp cell sc a t σ g d)
    (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (111 ≤ j ∧ j < 120)) → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, W x → scratchRet m0 S x) : RtB rt S σ0 m0 T pool wp cell sc a t σ g' d' :=
  h.frameT hpre hg hs hk fun x hx => .inl (hR x hx)

/-- **`PBP` across writes** to bytes `RtW` allows at the runtime's state (`hX`), under ghosts `g'`
that keep `PBP`'s, the pool's state `Pl'` and the cut's facts `X'` after them given by `hX`: `Base`
given. -/
theorem PBP.frameW (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Nat}
    {Pl Pl' : RtState → DataMem → Prop} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : PBP rt S σ0 m0 T dtpoff sc a t Pl X g d) (hb : Base m0 g' d')
    (hg : ∀ j, (j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (420 ≤ j ∧ j < 427) ∨ (111 ≤ j ∧ j < 120)) →
      g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hX : ∀ σ, RtBP rt S σ0 m0 T sc a t Pl σ g d → X σ g d →
      (∀ x, W x → RtW m0 a t σ g d x) ∧ Pl' σ d'.dmem ∧ X' σ g' d') :
    PBP rt S σ0 m0 T dtpoff sc a t Pl' X' g' d' := by
  obtain ⟨σ, hB, hx⟩ := h.rt
  have ho := h.ones
  obtain ⟨hW, hpl, hx'⟩ := hX σ hB hx
  refine ⟨hb, ⟨fun t' => ?_, ?_⟩, by rw [hg 26 (.inl rfl)]; exact h.D, h.D64,
    by rw [hg taskG (.inr (.inl rfl))]; exact h.task, σ,
    hB.frameW hpre (fun j hj => hg j (.inr (.inr (hj.imp_right .inr)))) hs hk hW hpl, hx'⟩
  · have ht := t'.isLt
    rw [hg (420 + t'.val) (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))),
      hg (424 + t'.val) (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩))))]
    exact ho.1 t'
  · rw [hg 423 (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩))))]
    exact ho.2

/-- **`PBP` across writes to the stack and off the heap but for the pool's** (`HeapFree`), under
ghosts `g'` that keep `PBP`'s (`D`, `IN_TASK`'s address, the clones', `OnesG`'s, the earlier trees'
layers'), the pool's state `Pl'` and the cut's facts `X'` after them given by `hX` (from the
runtime's facts `RtBP`): `Base` given. -/
theorem PBP.frameF (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Nat}
    {Pl Pl' : RtState → DataMem → Prop} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : PBP rt S σ0 m0 T dtpoff sc a t Pl X g d) (hb : Base m0 g' d')
    (hg : ∀ j, (j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (420 ≤ j ∧ j < 427) ∨ (111 ≤ j ∧ j < 120)) →
      g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, W x → scratchRet m0 S x ∨ HeapFree σ0 m0 T sc a x)
    (hX : ∀ σ, RtBP rt S σ0 m0 T sc a t Pl σ g d → X σ g d → Pl' σ d'.dmem ∧ X' σ g' d') :
    PBP rt S σ0 m0 T dtpoff sc a t Pl' X' g' d' :=
  h.frameW hpre hb hg hs hk fun σ hB hx => ⟨fun x hx => hB.rtW hpre (Bs := fun _ => False) (fun _ h => h.elim)
    (fun _ h => h.elim) (fun _ h => h.elim) ((hR x hx).elim .inl fun h => .inr (.inl h)), hX σ hB hx⟩

/-- **`PB` across writes to the stack and off the heap** (`OffHeap`, `PBP.frameF`: the pool kept),
under ghosts `g'` that keep `PB`'s, the cut's facts `X` made `X'` by `hX` (given the runtime's facts
`RtB`): `Base` given. -/
theorem PB.frameT (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Nat}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : PB rt S σ0 m0 T pool wp cell dtpoff sc a t X g d) (hb : Base m0 g' d')
    (hg : ∀ j, (j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (420 ≤ j ∧ j < 427) ∨ (111 ≤ j ∧ j < 120)) →
      g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, W x → scratchRet m0 S x ∨ OffHeap σ0 m0 T pool wp cell sc a x)
    (hX : ∀ σ, RtB rt S σ0 m0 T pool wp cell sc a t σ g d → X σ g d → X' σ g' d') :
    PB rt S σ0 m0 T pool wp cell dtpoff sc a t X' g' d' :=
  PBP.frameF hpre h hb hg hs hk (fun x hx => (hR x hx).imp_right OffHeap.free) fun σ hB hx =>
    ⟨PoolNowA.keep hB.pool hk hs fun q hq hf =>
      (hR q hq).elim (fun hst => PoolFoot.not_stack hpre hst hf) fun ho => ho.2.2.2.2.1 hf, hX σ hB hx⟩

/-- **`PB` across writes** to bytes `RtW` allows and none of `PoolReady`'s, at the runtime's state
(`hX`, which gives the cut's facts `X'` after them): `PBP.frameW`. -/
theorem PB.frameW (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Nat}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : PB rt S σ0 m0 T pool wp cell dtpoff sc a t X g d) (hb : Base m0 g' d')
    (hg : ∀ j, (j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (420 ≤ j ∧ j < 427) ∨ (111 ≤ j ∧ j < 120)) →
      g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hX : ∀ σ, RtB rt S σ0 m0 T pool wp cell sc a t σ g d → X σ g d →
      (∀ x, W x → RtW m0 a t σ g d x ∧ ¬PoolFoot T pool wp cell sc x) ∧ X' σ g' d') :
    PB rt S σ0 m0 T pool wp cell dtpoff sc a t X' g' d' :=
  PBP.frameW hpre h hb hg hs hk fun σ hB hx =>
    have hX' := hX σ hB hx
    ⟨fun x hx => (hX'.1 x hx).1, PoolNowA.keep hB.pool hk hs fun q hq => (hX'.1 q hq).2, hX'.2⟩

/-- **`PB` across writes to the stack** (`PB.frameT`). -/
theorem PB.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Nat}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : PB rt S σ0 m0 T pool wp cell dtpoff sc a t X g d) (hb : Base m0 g' d')
    (hg : ∀ j, (j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (420 ≤ j ∧ j < 427) ∨ (111 ≤ j ∧ j < 120)) →
      g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, W x → scratchRet m0 S x)
    (hX : ∀ σ, RtB rt S σ0 m0 T pool wp cell sc a t σ g d → X σ g d → X' σ g' d') :
    PB rt S σ0 m0 T pool wp cell dtpoff sc a t X' g' d' :=
  h.frameT hpre hb hg hs hk (fun x hx => .inl (hR x hx)) hX

/-- **`R`'s entry from tree 2's**: `PB 2` with tree 2's layers (cap, pointer, length `c`, `p`, `n`)
among the cut's facts is `R.PRt` under ghosts `g'` that keep `PB`'s and put the three trees' layers
at `120 + 3 t` (trees 0 and 1 from `111 + 3 t`). -/
theorem PB.toPRt (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {g g' : Nat → BitVec 64}
    {d : MachineData} {c p n : BitVec 64}
    (h : PB rt S σ0 m0 T pool wp cell dtpoff sc a 2
      (fun σ _ d => ∃ ls, LayersAt σ0 m0 T sc.lines a σ d c p n ls ∧ LayersOf a.D (a.P 2) ls) g d)
    (hb : Base m0 g' d) (hg : ∀ j, (j = 26 ∨ j = taskG ∨ j = 423 ∨ ∃ t, j = E.blkG t) → g' j = g j)
    (hl : ∀ j, 120 ≤ j → j < 126 → g' j = g (j - 9)) (hc : g' 126 = c) (hp : g' 127 = p) (hn : g' 128 = n)
    (hln : ∀ i < T, ∀ cap q, WordAt d.dmem (scratchCell (sc.tbs i) sc.off + 8#64) 8 cap →
      WordAt d.dmem (scratchCell (sc.tbs i) sc.off + 16#64) 8 q.toNat → 0 < cap → lineBlock (q, cap) ∉ a.ps.proofBlock)
    (hap : R.CallApart T sc a g' d) :
    R.PRt rt S σ0 m0 T pool wp cell dtpoff sc a g' d := by
  obtain ⟨σ, hB, hx⟩ := h.rt
  have hly := hB.layers
  have hcl : ∀ t : Fin 3, E.CloneOk σ0 m0 σ d (g' (E.blkG t)) (a.leaves t).ones := fun t => by
    rw [hg _ (.inr (.inr (.inr ⟨t, rfl⟩)))]; exact hB.clones t
  have hL : ∀ t : Fin 3, ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g' (120 + 3 * t.val)) (g' (121 + 3 * t.val))
      (g' (122 + 3 * t.val)) ls ∧ LayersOf a.D (a.P t) ls := fun t =>
    match t with
    | ⟨0, _⟩ => by
      show ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g' 120) (g' 121) (g' 122) ls ∧ _
      rw [hl 120 (by omega) (by omega), hl 121 (by omega) (by omega), hl 122 (by omega) (by omega)]
      exact hly 0 (by decide)
    | ⟨1, _⟩ => by
      show ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g' 123) (g' 124) (g' 125) ls ∧ _
      rw [hl 123 (by omega) (by omega), hl 124 (by omega) (by omega), hl 125 (by omega) (by omega)]
      exact hly 1 (by decide)
    | ⟨2, _⟩ => by
      show ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g' 126) (g' 127) (g' 128) ls ∧ _
      rw [hc, hp, hn]
      exact hx
  exact ⟨hb, by rw [hg 26 (.inl rfl)]; exact h.D, h.D64, by rw [hg taskG (.inr (.inl rfl))]; exact h.task,
    by rw [hg 423 (.inr (.inr (.inl rfl)))]; exact h.ones.2, R.Rest.start a,
    proofApart_of hpre hB.phdr (fun t => (hL t).imp fun _ h => h.1) hcl hln, hap, σ, hB.rt, hB.live,
    hB.pool.1, hcl, hB.ps, hL, trivial⟩

end

/-! ## The levels' loop -/

/-- **A tree's layers up to `level`** in `layers`' block at `p` (`D + 1` headers of 24 bytes): the
block live and handed out during the call (`NewBlkM`); header `j` a layer (`LayerAt`) holding `l`,
which for an even `j ≤ level` stores the product tree's level `j` (`StoresLevel`), and else is
empty, its capacity `0` (`build_layers`' `Vec::new()`, which its `free` skips). -/
def Built (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (a : ProductsArgs) (σ : RtState) (d : MachineData) (P : Array LeanVM.Parameters.E) (D level : Nat)
    (p : BitVec 64) : Prop :=
  (p, 24 * (D + 1)) ∈ σ.live ∧ NewBlkM σ0 m0 T lines a.taken σ d p (24 * (D + 1)) ∧
    ∀ j ≤ D, ∃ l, LayerAt σ0 m0 T lines a σ d (off p (24 * j)) l ∧
      if j ≤ level ∧ j % 2 = 0 then StoresLevel l ((LeanVM.Prover.treeLayers D P).getD j #[])
      else l = [] ∧ UsizeAt d.dmem (off p (24 * j)) 0

/-- **The blocks whose contents `BL` reads** at a cut of tree `t` in the levels' loop, `next`'s
aside: the later trees' `Leaves`' blocks, the transcript's, the clones', the earlier trees' layers'
(`R.LayBlk`), `layers`' block (ghost 44) and its layers' buffers. A runtime call must keep them
live and leave their bytes alone. -/
abbrev OldRd (a : ProductsArgs) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) (b : BitVec 64 × Nat) : Prop :=
    (∃ t' : Fin 3, t < t'.val ∧ b ∈ (a.bufs t').blocks) ∨ b ∈ a.ps.heap.blocks ∨
    (∃ t' : Fin 3, (a.leaves t').ones ≠ [] ∧ b = (g (E.blkG t'), 16 * (a.leaves t').ones.length)) ∨
    (∃ t' : Fin 3, t'.val < t ∧
      R.LayBlk d (g (111 + 3 * t'.val)) (g (112 + 3 * t'.val)) (g (113 + 3 * t'.val)) b) ∨
    b = (g 44, 24 * (a.D + 1)) ∨
    ∃ j ≤ a.D, ∃ c q, UsizeAt d.dmem (off (g 44) (24 * j)) c ∧
      UsizeAt d.dmem (off (off (g 44) (24 * j)) 8) q.toNat ∧ b = (q, 24 * c)

/-- A block `RtBP` reads is one `BL` reads. -/
theorem RtRd.oldRd {a : ProductsArgs} {t : Nat} {g : Nat → BitVec 64} {d : MachineData} {b : BitVec 64 × Nat}
    (h : RtRd a t g d b) : OldRd a t g d b := by
  rcases h with h | h | h | h
  exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h)))]

/-- **The blocks `BL` tracks** at a cut of tree `t` in the levels' loop, `next`'s aside: the entry's
live blocks the call keeps (none it may free, no entry line), whose contents `BL` does not read, so
a runtime call need only keep them live; and those it reads (`OldRd`). -/
def OldBlk (σ0 : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat) (a : ProductsArgs) (t : Nat)
    (g : Nat → BitVec 64) (d : MachineData) (b : BitVec 64 × Nat) : Prop :=
  (b ∈ σ0.live ∧ b ∉ freedB a ∧ b ∉ (List.range T).map fun i => lineBlock (lines i)) ∨ OldRd a t g d b

/-- **`OldBlk` under ghosts** that keep its (the clones', the earlier trees' layers', 44). -/
theorem OldBlk.congr {σ0 : RtState} {T : Nat} {lines : Nat → BitVec 64 × Nat} {a : ProductsArgs} {t : Nat}
    {g g' : Nat → BitVec 64} {d : MachineData}
    (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (111 ≤ j ∧ j < 120) ∨ j = 44) → g' j = g j) {b : BitVec 64 × Nat} :
    OldBlk σ0 T lines a t g' d b ↔ OldBlk σ0 T lines a t g d b := by
  have e0 : ∀ t' : Fin 3, g' (E.blkG t') = g (E.blkG t') := fun t' => hg _ (.inl ⟨t', rfl⟩)
  have e1 : ∀ t' : Fin 3, g' (111 + 3 * t'.val) = g (111 + 3 * t'.val) := fun t' =>
    hg _ (.inr (.inl ⟨by omega, by have := t'.isLt; omega⟩))
  have e2 : ∀ t' : Fin 3, g' (112 + 3 * t'.val) = g (112 + 3 * t'.val) := fun t' =>
    hg _ (.inr (.inl ⟨by omega, by have := t'.isLt; omega⟩))
  have e3 : ∀ t' : Fin 3, g' (113 + 3 * t'.val) = g (113 + 3 * t'.val) := fun t' =>
    hg _ (.inr (.inl ⟨by omega, by have := t'.isLt; omega⟩))
  simp only [OldBlk, OldRd, e0, e1, e2, e3, hg 44 (.inr (.inr rfl))]

/-- **Layer `j`'s buffer** `b` in `layers`' block at `p` (`j ≤ D`): the capacity and pointer its
header holds. -/
abbrev LvlBuf (D : Nat) (p : BitVec 64) (d : MachineData) (j : Nat) (b : BitVec 64 × Nat) : Prop :=
  j ≤ D ∧ ∃ c q, UsizeAt d.dmem (off p (24 * j)) c ∧ UsizeAt d.dmem (off (off p (24 * j)) 8) q.toNat ∧ b = (q, 24 * c)

/-- **`layers`' block and its layers' buffers apart** from each other and from the blocks `RtBP`
reads (`RtRd`): `layers`' block (ghost 44) is none of those, and a layer's nonempty buffer is not
`layers`' block, none of those, and no other layer's. Two different live blocks share no byte
(`apart_live`). `c339`'s `malloc` gives the first, each `next`'s `malloc` (`NextBlk`) the second. -/
def XSep (a : ProductsArgs) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∀ b, RtRd a t g d b → 0 < b.2 → b ≠ (g 44, 24 * (a.D + 1))) ∧
    ∀ j b, LvlBuf a.D (g 44) d j b → 0 < b.2 →
      b ≠ (g 44, 24 * (a.D + 1)) ∧ ¬RtRd a t g d b ∧ ∀ j', j' ≠ j → ¬LvlBuf a.D (g 44) d j' b

/-- **At the levels' loop** (`c641`, `.LBB384_79`) of tree `t`: the layers up to the level (ghost 58,
even) built in `layers`' block (ghost 44), the next level (ghost 72, the word at 224) two above it
and at most `D`, the blocks apart (`XSep`). -/
structure XL (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (a : ProductsArgs) (t : Fin 3) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  built : Built σ0 m0 T lines a σ d (a.P t) a.D (g 58).toNat (g 44)
  even : (g 58).toNat % 2 = 0
  next : (g 72).toNat = (g 58).toNat + 2
  le : (g 72).toNat ≤ a.D
  sep : XSep a t.val g d

/-- The header of `layers[level]` (ghost 44 `layers`' block, ghost 58 the level). -/
def hdrL (g : Nat → BitVec 64) : BitVec 64 := off (g 44) (24 * (g 58).toNat)

/-- **The current level** (`layers[level]`) as the loop reads it: its header's pointer and length
the ghosts 61 and 62, the tail's flag (84) whether its length is no multiple of four. The level's
entries are `Built`'s layer at the header. -/
def CurW (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  UsizeAt d.dmem (off (hdrL g) 8) (g 61).toNat ∧ UsizeAt d.dmem (off (hdrL g) 16) (g 62).toNat ∧
    (g 84).toNat = if (g 62).toNat % 4 = 0 then 0 else 1

/-- **`next`'s block** (ghost 60) for the level of length ghost 62: live and handed out during the
call, of the code's capacity `capS` (the word at 96): `⌈(⌊|cur| / 4⌋ + tail) / 4⌉ · 4` scalars;
`malloc`'s alignment; apart from the current level's scalars (ghost 61, `24 |cur|` bytes) and from
the blocks `BL` tracks for tree `t` (`OldBlk`), which were live when `malloc` handed it out. -/
def NextBlk (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (a : ProductsArgs) (t : Nat) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  let cap := ((g 62).toNat / 4 + (g 84).toNat + 3) / 4 * 4
  (g 60, 24 * cap) ∈ σ.live ∧ NewBlkM σ0 m0 T lines a.taken σ d (g 60) (24 * cap) ∧
    MallocAligned (24 * cap) (g 60) ∧
    (∀ i < 24 * cap, ¬InRange (g 61) (24 * (g 62).toNat) (g 60 + BitVec.ofNat 64 i)) ∧
    ∀ b, OldBlk σ0 T lines a t g d b → ∀ i < 24 * cap, ¬InRange b.1 b.2 (g 60 + BitVec.ofNat 64 i)

/-- **At `c670`**, after `next`'s `malloc`: the loop's facts, the current level (`CurW`), `next`'s
block null (the walk then stops at `handle_alloc_error`) or `NextBlk`. -/
def X670 (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (a : ProductsArgs) (t : Fin 3) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  XL σ0 m0 T lines a t σ g d ∧ CurW g d ∧ (g 60 = 0 ∨ NextBlk σ0 m0 T lines a t.val σ g d)

/-- **From `next`'s slot on** (`c678`): the loop's facts, the current level (`CurW`), `next`'s
block. -/
structure XN (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (a : ProductsArgs) (t : Fin 3) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  loop : XL σ0 m0 T lines a t σ g d
  cur : CurW g d
  next : NextBlk σ0 m0 T lines a t.val σ g d

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

omit [Host] in
/-- **`OldBlk` across writes** that miss the earlier trees' layers' `Vec`s' words (`hlay`) and
`layers`' headers' (`hbl`): a block `BL` tracks after them was one before. -/
theorem OldBlk.frame {lines : Nat → BitVec 64 × Nat} {t : Nat}
    {g : Nat → BitVec 64} {d d' : MachineData} {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hlay : ∀ t' : Fin 3, t'.val < t → ∀ j < (g (113 + 3 * t'.val)).toNat, ∀ i < 16,
      ¬W (off (g (112 + 3 * t'.val)) (24 * j) + BitVec.ofNat 64 i))
    (hbl : ∀ j ≤ a.D, ∀ i < 16, ¬W (off (g 44) (24 * j) + BitVec.ofNat 64 i))
    {b : BitVec 64 × Nat} (h : OldBlk σ0 T lines a t g d' b) : OldBlk σ0 T lines a t g d b := by
  have hs' : SameOutside d'.dmem d.dmem W := fun p hp => (hs p hp).symm
  have w16 : ∀ {x : BitVec 64}, (∀ i < 16, ¬W (x + BitVec.ofNat 64 i)) → ∀ {c q : Nat},
      UsizeAt d'.dmem x c → UsizeAt d'.dmem (off x 8) q → UsizeAt d.dmem x c ∧ UsizeAt d.dmem (off x 8) q :=
    fun hx _ _ h0 h8 => ⟨R.UsizeAt.keep h0 hs' fun i hi => hx i (by omega),
      R.UsizeAt.keep h8 hs' fun i hi => by rw [off, addr_add]; exact hx _ (by omega)⟩
  rcases h with h | h | h | h | ⟨t', ht, h | ⟨j, hj, c, q, h0, h8, rfl⟩⟩ | h | ⟨j, hj, c, q, h0, h8, rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨t', ht, .inl h⟩))))
  · obtain ⟨u0, u8⟩ := w16 (hlay t' ht j hj) h0 h8
    exact .inr (.inr (.inr (.inr (.inl ⟨t', ht, .inr ⟨j, hj, c, q, u0, u8, rfl⟩⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · obtain ⟨u0, u8⟩ := w16 (hbl j hj) h0 h8
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨j, hj, c, q, u0, u8, rfl⟩)))))

omit [Host] in
/-- **A header of a tree's layers** (`j` below the length, byte `i < 16`) is byte `24 j + i` of the
`Vec`'s block. -/
theorem LayersAt.hdr {lines : Nat → BitVec 64 × Nat} {σ : RtState} {d : MachineData} {cap p len : BitVec 64}
    {ls : List (Array LeanVM.Parameters.E)} (h : LayersAt σ0 m0 T lines a σ d cap p len ls) {j : Nat}
    (hj : j < len.toNat) {i : Nat} (hi : i < 16) :
    24 * j + i < 24 * cap.toNat ∧ off p (24 * j) + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (24 * j + i) := by
  have := h.1
  have := h.2.1
  exact ⟨by omega, by rw [off, addr_add]⟩

omit [Host] in
/-- Two words in a header's first 16 bytes, across writes that miss them, as they were before. -/
theorem usize16_back {d d' : MachineData} {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    {x : BitVec 64} (hx : ∀ i < 16, ¬W (x + BitVec.ofNat 64 i)) {c q : Nat}
    (h0 : UsizeAt d'.dmem x c) (h8 : UsizeAt d'.dmem (off x 8) q) : UsizeAt d.dmem x c ∧ UsizeAt d.dmem (off x 8) q :=
  have hs' : SameOutside d'.dmem d.dmem W := fun p hp => (hs p hp).symm
  ⟨R.UsizeAt.keep h0 hs' fun i hi => hx i (by omega),
    R.UsizeAt.keep h8 hs' fun i hi => by rw [off, addr_add]; exact hx _ (by omega)⟩

omit [Host] in
/-- **A block `RtBP` reads after writes** that miss the earlier trees' layers' `Vec`s' words
(`hlay`), under ghosts `g'` that keep the clones' and the earlier trees' layers', it read before. -/
theorem RtRd.back {t : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (111 ≤ j ∧ j < 120)) → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hlay : ∀ t' : Fin 3, t'.val < t → ∀ j < (g (113 + 3 * t'.val)).toNat, ∀ i < 16,
      ¬W (off (g (112 + 3 * t'.val)) (24 * j) + BitVec.ofNat 64 i))
    {b : BitVec 64 × Nat} (hb : RtRd a t g' d' b) : RtRd a t g d b := by
  have e0 : ∀ t' : Fin 3, g' (E.blkG t') = g (E.blkG t') := fun t' => hg _ (.inl ⟨t', rfl⟩)
  have e1 : ∀ t' : Fin 3, g' (111 + 3 * t'.val) = g (111 + 3 * t'.val) := fun t' =>
    hg _ (.inr ⟨by omega, by have := t'.isLt; omega⟩)
  have e2 : ∀ t' : Fin 3, g' (112 + 3 * t'.val) = g (112 + 3 * t'.val) := fun t' =>
    hg _ (.inr ⟨by omega, by have := t'.isLt; omega⟩)
  have e3 : ∀ t' : Fin 3, g' (113 + 3 * t'.val) = g (113 + 3 * t'.val) := fun t' =>
    hg _ (.inr ⟨by omega, by have := t'.isLt; omega⟩)
  simp only [RtRd, e0, e1, e2, e3] at hb
  rcases hb with h | h | h | ⟨t', ht, h | ⟨j, hj, c, q, h0, h8, rfl⟩⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨t', ht, .inl h⟩))
  · obtain ⟨u0, u8⟩ := usize16_back hs (hlay t' ht j hj) h0 h8
    exact .inr (.inr (.inr ⟨t', ht, .inr ⟨j, hj, c, q, u0, u8, rfl⟩⟩))

omit [Host] in
/-- **Layer `j`'s buffer after writes** that miss its header's first 16 bytes, as it was before. -/
theorem LvlBuf.back {D : Nat} {p : BitVec 64} {d d' : MachineData} {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W) {j : Nat} (hj : ∀ i < 16, ¬W (off p (24 * j) + BitVec.ofNat 64 i))
    {b : BitVec 64 × Nat} (hb : LvlBuf D p d' j b) : LvlBuf D p d j b := by
  obtain ⟨hjD, c, q, h0, h8, rfl⟩ := hb
  obtain ⟨u0, u8⟩ := usize16_back hs hj h0 h8
  exact ⟨hjD, c, q, u0, u8, rfl⟩

omit [Host] in
/-- **`XSep` across writes** that miss the earlier trees' layers' `Vec`s' words (`hlay`) and
`layers`' headers' (`hbl`), under ghosts `g'` that keep its (the clones', the earlier trees' layers',
44): a block it names after them it named before (`RtRd.back`, `LvlBuf.back`). -/
theorem XSep.frame {t : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (h : XSep a t g d)
    (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (111 ≤ j ∧ j < 120) ∨ j = 44) → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hlay : ∀ t' : Fin 3, t'.val < t → ∀ j < (g (113 + 3 * t'.val)).toNat, ∀ i < 16,
      ¬W (off (g (112 + 3 * t'.val)) (24 * j) + BitVec.ofNat 64 i))
    (hbl : ∀ j ≤ a.D, ∀ i < 16, ¬W (off (g 44) (24 * j) + BitVec.ofNat 64 i)) : XSep a t g' d' := by
  have e44 : g' 44 = g 44 := hg 44 (.inr (.inr rfl))
  have rd : ∀ b, RtRd a t g' d' b → RtRd a t g d b := fun b =>
    RtRd.back (fun j hj => hg j (hj.imp_right .inl)) hs hlay
  have lb : ∀ j b, LvlBuf a.D (g' 44) d' j b → LvlBuf a.D (g 44) d j b := fun j b hb => by
    rw [e44] at hb
    exact LvlBuf.back hs (hbl j hb.1) hb
  refine ⟨fun b hb hp => by rw [e44]; exact h.1 b (rd b hb) hp, fun j b hb hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2 j b (lb j b hb) hp
  exact ⟨by rw [e44]; exact h1, fun hr => h2 (rd b hr), fun j' hj' hb' => h3 j' hj' (lb j' b hb')⟩

/-- **The headers `BL` reads** (the earlier trees' layers' `Vec`s' and `layers`') miss writes to the
stack and off the heap but for the pool's (`HeapFree`): they are in the heap (`RtBP`, `Built`). -/
theorem hdrs_frameT (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Nat}
    {Pl : RtState → DataMem → Prop} {σ : RtState} {g : Nat → BitVec 64} {d : MachineData}
    (hB : RtBP rt S σ0 m0 T sc a t Pl σ g d)
    {P : Array LeanVM.Parameters.E} {level : Nat} (hbl : Built σ0 m0 T sc.lines a σ d P a.D level (g 44))
    {W : BitVec 64 → Prop} (hR : ∀ x, W x → scratchRet m0 S x ∨ HeapFree σ0 m0 T sc a x) :
    (∀ t' : Fin 3, t'.val < t → ∀ j < (g (113 + 3 * t'.val)).toNat, ∀ i < 16,
      ¬W (off (g (112 + 3 * t'.val)) (24 * j) + BitVec.ofNat 64 i)) ∧
    ∀ j ≤ a.D, ∀ i < 16, ¬W (off (g 44) (24 * j) + BitVec.ofNat 64 i) := by
  have hH : ∀ y, (RtMem σ0 T sc.lines m0.dmem y ∨ InRegions (freedB a) y) → ¬W y := fun y hy hr =>
    (hR y hr).elim (rtMemT_not_stack hpre hy) fun ho => ho.not_heap hy
  refine ⟨fun t' ht j hj i hi hw => ?_, fun j hj i hi hw => ?_⟩
  · obtain ⟨ls, hL, -⟩ := hB.layers t' ht
    obtain ⟨hk, e⟩ := LayersAt.hdr hL hj hi
    rw [e] at hw
    exact hH _ ((hL.2.2.2.1.2.2 _ hk).1.imp_right taken_freed) hw
  · rw [off, addr_add] at hw
    exact hH _ ((hbl.2.1.2.2 (24 * j + i) (by omega)).1.imp_right taken_freed) hw

/-- **`OldBlk` across writes to the stack and off the heap** (`OffHeap`), from a cut's runtime facts
(`RtB`) and `layers`' block (`Built`): the headers it reads are in the heap (`hdrs_frameT`). -/
theorem OldBlk.frameT (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Nat}
    {Pl : RtState → DataMem → Prop} {σ : RtState} {g : Nat → BitVec 64} {d d' : MachineData}
    (hB : RtBP rt S σ0 m0 T sc a t Pl σ g d)
    {P : Array LeanVM.Parameters.E} {level : Nat} (hbl : Built σ0 m0 T sc.lines a σ d P a.D level (g 44))
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hR : ∀ x, W x → scratchRet m0 S x ∨ HeapFree σ0 m0 T sc a x)
    {b : BitVec 64 × Nat} (h : OldBlk σ0 T sc.lines a t g d' b) : OldBlk σ0 T sc.lines a t g d b :=
  have hh := hdrs_frameT hpre hB hbl hR
  OldBlk.frame hs hh.1 hh.2 h

/-- **`XSep` across writes to the stack and off the heap but for the pool's** (`HeapFree`, from a
cut's runtime facts and `layers`' block: `hdrs_frameT`), under ghosts `g'` that keep its. -/
theorem XSep.frameT (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Nat}
    {Pl : RtState → DataMem → Prop} {σ : RtState} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hB : RtBP rt S σ0 m0 T sc a t Pl σ g d)
    {P : Array LeanVM.Parameters.E} {level : Nat} (hbl : Built σ0 m0 T sc.lines a σ d P a.D level (g 44))
    (h : XSep a t g d) (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (111 ≤ j ∧ j < 120) ∨ j = 44) → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hR : ∀ x, W x → scratchRet m0 S x ∨ HeapFree σ0 m0 T sc a x) : XSep a t g' d' :=
  have hh := hdrs_frameT hpre hB hbl hR
  h.frame hg hs hh.1 hh.2

/-- **A block `BL` tracks**, nonempty, is live (`RtB`, `Built`). -/
theorem OldBlk.live {t : Nat} {σ : RtState} {g : Nat → BitVec 64} {d : MachineData}
    (hB : RtB rt S σ0 m0 T pool wp cell sc a t σ g d) {P : Array LeanVM.Parameters.E} {level : Nat}
    (hbl : Built σ0 m0 T sc.lines a σ d P a.D level (g 44)) {b : BitVec 64 × Nat}
    (h : OldBlk σ0 T sc.lines a t g d b) (hpos : 0 < b.2) : b ∈ σ.live := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨t', ht, hb⟩ | hb | ⟨t', hne, rfl⟩ | ⟨t', ht, hb⟩ | rfl | ⟨j, hj, c, q, h0, h8, rfl⟩
  · exact hB.live b h1 h2 h3
  · exact hB.later t' ht b hb
  · obtain ⟨pv, hP, -, -⟩ := hB.ps
    obtain ⟨⟨hv0, hv8, -, -⟩, -, -⟩ := hP.2.1
    have e := hB.phdr.block hv0 hv8
    refine ProverAsm.Transcript.X64Tier.ProverStateAt.live hP b ?_
    simp only [TranscriptTier.PsHeap.blocks, List.mem_append] at hb ⊢
    rw [e]
    exact hb
  · rcases hB.clones t' with ⟨h1, -⟩ | ⟨-, hlv, -⟩
    · exact absurd h1 hne
    · exact hlv
  · obtain ⟨ls, hL, -⟩ := hB.layers t' ht
    exact (R.LayersAt.blk hL hb hpos).2
  · exact hbl.1
  · obtain ⟨l, ⟨cap, q', u0, u8, -, -, -, hblk⟩, -⟩ := hbl.2.2 j hj
    obtain rfl := UsizeAt.unique h0 u0
    obtain rfl : q = q' := BitVec.eq_of_toNat_eq (UsizeAt.unique h8 u8)
    rcases hblk with h0' | ⟨hlv, -⟩
    · subst h0'
      exact absurd hpos (by simp)
    · exact hlv

omit [Host] in
/-- **`Built` across writes** that miss memory a call may change at the entry and the blocks it may
free (the layers' block's bytes are one or the other). -/
theorem Built.keep {σ : RtState} {d d' : MachineData} {P : Array LeanVM.Parameters.E} {D level : Nat}
    {p : BitVec 64} (h : Built σ0 m0 T sc.lines a σ d P D level p) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem) (hN : ∀ y, RtMem σ0 T sc.lines m0.dmem y → ¬W y)
    (hA : ∀ y, InRegions (freedB a) y → ¬W y) : Built σ0 m0 T sc.lines a σ d' P D level p := by
  obtain ⟨hlv, hnew, hj⟩ := h
  refine ⟨hlv, hnew.kept hk, fun j hjD => ?_⟩
  obtain ⟨l, hl, hc⟩ := hj j hjD
  have hx : ∀ i < 24, ¬W (off p (24 * j) + BitVec.ofNat 64 i) := fun i hi => by
    rw [off, addr_add]
    exact ((hnew.2.2 _ (by omega)).1).elim (hN _) fun h => hA _ (taken_freed h)
  refine ⟨l, R.LayerAt.keep hl hs hk hN hA hx, ?_⟩
  revert hc
  split
  · exact id
  · exact fun hc => ⟨hc.1, R.UsizeAt.keep hc.2 hs fun i hi => hx i (by omega)⟩

/-- **`Built` across a runtime call** (`RtPost`, the caller giving it `G`) entered at `d1` from the
local area's base, the live blocks apart from the runtime's memory, that keeps the live blocks of
`F` (`hkl`), `layers`' block and its layers' buffers among them (`hF`), `G` missing those. -/
theorem Built.rtCallF (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {σ σ' : RtState} {d1 d2 : MachineData}
    (hd : rspOf d1 = l - 8#64) {P : Array LeanVM.Parameters.E} {D level : Nat} {p : BitVec 64}
    (h : Built σ0 m0 T sc.lines a σ d1 P D level p) (hla : LiveApart σ d1.dmem) {G : BitVec 64 → Prop}
    (hpost : RtPost rt Sr σ σ' G d1 d2) {F : BitVec 64 × Nat → Prop}
    (hF : ∀ b, (b = (p, 24 * (D + 1)) ∨ ∃ j ≤ D, ∃ c q, UsizeAt d1.dmem (off p (24 * j)) c ∧
      UsizeAt d1.dmem (off (off p (24 * j)) 8) q.toNat ∧ b = (q, 24 * c)) → F b)
    (hkl : ∀ b ∈ σ.live, F b → b ∈ σ'.live) (hG : ∀ x, G x → ∀ b ∈ σ.live, F b → ¬InRange b.1 b.2 x) :
    Built σ0 m0 T sc.lines a σ' d2 P D level p := by
  obtain ⟨hlv, hnew, hj⟩ := h
  have hla' := hpost.2.2.1
  have hF0 := hF _ (.inl rfl)
  have hlv' := hkl _ hlv hF0
  refine ⟨hlv', ⟨fun i hi => hpost.1.2 _ (hnew.1 i hi), hnew.2.1,
    fun i hi => ⟨(hnew.2.2 i hi).1, hla'.1 _ hlv' i hi⟩⟩, fun j hjD => ?_⟩
  obtain ⟨l, hlj, hc⟩ := hj j hjD
  have hx : ∀ i < 24, ¬RtFoot σ Sr d1 (off p (24 * j) + BitVec.ofNat 64 i) ∧
      ¬G (off p (24 * j) + BitVec.ofNat 64 i) := fun i hi => by
    rw [off, addr_add]
    exact ⟨R.blk_not_foot hpre hSr hl hd hla hlv (hnew.mono fun _ => taken_freed) (by omega),
      fun hg => hG _ hg _ hlv hF0 (inRange_add_self (by omega))⟩
  refine ⟨l, R.LayerAt.rtCall hpre hSr hl hd hlj hla hpost hx fun c q h0 h8 _ hlvq =>
    have hFq := hF _ (.inr ⟨j, hjD, c, q, h0, h8, rfl⟩)
    ⟨hkl _ hlvq hFq, fun i hi hg => hG _ hg _ hlvq hFq (inRange_add_self hi)⟩, ?_⟩
  revert hc
  split
  · exact id
  · exact fun hc => ⟨hc.1, R.UsizeAt.keep hc.2 hpost.2.2.2.1 fun i hi hr => by
      rcases hr with hr | hr | hr | hr
      · exact (hx i (by omega)).1 (.inl hr)
      · exact (hx i (by omega)).1 (.inr (.inl hr))
      · exact (hx i (by omega)).2 hr
      · exact (hx i (by omega)).1 (.inr (.inr hr))⟩

/-- **`Built` across a runtime call** (`Built.rtCallF`) that keeps the live blocks and is given
nothing. -/
theorem Built.rtCall (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {σ σ' : RtState} {d1 d2 : MachineData}
    (hd : rspOf d1 = l - 8#64) {P : Array LeanVM.Parameters.E} {D level : Nat} {p : BitVec 64}
    (h : Built σ0 m0 T sc.lines a σ d1 P D level p) (hla : LiveApart σ d1.dmem)
    (hpost : RtPost rt Sr σ σ' (fun _ => False) d1 d2) (hkl : KeepsLive σ σ') :
    Built σ0 m0 T sc.lines a σ' d2 P D level p :=
  h.rtCallF hpre hSr hl hd hla hpost (F := fun _ => True) (fun _ _ => trivial) (fun b hb _ => hkl b hb)
    fun _ h => h.elim

/-- **`RtBP` across a runtime call** (`RtPost`, the caller giving it `G`) entered at `d1` from the
local area's base, that keeps the live blocks `BL` tracks (`OldBlk`, `hkl`), `G` missing the
`ProverState`'s bytes, the round constants, the `Leaves`' 288 bytes and the blocks `BL` reads
(`OldRd`; the entry's other live blocks need only stay live); the runtime
after it at `σ'` (`hrt'`, by `rt_callEffE`) with the pool's state `Pl'` (`hpool`), under ghosts `g'`
that keep the clones' and the earlier trees' layers'. -/
theorem RtBP.rtCallF (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {t : Nat} {σ σ' : RtState}
    {Pl Pl' : RtState → DataMem → Prop}
    {g g' : Nat → BitVec 64} {d1 d2 : MachineData} (hd : rspOf d1 = l - 8#64) (hk0 : Kept m0.dmem d1.dmem)
    (h : RtBP rt S σ0 m0 T sc a t Pl σ g d1) {G : BitVec 64 → Prop}
    (hpost : RtPost rt Sr σ σ' G d1 d2) (hkl : ∀ b ∈ σ.live, OldBlk σ0 T sc.lines a t g d1 b → b ∈ σ'.live)
    (hG : ∀ x, G x → ¬(InRange (reg m0 .rdx) 288 x ∨ InRange TranscriptTier.rcAddr TranscriptTier.rcSize x) ∧
      ¬InRange (reg m0 .rsi) (3 * leavesBytes) x ∧
      ∀ b ∈ σ.live, OldRd a t g d1 b → ¬InRange b.1 b.2 x)
    (hrt' : RtAtM rt σ0 m0 T sc.lines (freedB a) σ' d2) (hpool : Pl' σ' d2.dmem)
    (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (111 ≤ j ∧ j < 120)) → g' j = g j) :
    RtBP rt S σ0 m0 T sc a t Pl' σ' g' d2 := by
  have hk : Kept d1.dmem d2.dmem := hpost.1.2
  have hla' := hpost.2.2.1
  have hso := hpost.2.2.2.1
  have hown := hpost.2.2.2.2.1
  have hla : LiveApart σ d1.dmem := h.rt.2.1.1
  have hstk : ∀ y, scratch d1 Sr y → scratchRet m0 S y := fun y hy =>
    (callee_stack hpre hSr hl hd (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _))).1
  /- the `Leaves`' bytes: arguments', data memory, none `G` writes -/
  have hlvm : ∀ t' : Fin 3, ∀ x, InRegions (leavesFoot (off (reg m0 .rsi) (leavesBytes * t'.val)) (a.bufs t')
      (a.leaves t')) x → (d1.dmem.get? x).isSome := fun t' x hx =>
    hk0 x (regionsRc_mapped hpre (let ⟨r, hr, hxr⟩ := leaves_foot hpre t' hx; ⟨r, List.mem_append_left _ hr, hxr⟩))
  have hLG : ∀ t' : Fin 3, t < t'.val → ∀ x, InRegions (leavesFoot (off (reg m0 .rsi) (leavesBytes * t'.val))
      (a.bufs t') (a.leaves t')) x → ¬G x := fun t' ht' x hx hg => by
    rcases leaves_bytes hpre t' hx with h3 | ⟨b, hb, hin⟩
    · exact (hG x hg).2.1 h3
    · exact (hG x hg).2.2 b (h.later t' ht' b hb) (.inl ⟨t', ht', hb⟩) hin
  refine ⟨hrt', fun b hb h1 h2 => hkl _ (h.live b hb h1 h2) (.inl ⟨hb, h1, h2⟩),
    fun t' ht' b hb => hkl _ (h.later t' ht' b hb) (.inr (.inl ⟨t', ht', hb⟩)), hpool, fun t' => ?_,
    fun t' ht' => ?_, fun t' ht' x hx ho => ?_,
    R.PsAt.rtCallF hpre hSr hl hd h.ps h.rt hpost (F := OldRd a t g d1) (fun b hb hF => hkl b hb (.inr hF))
      (fun pv w0 w8 b hb => ?_)
      (fun x hx => ⟨(hG x hx).1, (hG x hx).2.2⟩),
    h.phdr.keep hso fun i hi hr => ?_, fun t' ht' => ?_⟩
  · rw [hg _ (.inl ⟨t', rfl⟩)]
    have hcl := h.clones t'
    refine hcl.keepF hk hso (fun hne hlv i hi hr => ?_)
      (fun hne hlv => hkl _ hlv (.inr (.inr (.inr (.inl ⟨t', hne, rfl⟩))))) hla'.1
    rcases hcl with ⟨h1, -⟩ | ⟨-, -, ⟨hmp, -, hb⟩, -⟩
    · exact hne h1
    rcases hr with hr | hr | hr | hr
    · exact hla.1 _ hlv i hi hr
    · exact new_not_stack hpre (hb i hi).1 (hstk _ hr)
    · exact (hG _ hr).2.2 _ hlv (.inr (.inr (.inl ⟨t', hne, rfl⟩))) (inRange_add_self hi)
    · have := hmp i hi
      rw [Option.isNone_iff_eq_none.mp hr] at this
      cases this
  · exact LeavesAt.keep (h.leaves t' ht') hso fun x hx hsome hr => by
      rcases hr with hr | hr | hr | hr
      · exact h.own t' ht' x hx hr
      · exact regions_not_stack hpre (leaves_foot hpre t' hx) (hstk _ hr)
      · exact hLG t' ht' x hx hr
      · rw [Option.isNone_iff_eq_none.mp hr] at hsome; cases hsome
  · rcases hown x ho with ho | ho | ho
    · exact h.own t' ht' x hx ho
    · have := hlvm t' x hx
      rw [Option.isNone_iff_eq_none.mp ho] at this
      cases this
    · exact hLG t' ht' x hx ho
  · refine .inr (.inl ?_)
    simp only [TranscriptTier.PsHeap.blocks, List.mem_append] at hb ⊢
    rw [h.phdr.block w0 w8] at hb
    exact hb
  · have hin : InRange (reg m0 .rdx) 288 (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) := inRange_add_self (by omega)
    have hrc : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])
        (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) := ⟨_, List.mem_append_left _ R.ps_mem, hin⟩
    rcases hr with hr | hr | hr | hr
    · exact R.psRc_not_own hpre h.rt (.inl hin) hr
    · exact regionsRc_not_stack hpre hrc (hstk _ hr)
    · exact (hG _ hr).1 (.inl hin)
    · have := hk0 _ (regionsRc_mapped hpre hrc)
      rw [Option.isNone_iff_eq_none.mp hr] at this
      cases this
  · have ht := t'.isLt
    rw [hg (111 + 3 * t'.val) (.inr ⟨by omega, by omega⟩), hg (112 + 3 * t'.val) (.inr ⟨by omega, by omega⟩),
      hg (113 + 3 * t'.val) (.inr ⟨by omega, by omega⟩)]
    obtain ⟨ls, hL, hof⟩ := h.layers t' ht'
    exact ⟨ls, R.LayersAt.rtCallF hpre hSr hl hd hL hla hpost (F := OldRd a t g d1)
      (fun b hb => .inr (.inr (.inr (.inl ⟨t', ht', hb⟩)))) (fun b hb hF => hkl b hb (.inr hF))
      (fun x hx _ b hb hF => (hG x hx).2.2 b hb hF), hof⟩

/-- **`RtB` across a runtime call** (`RtBP.rtCallF`) with the pool ready after it (`hpool`). -/
theorem RtB.rtCallF (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {t : Nat} {σ σ' : RtState}
    {g g' : Nat → BitVec 64} {d1 d2 : MachineData} (hd : rspOf d1 = l - 8#64) (hk0 : Kept m0.dmem d1.dmem)
    (h : RtB rt S σ0 m0 T pool wp cell sc a t σ g d1) {G : BitVec 64 → Prop}
    (hpost : RtPost rt Sr σ σ' G d1 d2) (hkl : ∀ b ∈ σ.live, OldBlk σ0 T sc.lines a t g d1 b → b ∈ σ'.live)
    (hG : ∀ x, G x → ¬(InRange (reg m0 .rdx) 288 x ∨ InRange TranscriptTier.rcAddr TranscriptTier.rcSize x) ∧
      ¬InRange (reg m0 .rsi) (3 * leavesBytes) x ∧
      ∀ b ∈ σ.live, OldRd a t g d1 b → ¬InRange b.1 b.2 x)
    (hrt' : RtAtM rt σ0 m0 T sc.lines (freedB a) σ' d2)
    (hpool : PoolNowA σ0 m0 T pool wp cell sc a σ' d2.dmem)
    (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (111 ≤ j ∧ j < 120)) → g' j = g j) :
    RtB rt S σ0 m0 T pool wp cell sc a t σ' g' d2 :=
  RtBP.rtCallF hpre hSr hl hd hk0 h hpost hkl hG hrt' hpool hg

/-- **`RtB` across a runtime call** (`RtB.rtCallF`) that keeps the live blocks and is given
nothing. -/
theorem RtB.rtCall (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {t : Nat} {σ σ' : RtState}
    {g g' : Nat → BitVec 64} {d1 d2 : MachineData} (hd : rspOf d1 = l - 8#64) (hk0 : Kept m0.dmem d1.dmem)
    (h : RtB rt S σ0 m0 T pool wp cell sc a t σ g d1) (hpost : RtPost rt Sr σ σ' (fun _ => False) d1 d2)
    (hkl : KeepsLive σ σ') (hrt' : RtAtM rt σ0 m0 T sc.lines (freedB a) σ' d2)
    (hpool : PoolNowA σ0 m0 T pool wp cell sc a σ' d2.dmem)
    (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (111 ≤ j ∧ j < 120)) → g' j = g j) :
    RtB rt S σ0 m0 T pool wp cell sc a t σ' g' d2 :=
  h.rtCallF hpre hSr hl hd hk0 hpost (fun b hb _ => hkl b hb) (fun _ h => h.elim) hrt' hpool hg

end

/-- **Tree `t`'s `Leaves`' words** (`lv`): ghost `90 + i` the word at `8 i` of its 96 bytes at the
entry. -/
def LvG (m0 : MachineData) (t : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ i < 11, g (90 + i) = word m0.dmem (off (reg m0 .rsi) (leavesBytes * t + 8 * i))

/-- **The `fours`' capacity** (ghost 93) is below `2^63`: a `Vec`'s. -/
theorem LvG.cap4 {m0 : MachineData} {t : Nat} {g : Nat → BitVec 64} (hlv : LvG m0 t g) {b : LeavesBufs}
    {l : LeafVecs} (hl : LeavesAt m0.dmem (off (reg m0 .rsi) (leavesBytes * t)) b l) :
    (g 93).toNat < 2 ^ 63 := by
  obtain ⟨-, ⟨⟨⟨cap, hu, -, -, -, hc, -⟩, -⟩, -⟩, -⟩ := hl
  rw [off_off] at hu
  have h3 := hlv 3 (by omega)
  rw [show 90 + 3 = 93 from rfl, show leavesBytes * t + 8 * 3 = leavesBytes * t + 24 by omega,
    word_of_usizeAt hu] at h3
  rw [h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hc


/-! ## `next`'s capacity -/

/-- `y`'s bits from 2 to 58: `y` rounded down to a multiple of four, `y < 2^59`. -/
theorem and_mask (y : Nat) (h : y < 2 ^ 59) : y &&& 576460752303423484 = y / 4 * 4 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show 576460752303423484 = 2 ^ 2 * (2 ^ 57 - 1) + 0 by rfl,
    show y / 4 * 4 = 2 ^ 2 * (y / 2 ^ 2) + 0 by omega, ← Nat.div_add_mod y (2 ^ 2),
    Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide)), Nat.testBit_two_pow_mul_add _ (by decide),
    Nat.testBit_two_pow_mul_add _ (by decide)]
  rw [Nat.mul_add_div (by decide), Nat.mod_div_self, Nat.add_zero]
  split
  · simp
  · rw [Nat.testBit_two_pow_sub_one]
    rcases Nat.lt_or_ge (i - 2) 57 with h2 | h2
    · simp [h2]
    · simp [show ¬ (i - 2 < 57) by omega]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul (by omega))
        (Nat.pow_le_pow_right (by decide) h2))

/-- **`next`'s capacity** as the code computes it from a level's length `n` and the tail's flag
`ne`: `⌊n / 4⌋ + ne` rounded up to a multiple of four, for `n` below `2^60`. -/
theorem capOf_toNat [Kraken.Labels] (env : Env) (n ne : Sym) (hn : (n.eval env).toNat < 2 ^ 60)
    (hne : (ne.eval env).toNat ≤ 1) :
    ((Sym.bin .and .W64 (.bin .add .W64 (.lit 3) (.bin .add .W64 (.bin .shr .W64 n (.lit 2)) ne)) mask).eval
      env).toNat = ((n.eval env).toNat / 4 + (ne.eval env).toNat + 3) / 4 * 4 := by
  have h2 : shiftCount .W64 (BitVec.ofNat 64 2) = 2 := by decide
  simp only [mask, Sym.eval, BinOp.apply, low_W64, ext_W64, h2, BitVec.toNat_and,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show ((n.eval env).ushiftRight 2).toNat = (n.eval env).toNat / 2 ^ 2 from by
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]]
  have e : (3 % 2 ^ 64 + ((n.eval env).toNat / 2 ^ 2 + (ne.eval env).toNat) % 2 ^ 64) % 2 ^ 64 =
      (n.eval env).toNat / 4 + (ne.eval env).toNat + 3 := by
    rw [Nat.mod_eq_of_lt (a := 3) (by decide), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [e, Nat.mod_eq_of_lt (a := 576460752303423484) (by decide), and_mask _ (by omega)]

/-- **`next`'s capacity** (the code's `capS`, the word at 96), the level ghost 62, the tail's flag
ghost 84. -/
theorem capS_toNat [Kraken.Labels] (env : Env) (hn : (env.vars 62).toNat < 2 ^ 60) (hne : (env.vars 84).toNat ≤ 1) :
    (capS.eval env).toNat = ((env.vars 62).toNat / 4 + (env.vars 84).toNat + 3) / 4 * 4 :=
  capOf_toNat env nL neS hn hne

end

end ProverAsm.Bus.X64.Products.BL
