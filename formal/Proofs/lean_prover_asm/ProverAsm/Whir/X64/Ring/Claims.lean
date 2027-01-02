module

public import ProverAsm.Whir.X64.Ring.Start
public import ProverAsm.Whir.X64.Ring.Walks
import all ProverAsm.Whir.X64.Ring.Walks
public import ProverAsm.Whir.X64.Ring.Stops
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Commit.X64.Digests
public import ProverAsm.Runtime.X64.CallRule
public import ProverAsm.Whir.X64.Ring.Ends
import Elf.X64.Sym.Cfg.RtPost
public meta import ProverAsm.Whir.X64.Ring.Walks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The ring switch's claims phase, step by step

The fragment runs from `m0` (`RingPre`, `Ring.Start`) with the outer memory `OutR`: the runtime's memory and the
stack below the frame at `m0`, but the start's regions (`ringRegions`) and the claim's slices and point (`ringOut`),
which the `memcpy`s read. At `c0` the state is the start (`P0`); the walk
`w0` reaches `malloc`'s call for the states' buffer, and `malloc` returns at `cM` with `PM` (`c0_call`): the
runtime along the fragment, the block in RAX (ghost 26) null or handed out along the fragment, and the regions'
ghosts the start's (`BaseR`). From `cM` a null block ends at `handle_error`, a block is region 5 of `cN`
(`cM_step`). `__tls_get_addr` takes `cN` to `cT` (`cN_call`); `memcpy` of the claim's slices to the frame takes
`cT` to `cS` (`cT_call`, `PS`), the claim's own fold refuted by the slices' capacity.

The steps take `ringOut` off the callees' footprint (`RegionsOff`, `ringOut_off`) as a hypothesis.
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Contract.Whir
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked

set_option Elab.async false

@[expose] public section

section
variable [Host]

/-- The ranges the fragment keeps off its outer memory: the start's regions, the claim's slices (`1536` bytes), its
point of `n` coordinates, and the read-only data (`ringRodata`: the tables and `duplex`'s round constants). -/
def ringOut (b : RingBufs) (n : Nat) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  ringRegions m0 ++ [(b.slices, 1536), (b.point, 24 * n)] ++ ringRodata

/-- The fragment's outer memory: the runtime's memory and the stack below the frame at `m0`, but `ringOut`. -/
abbrev OutR (S : Nat) (σ0 : RtState) (b : RingBufs) (n : Nat) (m0 : MachineData) : BitVec 64 → Prop :=
  OutO S σ0 m0 (ringOut b n m0)

theorem inRegions_out {m0 : MachineData} {b : RingBufs} {n : Nat} {p : BitVec 64}
    (h : InRegions (ringRegions m0) p) : InRegions (ringOut b n m0) p :=
  let ⟨r, hr, hin⟩ := h
  ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hin⟩

/-- A frame byte is in the kept ranges (region 0 of `ringRegions`). -/
theorem inFrag_out {m0 : MachineData} {b : RingBufs} {n : Nat} {a : BitVec 64} (h : InFrag m0 18008 a) :
    InRegions (ringOut b n m0) a :=
  ⟨(rspOf m0 - BitVec.ofNat 64 8, 18016), by simp [ringOut, ringRegions], h⟩

/-- The facts at `c0`: the state is the start. -/
def P0 (m0 : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop := d = m0

/-- The ghosts of the regions after the frame are the start's: the GOT slots, the claim, the sponge; and so are
the claim's first five words' (21 to 25) and the sponge's first four (29 to 32). -/
def BaseR (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 18 = gotAddr "malloc" ∧ g 19 = gotAddr "memcpy" ∧ g 20 = claimOf m0 ∧ g 28 = openRingLoc.ps m0 ∧
    ∀ j ∈ [21, 22, 23, 24, 25, 29, 30, 31, 32], g j = startG m0 j

/-- **The runtime only took blocks along the fragment**, from `σ0` at `m0` to `σ`: the threads are the same, and each block live at `σ` was live at `σ0` or has only bytes that were the runtime's at `m0` or not data memory then. -/
def Grown (σ0 : RtState) (m0 : MachineData) (σ : RtState) : Prop :=
  SameThreads σ0 σ ∧ ∀ b ∈ σ.live, b ∈ σ0.live ∨ ∀ i < b.2, σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i)

omit [Host] in
theorem Grown.start (σ0 : RtState) (m0 : MachineData) : Grown σ0 m0 σ0 := ⟨⟨rfl, rfl⟩, fun _ h ↦ .inl h⟩

/-- A call that takes no block. -/
theorem Grown.same {rt : Runtime} {S : Nat} {G : BitVec 64 → Prop} {σ0 σ σ' : RtState} {m0 m m' : MachineData} (h : Grown σ0 m0 σ) (hpost : RtPost rt S σ σ' G m m')
    (hl : σ'.live = σ.live) : Grown σ0 m0 σ' :=
  have ht : SameThreads σ σ' := hpost.2.2.2.2.2.2
  ⟨⟨ht.1.trans h.1.1, ht.2.trans h.1.2⟩, fun b hb ↦ h.2 b (hl ▸ hb)⟩

/-- An allocation. -/
theorem Grown.alloc {rt : Runtime} {S n : Nat} {p : BitVec 64} {al : BitVec 64 → Prop} {why : Prop} {σ0 σ σ' : RtState} {m0 m m' : MachineData} (h : Grown σ0 m0 σ)
    (hk : KeptRel (rtRel σ0.own) m0.dmem m.dmem) (hσ : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a) (ha : Allocated rt S σ σ' m m' p n al why) : Grown σ0 m0 σ' := by
  have ht : SameThreads σ σ' := ha.1.2.2.2.2.2.2
  refine ⟨⟨ht.1.trans h.1.1, ht.2.trans h.1.2⟩, fun b hb ↦ ?_⟩
  rcases ha.2.1 with ⟨-, hl⟩ | ⟨-, hH, -, hl⟩
  · exact h.2 b (hl.1 ▸ hb)
  · rw [hl] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · refine .inr fun i hi ↦ ?_
      rcases (hH.2.2 i hi).1 with h | h | h
      · exact hσ _ h
      · exact hk.isNoneRt h
      · exact h.elim
    · exact h.2 b hb

/-- The facts at `cM` and `cN`: the direction flag clear; the regions' ghosts the start's; the runtime along the
fragment at some `σ`; the states' buffer (ghost 26) null, or `1560` bytes handed out along the fragment and
aligned as `malloc`'s. -/
def PM (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ BaseR m0 g ∧ ∃ σ, Grown σ0 m0 σ ∧ RtF rt σ0 0 sc m0 σ d ∧
    ((g 26 = 0 ∧ Host.refuses) ∨ (g 26 ≠ 0 ∧ FreshF σ0 σ m0 (g 26, 1560) d ∧ MallocAligned 1560 (g 26)))

/-- The facts from `cN` on: the direction flag clear; the regions' ghosts the start's; the runtime along the
fragment at some `σ`; the states' buffer (ghost 26) `1560` bytes handed out along the fragment, aligned as
`malloc`'s; and so the blocks `xs g`. -/
def PB (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData)
    (xs : (Nat → BitVec 64) → List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ BaseR m0 g ∧ g 26 ≠ 0 ∧ MallocAligned 1560 (g 26) ∧ ∃ σ, Grown σ0 m0 σ ∧ RtF rt σ0 0 sc m0 σ d ∧
    FreshF σ0 σ m0 (g 26, 1560) d ∧ ∀ x ∈ xs g, FreshF σ0 σ m0 x d

/-- The facts from `cS` on: `PB`, and the claim's slices `sHat` copied to `10280(%rsp)`. -/
def PS (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData) (sHat : List E)
    (xs : (Nat → BitVec 64) → List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB rt σ0 sc m0 xs g d ∧ BytesAt d.dmem (off (rspOf m0) 10280) (sHat.flatMap E.toBytes)

/-- The point's copy (ghost 27) of `24 n` bytes as a block handed out along the fragment: none for an empty
point or a failed `malloc`. -/
def copyB (n : Nat) (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  if g 27 = 0 ∨ n = 0 then [] else [(g 27, 24 * n)]

/-- The facts at `cP`, after `malloc` of the point's copy (a point of `n > 0` coordinates): `PS` with the copy,
aligned as `malloc`'s and apart from the states' buffer. -/
def PP (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData) (sHat : List E) (n : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS rt σ0 sc m0 sHat (copyB n) g d ∧ 0 < n ∧ (g 27 = 0 → Host.refuses) ∧
    (g 27 ≠ 0 → MallocAligned (24 * n) (g 27) ∧ Apart (g 26) 1560 (g 27) (24 * n))

/-- The point's copy (ghost 27) from `cQ` on: `8` for an empty point, else a block of `24 len` bytes, aligned as
`malloc`'s and apart from the states' buffer, holding the point. -/
abbrev CopyAt (point : List E) (g : Nat → BitVec 64) (dm : DataMem) : Prop :=
  point = [] ∧ g 27 = 8 ∨ point ≠ [] ∧ g 27 ≠ 0 ∧ MallocAligned (24 * point.length) (g 27) ∧
    Apart (g 26) 1560 (g 27) (24 * point.length) ∧ EsAt dm (g 27) point

/-- The facts at `cQ` and `cJ`: `PS` with the point's copy, which holds the point (`CopyAt`). -/
def PJ (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS rt σ0 sc m0 sHat (copyB point.length) g d ∧ CopyAt point g d.dmem

/-- The facts at `cK`: `PJ`, and the slices' second copy at `5248(%rsp)`. -/
def PK (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PJ rt σ0 sc m0 sHat point g d ∧ BytesAt d.dmem (off (rspOf m0) 5248) (sHat.flatMap E.toBytes)

/-- The facts at `cB` and at the samples' entry: `PJ`, and the slices in the claim's state, `24` bytes into the
states' buffer. -/
def PC (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PJ rt σ0 sc m0 sHat point g d ∧ BytesAt d.dmem (g 26 + BitVec.ofNat 64 24) (sHat.flatMap E.toBytes)

omit [Host] in
/-- The point's copy is kept by a change of memory that keeps the copy's bytes. -/
theorem CopyAt.frame {point : List E} {g : Nat → BitVec 64} {dm dm' : DataMem} (h : CopyAt point g dm)
    (hs : point ≠ [] → g 27 ≠ 0 → Apart (g 26) 1560 (g 27) (24 * point.length) → ∀ i < 24 * point.length,
      dm'.get? (g 27 + BitVec.ofNat 64 i) = dm.get? (g 27 + BitVec.ofNat 64 i)) : CopyAt point g dm' := by
  rcases h with h | ⟨h1, h2, h3, h4, hnw, hb⟩
  · exact .inl h
  · exact .inr ⟨h1, h2, h3, h4, hnw, fun i hi =>
      (hs h1 h2 h4 i (by rwa [ProverAsm.Bus.X64.LayoutTables.esBytes_length] at hi)).trans (hb i hi)⟩

theorem BaseR.congr {m0 : MachineData} {g g' : Nat → BitVec 64} (h : BaseR m0 g)
    (he : ∀ j, j ≠ 26 → j ≠ 27 → g' j = g j) : BaseR m0 g' := by
  obtain ⟨h18, h19, h20, h28, hj⟩ := h
  refine ⟨(he 18 (by decide) (by decide)).trans h18, (he 19 (by decide) (by decide)).trans h19,
    (he 20 (by decide) (by decide)).trans h20, (he 28 (by decide) (by decide)).trans h28, fun j hj' => ?_⟩
  have : j ≠ 26 ∧ j ≠ 27 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    omega
  exact (he j this.1 this.2).trans (hj j hj')

/-- The point's copy's size as the code computes it. -/
theorem sz24_eval {env : Env} {n : Nat} (h : env.vars 23 = BitVec.ofNat 64 n) :
    sz24.eval env = BitVec.ofNat 64 (24 * n) := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (env.vars 23) (BitVec.ofNat 64 8))
    (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (env.vars 23) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
  simp only [BinOp.apply, low_W64, ext_W64, h]
  rw [show 24 * n = n * 8 + n * 8 * 2 by omega, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_mul, BitVec.ofNat_mul]

/-- The first five regions of the cuts, at ghosts the start's, are the start's (`ringRegions`). -/
theorem rs0_regions {m0 : MachineData} {g : Nat → BitVec 64} (h17 : g 17 = Fragment.fragBase m0)
    (hb : BaseR m0 g) : rs0.map (fun p => (g p.1, p.2)) = ringRegions m0 := by
  obtain ⟨h18, h19, h20, h28, -⟩ := hb
  simp only [rs0, List.map_cons, List.map_nil, h17, h18, h19, h20, h28]
  rfl

/-- Region `r < 5` of a cut whose regions begin with `rs0`, at ghosts the start's. -/
theorem region_lt5 {A : Cut2} {X : List (Nat × Nat)} (hrs : A.rs = rs0 ++ X) {m0 : MachineData}
    {g : Nat → BitVec 64} (h17 : g 17 = Fragment.fragBase m0) (hb : BaseR m0 g) {r : Nat} (hr : r < 5) :
    (A.regions g)[r]? = (ringRegions m0)[r]? := by
  rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [rs0]; omega), ← rs0_regions h17 hb,
    List.getElem?_map]

/-- The start's regions are not empty. -/
theorem ringRegions_pos {m0 : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (ringRegions m0)[r]? = some (b, n)) : 0 < n := by
  match r, h with
  | 0, h | 1, h | 2, h | 3, h | 4, h => simp only [ringRegions, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at h; omega
  | _ + 5, h => simp [ringRegions] at h

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex : BitVec 64} {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat}
  {point sHat : List E} {m0 : MachineData}

/-- **The fragment's kept ranges are off the callees' footprint**: the start's regions (`ring_off`), the claim's
slices and point, and the read-only data, mapped at the start. -/
theorem ringOut_off (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {pc : Int64}
    (hA : At2 k m0 8 Out H c0 P (startG m0) ⟨m0, pc⟩ (rtRel σ0.own)) : RegionsOff σ0 S m0 (ringOut b point.length m0)
      := by
  have hoff := ring_off h hS hA
  obtain ⟨hRt, -, -, -, -, hrs, -, ⟨-, -, ⟨-, hpt⟩, ⟨-, hsl⟩⟩, hlen, -, -, ⟨hreg, hro'⟩, -⟩ := h
  have hmap : ∀ {a : BitVec 64} {xs : List E}, NoWrap a (24 * xs.length) ∧ BytesAt m0.dmem a (xs.flatMap E.toBytes) →
      Mapped m0.dmem a (24 * xs.length) := fun hx i hi => by
    rw [hx.2 i (by rw [ProverAsm.Bus.X64.LayoutTables.esBytes_length]; exact hi)]
    rfl
  have hsm : Mapped m0.dmem b.slices 1536 := by
    have := hmap hsl
    rwa [hlen] at this
  have hro : RegionsOff σ0 S m0 ringRodata :=
    regionsOff_offStack hRt.1 (fun r hr => (hro' r hr).1) (fun r hr i hi => ((hrs r hr).2 i hi).1)
      fun r hr => (hrs r hr).1
  exact (hoff.append ((Fragment.regionsOff_sub hRt.1 hreg (r := (b.slices, 24 * sHat.length))
    (by simp [RingLoc.regions, RingLoc.args]) (by simp [hlen]) hsm).append
    (Fragment.regionsOff_sub hRt.1 hreg (r := (b.point, 24 * point.length))
      (by simp [RingLoc.regions, RingLoc.args]) (Nat.le_refl _) (hmap hpt)))).append hro

/-- The point's ghosts: its buffer (22) and its length (23), whose `24` bytes per coordinate do not wrap. -/
theorem point_ghosts (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    {g : Nat → BitVec 64} (hb : BaseR m0 g) :
    g 22 = b.point ∧ g 23 = BitVec.ofNat 64 point.length ∧ 24 * point.length < 2 ^ 64 := by
  have hcl := claimOf_eq h
  obtain ⟨-, -, -, -, -, -, -, ⟨-, -, ⟨⟨cap, -, h8, h16, -, -, hp0, -⟩, hpt⟩, -⟩, -⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [hb.2.2.2.2 22 (by simp)]
    show word m0.dmem (off (claimOf m0) 8) = _
    rw [hcl, ProverAsm.Bus.X64.word_of_usizeAt h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [hb.2.2.2.2 23 (by simp)]
    show word m0.dmem (off (claimOf m0) 16) = _
    rw [hcl, ProverAsm.Bus.X64.word_of_usizeAt h16]
  · have hnw := hpt.1
    unfold NoWrap at hnw
    have : b.point.toNat ≠ 0 := fun h0 => hp0 (BitVec.eq_of_toNat_eq h0)
    omega

omit [Host] in
/-- **A block handed out along the fragment misses ranges off the callees' footprint**, which were data memory and
none of the runtime's at the start. -/
theorem fresh_not_out {R : List (BitVec 64 × Nat)} (hoff : RegionsOff σ0 S m0 R) {σ : RtState} {d : MachineData}
    {x : BitVec 64 × Nat} (h : FreshF σ0 σ m0 x d) {p : BitVec 64} (hp : InRange x.1 x.2 p) : ¬ InRegions R p :=
  fun hin => by
    obtain ⟨hno, hsome, -⟩ := hoff p hin
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange h.2.2.2.1 hp
    rcases h.2.2.2.2 i hi with ho | hu
    · exact hno ho
    · unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at hsome
      cases hsome

/-- **An argument or read-only data is apart from the frame** with its return slot. -/
theorem arg_apart (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) {r : BitVec 64 × Nat} (hx : r ∈ openRingLoc.args b point sHat m0 ++ ringRodata) (hn : 0 < r.2) :
    (rspOf m0).toNat + 18008 ≤ r.1.toNat ∨ r.1.toNat + r.2 ≤ (rspOf m0).toNat - 8 := by
  have hoff := offStack_of_mem h ((List.mem_append.mp hx).elim
    (fun h => List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _))
  obtain ⟨hRt, -, -, -, -, -, -, -, -, -, -, -, hF, hapF, -⟩ := h
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 (openRingLoc.regions b point sHat m0 ++ ringRodata) m0 ringRodata := hF
  have hfs : Apart (rspOf m0 - BitVec.ofNat 64 8) (18008 + 8) r.1 r.2 :=
    frame_apart hF hRt.1 hS hn hoff
      fun p h1 h2 => hapF p h1 (by
        obtain ⟨_, hy, hin⟩ := h2
        rw [List.mem_singleton] at hy
        subst hy
        exact ⟨_, hx, hin⟩)
  unfold Apart at hfs
  rw [Fragment.sub_toNat hF.1] at hfs
  have := hF.1
  omega

/-- **An argument's bytes are kept by a walk** whose writes are in the frame region, from a cut whose dirty ranges
are in it: the argument is apart from the frame and kept off the outer memory. -/
theorem arg_walk (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) {a : BitVec 64} {xs : List E} (hx : (a, 24 * xs.length) ∈ openRingLoc.args b point sHat m0)
    (hb : BytesAt m0.dmem a (xs.flatMap E.toBytes))
    (hO : ∀ i < 24 * xs.length, InRegions (ringOut b point.length m0) (a + BitVec.ofNat 64 i))
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) A P g st (rtRel σ0.own))
    (hdirty : DirtyFrag 18008 A = true) {S' : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) S' d)
    {lim : List (Nat × Nat × Nat)} (hlim : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 18008 + 8)) = true)
    (hw : writesWithin S' lim = true) : BytesAt d.dmem a (xs.flatMap E.toBytes) := fun i hi => by
  have hi' : i < 24 * xs.length := by rwa [ProverAsm.Bus.X64.LayoutTables.esBytes_length] at hi
  have hfs : (rspOf m0).toNat + 18008 ≤ a.toNat ∨ a.toNat + 24 * xs.length ≤ (rspOf m0).toNat - 8 :=
    arg_apart h hS (List.mem_append_left _ hx) (show 0 < 24 * xs.length by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, hF, -⟩ := h
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 (openRingLoc.regions b point sHat m0 ++ ringRodata) m0 ringRodata := hF
  have hnw : a.toNat + 24 * xs.length ≤ 2 ^ 64 := (hreg.1 _ (List.mem_append_left _ hx)).1.1
  have hnF : ¬ InFrag m0 18008 (a + BitVec.ofNat 64 i) := fun hin => by
    rw [hF.inFrag_iff, toNat_add_ofNat _ _ (by omega)] at hin
    omega
  have hd := hdirty
  simp only [DirtyFrag, Bool.and_eq_true, beq_iff_eq] at hd
  refine ((hA.frame.trans (hm.sameOutside_within hA.wf hw)) _ ?_).trans (hb i hi)
  rintro ((h | h | h | h) | h)
  · exact hnF (dirty_inFrag hA hdirty h)
  · exact h
  · exact h.2 (hO i hi')
  · unfold Unm at h
    rw [hb i hi] at h
    simp at h
  · exact hnF (inFrag_of_inLim (region0 hA (size := 18008) hd.1 st.data) hF.noWrap hlim h)

/-- **A frame byte is kept by a call into the runtime** entered at the frame's base with `Sr + 8 ≤ S`, at a
runtime state that owns only what the start's owned or what was not data memory then, its gift apart from the
frame. -/
theorem frame_rtPost {rs ix : List (BitVec 64 × Nat)} (hF : FragmentFrame σ0 pool wp cell T sc S 18008 rs m0 ix) (hstk :
    StackOk m0 S) (hS : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) {σ σ' : RtState} (hσ : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a) {d1 d2 : MachineData}
    (hrsp : rspOf d1 = fragBase m0) (hk : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) {G : BitVec 64 → Prop}
    (hG : ∀ a, G a → ¬ InFrag m0 18008 a) (hpost : RtPost rt Sr σ σ' G d1 d2) {a : BitVec 64}
    (ha : InFrag m0 18008 a) : d2.dmem.get? a = d1.dmem.get? a :=
  hpost.2.2.2.1 a fun h => by
    have hc := hF.call_apart hstk hSr hG (fun a h => (hσ a h).imp_right .inl) hrsp (fun _ h => h) ha
    rcases h with h | h | h | h
    · exact hc (.inl h)
    · exact hc (.inr (.inl h))
    · exact hc (.inr (.inr h))
    · have := hk.getRt (hF.byte ha).1 (hF.isSome hstk hS ha)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this

/-- **A frame slot's bytes are kept by a call** entered at the frame's base with `Sr + 8 ≤ S` that writes `W`,
apart from them, and its own stack. -/
theorem slot_call {rs ix : List (BitVec 64 × Nat)} (hF : FragmentFrame σ0 pool wp cell T sc S 18008 rs m0 ix)
    (hstk : StackOk m0 S) (hSr : Sr + 8 ≤ S) {d1 d2 : MachineData} (hrsp : rspOf d1 = fragBase m0)
    {o : Nat} {xs : List UInt8} (ho : o + xs.length ≤ 18008) {W : BitVec 64 → Prop}
    (hW : ∀ i < xs.length, ¬ W (off (rspOf m0) o + BitVec.ofNat 64 i)) {dm : DataMem}
    (hs : SameOutside dm d2.dmem fun a => W a ∨ scratch d1 Sr a) (hb : BytesAt dm (off (rspOf m0) o) xs) :
    BytesAt d2.dmem (off (rspOf m0) o) xs := fun i hi =>
  (hs _ fun h => h.elim (hW i hi) fun hsc => hF.call_apart hstk hSr (X := fun _ => False) (σ' := σ0)
    (fun _ h => h.elim) (fun _ h => .inl h) hrsp (G := fun _ => False) (fun _ h => h)
    (hF.inFrag_slot (o := o) (n := xs.length) ho (inRange_add hi)) (.inr (.inl hsc))).trans
    (hb i hi)

/-- **`malloc`'s call from the start to `cM`**: from `c0`, through `w0` and `malloc`'s contract (with
`Sr + 8 ≤ S` bytes of stack), the run reaches `cM` with `PM`; a null block there is this call's answer. -/
theorem c0_call (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) c0 (P0 m0) (startG m0) st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0)
      (fun _ _ => False) cM
      (PM rt σ0 sc m0) g' st2 (rtRel σ0.own) ∧ (g' 26 = 0 → NullFrom st "malloc" st2)) st := by
  obtain ⟨d, pc⟩ := st
  have hd : m0 = d := hA.p.symm
  subst hd
  have hS8 : 8 ≤ S := by omega
  have hoff := ringOut_off h hS8 hA
  obtain ⟨hRt, h16, hdf, -, -, -, -, -, -, -, -, -, hF, -⟩ := h
  have hstk : StackOk m0 S := hRt.1
  obtain ⟨hok, hcov, hwr, hrspS, hrdiS⟩ := w0_malloc_ok
  refine At2.walkReach (cuts := cuts) (jt := jt) hp hA w0 ⟨rfl, trivial⟩ ⟨fun st1 hh hr1 => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hb0 : (c0.envAt k (startG m0) m0).base 0 = fragBase m0 := base17 hA
  have hrsp : rspOf st1.data = fragBase m0 := by
    have := hm.regs _ _ hrspS
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (BitVec.add_zero _)
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrt1 : RtF rt σ0 0 sc m0 σ0 st1.data := RtF.walk hF hstk hS8 hA rfl (rtF_start hRt) hm (by decide) hwr
  have hPc : RtPre rt Sr σ0 st1.data :=
    callee_rtPre_rt hRt hSr hrsp hk1 hrt1.1 hrt1.2.1 hrt1.2.2.1 fun _ h => .inl h
  have hrdi : (reg st1.data .rdi).toNat = 1560 := by
    rw [show reg st1.data .rdi = _ from hm.regs _ _ hrdiS]
    rfl
  have hreg : ∀ (r : Nat) (a : BitVec 64) (n : Nat), (c0.envAt k (startG m0) m0).regions[r]? = some (a, n) →
      ∀ i < n, InRegions (ringOut b point.length m0) (a + BitVec.ofNat 64 i) := fun r a n hr i hi =>
    inRegions_out ⟨(a, n), List.mem_of_getElem? (by rw [c0_env_regions] at hr; exact hr),
      inRange_add (a := a) hi⟩
  refine Eventually.mono (At2.call (H' := fun _ _ => False) (P' := fun g d => PM rt σ0 sc m0 g d ∧ (g 26 = 0 → NullFrom ⟨m0, pc⟩ "malloc" ⟨d, Host.addrOf (k + 89)⟩))
    hA hm hpc (Spec.reaches (hmal σ0)) ⟨hPc, by rw [hrdi]; decide,
    .of (by rw [hrsp, Fragment.fragBase_toNat hF.1]; have : (rspOf m0).toNat % 16 = 0 := h16; have := hF.1; omega) (hm.df.trans hdf)⟩ rfl (σ := [])
    (res := [(.rax, 26)]) (resM := []) (p := 5) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone) hok ?_)
    fun st2 h => ⟨_, { h with p := h.p.1 }, fun h0 => by
      obtain ⟨d2, pc2⟩ := st2
      obtain rfl : pc2 = Host.addrOf (k + 89) := h.pc
      exact h.p.2 h0⟩
  intro st2 ⟨⟨⟨σ1, hal⟩, hdf2⟩, hsp2, hr2⟩
  have hpost := hal.1
  refine ⟨call_effOf_rt (outO_own hoff) (outO_below hoff) hstk hSr hA hm hrsp (fun _ h => .inl h)
      (fun r a n hr i hi => callee_off hoff hstk hSr (fun _ h => .inl h) hrsp (hreg r a n hr i hi))
      (fun _ h => h.elim) hpost,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cM] at hq,
    fun q hq => by simp [cM] at hq,
    fun a ha => .inl (covered_all (ex := exOf [(.rax, 26)] []) (gC_gok _ _ _ _ _) hcov
      (ha.resolve_right fun h => h)), ⟨hdf2, ?_, σ1, (Grown.start σ0 m0).alloc hk1 (fun _ h => .inl h) hal, ⟨hpost.2.1, hpost.2.2.1, hpost.got, fun a ha => ?_,
      fun b' hb' _ => ?_⟩, ?_⟩, fun h0 => ⟨st1, ⟨hr1, hpc.1, hpc.2⟩, by rw [hpc.2, ← hpc.1] at hr2; exact hr2, hsp2, h0⟩⟩
  · refine ⟨rfl, rfl, rfl, rfl, fun j hj => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rcases hpost.2.2.2.2.1 a ha with h | h | h
    · exact .inl h
    · exact hk1.isNoneRt h
    · exact h.elim
  · rcases hal.2.1 with ⟨-, hl, -⟩ | ⟨-, -, -, hl⟩
    · exact hl ▸ hb'
    · exact hl ▸ List.mem_cons_of_mem _ hb'
  · show (reg st2.data .rax = 0 ∧ Host.refuses) ∨ (reg st2.data .rax ≠ 0 ∧ FreshF σ0 σ1 m0 (reg st2.data .rax, 1560) st2.data ∧
      MallocAligned 1560 (reg st2.data .rax))
    rcases hal.2.1 with ⟨h0, -, hr⟩ | ⟨h0, hH, hal', hl⟩
    · exact .inl ⟨h0, hr⟩
    · rw [hrdi] at hH hal' hl
      exact .inr ⟨h0, freshF_of_handed_rt hRt.2.2.1 hk1 (fun _ h => .inl h) hH (hl ▸ List.mem_cons_self)
          (show 0 < 1560 by decide),
        hal'⟩


/-- **After `malloc` of the states' buffer** (`cM`): a null block ends at `handle_error`; a block is region 5 of
`cN`. -/
theorem cM_step (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS : 8 ≤ S)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cM (PM rt σ0 sc m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 8 (OutR S σ0 b point.length m0)
      (fun _ _ => False) cN
      (PB rt σ0 sc m0 fun _ => []) g' st' (rtRel σ0.own)) ∨ (g 26 = 0 ∧ Reaches st st' ∧ FailStop st')) st := by
  obtain ⟨hRt, -, -, -, -, -, -, -, -, -, -, -, hF, -⟩ := h
  obtain ⟨hdf, hbase, σ1, hgr, hrt, hcase⟩ := hA.p
  obtain ⟨hok, hcovB, hwr, hrsp0⟩ := wM_ok
  have h17 : g 17 = Fragment.fragBase m0 := base17 hA
  refine At2.walkReach (cuts := cuts) (jt := jt) hp hA wM ⟨trivial, trivial, trivial⟩ ⟨fun st' hh hr => ?_, fun st' hh _ => ?_,
      trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hh
    exact (eventually_reaches (fail_leaf hp hA rfl hm hrsp0 (by decide +kernel) (.inr rfl) hpc
      (ProverAsm.Runtime.cause_of_null (p := g 26) (hcase.imp_left fun h ↦ ⟨h.1, trivial, h.2⟩) ((ProverAsm.Bus.X64.LayoutTables.zero_test (.var 26) hc.1).mp rfl)))).mono fun _ ⟨hs, hr'⟩ =>
      .inr ⟨(ProverAsm.Bus.X64.LayoutTables.zero_test (.var 26) hc.1).mp rfl, hr.trans hr', hs⟩
  obtain ⟨hm, hc, hpc⟩ := hh
  have h0 : g 26 ≠ 0 := fun h0 =>
    absurd ((ProverAsm.Bus.X64.LayoutTables.zero_test (.var 26) hc.1).mpr h0) (by decide)
  obtain ⟨-, hfresh, halign⟩ := hcase.resolve_left fun h => h0 h.1
  have hrt' := RtF.walk hF hRt.1 hS hA rfl hrt hm (by decide) hwr
  have hfresh' := hfresh.post hrt'.2.1 fun _ h => h
  refine .done _ (.inl ⟨_, hA.next (B := cN) hm hpc (σ := []) (p := 5) (lim := []) hok ?_
    (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcovB h)) (fun h => h.elim))
    ⟨hm.df.trans hdf, hbase, h0, halign, σ1, hgr, hrt', hfresh', fun _ h => absurd h List.not_mem_nil⟩⟩)
  refine fresh2_new (B := cN) (p := 5) rfl (by decide) rfl hfresh'.2.2.1 hfresh'.2.2.2.1
    (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_
  · have hr2 : r2 < 5 := by
      have := regions_lt (B := cN.toCut) hb2
      simp only [show cN.toCut.rs = rsB from rfl, rsB, rs0, List.length_append, List.length_cons,
        List.length_nil] at this
      omega
    have hr : (ringRegions m0)[r2]? = some (b2, n2) := by
      rw [← region_lt5 (A := cN) rfl h17 hbase hr2]
      exact hb2
    have hcm : (cM.envAt k g st.data).regions[r2]? = some (b2, n2) := by
      rw [show (cM.envAt k g st.data).regions = cM.regions g from rfl,
        region_lt5 (A := cM) (X := []) rfl h17 hbase hr2]
      exact hr
    refine Fragment.apart_of_disjoint (by decide) (ringRegions_pos hr) hfresh.2.2.2.1
      (hA.wf.noWrap r2 b2 n2 hcm) fun p h1 h2 => ?_
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hfresh.2.2.2.1 h1
    have ho := hoff _ (inRegions_out ⟨(b2, n2), List.mem_of_getElem? hr, h2⟩)
    rcases hfresh.2.2.2.2 i hi with hw | hw
    · exact ho.1 hw
    · unfold Unm at hw
      have := ho.2.1
      rw [Option.isNone_iff_eq_none.mp hw] at this
      cases this
  · rcases hfresh.2.2.2.2 i hi with hw | hw
    · exact .inl (outO_own hoff hw)
    · exact .inr (Option.isNone_iff_eq_none.mp hw)


/-- **A region of a cut from `cN` on**: one of the start's, in `ringOut`, or the states' buffer. -/
theorem rsB_region {n : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st (rtRel σ0.own)) (hrs : A.rs = rsB) (hbase : BaseR m0 g) {r : Nat} {a : BitVec 64}
    {n' : Nat} (hr : (A.envAt k g st.data).regions[r]? = some (a, n')) :
    (∀ i < n', InRegions (ringOut b n m0) (a + BitVec.ofNat 64 i)) ∨ (a, n') = (g 26, 1560) := by
  have h17 : g 17 = Fragment.fragBase m0 := base17 hA
  have hr5 : r < 6 := by
    have := regions_lt (B := A.toCut) hr
    simp only [show A.toCut.rs = rsB from hrs, rsB, rs0, List.length_append, List.length_cons,
      List.length_nil] at this
    omega
  by_cases hr' : r < 5
  · have hrr : (ringRegions m0)[r]? = some (a, n') := by
      rw [← region_lt5 (A := A) (X := [(26, 1560)]) hrs h17 hbase hr']
      exact hr
    exact .inl fun i hi => inRegions_out
      ⟨(a, n'), List.mem_of_getElem? hrr, inRange_add (a := a) hi⟩
  · obtain rfl : r = 5 := by omega
    have : (A.envAt k g st.data).regions[5]? = some (g 26, 1560) := by
      show (A.regions g)[5]? = _
      rw [Cut.regions_get, show A.toCut.rs = rsB from hrs]
      rfl
    rw [this] at hr
    exact .inr (Option.some.inj hr).symm

/-- **The regions from `cN` on are off a callee's footprint**: the start's (in `ringOut`) and the states' buffer
handed out along the fragment, for a callee entered at the frame's base with `Sr + 8 ≤ S`, the runtime along the
fragment at `σ`. -/
theorem rsB_off (hRt : RtPre rt S σ0 m0) (hSr : Sr + 8 ≤ S) {n : Nat} (hoff : RegionsOff σ0 S m0 (ringOut b n m0))
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st (rtRel σ0.own)) (hrs : A.rs = rsB) (hbase : BaseR m0 g) {σ : RtState} {d d1 :
      MachineData}
    (hrt : RtF rt σ0 0 sc m0 σ d1) (hfresh : FreshF σ0 σ m0 (g 26, 1560) d) (hrsp : rspOf d1 = fragBase m0)
    (r : Nat) (a : BitVec 64) (n' : Nat) (hr : (A.envAt k g st.data).regions[r]? = some (a, n')) (i : Nat)
    (hi : i < n') : ¬ σ.own (a + BitVec.ofNat 64 i) ∧ ¬ scratch d1 Sr (a + BitVec.ofNat 64 i) := by
  rcases rsB_region (b := b) (n := n) hA hrs hbase hr with h | he
  · exact callee_off hoff hRt.1 hSr hrt.2.2.2.1 hrsp (h i hi)
  · cases he
    exact hfresh.callee_off hrt.2.1 hRt hSr hrsp hi

/-- **A frame slot's bytes are kept by a walk** from a cut from `cN` on whose writes miss them: frame ranges below or
above the slot, and ranges of the states' buffer, a block handed out along the fragment. -/
theorem slot_walk {rs ix : List (BitVec 64 × Nat)} (hF : FragmentFrame σ0 pool wp cell T sc S 18008 rs m0 ix) {n : Nat}
    (hoff : RegionsOff σ0 S m0 (ringOut b n m0)) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 8 Out H A P g st (rtRel σ0.own)) (hrs : A.rs = rsB)
    {σ : RtState} {d0 : MachineData} (hfresh : FreshF σ0 σ m0 (g 26, 1560) d0) {o L : Nat} {xs : List UInt8}
    (hL : xs.length = L) (ho : o + L ≤ 18008) {S' : SState} {d : MachineData}
    (hm : Match (A.envAt k g st.data) S' d) {lim : List (Nat × Nat × Nat)}
    (hlim : lim.all (fun q => q.1 == 5 && decide (q.2.2 ≤ 1560) ||
      q.1 == 0 && (decide (q.2.2 ≤ o + 8) || decide (o + 8 + L ≤ q.2.1))) = true)
    (hw : writesWithin S' lim = true) (hb : BytesAt st.data.dmem (off (rspOf m0) o) xs) :
    BytesAt d.dmem (off (rspOf m0) o) xs := fun i hi => by
  refine (hm.sameOutside_within hA.wf hw _ fun h => ?_).trans (hb i hi)
  have hi' : i < L := hL ▸ hi
  obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := h
  have hR8 : 8 ≤ (rspOf m0).toNat := hF.1
  have hnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := hF.2.1
  have ha : (off (rspOf m0) o + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + o + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  rw [ha] at h1 h2
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlim
  rcases hlim q hq with ⟨h5, hq5⟩ | ⟨h0, hq0⟩
  · have e : (A.envAt k g st.data).regions[5]? = some (g 26, 1560) := by
      show (A.regions g)[5]? = _
      rw [Cut.regions_get, hrs]
      rfl
    rw [h5, e, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have hin : InFrag m0 18008 (off (rspOf m0) o + BitVec.ofNat 64 i) := by
      rw [hF.inFrag_iff, ha]
      omega
    refine fresh_not_out hoff hfresh (show InRange (g 26) 1560 _ from ?_) (inFrag_out hin)
    rw [inRange_iff (show (g 26).toNat + 1560 ≤ 2 ^ 64 from hfresh.2.2.2.1), ha]
    omega
  · rw [h0, region0 hA (size := 18008) (by rw [hrs]; rfl) st.data, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, -⟩ := hb'
    rw [Fragment.fragBase_toNat hR8] at h1 h2
    omega

omit [Host] in
/-- The point's copy of a nonempty point, not null, is among the blocks handed out along the fragment. -/
theorem copy_fresh {σ : RtState} {d : MachineData} {g : Nat → BitVec 64}
    (hxs : ∀ x ∈ copyB point.length g, FreshF σ0 σ m0 x d) (hne : point ≠ []) (h27 : g 27 ≠ 0) :
    FreshF σ0 σ m0 (g 27, 24 * point.length) d :=
  hxs _ (by simp only [copyB, not_or.mpr ⟨h27, fun h => hne (List.length_eq_zero_iff.mp h)⟩, ↓reduceIte,
    List.mem_singleton])

/-- **The point's copy misses the regions of a cut from `cN` on**: a block handed out along the fragment, apart
from the states' buffer. -/
theorem copy_region {n c : Nat} (hoff : RegionsOff σ0 S m0 (ringOut b n m0)) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 8 Out H A P g st (rtRel σ0.own)) (hrs : A.rs = rsB)
    (hbase : BaseR m0 g) {σ : RtState} {d : MachineData} (hfc : FreshF σ0 σ m0 (g 27, c) d)
    (hap : Apart (g 26) 1560 (g 27) c) {r : Nat} {a : BitVec 64} {n' : Nat}
    (hr : (A.envAt k g st.data).regions[r]? = some (a, n')) {i : Nat} (hi : i < n') :
    ¬ InRange (g 27) c (a + BitVec.ofNat 64 i) := fun hin => by
  rcases rsB_region (b := b) (n := n) hA hrs hbase hr with ho | he
  · exact fresh_not_out hoff hfc hin (ho i hi)
  · cases he
    exact Fragment.not_apart (hA.wf.noWrap r _ _ hr) hfc.2.2.2.1 (inRange_add hi) hin hap

/-- **The point's copy is kept by a walk** from a cut from `cN` on whose writes lie in the cut's regions. -/
theorem copyAt_walk (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 8 Out H A P g st (rtRel σ0.own)) (hrs : A.rs = rsB)
    (hbase : BaseR m0 g) {σ : RtState} (hxs : ∀ x ∈ copyB point.length g, FreshF σ0 σ m0 x st.data)
    (hc : CopyAt point g st.data.dmem) {S' : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) S' d)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S' lim = true)
    (hl : lim.all (fun q => decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true) : CopyAt point g d.dmem :=
  CopyAt.frame hc fun hne h27 hap i hi => hm.sameOutside_within hA.wf hw _ fun ha => by
    have hfc := copy_fresh hxs hne h27
    obtain ⟨q, hq, a', sz, hb, h1, h2⟩ := ha
    have hsz : q.2.2 ≤ sz := by
      have := of_decide_eq_true (List.all_eq_true.mp hl q hq)
      rwa [sizeAt_of (c := A.toCut) (g := g) hb] at this
    obtain ⟨j, hj, he⟩ := addr_of_range (b := a') (a := g 27 + BitVec.ofNat 64 i) (n := sz) (by omega) (by omega)
    refine copy_region hoff hA hrs hbase hfc hap hb hj ?_
    rw [← he]
    exact inRange_add hi

/-- **The point's copy is kept by a call** entered at the frame's base with `Sr + 8 ≤ S` that writes bytes `W` of
the cut's regions and its own stack. -/
theorem copyAt_call (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) (hRt : RtPre rt S σ0 m0)
    (hSr : Sr + 8 ≤ S) {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A P g st (rtRel σ0.own)) (hrs : A.rs = rsB) (hbase : BaseR m0 g) {σ : RtState}
    {d1 d2 : MachineData} (hxs : ∀ x ∈ copyB point.length g, FreshF σ0 σ m0 x st.data)
    (hla : LiveApart σ d1.dmem) (hrsp : rspOf d1 = fragBase m0) (hc : CopyAt point g d1.dmem)
    {W : BitVec 64 → Prop} (hW : ∀ p, W p → ∃ (r : Nat) (a : BitVec 64) (n : Nat),
      (A.envAt k g st.data).regions[r]? = some (a, n) ∧ ∃ i < n, p = a + BitVec.ofNat 64 i)
    (hs : SameOutside d1.dmem d2.dmem fun p => W p ∨ scratch d1 Sr p) : CopyAt point g d2.dmem :=
  CopyAt.frame hc fun hne h27 hap i hi => hs _ fun h => by
    have hfc := copy_fresh hxs hne h27
    rcases h with hw | hsc
    · obtain ⟨r, a, n, hb, j, hj, he⟩ := hW _ hw
      refine copy_region hoff hA hrs hbase hfc hap hb hj ?_
      rw [← he]
      exact inRange_add hi
    · exact (hfc.callee_off hla hRt hSr hrsp hi).2 hsc

/-- **`__tls_get_addr`'s call** (`IN_TASK`'s address, through its PLT entry) from `cN` to `cT`, with `Sr + 8 ≤ S`
bytes of stack and `tlsIndex` the label of `IN_TASK`'s `tls_index`. -/
theorem cN_call (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hSr : Sr + 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {tb : BitVec 64}
    (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hidx : (Kraken.Labels.label! inTaskLd).toBitVec = tlsIndex) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cN
      (PB rt σ0 sc m0 fun _ => []) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0)
      (fun _ _ => False) cT
      (PB rt σ0 sc m0 fun _ => []) g' st2 (rtRel σ0.own)) st := by
  obtain ⟨hRt, h16, -, -, -, -, -, -, -, -, -, -, hF, -, -, htm, htnw, hto⟩ := h
  have hS8 : 8 ≤ S := by omega
  have hstk : StackOk m0 S := hRt.1
  obtain ⟨hdf, hbase, h0, halign, σ1, hgr, hrt, hfresh, -⟩ := hA.p
  obtain ⟨hok, hcov, hwr, hrspS, hrdiS⟩ := wN_ok
  have h17 : g 17 = Fragment.fragBase m0 := base17 hA
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wN ⟨rfl, trivial⟩ ⟨fun st1 hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hrsp : rspOf st1.data = fragBase m0 := by
    have := hm.regs _ _ hrspS
    simp only [Sym.eval] at this
    rw [show (cN.envAt k g st.data).base 0 = g 17 from rfl, h17] at this
    exact this.trans (BitVec.add_zero _)
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrt1 := RtF.walk hF hstk hS8 hA rfl hrt hm (by decide) hwr
  have hPc : RtPre rt Sr σ1 st1.data := callee_rtPre_rt hRt hSr hrsp hk1 hrt1.1 hrt1.2.1 hrt1.2.2.1 hrt1.2.2.2.1
  have hrdi : reg st1.data .rdi = tlsIndex := (hm.regs _ _ hrdiS).trans hidx
  have hspec : Spec (Kraken.Labels.label! "__tls_get_addr@PLT") _ _ :=
    ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σ1
  refine Eventually.mono (At2.call hA hm hpc hspec ⟨hPc,
      by rw [hrdi]; exact fun i hi => hk1.getRt (hto i hi) (htm i hi),
    by rw [hrdi]; exact htnw, .of (by rw [hrsp, Fragment.fragBase_toNat hF.1]; have : (rspOf m0).toNat % 16 = 0 := h16; have := hF.1; omega) (hm.df.trans hdf)⟩ rfl (σ := []) (res := []) (resM := []) (p := 6) (lim := limT)
    (clim := []) (cp := []) (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone)
    hok ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ2, hpost, hlive, _⟩, hdf2⟩
  have hkl : KeepsLive σ1 σ2 := fun b hb => hlive ▸ hb
  have hng : NoGift σ1 σ2 st1.data := fun a ha =>
    (hpost.2.2.2.2.1 a ha).elim .inl fun h => h.elim .inr False.elim
  refine ⟨call_effOf_rt (outO_own hoff) (outO_below hoff) hstk hSr hA hm hrsp hrt1.2.2.2.1 (rsB_off hRt hSr hoff hA
      rfl hbase hrt1 hfresh hrsp)
      (fun _ h => h.elim) hpost,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cT] at hq,
    fun q hq => by simp [cT] at hq,
    fun a ha => .inl (covered_all (gC_gok _ _ _ _ _) hcov (ha.resolve_right fun h => h)),
    hdf2, hbase, h0, halign, σ2, hgr.same hpost hlive, hrt1.post_rt hk1 hpost hng hkl, hfresh.post hpost.2.2.1 hkl,
    fun _ h => absurd h List.not_mem_nil⟩

/-- **`memcpy` of the claim's slices** to `10280(%rsp)`, from `cT` to `cS` with `Sr + 8 ≤ S` bytes of stack, or
a panic where the packed witness does not fit the claim's point (`Packed`). The claim's own fold (177) is not reached: the slices' capacity is below `2^63`. -/
theorem cT_call (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hSr : Sr + 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) (hmc : MemcpySpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cT
      (PB rt σ0 sc m0 fun _ => []) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 8 (OutR S σ0 b point.length m0)
      (fun _ _ => False) cS (PS rt σ0 sc m0 sHat fun _ => []) g' st' (rtRel σ0.own)) ∨
      (¬ Packed m0 point.length ∧ AtStop st')) st := by
  have hcl := claimOf_eq h
  obtain ⟨-, hg23, -⟩ := point_ghosts h hA.p.2.1
  have hS8 : 8 ≤ S := by omega
  have hslA : (b.slices, 24 * sHat.length) ∈ openRingLoc.args b point sHat m0 := by simp [RingLoc.args]
  have harg := arg_walk (k := k) h hS8 hslA
  have hfs : (rspOf m0).toNat + 18008 ≤ b.slices.toNat ∨ b.slices.toNat + 24 * sHat.length ≤ (rspOf m0).toNat - 8 :=
    arg_apart h hS8 (List.mem_append_left _ hslA) (show 0 < 24 * sHat.length by rw [h.2.2.2.2.2.2.2.2.1]; decide)
  obtain ⟨hRt, h16, -, -, -, -, -, ⟨-, -, -, ⟨⟨cap, h24, h32, -, -, hcap, -⟩, hsl⟩⟩, hlen, -, -, -, hF, -⟩ := h
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 (openRingLoc.regions b point sHat m0 ++ ringRodata) m0 ringRodata := hF
  have hstk : StackOk m0 S := hRt.1
  have hR8 : 8 ≤ (rspOf m0).toNat := hF.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := hF.2.1
  obtain ⟨hdf, hbase, h0, halign, σ1, hgr, hrt, hfresh, -⟩ := hA.p
  obtain ⟨hok, hcov, hwr, hrspS, hrdiS, hrsiS, hrdxS, hrsp0, hrsp2⟩ := wT_ok
  have h17 : g 17 = Fragment.fragBase m0 := base17 hA
  have hlenB : (sHat.flatMap E.toBytes).length = 1536 := by
    rw [ProverAsm.Bus.X64.LayoutTables.esBytes_length, hlen]
  -- the slices' capacity and buffer (ghosts 24 and 25)
  have e8 : off (off b.claims 24) 8 = off b.claims 32 := by simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e8] at h32
  have hg24 : g 24 = BitVec.ofNat 64 cap := by
    rw [hbase.2.2.2.2 24 (by simp)]
    show word m0.dmem (off (claimOf m0) 24) = _
    rw [hcl]
    exact ProverAsm.Bus.X64.word_of_usizeAt h24
  have hg25 : g 25 = b.slices := by
    rw [hbase.2.2.2.2 25 (by simp)]
    show word m0.dmem (off (claimOf m0) 32) = _
    rw [hcl, ProverAsm.Bus.X64.word_of_usizeAt h32, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- the slices: kept off the outer memory
  have hnwS : b.slices.toNat + 1536 ≤ 2 ^ 64 := by
    have := hsl.1
    unfold NoWrap at this
    rwa [hlen] at this
  have hsO : ∀ i < 24 * sHat.length, InRegions (ringOut b point.length m0) (b.slices + BitVec.ofNat 64 i) :=
    fun i hi => ⟨(b.slices, 1536), by simp [ringOut], inRange_add (by rw [hlen] at hi; omega)⟩
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wT ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' hh => ?_, fun st' hh => ?_, fun st' hh => ?_, fun st1 hh => ?_, trivial⟩
  · obtain ⟨-, hc, -⟩ := hh
    have hc : (!CmpOp.eq.apply .W64 (g 23) (g 23)) = true := hc.1
    exact absurd hc (by simp [CmpOp.apply])
  · obtain ⟨-, hc, -⟩ := hh
    have h1 := (ProverAsm.Bus.X64.LayoutTables.eq_test (.var 24) 18446744073709551615 hc.1).mp rfl
    have hc' : (g 24).toNat < 2 ^ 63 := by
      rw [hg24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]
      exact hcap
    rw [show g 24 = BitVec.ofNat 64 18446744073709551615 from h1] at hc'
    exact absurd hc' (by simp)
  · obtain ⟨hm, hc, hpc⟩ := hh
    have hn : ¬ Packed m0 point.length := fun ⟨h64, hle⟩ => by
      have hc : (!CmpOp.ult.apply .W64 (BinOp.sub.apply .W64 (g 13) (g 14)) (BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (g 23)) &&
        !CmpOp.eq.apply .W64 (BinOp.sub.apply .W64 (g 13) (g 14)) (BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (g 23))) = true := hc.1
      rw [hg23, show g 13 = reg m0 .r13 from hA.fixed.regs .r13, show g 14 = reg m0 .r14 from hA.fixed.regs .r14] at hc
      have hshl : (BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 point.length)).toNat = 2 ^ point.length :=
        (by decide +kernel : ∀ n : Fin 64, (BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 n.val)).toNat = 2 ^ n.val) ⟨_, h64⟩
      have hsub : BinOp.sub.apply .W64 (reg m0 .r13) (reg m0 .r14) = reg m0 .r13 - reg m0 .r14 := by simp [BinOp.apply, low, ext]
      rw [hsub] at hc
      generalize BinOp.shl.apply .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 point.length) = y at hc hshl
      simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq,
        ← BitVec.toNat_inj] at hc
      omega
    exact (stop_leaf hp hA rfl hm hrsp2 (by decide) hpc).mono fun _ h => .inr ⟨hn, h⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hrsp : rspOf st1.data = fragBase m0 := by
    have := hm.regs _ _ hrspS
    simp only [Sym.eval] at this
    rw [show (cT.envAt k g st.data).base 0 = g 17 from rfl, h17] at this
    exact this.trans (BitVec.add_zero _)
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrt1 := RtF.walk hF hstk hS8 hA rfl hrt hm (by decide) hwr
  have hPc : RtPre rt Sr σ1 st1.data := callee_rtPre_rt hRt hSr hrsp hk1 hrt1.1 hrt1.2.1 hrt1.2.2.1 hrt1.2.2.2.1
  have hrdi : reg st1.data .rdi = off (rspOf m0) 10280 := by
    have := hm.regs _ _ hrdiS
    simp only [Sym.eval] at this
    rw [show (cT.envAt k g st.data).base 0 = g 17 from rfl, h17] at this
    exact this.trans (Fragment.fragBase_add m0 (j := 10288) (by omega))
  have hrsi : reg st1.data .rsi = b.slices := (hm.regs _ _ hrsiS).trans hg25
  have hrdx : (reg st1.data .rdx).toNat = 1536 := by
    rw [show reg st1.data .rdx = _ from hm.regs _ _ hrdxS]
    rfl
  have hdN : (off (rspOf m0) 10280).toNat = (rspOf m0).toNat + 10280 := toNat_add_ofNat _ _ (by omega)
  -- the slices at the call: as at the start
  have hsl1 : BytesAt st1.data.dmem b.slices (sHat.flatMap E.toBytes) :=
    harg hsl.2 hsO hA (by decide) hm (by decide) hwr
  have hcopy : bytesOf st1.data.dmem b.slices 1536 = sHat.flatMap E.toBytes := by
    have := ProverAsm.Commit.X64.bytesOf_of_bytesAt hsl1
    rwa [hlenB] at this
  have hPm : MemcpyPre st1.data := by
    show StackOk st1.data 0 ∧ Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧
      Mapped st1.data.dmem (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧ NoWrap (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
    rw [hrdi, hrsi, hrdx, hrsp]
    refine ⟨ProverAsm.Runtime.LibcWitness.stackOk_zero hPc.1,
      fun i hi => hk1.getRt (hF.byte (hF.inFrag_slot (o := 10280) (n := 1536) (by omega) (inRange_add hi))).1
        ((hF.2.2.1.shift (o := 10280) (n' := 1536) (by omega)) i hi),
      fun i hi => hk1.getRt (hoff _ (hsO i (by rw [hlen]; exact hi))).1 (by rw [hsl.2 i (hlenB ▸ hi)]; rfl), ?_, hnwS,
        ?_, ?_⟩
    · unfold NoWrap; rw [hdN]; omega
    · unfold Apart; rw [hdN]; omega
    · unfold Apart; rw [hdN, Fragment.fragBase_toNat hR8]; omega
  refine Eventually.mono (At2.call hA hm hpc hmc ⟨hPm, hPc.1, .of_rt (.of (by rw [hrsp, Fragment.fragBase_toNat hF.1]; have : (rspOf m0).toNat % 16 = 0 := h16; have := hF.1; omega) (hm.df.trans hdf)) hPc
      fun q hq => hF.not_own hstk hS8 (X := fun _ => False) (fun _ h => h.elim)
      (fun a h => (hrt1.2.2.2.1 a h).imp_right .inl) (hF.inFrag_slot (o := 10280) (n := 1536) (by omega) (by rwa [hrdi, hrdx] at hq))⟩ rfl (σ := []) (res := [])
    (resM := []) (p := 6) (lim := dirtyC) (clim := [(0, 10288, 11824)]) (cp := [])
    (Rc := fun a => False ∨ scratch st1.data Sr a) hok ?_) fun st2 h => .inl ⟨_, h⟩
  rintro st2 ⟨⟨⟨d, ⟨-, hbytes, hsod, hsvd⟩, hsc⟩, hk2⟩, hdf2⟩
  simp only [hrdi, hrsi, hrdx, hcopy] at hbytes hsod
  have hsoS : SameOutside st1.data.dmem st2.data.dmem
      (fun a => InRange (off (rspOf m0) 10280) 1536 a ∨ scratch st1.data Sr a) :=
    fun a ha => (hsc a fun h => ha (.inr h)).trans (hsod a fun h => ha (.inl h))
  have hdst : ∀ a, InRange (off (rspOf m0) 10280) 1536 a → InFrag m0 18008 a := fun a ha =>
    hF.inFrag_slot (o := 10280) (n := 1536) (by omega) ha
  have hrt2 : RtF rt σ0 0 sc m0 σ1 st2.data := hrt1.upTo hPc hk2 hsoS fun a ha =>
    ⟨hF.not_own hstk hS8 (X := fun _ => False) (fun _ h => h.elim)
      (fun a h => (hrt1.2.2.2.1 a h).elim .inl fun u => .inr (.inl u)) (hdst a ha),
      fun l hl i hi he => hF.gotApart l hl i hi (he ▸ hdst a ha)⟩
  refine ⟨(upTo_effOf (outO_below hoff) hstk hSr hrsp (fun r a n hr i hi => ⟨id, (rsB_off hRt hSr hoff hA rfl hbase
      hrt1 hfresh
      hrsp r a n hr i hi).2⟩) (X := fun _ => False) (W := InRange (off (rspOf m0) 10280) 1536) (fun a ha => ?_)
          (fun _ h => h.elim)
      (hsoS.mono fun a h => h.elim .inl fun h => .inr (.inr h)) hk2 hsvd.1).toRel,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cS] at hq,
    fun q hq => by simp [cS] at hq, fun a ha => ?_,
    ⟨hdf2, hbase, h0, halign, σ1, hgr, hrt2, hfresh.post hrt2.2.1 fun _ h => h, fun _ h => absurd h List.not_mem_nil⟩,
    fun i hi => ?_⟩
  · obtain ⟨x1, x2⟩ := (inRange_iff (by rw [hdN]; omega)).mp ha
    rw [hdN] at x1 x2
    refine ⟨(0, 10288, 11824), List.mem_singleton_self _, fragBase m0, _, region0 hA rfl st.data, ?_, ?_⟩ <;>
      dsimp only <;> rw [Fragment.fragBase_toNat hR8] <;> omega
  · have hl := ha.resolve_right fun h => h
    exact .inl (covered_all (gC_gok [] [] [] (cT.envAt k g st.data) st2.data) hcov hl)
  · have hi' : i < 1536 := hlenB ▸ hi
    refine (hsc _ fun hs => ?_).trans (hbytes i hi)
    have := (callee_scratch hstk hSr hrsp hs).2
    rw [toNat_add_ofNat _ _ (by rw [hdN]; omega), hdN] at this
    omega

/-- **From the slices' copy** (`cS`): an empty point goes to the slices' second copy (`cJ`), its copy's buffer `8`;
else `malloc` of the point's copy, `24 len` bytes with `Sr + 8 ≤ S` bytes of stack, returns at `cP`. -/
theorem cS_call (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hSr : Sr + 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) (hmal : MallocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cS
      (PS rt σ0 sc m0 sHat fun _ => []) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cP
        (PP rt σ0 sc m0 sHat point.length) g' st' (rtRel σ0.own) ∧ (g' 27 = 0 → NullFrom st "malloc" st')) ∨
      ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cJ
        (PJ rt σ0 sc m0 sHat point) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hg22, hg23, h24n⟩ := point_ghosts h hA.p.1.2.1
  obtain ⟨hRt, h16, -, -, -, -, -, -, hlen, -, -, -, hF, -⟩ := h
  have hlenB : (sHat.flatMap E.toBytes).length = 1536 := by
    rw [ProverAsm.Bus.X64.LayoutTables.esBytes_length, hlen]
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 _ m0 ringRodata := hF
  have hS8 : 8 ≤ S := by omega
  have hstk : StackOk m0 S := hRt.1
  obtain ⟨⟨hdf, hbase, h0, halign, σ1, hgr, hrt, hfresh, -⟩, hcp⟩ := hA.p
  obtain ⟨hokJ, hcovJ, hwrJ, hok, hcov, hwr, hrspS, hrdiS⟩ := wS_ok
  have h17 : g 17 = Fragment.fragBase m0 := base17 hA
  refine At2.walkReach (cuts := cuts) (jt := jt) hp hA wS ⟨trivial, rfl, trivial⟩
    ⟨fun st' hh _ => ?_, fun st1 hh hr1 => ?_, trivial⟩
  · -- an empty point
    obtain ⟨hm, hc, hpc⟩ := hh
    have hz : g 23 = 0 := (ProverAsm.Bus.X64.LayoutTables.zero_test (.var 23) hc.1).mp rfl
    have hn : point = [] := by
      rw [hg23] at hz
      have := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact List.length_eq_zero_iff.mp this
    have hrt' := RtF.walk hF hstk hS8 hA rfl hrt hm (by decide) hwrJ
    refine .done _ (.inr ⟨_, hA.next (B := cJ) hm hpc (σ := [(27, .lit 8)]) (p := 6) (lim := []) hokJ
      (fresh2_none (by decide)) (fun q hq => by simp [cJ, cQ, cS] at hq) (fun q hq => by simp [cJ, cQ, cS] at hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcovJ h)) (fun h => h.elim))
      ⟨⟨⟨hm.df.trans hdf, hbase.congr fun j h26 h27 => ?_, h0, halign, σ1, hgr, hrt',
        hfresh.post hrt'.2.1 fun _ h => h, fun x hx => by simp [copyB, hn] at hx⟩,
        slot_walk hF hoff hA rfl hfresh (o := 10280) hlenB (by omega) hm (by decide) hwrJ hcp⟩,
        .inl ⟨hn, rfl⟩⟩⟩)
    have he : (j == 27) = false := by simp [h27]
    show (sv [(27, .lit 8)] j).eval _ = g j
    simp only [sv, List.lookup, he, Option.getD_none]
    rfl
  -- `malloc` of the point's copy
  obtain ⟨hm, hc, hpc⟩ := hh
  have hnpos : 0 < point.length := by
    have hz : g 23 ≠ 0 := fun hz =>
      absurd ((ProverAsm.Bus.X64.LayoutTables.zero_test (.var 23) hc.1).mpr hz) (by decide)
    rw [hg23] at hz
    exact Nat.pos_of_ne_zero fun h0 => hz (by rw [h0]; rfl)
  have hrsp : rspOf st1.data = fragBase m0 := by
    have := hm.regs _ _ hrspS
    simp only [Sym.eval] at this
    rw [show (cS.envAt k g st.data).base 0 = g 17 from rfl, h17] at this
    exact this.trans (BitVec.add_zero _)
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrt1 := RtF.walk hF hstk hS8 hA rfl hrt hm (by decide) hwr
  have hPc : RtPre rt Sr σ1 st1.data := callee_rtPre_rt hRt hSr hrsp hk1 hrt1.1 hrt1.2.1 hrt1.2.2.1 hrt1.2.2.2.1
  have hrdi : (reg st1.data .rdi).toNat = 24 * point.length := by
    rw [show reg st1.data .rdi = _ from hm.regs _ _ hrdiS, sz24_eval hg23, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h24n]
  have hcp1 := slot_walk hF hoff hA rfl hfresh (o := 10280) hlenB (by omega) hm (by decide) hwr hcp
  refine Eventually.mono (At2.call (H' := fun _ _ => False) (P' := fun g d => PP rt σ0 sc m0 sHat point.length g d ∧ (g 27 = 0 → NullFrom st "malloc" ⟨d, Host.addrOf (k + 167)⟩))
    hA hm hpc (Spec.reaches (hmal σ1)) ⟨hPc, by rw [hrdi]; omega,
    .of (by rw [hrsp, Fragment.fragBase_toNat hF.1]; have : (rspOf m0).toNat % 16 = 0 := h16; have := hF.1; omega) (hm.df.trans hdf)⟩ rfl (σ := [])
    (res := [(.rax, 27)]) (resM := []) (p := 6) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone) hok ?_)
    fun st2 h => .inl ⟨_, { h with p := h.p.1 }, fun h0 => by
      obtain ⟨d2, pc2⟩ := st2
      obtain rfl : pc2 = Host.addrOf (k + 167) := h.pc
      exact h.p.2 h0⟩
  intro st2 ⟨⟨⟨σ2, hal⟩, hdf2⟩, hsp2, hr2⟩
  have hpost := hal.1
  have hkl : KeepsLive σ1 σ2 := fun b' hb' => by
    rcases hal.2.1 with ⟨-, hl, -⟩ | ⟨-, -, -, hl⟩
    · exact hl ▸ hb'
    · exact hl ▸ List.mem_cons_of_mem _ hb'
  have hng : NoGift σ1 σ2 st1.data := fun a ha =>
    (hpost.2.2.2.2.1 a ha).elim .inl fun h => h.elim .inr False.elim
  have hrt2 := hrt1.post_rt hk1 hpost hng hkl
  refine ⟨call_effOf_rt (outO_own hoff) (outO_below hoff) hstk hSr hA hm hrsp hrt1.2.2.2.1 (rsB_off hRt hSr hoff hA
      rfl hbase hrt1 hfresh hrsp)
      (fun _ h => h.elim) hpost,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cP, cS] at hq,
    fun q hq => by simp [cP, cS] at hq, fun a ha => ?_,
    ⟨⟨⟨hdf2, hbase.congr fun j h26 h27 => ?_, h0, halign, σ2, hgr.alloc hk1 hrt1.2.2.2.1 hal, hrt2, hfresh.post hpost.2.2.1 hkl, ?_⟩, ?_⟩,
      hnpos, fun h0 => ProverAsm.Runtime.cause_of_null hal.2.1 h0, ?_⟩, fun h0 => ⟨st1, ⟨hr1, hpc.1, hpc.2⟩, by rw [hpc.2, ← hpc.1] at hr2; exact hr2, hsp2, h0⟩⟩
  · have hl := ha.resolve_right fun h => h
    exact .inl (covered_all (gC_gok [] [(.rax, 27)] [] (cS.envAt k g st.data) st2.data) hcov hl)
  · show gC [] [(.rax, 27)] [] _ _ j = g j
    simp [gC, sv, Ne.symm h27]
    rfl
  · intro x hx
    show FreshF σ0 σ2 m0 x st2.data
    simp only [copyB] at hx
    split at hx
    · exact absurd hx List.not_mem_nil
    · rename_i hne
      rw [List.mem_singleton] at hx
      subst hx
      rcases hal.2.1 with ⟨h0', -⟩ | ⟨-, hH, -, hl⟩
      · exact absurd (.inl h0') hne
      · rw [hrdi] at hH hl
        exact freshF_of_handed_rt hRt.2.2.1 hk1 hrt1.2.2.2.1 hH (hl ▸ List.mem_cons_self)
          (by have := hne; simp only [not_or] at this; have := this.2; omega)
  · intro i hi
    refine (frame_rtPost hF hstk hS8 hSr hrt1.2.2.2.1 hrsp hk1 (fun _ h => h.elim) hpost ?_).trans (hcp1 i hi)
    have hi' : i < 1536 := by rw [ProverAsm.Bus.X64.LayoutTables.esBytes_length, hlen] at hi; exact hi
    exact hF.inFrag_slot (o := 10280) (n := 1536) (by omega)
      (inRange_add hi')
  · intro hne
    show MallocAligned (24 * point.length) (reg st2.data .rax) ∧ Apart (g 26) 1560 (reg st2.data .rax) _
    rcases hal.2.1 with ⟨h0', -⟩ | ⟨-, hH, hal', -⟩
    · exact absurd h0' hne
    · rw [hrdi] at hal' hH
      refine ⟨hal', Fragment.apart_of_disjoint (by decide) (by omega) hfresh.2.2.2.1 hH.2.1 fun p h1 h2 => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hfresh.2.2.2.1 h1
      obtain ⟨j, hj, hj'⟩ := Fragment.off_of_inRange hH.2.1 h2
      rcases (hH.2.2 j hj).1 with ho | hn | hf
      · exact hrt1.2.1.1 _ hfresh.1 i hi (by rw [hj']; exact ho)
      · have := hm.kept_ro hA.wf _ (hfresh.2.2.1 i hi)
        rw [hj', Option.isNone_iff_eq_none.mp hn] at this
        cases this
      · exact hf

/-- **`memcpy` of the point into its copy**, from `cP` to `cQ` with `Sr + 8 ≤ S` bytes of stack; a null copy ends
at `handle_error`. The copy, a block handed out along the fragment, is apart from the point, the frame and the
cut's regions. -/
theorem cP_call (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hSr : Sr + 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) (hmc : MemcpySpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cP
      (PP rt σ0 sc m0 sHat point.length) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 8 (OutR S σ0 b point.length m0)
      (fun _ _ => False) cQ (PJ rt σ0 sc m0 sHat point) g' st' (rtRel σ0.own)) ∨ (g 27 = 0 ∧ Reaches st st' ∧ FailStop st')) st := by
  have hS8 : 8 ≤ S := by omega
  have harg := arg_walk (k := k) h hS8 (a := b.point) (xs := point) (by simp [RingLoc.args])
  obtain ⟨hg22, hg23, h24n⟩ := point_ghosts h hA.p.1.1.2.1
  obtain ⟨hRt, h16, -, -, -, -, -, ⟨-, -, ⟨-, hpt⟩, -⟩, hlen, -, -, -, hF, -⟩ := h
  have hlenB : (sHat.flatMap E.toBytes).length = 1536 := by
    rw [ProverAsm.Bus.X64.LayoutTables.esBytes_length, hlen]
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 _ m0 ringRodata := hF
  have hstk : StackOk m0 S := hRt.1
  obtain ⟨⟨⟨hdf, hbase, h0, halign, σ1, hgr, hrt, hfresh, hxs⟩, hcp⟩, hnpos, hnull, hcpy⟩ := hA.p
  obtain ⟨hok, hcov, hwr, hrspS, hrdiS, hrsiS, hrdxS, hrsp0⟩ := wP_ok
  have h17 : g 17 = Fragment.fragBase m0 := base17 hA
  refine At2.walkReach (cuts := cuts) (jt := jt) hp hA wP ⟨trivial, rfl, trivial⟩
    ⟨fun st' hh hr => ?_, fun st1 hh _ => ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hh
    exact (eventually_reaches (fail_leaf hp hA rfl hm hrsp0 (by decide +kernel) (.inl rfl) hpc
      (hnull ((ProverAsm.Bus.X64.LayoutTables.zero_test (.var 27) hc.1).mp rfl)))).mono fun _ ⟨hs, hr'⟩ =>
      .inr ⟨(ProverAsm.Bus.X64.LayoutTables.zero_test (.var 27) hc.1).mp rfl, hr.trans hr', hs⟩
  obtain ⟨hm, hc, hpc⟩ := hh
  have h27 : g 27 ≠ 0 := fun h0 =>
    absurd ((ProverAsm.Bus.X64.LayoutTables.zero_test (.var 27) hc.1).mpr h0) (by decide)
  have hn0 : point.length ≠ 0 := by omega
  obtain ⟨halc, hapc⟩ := hcpy h27
  have hfc : FreshF σ0 σ1 m0 (g 27, 24 * point.length) st.data :=
    copy_fresh hxs (fun h => hn0 (by simp [h])) h27
  have hcO : ∀ p, InRange (g 27) (24 * point.length) p → ¬ InRegions (ringOut b point.length m0) p :=
    fun p hp' => fresh_not_out hoff hfc hp'
  have hpO : ∀ i < 24 * point.length, InRegions (ringOut b point.length m0) (b.point + BitVec.ofNat 64 i) :=
    fun i hi => ⟨(b.point, 24 * point.length), by simp [ringOut], inRange_add hi⟩
  have hrsp : rspOf st1.data = fragBase m0 := by
    have := hm.regs _ _ hrspS
    simp only [Sym.eval] at this
    rw [show (cP.envAt k g st.data).base 0 = g 17 from rfl, h17] at this
    exact this.trans (BitVec.add_zero _)
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrt1 := RtF.walk hF hstk hS8 hA rfl hrt hm (by decide) hwr
  have hPc : RtPre rt Sr σ1 st1.data := callee_rtPre_rt hRt hSr hrsp hk1 hrt1.1 hrt1.2.1 hrt1.2.2.1 hrt1.2.2.2.1
  have hrdi : reg st1.data .rdi = g 27 := hm.regs _ _ hrdiS
  have hrsi : reg st1.data .rsi = b.point := (hm.regs _ _ hrsiS).trans hg22
  have hrdx : (reg st1.data .rdx).toNat = 24 * point.length := by
    rw [show reg st1.data .rdx = _ from hm.regs _ _ hrdxS, sz24_eval hg23, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h24n]
  have hnw8 : NoWrap (fragBase m0) 8 := by
    have := hF.noWrap
    unfold NoWrap at this ⊢
    omega
  -- the point at the call: as at the start
  have hpt1 : BytesAt st1.data.dmem b.point (point.flatMap E.toBytes) :=
    harg hpt.2 hpO hA (by decide) hm (by decide) hwr
  have hcopy : bytesOf st1.data.dmem b.point (24 * point.length) = point.flatMap E.toBytes := by
    have := ProverAsm.Commit.X64.bytesOf_of_bytesAt hpt1
    rwa [ProverAsm.Bus.X64.LayoutTables.esBytes_length] at this
  have hPm : MemcpyPre st1.data := by
    show StackOk st1.data 0 ∧ Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧
      Mapped st1.data.dmem (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧ NoWrap (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
    rw [hrdi, hrsi, hrdx, hrsp]
    refine ⟨ProverAsm.Runtime.LibcWitness.stackOk_zero hPc.1, fun i hi => hm.kept_ro hA.wf _ (hfc.2.2.1 i hi),
      fun i hi => hk1.getRt (hoff _ (hpO i hi)).1
        (by rw [hpt.2 i (by rwa [ProverAsm.Bus.X64.LayoutTables.esBytes_length])]; rfl),
      hfc.2.2.2.1, hpt.1, Fragment.apart_of_disjoint (by omega) (by omega) hfc.2.2.2.1 hpt.1 fun p h1 h2 => ?_,
      Fragment.apart_of_disjoint (by omega) (by decide) hfc.2.2.2.1 hnw8 fun p h1 h2 => hcO p h1 (inFrag_out ?_)⟩
    · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hpt.1 h2
      exact hcO _ h1 (hpO i hi)
    · unfold InFrag
      rw [inRange_iff hF.noWrap]
      rw [inRange_iff hnw8] at h2
      omega
  refine Eventually.mono (At2.call hA hm hpc hmc ⟨hPm, hPc.1, .of_rt (.of (by rw [hrsp, Fragment.fragBase_toNat hF.1]; have : (rspOf m0).toNat % 16 = 0 := h16; have := hF.1; omega) (hm.df.trans hdf)) hPc fun q hq => by
      rw [hrdi, hrdx] at hq
      obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hfc.2.2.2.1 hq
      exact hPc.2.2.1.1 _ hfc.1 i hi⟩ rfl (σ := []) (res := [])
    (resM := []) (p := 6) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun a => InRange (g 27) (24 * point.length) a ∨ scratch st1.data Sr a) hok ?_) fun st2 h => .inl ⟨_, h⟩
  rintro st2 ⟨⟨⟨d, ⟨-, hbytes, hsod, hsvd⟩, hsc⟩, hk2⟩, hdf2⟩
  simp only [hrdi, hrsi, hrdx, hcopy] at hbytes hsod
  have hsoS : SameOutside st1.data.dmem st2.data.dmem
      (fun a => InRange (g 27) (24 * point.length) a ∨ scratch st1.data Sr a) :=
    fun a ha => (hsc a fun h => ha (.inr h)).trans (hsod a fun h => ha (.inl h))
  have hrt2 : RtF rt σ0 0 sc m0 σ1 st2.data := hrt1.upTo hPc hk2 hsoS fun a ha =>
    ⟨fun ho => by
      obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hfc.2.2.2.1 ha
      exact hrt1.2.1.1 _ hfc.1 i hi ho,
    fun l hl j hj he => hrt1.2.2.1.2.1 _ hfc.1 l hl j hj (he ▸ ha)⟩
  refine ⟨(upTo_effOf (outO_below hoff) hstk hSr hrsp (fun r a n hr i hi => ⟨copy_region hoff hA rfl hbase hfc hapc hr
      hi, (rsB_off hRt hSr hoff hA rfl
      hbase hrt1 hfresh hrsp r a n hr i hi).2⟩) (X := InRange (g 27) (24 * point.length)) (W := fun _ => False)
          (fun _ h => h.elim)
      (fun a ha => by
        obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hfc.2.2.2.1 ha
        exact (hfc.2.2.2.2 i hi).imp_left (outO_own hoff))
      (hsoS.mono fun a h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h)) hk2 hsvd.1).toRel,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cQ, cS] at hq,
    fun q hq => by simp [cQ, cS] at hq, fun a ha => ?_,
    ⟨⟨hdf2, hbase, h0, halign, σ1, hgr, hrt2, hfresh.post hrt2.2.1 fun _ h => h,
      fun x hx => (hxs x hx).post hrt2.2.1 fun _ h => h⟩, fun i hi => ?_⟩,
    .inr ⟨fun hn => hn0 (by simp [hn]), h27, halc, hapc, hfc.2.2.2.1, fun i hi => (hsc _ (hfc.callee_off
      hrt1.2.1 hRt hSr hrsp (by rwa [ProverAsm.Bus.X64.LayoutTables.esBytes_length] at hi)).2).trans
      (hbytes i hi)⟩⟩
  · have hl := ha.resolve_right fun h => h
    exact .inl (covered_all (gC_gok [] [] [] (cP.envAt k g st.data) st2.data) hcov hl)
  · exact slot_call hF hstk hSr hrsp (by rw [hlenB]; decide) (fun i hi hx => hcO _ hx (inFrag_out
      (hF.inFrag_slot (o := 10280) (n := 1536) (by omega) (inRange_add (hlenB ▸ hi))))) hsoS
      (slot_walk hF hoff hA rfl hfresh (o := 10280) hlenB (by omega) hm (by decide) hwr hcp) i hi

/-- **From the point's copy to the slices' second copy** (`cQ` to `cJ`), writing nothing. -/
theorem cQ_step (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS : 8 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cQ
      (PJ rt σ0 sc m0 sHat point) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0)
      (fun _ _ => False) cJ (PJ rt σ0 sc m0 sHat point) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hRt, -, -, -, -, -, -, -, -, -, -, -, hF, -⟩ := h
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 _ m0 ringRodata := hF
  obtain ⟨⟨⟨hdf, hbase, h0, halign, σ1, hgr, hrt, hfresh, hxs⟩, hcp⟩, hcase⟩ := hA.p
  obtain ⟨hok, hcov, hwr⟩ := wQ_ok
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wQ ⟨trivial, trivial⟩ ⟨fun st' hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hrt' := RtF.walk hF hRt.1 hS hA rfl hrt hm (by decide) hwr
  have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
    hm.sameOutside_within hA.wf hwr a fun ⟨_, hq, _⟩ => absurd hq List.not_mem_nil
  refine .done _ ⟨_, hA.next (B := cJ) hm hpc (σ := []) (p := 6) (lim := []) hok (fresh2_none (by decide))
    (fun q hq => by simp [cJ, cQ, cS] at hq) (fun q hq => by simp [cJ, cQ, cS] at hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) (fun h => h.elim))
    ⟨⟨⟨hm.df.trans hdf, hbase, h0, halign, σ1, hgr, hrt', hfresh.post hrt'.2.1 fun _ h => h,
      fun x hx => (hxs x hx).post hrt'.2.1 fun _ h => h⟩, fun i hi => (hsame _).trans (hcp i hi)⟩,
      CopyAt.frame hcase fun _ _ _ i _ => hsame _⟩⟩

/-- **`memcpy` of the slices' copy** from `10280(%rsp)` to `5248(%rsp)`, from `cJ` to `cK` with `Sr + 8 ≤ S` bytes
of stack. -/
theorem cJ_call (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hSr : Sr + 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) (hmc : MemcpySpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cJ
      (PJ rt σ0 sc m0 sHat point) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0)
      (fun _ _ => False) cK (PK rt σ0 sc m0 sHat point) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hRt, h16, -, -, -, -, -, -, hlen, -, -, -, hF, -⟩ := h
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 _ m0 ringRodata := hF
  have hS8 : 8 ≤ S := by omega
  have hstk : StackOk m0 S := hRt.1
  have hR8 : 8 ≤ (rspOf m0).toNat := hF.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := hF.2.1
  obtain ⟨⟨⟨hdf, hbase, h0, halign, σ1, hgr, hrt, hfresh, hxs⟩, hcp⟩, hcase⟩ := hA.p
  obtain ⟨hok, hcov, hwr, hrspS, hrdiS, hrsiS, hrdxS⟩ := wJ_ok
  have h17 : g 17 = Fragment.fragBase m0 := base17 hA
  have hlenB : (sHat.flatMap E.toBytes).length = 1536 := by
    rw [ProverAsm.Bus.X64.LayoutTables.esBytes_length, hlen]
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wJ ⟨rfl, trivial⟩ ⟨fun st1 hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hb0 : (cJ.envAt k g st.data).base 0 = fragBase m0 := h17
  have hrsp : rspOf st1.data = fragBase m0 := by
    have := hm.regs _ _ hrspS
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (BitVec.add_zero _)
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrt1 := RtF.walk hF hstk hS8 hA rfl hrt hm (by decide) hwr
  have hPc : RtPre rt Sr σ1 st1.data := callee_rtPre_rt hRt hSr hrsp hk1 hrt1.1 hrt1.2.1 hrt1.2.2.1 hrt1.2.2.2.1
  have hrdi : reg st1.data .rdi = off (rspOf m0) 5248 := by
    have := hm.regs _ _ hrdiS
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (Fragment.fragBase_add m0 (j := 5256) (by omega))
  have hrsi : reg st1.data .rsi = off (rspOf m0) 10280 := by
    have := hm.regs _ _ hrsiS
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (Fragment.fragBase_add m0 (j := 10288) (by omega))
  have hrdx : (reg st1.data .rdx).toNat = 1536 := by
    rw [show reg st1.data .rdx = _ from hm.regs _ _ hrdxS]
    rfl
  have hdN : (off (rspOf m0) 5248).toNat = (rspOf m0).toNat + 5248 := toNat_add_ofNat _ _ (by omega)
  have hsN : (off (rspOf m0) 10280).toNat = (rspOf m0).toNat + 10280 := toNat_add_ofNat _ _ (by omega)
  have hcp1 := slot_walk hF hoff hA rfl hfresh (o := 10280) hlenB (by omega) hm (by decide) hwr hcp
  have hcopy : bytesOf st1.data.dmem (off (rspOf m0) 10280) 1536 = sHat.flatMap E.toBytes := by
    have := ProverAsm.Commit.X64.bytesOf_of_bytesAt hcp1
    rwa [hlenB] at this
  have hPm : MemcpyPre st1.data := by
    show StackOk st1.data 0 ∧ Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧
      Mapped st1.data.dmem (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧ NoWrap (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
    rw [hrdi, hrsi, hrdx, hrsp]
    refine ⟨ProverAsm.Runtime.LibcWitness.stackOk_zero hPc.1,
      fun i hi => hk1.getRt (hF.byte (hF.inFrag_slot (o := 5248) (n := 1536) (by omega) (inRange_add hi))).1
        ((hF.2.2.1.shift (o := 5248) (n' := 1536) (by omega)) i hi),
      fun i hi => hk1.getRt (hF.byte (hF.inFrag_slot (o := 10280) (n := 1536) (by omega) (inRange_add hi))).1
        ((hF.2.2.1.shift (o := 10280) (n' := 1536) (by omega)) i hi), ?_, ?_, ?_, ?_⟩
    · unfold NoWrap; rw [hdN]; omega
    · unfold NoWrap; rw [hsN]; omega
    · unfold Apart; rw [hdN, hsN]; omega
    · unfold Apart; rw [hdN, Fragment.fragBase_toNat hR8]; omega
  refine Eventually.mono (At2.call hA hm hpc hmc ⟨hPm, hPc.1, .of_rt (.of (by rw [hrsp, Fragment.fragBase_toNat hF.1]; have : (rspOf m0).toNat % 16 = 0 := h16; have := hF.1; omega) (hm.df.trans hdf)) hPc
      fun q hq => hF.not_own hstk hS8 (X := fun _ => False) (fun _ h => h.elim)
      (fun a h => (hrt1.2.2.2.1 a h).imp_right .inl) (hF.inFrag_slot (o := 5248) (n := 1536) (by omega) (by rwa [hrdi, hrdx] at hq))⟩ rfl (σ := []) (res := [])
    (resM := []) (p := 6) (lim := [(0, 0, 8)]) (clim := [(0, 5256, 6792)]) (cp := [])
    (Rc := fun a => False ∨ scratch st1.data Sr a) hok ?_) fun st2 h => ⟨_, h⟩
  rintro st2 ⟨⟨⟨d, ⟨-, hbytes, hsod, hsvd⟩, hsc⟩, hk2⟩, hdf2⟩
  simp only [hrdi, hrsi, hrdx, hcopy] at hbytes hsod
  have hsoS : SameOutside st1.data.dmem st2.data.dmem
      (fun a => InRange (off (rspOf m0) 5248) 1536 a ∨ scratch st1.data Sr a) :=
    fun a ha => (hsc a fun h => ha (.inr h)).trans (hsod a fun h => ha (.inl h))
  have hdst : ∀ a, InRange (off (rspOf m0) 5248) 1536 a → InFrag m0 18008 a := fun a ha =>
    hF.inFrag_slot (o := 5248) (n := 1536) (by omega) ha
  have hrt2 : RtF rt σ0 0 sc m0 σ1 st2.data := hrt1.upTo hPc hk2 hsoS fun a ha =>
    ⟨hF.not_own hstk hS8 (X := fun _ => False) (fun _ h => h.elim)
      (fun a h => (hrt1.2.2.2.1 a h).elim .inl fun u => .inr (.inl u)) (hdst a ha),
      fun l hl i hi he => hF.gotApart l hl i hi (he ▸ hdst a ha)⟩
  refine ⟨(upTo_effOf (outO_below hoff) hstk hSr hrsp (fun r a n hr i hi => ⟨id, (rsB_off hRt hSr hoff hA rfl hbase
      hrt1 hfresh
      hrsp r a n hr i hi).2⟩) (X := fun _ => False) (W := InRange (off (rspOf m0) 5248) 1536) (fun a ha => ?_)
          (fun _ h => h.elim)
      (hsoS.mono fun a h => h.elim .inl fun h => .inr (.inr h)) hk2 hsvd.1).toRel,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cK, cQ, cS] at hq,
    fun q hq => by simp [cK, cQ, cS] at hq, fun a ha => ?_,
    ⟨⟨⟨hdf2, hbase, h0, halign, σ1, hgr, hrt2, hfresh.post hrt2.2.1 fun _ h => h,
      fun x hx => (hxs x hx).post hrt2.2.1 fun _ h => h⟩,
      slot_call hF hstk hSr hrsp (by rw [hlenB]; decide) (fun i hi hx => by
        rw [hlenB] at hi
        rw [inRange_iff (by rw [hdN]; omega), hdN, toNat_add_ofNat _ _ (by rw [hsN]; omega), hsN] at hx
        omega) hsoS hcp1⟩,
      copyAt_call hoff hRt hSr hA rfl hbase hxs hrt1.2.1 hrsp
        (copyAt_walk hoff hA rfl hbase hxs hcase hm hwr (by decide)) (W := InRange (off (rspOf m0) 5248) 1536)
        (fun p hp => ⟨0, fragBase m0, 18008 + 8, region0 hA rfl st.data, hF.inFrag_off (hdst p hp)⟩) hsoS⟩,
    slot_call hF hstk hSr hrsp (W := fun _ => False) (by rw [hlenB]; decide) (fun _ _ h => h)
      (hsc.mono fun _ h => .inr h) hbytes⟩
  · obtain ⟨x1, x2⟩ := (inRange_iff (by rw [hdN]; omega)).mp ha
    rw [hdN] at x1 x2
    refine ⟨(0, 5256, 6792), List.mem_singleton_self _, fragBase m0, _, region0 hA rfl st.data, ?_, ?_⟩ <;>
      dsimp only <;> rw [Fragment.fragBase_toNat hR8] <;> omega
  · have hl := ha.resolve_right fun h => h
    exact .inl (covered_all (gC_gok [] [] [] (cJ.envAt k g st.data) st2.data) hcov hl)

/-- **`memcpy` of the slices' second copy into the claim's state** (`states + 24`), from `cK` to `cB` with
`Sr + 8 ≤ S` bytes of stack: the states' `Vec` has room, and the walk writes the state's point's `Vec`. -/
theorem cK_call (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hSr : Sr + 8 ≤ S) (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) (hmc : MemcpySpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cK
      (PK rt σ0 sc m0 sHat point) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0)
      (fun _ _ => False) cB (PC rt σ0 sc m0 sHat point) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hRt, h16, -, -, -, -, -, -, hlen, -, -, -, hF, -⟩ := h
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 _ m0 ringRodata := hF
  have hS8 : 8 ≤ S := by omega
  have hstk : StackOk m0 S := hRt.1
  have hR8 : 8 ≤ (rspOf m0).toNat := hF.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := hF.2.1
  obtain ⟨⟨⟨⟨hdf, hbase, h0, halign, σ1, hgr, hrt, hfresh, hxs⟩, hcp⟩, hcase⟩, hk5⟩ := hA.p
  obtain ⟨hok, hcov, hwr, hrspS, hrdiS, hrsiS, hrdxS⟩ := wK_ok
  have h17 : g 17 = Fragment.fragBase m0 := base17 hA
  have hlenB : (sHat.flatMap E.toBytes).length = 1536 := by
    rw [ProverAsm.Bus.X64.LayoutTables.esBytes_length, hlen]
  have hnw26 : (g 26).toNat + 1560 ≤ 2 ^ 64 := hfresh.2.2.2.1
  have hnw8 : NoWrap (fragBase m0) 8 := by
    have := hF.noWrap
    unfold NoWrap at this ⊢
    omega
  have h26 : (cK.envAt k g st.data).regions[5]? = some (g 26, 1560) := by
    show (cK.regions g)[5]? = _
    rw [Cut.regions_get]
    rfl
  -- a byte of the states' buffer: none of the runtime's, no GOT slot's, no frame byte
  have hS5 : ∀ p, InRange (g 26) 1560 p → ¬ σ1.own p ∧
      (∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i) ∧ ¬ InFrag m0 18008 p := fun p hp => by
    refine ⟨?_, fun l hl j hj he => hrt.2.2.1.2.1 _ hfresh.1 l hl j hj (he ▸ hp),
      fun hin => fresh_not_out hoff hfresh hp (inFrag_out hin)⟩
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw26 hp
    exact hrt.2.1.1 _ hfresh.1 i hi
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wK ⟨rfl, trivial⟩ ⟨fun st1 hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hb0 : (cK.envAt k g st.data).base 0 = fragBase m0 := h17
  have hrsp : rspOf st1.data = fragBase m0 := by
    have := hm.regs _ _ hrspS
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (BitVec.add_zero _)
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  -- the walk writes frame bytes and the states' buffer's first 24 bytes
  have hwK : ∀ a, InLim (cK.envAt k g st.data) limK a → InFrag m0 18008 a ∨ InRange (g 26) 1560 a := by
    intro a ha
    rw [show limK = [(0, 0, 8), (0, 200, 208)] ++ [(5, 0, 24)] from rfl, inLim_append] at ha
    rcases ha with ha | ⟨q, hq, b', sz, hb', h1, h2⟩
    · exact .inl (inFrag_of_inLim (region0 hA (size := 18008) rfl st.data) hF.noWrap (by decide) ha)
    · rw [List.mem_singleton] at hq
      subst hq
      dsimp only at hb' h1 h2
      rw [h26, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact .inr ((inRange_iff hnw26).mpr ⟨by omega, by omega⟩)
  have hrt1 : RtF rt σ0 0 sc m0 σ1 st1.data :=
    hrt.frame (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hwr) fun a ha => (hwK a ha).elim
      (fun hf => ⟨hF.not_own hstk hS8 (X := fun _ => False) (fun _ h => h.elim)
        (fun a h => (hrt.2.2.2.1 a h).elim .inl fun u => .inr (.inl u)) hf,
        fun l hl i hi he => hF.gotApart l hl i hi (he ▸ hf)⟩)
      fun h5 => ⟨(hS5 a h5).1, (hS5 a h5).2.1⟩
  have hPc : RtPre rt Sr σ1 st1.data := callee_rtPre_rt hRt hSr hrsp hk1 hrt1.1 hrt1.2.1 hrt1.2.2.1 hrt1.2.2.2.1
  have hrdi : reg st1.data .rdi = g 26 + BitVec.ofNat 64 24 := hm.regs _ _ hrdiS
  have hrsi : reg st1.data .rsi = off (rspOf m0) 5248 := by
    have := hm.regs _ _ hrsiS
    simp only [Sym.eval] at this
    rw [hb0] at this
    exact this.trans (Fragment.fragBase_add m0 (j := 5256) (by omega))
  have hrdx : (reg st1.data .rdx).toNat = 1536 := by
    rw [show reg st1.data .rdx = _ from hm.regs _ _ hrdxS]
    rfl
  have hdN : (g 26 + BitVec.ofNat 64 24).toNat = (g 26).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have hsN : (off (rspOf m0) 5248).toNat = (rspOf m0).toNat + 5248 := toNat_add_ofNat _ _ (by omega)
  have hdst : ∀ p, InRange (g 26 + BitVec.ofNat 64 24) 1536 p → InRange (g 26) 1560 p := fun p hp => by
    rw [inRange_iff (by rw [hdN]; omega), hdN] at hp
    exact (inRange_iff hnw26).mpr ⟨by omega, by omega⟩
  have hsrc : ∀ p, InRange (off (rspOf m0) 5248) 1536 p → InFrag m0 18008 p := fun p hp =>
    hF.inFrag_slot (o := 5248) (n := 1536) (by omega) hp
  have hk51 := slot_walk hF hoff hA rfl hfresh (o := 5248) hlenB (by omega) hm (by decide) hwr hk5
  have hcopy : bytesOf st1.data.dmem (off (rspOf m0) 5248) 1536 = sHat.flatMap E.toBytes := by
    have := ProverAsm.Commit.X64.bytesOf_of_bytesAt hk51
    rwa [hlenB] at this
  have hPm : MemcpyPre st1.data := by
    show StackOk st1.data 0 ∧ Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧
      Mapped st1.data.dmem (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧ NoWrap (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
    rw [hrdi, hrsi, hrdx, hrsp]
    have hnwD : NoWrap (g 26 + BitVec.ofNat 64 24) 1536 := by unfold NoWrap; rw [hdN]; omega
    refine ⟨ProverAsm.Runtime.LibcWitness.stackOk_zero hPc.1, fun i hi => ?_,
      fun i hi => hk1.getRt (hF.byte (hF.inFrag_slot (o := 5248) (n := 1536) (by omega) (inRange_add hi))).1
        ((hF.2.2.1.shift (o := 5248) (n' := 1536) (by omega)) i hi), hnwD,
      by unfold NoWrap; rw [hsN]; omega,
      Fragment.apart_of_disjoint (by decide) (by decide) hnwD (by unfold NoWrap; rw [hsN]; omega)
        fun p h1 h2 => (hS5 p (hdst p h1)).2.2 (hsrc p h2),
      Fragment.apart_of_disjoint (by decide) (by decide) hnwD hnw8 fun p h1 h2 => (hS5 p (hdst p h1)).2.2 ?_⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hm.kept_ro hA.wf _ (hfresh.2.2.1 (24 + i) (by omega))
    · unfold InFrag
      rw [inRange_iff hF.noWrap]
      rw [inRange_iff hnw8] at h2
      omega
  refine Eventually.mono (At2.call hA hm hpc hmc ⟨hPm, hPc.1, .of_rt (.of (by rw [hrsp, Fragment.fragBase_toNat hF.1]; have : (rspOf m0).toNat % 16 = 0 := h16; have := hF.1; omega) (hm.df.trans hdf)) hPc fun q hq =>
      (hS5 q (hdst q (by rwa [hrdi, hrdx] at hq))).1⟩ rfl (σ := []) (res := [])
    (resM := []) (p := 6) (lim := limK) (clim := [(5, 24, 1560)]) (cp := [])
    (Rc := fun a => False ∨ scratch st1.data Sr a) hok ?_) fun st2 h => ⟨_, h⟩
  rintro st2 ⟨⟨⟨d, ⟨-, hbytes, hsod, hsvd⟩, hsc⟩, hk2⟩, hdf2⟩
  simp only [hrdi, hrsi, hrdx, hcopy] at hbytes hsod
  have hsoS : SameOutside st1.data.dmem st2.data.dmem
      (fun a => InRange (g 26 + BitVec.ofNat 64 24) 1536 a ∨ scratch st1.data Sr a) :=
    fun a ha => (hsc a fun h => ha (.inr h)).trans (hsod a fun h => ha (.inl h))
  have hrt2 : RtF rt σ0 0 sc m0 σ1 st2.data :=
    hrt1.upTo hPc hk2 hsoS fun a ha => ⟨(hS5 a (hdst a ha)).1, (hS5 a (hdst a ha)).2.1⟩
  refine ⟨(upTo_effOf (outO_below hoff) hstk hSr hrsp (fun r a n hr i hi => ⟨id, (rsB_off hRt hSr hoff hA rfl hbase
      hrt1 hfresh
      hrsp r a n hr i hi).2⟩) (X := fun _ => False) (W := InRange (g 26 + BitVec.ofNat 64 24) 1536) (fun a ha => ?_)
      (fun _ h => h.elim) (hsoS.mono fun a h => h.elim .inl fun h => .inr (.inr h)) hk2 hsvd.1).toRel,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cB, cQ, cS] at hq,
    fun q hq => by simp [cB, cQ, cS] at hq, fun a ha => ?_,
    ⟨⟨⟨hdf2, hbase, h0, halign, σ1, hgr, hrt2, hfresh.post hrt2.2.1 fun _ h => h,
      fun x hx => (hxs x hx).post hrt2.2.1 fun _ h => h⟩,
      slot_call hF hstk hSr hrsp (by rw [hlenB]; decide) (fun i hi hx => (hS5 _ (hdst _ hx)).2.2
        (hF.inFrag_slot (o := 10280) (n := 1536) (by omega) (inRange_add (hlenB ▸ hi)))) hsoS
        (slot_walk hF hoff hA rfl hfresh (o := 10280) hlenB (by omega) hm (by decide) hwr hcp)⟩,
      copyAt_call hoff hRt hSr hA rfl hbase hxs hrt1.2.1 hrsp
        (copyAt_walk hoff hA rfl hbase hxs hcase hm hwr (by decide)) (W := InRange (g 26 + BitVec.ofNat 64 24) 1536)
        (fun p hp => ⟨5, g 26, 1560, h26, Fragment.off_of_inRange hnw26 (hdst p hp)⟩) hsoS⟩,
    fun i hi => ?_⟩
  · obtain ⟨x1, x2⟩ := (inRange_iff (by rw [hdN]; omega)).mp ha
    rw [hdN] at x1 x2
    refine ⟨(5, 24, 1560), List.mem_singleton_self _, g 26, 1560, h26, ?_, ?_⟩ <;> dsimp only <;> omega
  · have hl := ha.resolve_right fun h => h
    rw [show cK.dirty ++ limK ++ [(5, 24, 1560)] =
      (cK.dirty ++ [(0, 0, 8), (0, 200, 208)]) ++ [(5, 0, 24), (5, 24, 1560)] from rfl, inLim_append] at hl
    rcases hl with hl | ⟨q, hq, b', sz, hb', h1, h2⟩
    · exact .inl (covered_all (gC_gok [] [] [] (cK.envAt k g st.data) st2.data) hcov hl)
    · have hq5 : q.1 = 5 ∧ q.2.2 ≤ 1560 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide
      rw [hq5.1, h26, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 26) (a := a) (n := 1560) (by omega) (by omega)
      rcases hA.born 5 (by decide) (g 26) 1560 h26 i hi with ho | hn
      · exact .inr (.inr (.inl ho))
      · exact .inr (.inr (.inr (by unfold Unm; rw [hn]; rfl)))
  · have hi' : i < 1536 := hlenB ▸ hi
    have e : g 26 + BitVec.ofNat 64 24 + BitVec.ofNat 64 i = g 26 + BitVec.ofNat 64 (24 + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine (hsc _ fun hs => (hfresh.callee_off hrt1.2.1 hRt hSr hrsp (i := 24 + i) (by omega)).2 ?_).trans
      (hbytes i hi)
    show scratch st1.data Sr (g 26 + BitVec.ofNat 64 (24 + i))
    rw [← e]
    exact hs

/-- **The `vmovaps` stores' alignment** at the samples' cuts, from RSP `0` mod `16`. -/
theorem alignS_ok {env : Env} (h16 : (rspOf m0).toNat % 16 = 0) (hR8 : 8 ≤ (rspOf m0).toNat)
    (hnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64) (hb : env.base 0 = fragBase m0) :
    ∀ q ∈ alignS, (q.1.eval env).toNat < q.2 := by
  have key : ∀ o : Nat, o ≤ 18016 → o % 16 = 8 →
      ((alignFactAt 0 o 16).1.eval env).toNat < (alignFactAt 0 o 16).2 := fun o ho h8 => by
    show (BinOp.apply .and .W64 (env.base 0 + BitVec.ofInt 64 o) (BitVec.ofNat 64 15)).toNat < 1
    rw [ProverAsm.Bus.X64.LayoutTables.and15_toNat, BitVec.ofInt_natCast, hb,
      toNat_add_ofNat _ _ (by rw [Fragment.fragBase_toNat hR8]; omega), Fragment.fragBase_toNat hR8]
    omega
  intro q hq
  simp only [alignS, List.mem_cons, List.mem_map, List.mem_range] at hq
  rcases hq with rfl | ⟨j, hj, rfl⟩
  · exact key 648 (by omega) (by omega)
  · exact key (5256 + 48 * j) (by omega) (by omega)

/-- **The claims' loop's exit**, from `cB` to the samples' entry `cE`: one claim, so RBP is the claims' end. -/
theorem cB_step (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS : 8 ≤ S)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (fun _ _ => False) cB
      (PC rt σ0 sc m0 sHat point) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0)
      (fun _ _ => False) cE (PC rt σ0 sc m0 sHat point) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hRt, h16, -, -, -, -, -, -, hlen, -, -, -, hF, -⟩ := h
  replace hF : FragmentFrame σ0 pool wp cell T sc S 18008 _ m0 ringRodata := hF
  obtain ⟨⟨⟨⟨hdf, hbase, h0, halign, σ1, hgr, hrt, hfresh, hxs⟩, hcp⟩, hcase⟩, hst⟩ := hA.p
  obtain ⟨hok, hcov, hwr⟩ := wB_ok
  have h17 : g 17 = Fragment.fragBase m0 := base17 hA
  have hlenB : (sHat.flatMap E.toBytes).length = 1536 := by
    rw [ProverAsm.Bus.X64.LayoutTables.esBytes_length, hlen]
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wB ⟨trivial, trivial⟩ ⟨fun st' hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hrt' := RtF.walk hF hRt.1 hS hA rfl hrt hm (by decide) hwr
  refine .done _ ⟨_, hA.next (B := cE) hm hpc (σ := []) (p := 6) (lim := [(0, 40, 48), (0, 256, 264)]) hok
    (fresh2_none (by decide)) (fun q hq => by simp [cE, dC] at hq) (alignS_ok h16 hF.1 hF.2.1 h17)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) (fun h => h.elim))
    ⟨⟨⟨⟨hm.df.trans hdf, hbase, h0, halign, σ1, hgr, hrt', hfresh.post hrt'.2.1 fun _ h => h,
      fun x hx => (hxs x hx).post hrt'.2.1 fun _ h => h⟩,
      slot_walk hF hoff hA rfl hfresh (o := 10280) hlenB (by omega) hm (by decide) hwr hcp⟩,
      copyAt_walk hoff hA rfl hbase hxs hcase hm hwr (by decide)⟩, fun i hi => ?_⟩⟩
  have hi' : i < 1536 := hlenB ▸ hi
  refine (hm.sameOutside_within hA.wf hwr _ fun hl => ?_).trans (hst i hi)
  have hf := inFrag_of_inLim (region0 hA (size := 18008) rfl st.data) hF.noWrap (by decide) hl
  refine fresh_not_out hoff hfresh (show InRange (g 26) 1560 _ from ?_) (inFrag_out hf)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_add (by omega)

end

end

end ProverAsm.Whir.X64.Ring
