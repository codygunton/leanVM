module

public import ProverAsm.Commit.X64.Keep.Run
public import ProverAsm.Commit.X64.Keep.SegAbsorb
public import ProverAsm.Commit.X64.Keep.SegXadd
public import ProverAsm.Commit.X64.Keep.SegStart
public import ProverAsm.Runtime.X64.FinishGrow
import ProverAsm.Heavy

/-!
# `absorb`'s precondition at a call of `commit_keeping`'s sink

`absorb`'s contract has a precondition at the closure's tail jump. A call of the sink (`SinkCallPre` of the
Merkle job at the pins, `keepJob`) gives the builder's state, the rows, the runtime and the flags; it does not speak
of what the job's bytes leave out.

- `apreW_of_sinkCall`: `absorb`'s precondition from the call and `ClaimImage`, the facts the call lacks: the closure's
  environment word, `absorb`'s read-only data, the GOT slot of `__errno_location` and the builder's blocks live.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-! ## The block's size -/

/-- **The block log is at most `18`** from `2^12` rows on: at most a cache budget's rows. -/
theorem chosenLog_le {T N r ρ : Nat} (hN : 12 ≤ N) (hρ1 : 1 ≤ ρ) (hρ : ρ < N) : chosenLog T N r ρ ≤ 18 := by
  have pos : ∀ w, 1 ≤ planFit w r := fun w => by
    unfold planFit
    exact le_log2_of_pow_le (Nat.le_max_right _ _)
  have h17 := planFit_lt (w := 2 ^ 17) (rw := r) (by omega)
  have h18 := planFit_lt (w := 2 ^ 18) (rw := r) le_rfl
  have p17 := pos (2 ^ 17)
  have p18 := pos (2 ^ 18)
  have hpar : planParLog T N ≤ N - 8 := by
    unfold planParLog; simp only [hN, ↓reduceIte]; exact Nat.min_le_right _ _
  unfold chosenLog planDeepStart
  dsimp only
  generalize planFit (2 ^ 17) r = f17 at *
  generalize planFit (2 ^ 18) r = f18 at *
  generalize planParLog T N = pl at *
  have hdeep : (if N - ρ ≤ f18 then f18 else f17) ≤ 18 ∧ 1 ≤ (if N - ρ ≤ f18 then f18 else f17) := by
    split <;> omega
  generalize (if N - ρ ≤ f18 then f18 else f17) = dp at *
  have hc : 0 < max (max (N - dp) pl) ρ ∧ max (max (N - dp) pl) ρ < N := by omega
  simp only [hc, and_self, ↓reduceIte]
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins}

/-- **A block's rows are below `2^63` bytes**: at most `2^18` rows of at most `64` words. -/
theorem blockWords_lt (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    8 * (2 ^ keepLog T m0 * rwOf m0) < 2 ^ 63 := by
  obtain ⟨hLρ, -, hρ1, -, h64, -, -⟩ := plan_vals h
  have h6 : 6 < proveCommitLoc.logN m0 := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlr : logRowsOf m0 = proveCommitLoc.logN m0 - 6 := rfl
  have h18 : keepLog T m0 ≤ 18 := by
    rcases Nat.lt_or_ge (codeLogOf m0) 12 with h12 | h12
    · exact Nat.le_trans keepLog_le (by omega)
    · exact chosenLog_le h12 hρ1 (by omega)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h18) h64)) (by decide)

/-- **`new`'s leaf hasher is one `absorb` takes** (`LeafOk`): rows of `8 · rwOf m0` bytes, `8 ≤ rwOf m0 ≤ 64`, an
image of at most `512` bytes, not empty. -/
theorem leafOk_builder0 (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    LeafOk (builder0 lanes m0).leaves := by
  obtain ⟨-, -, -, h8, h64, -, -⟩ := plan_vals h
  refine ⟨?_, ?_, fun _ => ⟨?_, ?_⟩⟩
  · show 0 < 8 * rwOf m0
    omega
  · show 0 < 8 * 64 - (8 * 64 - 8 * nLanesOf m0) / LeanVM.Protocol.KeccakHash.rate * LeanVM.Protocol.KeccakHash.rate
    rw [show LeanVM.Protocol.KeccakHash.rate = 136 from rfl]
    generalize 8 * nLanesOf m0 = y
    omega
  · show 8 * 64 - (8 * 64 - 8 * nLanesOf m0) / LeanVM.Protocol.KeccakHash.rate * LeanVM.Protocol.KeccakHash.rate ≤
      ProverAsm.Statement.Keccak.stageTileBytes
    exact Nat.le_trans (Nat.sub_le _ _) (by decide)
  · show ProverAsm.Statement.Keccak.stageTileBytes * (8 * rwOf m0) < 2 ^ 64
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 8 h64)) (by decide)

/-! ## What the call lacks -/

/-- The builder's regions at the pins, without tables. -/
abbrev pinRegions (lanes : Nat) (m0 : MachineData) (pin : JPins) : List (BitVec 64 × Nat) :=
  merkleRegions (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
    (builder0 lanes m0).cut []

/-- **What `absorb` needs at a call `m` of the sink that `SinkCallPre` of `keepJob` does not give**, the call on the
rows `xs` with `S` bytes of stack and the runtime at `σ`; `sb` the bytes of the `call_mut` slot.
- `envm`, `env`: the closure's environment word, at `296(%rsp)` of the frame `m0`, holds the builder's address.
  `commit_keeping` stores it; the job does not list it.
- `live`: the builder's nodes, slices and counters are live blocks (`malloc`'s and `calloc`'s, from `new`). The job's
  heap holds the flags' block only.
- `tab`, `tabs`, `tabB`, `align`, `vt`: `absorb`'s tables and the `call_mut` slot (`absorbTabs`) hold their bytes, off
  the call's stack, its rows, the runtime's memory, the flags' bytes, the scratch cells and the builder's regions. The
  loaded image; `CommitPre` lists the round constants and the slot, not the other tables.
- `errno`: the GOT slot of `__errno_location`. The loaded image; no contract of the commitment speaks of it. -/
structure ClaimImage (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData) (pin : JPins) (S : Nat)
    (σ : RtState) (xs : List K) (sb : List UInt8) (m : MachineData) : Prop where
  envm : Mapped m.dmem (frameAt m0 296) 8
  env : word m.dmem (frameAt m0 296) = frameAt m0 1344
  live : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ.live
  sbl : sb.length = 8
  tab : ∀ t ∈ absorbTabs sb, BytesAt m.dmem t.1 t.2 ∧ NoWrap t.1 t.2.length ∧ ∀ q, InRange t.1 t.2.length q →
    ¬ keepArena σ0 T sc lanes m0 pin q ∧ ¬ keepFree T sc q ∧ Safe σ m S q ∧
      ¬ InRange (reg m .rdx) (8 * xs.length) q
  tabs : ((absorbTabs sb).map fun t ↦ (t.1, t.2.length)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  tabB : ∀ r ∈ pinRegions lanes m0 pin, ∀ t ∈ absorbTabs sb, Apart r.1 r.2 t.1 t.2.length
  align : ∀ t ∈ absorbTables, (Kraken.label! t.1).toBitVec.toNat % ProverAsm.Statement.tableAlign t.1 = 0
  vt : ClaimOnceVtableAt m.dmem
  errno : OnceErrnoOk S m (off (frameAt m0 1344) 304) ∧ ∀ i < 8, ¬ σ.own (off (gotAddr "__errno_location") i)

omit [Host] in
/-- **The sink's invariant with tables `tabs`** from the one without. -/
theorem merkleInv_tabs {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
    {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {d : DataMem}
    (h0 : MerkleInv p base units uptr N cut lh [] Arena Free d)
    (ht : ∀ t ∈ tabs, BytesAt d t.1 t.2 ∧ NoWrap t.1 t.2.length ∧ ∀ q, InRange t.1 t.2.length q → ¬ Arena q ∧ ¬ Free q)
    (hp : (tabs.map fun t ↦ (t.1, t.2.length)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)
    (hb : ∀ r ∈ merkleRegions p base units uptr N cut [], ∀ t ∈ tabs, Apart r.1 r.2 t.1 t.2.length) :
    MerkleInv p base units uptr N cut lh tabs Arena Free d := by
  obtain ⟨hown, hMA, hfl, -, hnw, hpw⟩ := h0
  have hh : (p, mbBytes) ∈ merkleRegions p base units uptr N cut [] := List.mem_cons_self
  have hnwp : NoWrap p mbBytes := hnw _ hh
  refine ⟨fun q hq => ?_, hMA, hfl, fun t h => (ht t h).1, fun r hr => ?_, ?_⟩
  · rcases hq with h1 | h1 | h1 | h1 | ⟨t, h, h1⟩
    · exact hown q (.inl h1)
    · exact hown q (.inr (.inl h1))
    · exact hown q (.inr (.inr (.inl h1)))
    · exact hown q (.inr (.inr (.inr (.inl h1))))
    · obtain ⟨hB, hN, hq⟩ := ht t h
      refine ⟨(hq q h1).1, (hq q h1).2, fun hw => ?_, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := hdr_of_ptrWord hw
        exact not_both_of_apart (hb _ hh t h) hnwp hN (Runtime.inRange_add hi) h1
      · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hN h1
        rw [hB i hi]; rfl
  · rw [merkleRegions_append] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hnw r hr
    · obtain ⟨t, h, rfl⟩ := List.mem_map.mp hr
      exact (ht t h).2.1
  · rw [merkleRegions_append]
    refine List.pairwise_append.mpr ⟨hpw, hp, fun r hr r' hr' => ?_⟩
    obtain ⟨t, h, rfl⟩ := List.mem_map.mp hr'
    exact hb r hr t h

omit [Host] in
/-- A byte of the builder's regions is the job's. -/
theorem keepJ_region {r : BitVec 64 × Nat} (hr : r ∈ pinRegions lanes m0 pin) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : keepJ m0 lanes pin q := by
  rcases merkleRegions_own hr hq with h | h
  · exact merkleJ_hdr ⟨_, h, eq_add_of_inRange h⟩
  · exact .inl h

/-! ## `absorb`'s precondition -/

/-- **`absorb`'s precondition at the tail jump of a call of `commit_keeping`'s sink**: from the sink's precondition for
the Merkle job at the pins and `ClaimImage`, for the builder and the flags the memory represents, whose block has not
begun. -/
theorem apreW_of_sinkCall (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {d : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp d)
    {cx : Ctx} (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64} {Ss : Nat} {σ : RtState} {k first : Nat}
    {xs : List K} {sb : List UInt8} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (keepJob cx σ0 T sc lanes m0 msg pin a) (keepJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hI : ClaimImage σ0 T sc lanes m0 pin Ss σ xs sb m) :
    ∃ d0 x, Rep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
        (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (m.dmem, canonLs x.2) x ∧
      AtStart (x.2 (first / 2 ^ cx.sh.b)) ∧
      ∀ m1, Sink.Tail m m1 → AbsorbPreW rt Ss lanes σ x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) m.dmem)
        (flagsDone (frameAt m0 1344) m.dmem) first xs m1 := by
  obtain ⟨hrt, hrdi, hrsi, hrcx, hks, hInv, ⟨hxs, d0, x, hR, hst, -⟩, -, hfit, hdf, hal, hsJ, hJo, hHl, hoff, hrown,
    hrgot, hrJ, hrH, -, hHS⟩ := hpre
  refine ⟨d0, x, hR, hst, fun m1 ht => ?_⟩
  have hups := ups_of_pin hps
  obtain ⟨-, -, -, h8, -, -, -⟩ := plan_vals h
  have hlen : xs.length = 2 ^ keepLog T m0 * rwOf m0 := by rw [hxs]; simp [keepBlk, blockRows]
  have hfirst : first ≤ 2 ^ codeLogOf m0 := by
    have h1 := hfit.2.2.1
    rw [inv_leaves hInv] at h1
    exact Nat.le_trans (Nat.le_add_right _ _) h1
  have hInvA := merkleInv_tabs hInv (fun t h => ⟨(hI.tab t h).1, (hI.tab t h).2.1, fun q hq =>
    ⟨((hI.tab t h).2.2 q hq).1, ((hI.tab t h).2.2 q hq).2.1⟩⟩) hI.tabs hI.tabB
  -- a byte of the builder's blocks is the job's
  have hB : ∀ r ∈ (pinRegions lanes m0 pin).tail, ∀ q, InRange r.1 r.2 q → keepJ m0 lanes pin q :=
    fun r hr q hq => keepJ_region (List.mem_of_mem_tail hr) hq
  -- the call with the tables among the job's bytes and the builder's blocks in its heap
  have hc : SinkCallAt rt Ss (keepSink m0)
      (fun q => keepJ m0 lanes pin q ∨ ∃ t ∈ absorbTabs sb, InRange t.1 t.2.length q)
      (fun d => merkleHeap (frameAt m0 1344) d ++ (pinRegions lanes m0 pin).tail) σ first xs m := by
    refine ⟨hrt, hrdi, hrsi, hrcx, hks, hdf, hal, fun p hp hj => ?_, fun p hj => ?_, fun b hb => ?_, hoff, hrown, hrgot,
      fun i hi hj => ?_, fun i hi b hb hq => ?_, fun b hb p hp hs => ?_⟩
    · rcases hj with hj | ⟨t, h, hq⟩
      · exact hsJ p hp hj
      · exact ((hI.tab t h).2.2 p hq).2.2.1.1 hp
    · rcases hj with hj | ⟨t, h, hq⟩
      · exact hJo p hj
      · exact ((hI.tab t h).2.2 p hq).2.2.1.2
    · rcases List.mem_append.mp hb with hb | hb
      · exact hHl b hb
      · exact hI.live b hb
    · rcases hj with hj | ⟨t, h, hq⟩
      · exact hrJ i hi hj
      · exact ((hI.tab t h).2.2 _ hq).2.2.2 (Runtime.inRange_add hi)
    · rcases List.mem_append.mp hb with hb | hb
      · exact hrH i hi b hb hq
      · exact hrJ i hi (hB b hb _ hq)
    · rcases List.mem_append.mp hb with hb | hb
      · exact hHS b hb p hp hs
      · exact hsJ p hs (hB b hb p hp)
  have hp1 : reg m1 .rdi = frameAt m0 1344 := by
    rw [ht.2.2.1, show reg m .rdi = frameAt m0 296 from hrdi]
    exact hI.env
  obtain ⟨B0, C, B, φ, hrun⟩ := hR.2.2.2.2.2
  rw [← hcx.hl]
  refine apreW_of_call hc ht hp1 (layout_of_pin h hS hps) hInvA hR hcx.hlh (leafOk_builder0 h) hI.sbl (fun _ => hI.vt)
    hI.align hups.1 hups.2 (fun j u _ => units_lt_of_run hrun j u) (fun q hq => ?_)
    (fun r hr => List.mem_append_right _ hr) (fun ho => List.mem_append_left _ (mem_merkleHeap ho))
    (fun ho i hi hs => hHS _ (mem_merkleHeap ho) _ (Runtime.inRange_add hi) hs) hfirst ?_ ?_ hI.errno
  · rcases hq with hq | hq | hq | hq | hq | hq
    · exact .inl (merkleJ_hdr ⟨_, hq, eq_add_of_inRange hq⟩)
    · exact .inl (.inl (.inl hq))
    · exact .inl (.inl (.inr (.inl hq)))
    · exact .inl (.inl (.inr (.inr (.inl hq))))
    · exact .inl (.inl (.inr (.inr (.inr (.inl hq)))))
    · exact .inr hq
  · rw [hlen]; exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  · rw [hlen]; exact blockWords_lt h

end

end

#guard_axioms apreW_of_sinkCall

end ProverAsm.Commit.X64.Keep
