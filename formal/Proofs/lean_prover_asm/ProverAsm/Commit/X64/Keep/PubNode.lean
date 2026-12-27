module

public import ProverAsm.Commit.X64.Keep.PubBack
import ProverAsm.Heavy

/-!
# The entry of `complete`'s next climb, in the memory now

At a boundary `SinkClimb` the claim's task can be at a node: the arrival filled the unit, and `complete` climbs the
unit's group. Its call `C` was entered in a memory of the past, on the builder of that time. Other claims changed the
nodes, the counters and the flags since then. So this module enters `complete` again, without a machine step, in the
memory now (`nowCall`): the builder is the one that memory represents now, and the group is the unit's.

- `rep_agree`, `samePRep_node`: the memory of the machine represents a configuration in which the task is at the same
  node.
- `apreW_now`: `absorb`'s precondition for the memory now and that configuration's builder, with no fact on the call's
  block. It has the flags' block in the regions, apart from the others.
- `preC_of_pre`: `complete`'s precondition without its arguments (`Complete.PreC`) from the one with them.
- `AtNode`: the machine is at `Complete.cXa` in a call with the entry's memory the memory now, the unit filled, with
  `PreC` and the group's facts. `callIn_node`, `sinkClimb_node` give it from the boundary, with `complete`'s
  return (`RetIn`) for the new call, which is one of the sink call too (`CallIn`).
- `atNode_climbN`, `atNode_climbR`: from there the machine reaches the unit's own climb (`Complete.c8`) or the whole
  level's (`Complete.c2`), with their facts (`P8`, `P2`) for the new call. `to_xaddR` goes on from them.

The count of the unit in the builder now is not needed: the comparison reads registers, and the group's facts come from
the model's run (`groupOk_of_rep`).

Not here: the climb itself, and the boundary after the next `lock xadd`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn)

@[expose] public section

/-! ## The configuration of the memory now -/

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat}

/-- **A representation reads only the sink's bytes and the flags' block.** The start memory `d0` takes the new memory's
other bytes. -/
theorem rep_agree {d0 d d' : DataMem} {f0 : Nat} {ls : Claim → MLoc} {x : MerkleConf}
    (h : ∀ q, merkleJ p base units uptr N cut tabs q ∨ FlagsBlk p d q → d.get? q = d'.get? q)
    (hR : Rep cx p base uptr N cut d0 Arena Free f0 (d, ls) x) :
    ∃ d1, Rep cx p base uptr N cut d1 Arena Free f0 (d', ls) x := by
  obtain ⟨hm, hout, hptr, hfl, hloc, hrun⟩ := hR
  have hm' : RepMem base uptr N cut d0 d x.1 := hm
  have hout' : ∀ q, ¬ InBuilder base uptr N cut q → ¬ Arena q → ¬ Free q → ¬ PtrWord p q →
      d.get? q = Out cx p d0 x.2 q := hout
  have hptr' : ∀ i < 8, (d.get? (p + BitVec.ofNat 64 (mbFlagsPtr + i))).isSome := hptr
  have hfl' : OnceDone p d → NoWrap (flagsPtr p d) (flagsLen p d) ∧
      (∀ i < flagsLen p d, Arena (flagsPtr p d + BitVec.ofNat 64 i)) ∧
      ∀ i < flagsLen p d, d.get? (flagsPtr p d + BitVec.ofNat 64 i) = OutFlags x.2 i := hfl
  let S : BitVec 64 → Prop := fun q ↦ ¬ (merkleJ p base units uptr N cut tabs q ∨ FlagsBlk p d q)
  have hS : ∀ q, merkleJ p base units uptr N cut tabs q ∨ FlagsBlk p d q → (patch d0 d' S).get? q = d0.get? q :=
    fun q hq ↦ by rw [get?_patch, ite_eq_right (show ¬ S q from not_not_intro hq)]
  have hh : ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ (h _ (.inl (merkleJ_hdr ⟨i, hi, rfl⟩))).symm
  obtain ⟨o1, p1, l1, -, -⟩ := hdr_words (cx := cx) (Arena := Arena) hh
  refine ⟨patch d0 d' S, ⟨hm.numLeaves_eq, hm.cut_eq, ?_, ?_⟩, ?_, ?_, ?_, hloc, hrun⟩
  · intro j i hin k hk
    dsimp only
    have hb : merkleJ p base units uptr N cut tabs (nodeAddr base N cut j i + BitVec.ofNat 64 k) :=
      merkleJ_builder (.inl ⟨j, i, hin, ProverAsm.Runtime.inRange_add hk⟩)
    rw [← h _ (.inl hb), hm'.nodes_eq j i hin k hk, hS _ (.inl hb)]
  · intro j u hin k hk
    dsimp only
    rw [← h _ (.inl (merkleJ_builder (.inr ⟨j, u, hin, ProverAsm.Runtime.inRange_add hk⟩)))]
    exact hm'.units_eq j u hin k hk
  · intro q h1 h2 h3 h4
    dsimp only
    by_cases hq : merkleJ p base units uptr N cut tabs q ∨ FlagsBlk p d q
    · rw [← h q hq, hout' q h1 h2 h3 h4]
      unfold Out
      rw [hS q hq]
    · rw [out_off_F (fun hf ↦ hq (.inl (.inr (.inr hf)))) x.2, get?_patch, ite_eq_left (show S q from hq)]
  · intro i hi
    dsimp only
    rw [← h _ (.inl (merkleJ_ptr hi))]; exact hptr' i hi
  · intro ho
    dsimp only at ho ⊢
    obtain ⟨hnw, har, hby⟩ := hfl' (o1.mp ho)
    rw [p1, l1]
    exact ⟨hnw, har, fun i hi ↦ by
      rw [← h _ (.inr ⟨o1.mp ho, ProverAsm.Runtime.inRange_add hi⟩)]; exact hby i hi⟩

/-- **The machine's memory represents a configuration with the claim's task at its node.** A task is past its first
step, so the flags are allocated by a block's claim and not by the allocation alone (`Rep`, not `Pub`). -/
theorem samePRep_node (hL : Layout p base uptr N cut Arena Free) {M : DataMem} {s : DataMem × (Claim → MLoc)}
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) M s) {c : Claim} {t fuel L F n : Nat} (hx : s.2 c t = some (.node fuel L F n)) :
    ∃ d0 x, Rep cx p base uptr N cut d0 Arena Free 0 (M, canonLs x.2) x ∧ x.2 t = .node fuel L F n := by
  obtain ⟨⟨hi, d1, x, hR, -, -⟩, d, hd, -, ha⟩ := h
  have hF := free_of_inv hi
  obtain ⟨⟨hloc, -⟩, B0, C, B, φ, hrun⟩ := repP_run hR
  have hxt : x.2 t = .node fuel L F n := (hloc c t _ hx).2.1
  have ht : t < cx.G0 := Nat.lt_of_not_le fun hle ↦ by
    rw [hrun.outside t hle] at hxt
    cases hxt
  have hR1 : Rep cx p base uptr N cut d1 Arena Free first0 (s.1, s.2) x := by
    rcases hR with hR | hP
    · exact hR
    · obtain ⟨_, _, e⟩ := (pub_facts hL hP).2.2.2.2 t ht
      rw [hxt] at e
      cases e
  have hR2 : Rep cx p base uptr N cut d1 Arena Free 0 (d, canonLs x.2) x := rep_of_same hL hF hd.symm (rep_canon hR1)
  have hH : merkleHeap p M = merkleHeap p d :=
    merkleHeap_hdr d M fun q hq ↦ ha q (.inl (merkleJ_hdr hq))
  obtain ⟨d0, hR3⟩ := rep_agree (units := units) (tabs := tabs) (d' := M) (fun q hq ↦ (ha q (by
    rcases hq with hq | hq
    · exact .inl hq
    · exact .inr ⟨(flagsPtr p d, flagsLen p d), by rw [hH]; exact mem_merkleHeap hq.1, hq.2⟩)).symm) hR2
  exact ⟨d0, x, hR3, hxt⟩

end

/-! ## `absorb`'s precondition in the memory now -/

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **The sink's invariant holds of each memory that represents a state of the model.** -/
theorem inv_now (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) {M : DataMem}
    {s : DataMem × (Claim → MLoc)} (hrep : readPRep cx σ0 T sc lanes m0 pin w M s) :
    MerkleInv (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
      (builder0 lanes m0).leaves (readTabs m0) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) M := by
  have hC : (readJobP cx σ0 T sc lanes m0 msg pin a).Composes (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) :=
    merkleP_composes (layout_of_pin h hS hps)
      (fun q hq => ((inv_of_pin h hS hps).1 q (.inr (.inr (.inr (.inl hq))))).2.1) hfa _ _
  obtain ⟨⟨hi, -⟩, d, hd, -, ha⟩ := hrep
  have hH : merkleHeap (frameAt m0 1344) d = merkleHeap (frameAt m0 1344) M :=
    merkleHeap_hdr _ _ fun q hq ↦ (ha q (.inl (readJ_hdr hq))).symm
  have hA : AgreeJH (readJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) d M := fun q hq ↦ by
    refine (ha q ?_).symm
    rcases hq with hq | ⟨b, hb, hin⟩
    · exact .inl hq
    · exact .inr ⟨b, by rw [← hH]; exact hb, hin⟩
  have hs : (readJobP cx σ0 T sc lanes m0 msg pin a).Same s.1 d := hC.symm d s.1 hd
  exact hC.inv _ _ hA (hC.invSame _ _ hs hi)

/-- **`absorb`'s precondition at any time of the call.** The machine's part of the sink's precondition holds of `m`,
whose memory meets the sink's invariant and represents `x`. Then the environment's word is the builder's address, and
`AbsorbPreW` holds for the builder of `x` and the flags in memory. Nothing is asked of the call's block: it can be at
any step. -/
theorem apreW_now (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) {σ : RtState} {first : Nat} {xs : List K} {m : MachineData}
    (hc : SinkCallAt rt Ss (keepSink m0) (readJ m0 lanes pin) (readHeap lanes m0 pin) σ first xs m)
    (hInv : MerkleInv (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (builder0 lanes m0).leaves (readTabs m0) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc)
      m.dmem) {d0 : DataMem} {x : MerkleConf}
    (hR : Rep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (m.dmem, canonLs x.2) x)
    (hfirst : first ≤ 2 ^ codeLogOf m0) (hlen : xs.length = 2 ^ keepLog T m0 * rwOf m0) :
    word m.dmem (reg m .rdi) = frameAt m0 1344 ∧ ∀ m1, Sink.Tail m m1 →
      AbsorbPreW rt Ss lanes σ x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) m.dmem)
        (flagsDone (frameAt m0 1344) m.dmem) first xs m1 := by
  obtain ⟨hrt, hrdi, hrsi, hrcx, hks, hdf, hal, hsJ, hJo, hHl, hoff, hrown, hrgot, hrJ, hrH, hHS⟩ := id hc
  have hI := claimImage_of_inv h hRI hInv hsJ hJo hrJ fun r hr ↦ hHl r (List.mem_append_right _ hr)
  have hword : word m.dmem (reg m .rdi) = frameAt m0 1344 := by
    rw [show reg m .rdi = frameAt m0 296 from hrdi]; exact hI.env
  refine ⟨hword, fun m1 ht ↦ ?_⟩
  have hInv0 := inv_nil hInv
  have hups := ups_of_pin hps
  obtain ⟨-, -, -, h8, -, -, -⟩ := plan_vals h
  have hInvA := merkleInv_tabs hInv0 (fun t ht ↦ ⟨(hI.tab t ht).1, (hI.tab t ht).2.1, fun q hq ↦
    ⟨((hI.tab t ht).2.2 q hq).1, ((hI.tab t ht).2.2 q hq).2.1⟩⟩) hI.tabs hI.tabB
  -- the call with the tables among the job's bytes
  have hc' : SinkCallAt rt Ss (keepSink m0)
      (fun q ↦ keepJ m0 lanes pin q ∨ ∃ t ∈ absorbTabs (startSlot m0), InRange t.1 t.2.length q)
      (readHeap lanes m0 pin) σ first xs m := by
    refine ⟨hrt, hrdi, hrsi, hrcx, hks, hdf, hal, fun p hp hj ↦ ?_, fun p hj ↦ ?_, hHl, hoff, hrown, hrgot,
      fun i hi hj ↦ ?_, hrH, hHS⟩
    · rcases hj with hj | ⟨t, ht, hq⟩
      · exact hsJ p hp (readJ_of_keepJ hj)
      · exact ((hI.tab t ht).2.2 p hq).2.2.1.1 hp
    · rcases hj with hj | ⟨t, ht, hq⟩
      · exact hJo p (readJ_of_keepJ hj)
      · exact ((hI.tab t ht).2.2 p hq).2.2.1.2
    · rcases hj with hj | ⟨t, ht, hq⟩
      · exact hrJ i hi (readJ_of_keepJ hj)
      · exact ((hI.tab t ht).2.2 _ hq).2.2.2 (ProverAsm.Runtime.inRange_add hi)
  have hp1 : reg m1 .rdi = frameAt m0 1344 := ht.2.2.1.trans hword
  obtain ⟨B0, C, B, φ, hrun⟩ := hR.2.2.2.2.2
  rw [← hcx.hl]
  refine apreW_of_call hc' ht hp1 (layout_of_pin h hS hps) hInvA hR hcx.hlh (leafOk_builder0 h) hI.sbl
    (fun _ ↦ hI.vt) hI.align hups.1 hups.2 (fun j u _ ↦ units_lt_of_run hrun j u) (fun q hq ↦ ?_)
    (fun r hr ↦ List.mem_append_right _ hr) (fun ho ↦ List.mem_append_left _ (mem_merkleHeap ho))
    (fun ho i hi hs ↦ hHS _ (List.mem_append_left _ (mem_merkleHeap ho)) _ (ProverAsm.Runtime.inRange_add hi) hs) hfirst
    ?_ ?_ hI.errno
  · rcases hq with hq | hq | hq | hq | hq | hq
    · exact .inl (merkleJ_hdr ⟨_, hq, ProverAsm.Runtime.eq_add_of_inRange hq⟩)
    · exact .inl (.inl (.inl hq))
    · exact .inl (.inl (.inr (.inl hq)))
    · exact .inl (.inl (.inr (.inr (.inl hq))))
    · exact .inl (.inl (.inr (.inr (.inr (.inl hq)))))
    · exact .inr hq
  · rw [hlen]; exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  · rw [hlen]; exact blockWords_lt h

end

/-! ## `complete`'s precondition without its arguments -/

section
variable [Kraken.Labels]

/-- **`PreC` from `CompletePre`** at a machine `d` with the same RSP, builder, memory and direction flag as `m`. The
arguments' registers can differ: `PreC` does not read them. -/
theorem preC_of_pre {S S0 : Nat} {st : Builder} {np up : BitVec 64} {ups : List (BitVec 64)}
    {fp : Option (BitVec 64 × Nat)} {level first n : Nat} {d m : MachineData}
    (h : CompletePre S 4 st np up ups fp level first n d) (hr : rspOf m = rspOf d) (hp : reg m .rdi = reg d .rdi)
    (hd : m.dmem = d.dmem) (hf : m.df = d.df) (hs : Complete.fsz + hashManyStack S0 ≤ S) (l f k : Nat)
    (P : Builder → Prop) :
    Complete.PreC (Complete.Call.mk S S0 m st np up ups fp l f k P) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, -, -, -, -, -, -, h16, h17, h18⟩ := h
  refine ⟨?_, hf.trans h2, ?_, ?_, h5, ?_, ?_, ?_, ?_, ?_, hs⟩
  · show StackOk m S
    unfold StackOk at h1 ⊢
    rw [hr, hd]; exact h1
  · show BuilderAt m.dmem (reg m .rdi) 4 st np up ups fp
    rw [hd, hp]; exact h3
  · show Mapped m.dmem (reg m .rdi) builderBytes
    rw [hd, hp]; exact h4
  · show ∀ r ∈ builderRegions (reg m .rdi) np up ups fp st, OffStack m S r.1 r.2
    rw [hp]
    intro r hr'
    obtain ⟨a1, a2⟩ := h6 r hr'
    refine ⟨a1, ?_⟩
    rw [hr]; exact a2
  · show (builderRegions (reg m .rdi) np up ups fp st).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
    rw [hp]; exact h7
  · show ProverAsm.Statement.TablesAt m S absorbTables
    intro t ht
    obtain ⟨a1, a2, a3, a4⟩ := h16 t ht
    refine ⟨?_, ?_, a3, ?_⟩
    · rw [hd]; exact a1
    · rw [hd]; exact a2
    · show Apart _ _ (rspOf m - BitVec.ofNat 64 S) (S + 8)
      rw [hr]; exact a4
  · show ∀ r ∈ builderRegions (reg m .rdi) np up ups fp st, ProverAsm.Statement.ApartTables r.1 r.2 absorbTables
    rw [hp]; exact h17
  · show GotAt m S (builderRegions (reg m .rdi) np up ups fp st) ["memcpy"]
    rw [hp]
    refine ⟨fun l hl ↦ ?_, h18.2⟩
    obtain ⟨a1, a2, a3, a4⟩ := h18.1 l hl
    refine ⟨?_, a2, ?_, a4⟩
    · rw [hd]; exact a1
    · show Apart (gotAddr l) 8 (rspOf m - BitVec.ofNat 64 S) (S + 8)
      rw [hr]; exact a3

end

/-! ## The call entered in the memory now -/

/-- **The call `C` of `complete` entered again** in the memory `M`, which holds the builder `B` and the flags `fl`, for
the group of `n` nodes of level `L` from `F`. Its registers and its stack are those of `C`. -/
def nowCall (C : Complete.Call) (M : DataMem) (B : Builder) (fl : BitVec 64 × Nat) (L F n : Nat) : Complete.Call :=
  Complete.Call.mk C.S C.S0 { C.m0 with dmem := M } B C.np C.up C.ups (some fl) L F n (· = B)

/-- **The machine is right after a `lock xadd` that filled the unit, in the call `C`** entered with the memory of `st`.
The call's group is the unit's.

- `pre`: the precondition, but for the arguments' registers.
- `group`, `whole`: the group's facts, below the whole level and at it. The call's result is that group's `complete`.
- `cut`: the registers and the frame, and the ghosts that the comparison and the climb read. -/
structure AtNode [Host] (kq : Nat) (C : Complete.Call) (st : MachineState) : Prop where
  pre : Complete.PreC C
  mem : st.data.dmem = C.m0.dmem
  group : C.n ≠ C.N >>> C.level → ∃ fuel, C.Group fuel C.st C.level C.first C.n
  whole : C.n = C.N >>> C.level → C.Whole C.st C.level C.n
  cut : ∃ g : Nat → BitVec 64, At2 kq C.m0 Complete.fsz C.Out C.Hx Complete.cXa (fun _ d ↦ d.df = false) g st ∧
    g 42 = BitVec.ofNat 64 C.N ∧ (g 24).toNat ≤ Nat.log2 C.N ∧ (g 32).toNat = (g 24).toNat ∧
    (g 41).toNat ≤ (g 33).toNat ∧ (g 44).toNat + (g 38).toNat < 2 ^ 64 ∧
    (g 44).toNat + (g 38).toNat = (g 31).toNat ∧ (g 24).toNat = C.level ∧
    (g 33).toNat - (g 41).toNat = C.first ∧ (g 31).toNat = C.n

section
variable [Host]

omit [Host] in
/-- **`complete`'s return for the call entered again.** The registers and the return address are the same. The new set
`X'` holds each byte that `X` holds and each byte that changed. -/
theorem RetIn.move {Ret : MachineState → Prop} {C C' : Complete.Call} {X X' : BitVec 64 → Prop} {d d' : DataMem}
    (h : RetIn Ret C X d) (hr : retOf C'.m0 = retOf C.m0) (hs : rspOf C'.m0 = rspOf C.m0)
    (hc : ∀ r, calleeSaved r = true → C'.m0.regs.get64 r = C.m0.regs.get64 r)
    (hq : ∀ q, ¬ X' q → ¬ X q ∧ d'.get? q = d.get? q) : RetIn Ret C' X' d' := by
  obtain ⟨dF, h1, h2⟩ := h
  refine ⟨dF, fun q hq' ↦ (h1 q (hq q hq').1).trans (hq q hq').2.symm, fun d2 e1 e2 e3 ↦ ?_⟩
  rw [hr]
  exact h2 d2 (e1.trans (by rw [hs])) e2 fun r hr' ↦ (e3 r hr').trans (hc r hr')

/-- **The call entered again, from the snapshot after the `lock xadd`.** The call `C` is one of the sink call entered
with `m` (`CallIn`). The cut held in a memory `dc` with the same frame (`hag`), the claim's place the node. The memory
now has `absorb`'s precondition for the builder `B` and the flags `fl` (`h1`), and the group is `GroupOk` there. -/
theorem callIn_node {rt : Runtime} {Ss kq Sc S0 : Nat} {σ : RtState} {m0 m m1 : MachineData} {pin : JPins} {cx : Ctx}
    {B B0 : Builder} {fl : BitVec 64 × Nat} {dn : Nat → Bool} {first : Nat} {xs : List K} {C : Complete.Call}
    {st : MachineState} {dc : DataMem} {fuel L F n : Nat} (hxC : CallIn Sc S0 m0 pin cx m C)
    (hrsp : rspOf m1 = rspOf m) (h5 : reg m1 .rdi = frameAt m0 1344)
    (hX : XAt kq C B0 (.node fuel L F n) ⟨{ st.data with dmem := dc }, st.pc⟩)
    (hag : ∀ j < Complete.fsz + 8,
      st.data.dmem.get? (rspOf C.m0 - BitVec.ofNat 64 Complete.fsz + BitVec.ofNat 64 j) =
        dc.get? (rspOf C.m0 - BitVec.ofNat 64 Complete.fsz + BitVec.ofNat 64 j))
    (h1 : AbsorbPreW rt Ss 4 σ B pin.np pin.up pin.ups (some fl) dn first xs { m1 with dmem := st.data.dmem })
    (hpos : 0 < fl.2) (hSc : Sc + Absorb.fsz ≤ Ss) (hBN : B.numLeaves = 2 ^ cx.sh.h) (hBc : B.cut = cx.sh.c)
    (hG : GroupOk keccakF1600 B.numLeaves B.cut fuel B L F n) (hfl : fuel ≤ 64) :
    AtNode kq (nowCall C st.data.dmem B fl L F n) st := by
  obtain ⟨g, hA, fuel0, hpc⟩ := hX
  obtain ⟨hdf, h42, -, hL1, -, h32, -, h41, hlt, stc, hps, hun, -⟩ := hA.p
  obtain rfl : stc = B0 := hps
  by_cases hcnt : stc.units (g 24).toNat ((g 33).toNat / (g 31).toNat) = (g 31).toNat
  swap
  · rw [ite_eq_right hcnt] at hpc
    cases hpc
  rw [ite_eq_left hcnt] at hpc
  obtain ⟨-, rfl, rfl, rfl⟩ := AbsorbPc.node.inj hpc
  rw [← hxC.np_eq, ← hxC.up_eq, ← hxC.ups_eq] at h1
  have hBN' : B.numLeaves = C.st.numLeaves := hBN.trans hxC.leaves_eq.symm
  have hBc' : B.cut = C.st.cut := hBc.trans hxC.cut_eq.symm
  have hp1 : reg C.m0 .rdi = reg m1 .rdi := hxC.p_eq.trans h5.symm
  have hr1 : rspOf C.m0 = rspOf m1 - BitVec.ofNat 64 Absorb.fsz := hxC.rsp_eq.trans (by rw [hrsp])
  have hL2 : (g 24).toNat ≤ Nat.log2 B.numLeaves := by rw [hBN']; exact hL1
  obtain ⟨hok, hfu, hcL, hpow, hal, hin, hmore⟩ := hG
  have hpre : Complete.PreC (nowCall C st.data.dmem B fl (g 24).toNat ((g 33).toNat - (g 41).toNat) (g 31).toNat) := by
    -- a machine with the group in the arguments' registers
    let R : Reg64s := ((C.m0.regs.set64 .rsi (BitVec.ofNat 64 (g 24).toNat)).set64 .rdx
      (BitVec.ofNat 64 ((g 33).toNat - (g 41).toNat))).set64 .rcx (BitVec.ofNat 64 (g 31).toNat)
    have hget : ∀ r, Reg64.rsi ≠ r → Reg64.rdx ≠ r → Reg64.rcx ≠ r → R.get64 r = C.m0.regs.get64 r :=
      fun r a1 a2 a3 ↦ by
        show (((C.m0.regs.set64 .rsi _).set64 .rdx _).set64 .rcx _).get64 r = _
        rw [get64_set64_ne _ _ a3, get64_set64_ne _ _ a2, get64_set64_ne _ _ a1]
    have hsp : R.get64 .rsp = C.m0.regs.get64 .rsp := hget .rsp (by decide) (by decide) (by decide)
    have hdi : R.get64 .rdi = C.m0.regs.get64 .rdi := hget .rdi (by decide) (by decide) (by decide)
    have ha1 : (R.get64 .rsi).toNat = (g 24).toNat := by
      show ((((C.m0.regs.set64 .rsi _).set64 .rdx _).set64 .rcx _).get64 .rsi).toNat = _
      rw [get64_set64_ne _ _ (show Reg64.rcx ≠ Reg64.rsi by decide),
        get64_set64_ne _ _ (show Reg64.rdx ≠ Reg64.rsi by decide), get64_set64_self, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (g 24).isLt]
    have ha2 : (R.get64 .rdx).toNat = (g 33).toNat - (g 41).toNat := by
      show ((((C.m0.regs.set64 .rsi _).set64 .rdx _).set64 .rcx _).get64 .rdx).toNat = _
      rw [get64_set64_ne _ _ (show Reg64.rcx ≠ Reg64.rdx by decide), get64_set64_self, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (g 33).isLt)]
    have ha3 : (R.get64 .rcx).toNat = (g 31).toNat := by
      show ((((C.m0.regs.set64 .rsi _).set64 .rdx _).set64 .rcx _).get64 .rcx).toNat = _
      rw [get64_set64_self, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (g 31).isLt]
    have hcp := Absorb.completePre h1 (Sc := C.S) (by rw [hxC.stack_eq]; exact hSc)
      (d1 := { C.m0 with dmem := st.data.dmem, regs := R }) hxC.pre.df (fun _ _ h ↦ h) (hsp.trans hr1)
      (fun _ _ _ ↦ rfl) (st1 := B) rfl rfl (Absorb.apre_b h1) (σ := σ) (d := m1) (fun h ↦ by cases h)
      (fun f hf ↦ Option.some.inj hf) hpos (level := (g 24).toNat) (f := (g 33).toNat - (g 41).toNat)
      (n := (g 31).toNat) (hdi.trans hp1) ha1 ha2 ha3 hcL hpow hal hin (hmore 64 hfl).2
    exact preC_of_pre hcp (m := { C.m0 with dmem := st.data.dmem }) hsp.symm hdi.symm rfl rfl hxC.pre.stack _ _ _ _
  refine ⟨hpre, rfl, fun hne ↦ ⟨fuel, (hmore 64 hfl).1.symm, hok, hfu, hcL, hpow, hal, hin, hne, rfl⟩, fun hw ↦ ?_,
    ⟨g, ?_, h42.trans (congrArg (BitVec.ofNat 64) hBN'.symm), hL2, h32, by rw [h41]; exact Nat.mod_le _ _, hlt,
      hun.symm.trans hcnt, rfl, rfl, rfl⟩⟩
  · -- the whole level: its climb is the call's result, its nodes are written
    replace hw : (g 31).toNat = B.width (g 24).toNat := hw
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := by
      unfold Complete.Fuel at hfu
      exact ⟨fuel - 1, (Nat.sub_add_cancel
        (Nat.le_trans (Nat.le_trans (Nat.le_add_left 1 _) (Nat.le_add_right _ _)) hfu)).symm⟩
    have hF0 : (g 33).toNat - (g 41).toNat = 0 := by
      have h2 : (g 33).toNat - (g 41).toNat + (g 31).toNat ≤ B.width (g 24).toNat := hin
      rw [← hw] at h2
      omega
    have e : Builder.complete keccakF1600 (f + 1) B (g 24).toNat ((g 33).toNat - (g 41).toNat) (g 31).toNat =
        B.climb keccakF1600 (g 24).toNat 0 (g 31).toNat (Nat.log2 (g 31).toNat) := by
      rw [Builder.complete, ite_eq_left hw]
    have hok' := hok
    rw [Builder.CompleteOk] at hok'
    exact ⟨e.symm.trans (hmore 64 hfl).1.symm, hw, hcL, hL2,
      fun i hi ↦ hok'.1 i (by rw [hF0]; exact Nat.zero_le _) (by
        rw [hF0, Nat.zero_add]; exact hi), rfl⟩
  · -- the cut, its outer memory the old call's
    have hB := cXa_at hA (M := st.data.dmem) hag fun j hj ↦ by
      rw [hp1]
      exact Absorb.apre_pmap h1 j (Nat.lt_trans hj (by decide))
    refine ⟨hB.pc, hB.fixed, hB.wf, hB.m, hB.kept, fun _ _ ↦ rfl, fun r b' n' hb' hr i hi ho ↦ ?_,
      (fun r hr ↦ by cases hr), hdf⟩
    refine hA.outer r b' n' hb' hr i hi ?_
    have ho' : InRange (rspOf C.m0 - BitVec.ofNat 64 C.S) (C.S - Complete.fsz) (b' + BitVec.ofNat 64 i) ∨
        InRegions (builderRegions (reg C.m0 .rdi) C.np C.up C.ups none B).tail (b' + BitVec.ofNat 64 i) := ho
    rw [Absorb.builderRegions_congr _ _ _ _ _ hBN' hBc'] at ho'
    exact ho'

end

/-! ## The comparison, the unit filled -/

section
open ProverAsm.Commit.X64.Complete
open ProverAsm.Bus.X64.Coarsen (df_leaf)

/-- **The unit is filled: `complete` goes to the next climb.** From `AtNode` the machine reaches the outer loop's head
(`c8`) with the unit's group, or the whole level's climb (`c2`), with their facts for the call entered again. The steps
are within `complete`'s accesses for that call. The nodes' bytes are any set `Nd`. -/
theorem atNode_climbN [Host] {Nd : BitVec 64 → Prop} {kq : Nat} {C : Complete.Call}
    {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Complete.LiftN C Nd tr) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    {st : MachineState} (h : AtNode kq C st) :
    Eventually tr (fun s ↦
      (∃ g, At2 kq C.m0 Complete.fsz C.Out C.Hx c8 C.P8 g s ∧ (g 21).toNat = C.level ∧ (g 22).toNat = C.first ∧
        (g 20).toNat = C.n ∧ C.n ≠ C.N >>> C.level) ∨
      ∃ g, At2 kq C.m0 Complete.fsz C.Out C.Hx c2 C.P2 g s ∧ (g 21).toNat = C.level ∧ (g 20).toNat = C.n ∧
        C.n = C.N >>> C.level) st := by
  obtain ⟨hp, hmem, hgr, hwh, g, hA, h42, hLle, h32, h41le, hlt, hcu, h24, h33, h31⟩ := h
  have hdf : st.data.df = false := hA.p
  obtain ⟨h, hN, hh, -, -⟩ := hp.shape
  have hlog : Nat.log2 C.N = h := by rw [hN, Nat.log2_two_pow]
  rw [hlog] at hLle
  have hM : C.Mem C.st st.data := hp.mem_tr hN hp.mem0.1 fun a _ ↦ by rw [hmem]
  have hF : C.Fr C.st st.data := PreC.fr_tr hp.mem0.2 fun a _ ↦ by rw [hmem]
  have l256 : (cXa.envAt kq g st.data).load 1 256 8 = BitVec.ofNat 64 C.N :=
    hp.load_b rfl (hA.fixed.regs .rdi) hN hM.1 hF (by decide) hp.b.2.2.2.2.2.2.1
  have hcond : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 38) (g 44)) (g 31) = true := by
    rw [eq_toNat, add_toNat (by omega), Nat.add_comm]
    exact decide_eq_true hcu
  have hwcond : CmpOp.apply .eq .W64 (g 31) (BinOp.apply .shr .W64 ((cXa.envAt kq g st.data).load 1 256 8) (g 32)) =
      decide ((g 31).toNat = C.N >>> (g 24).toNat) := by
    have hNlt : C.N < 2 ^ 64 := by rw [hN]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    rw [eq_toNat, l256, shr_toNat _ (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNlt, h32]
  have hsub : (BinOp.apply .sub .W64 (g 33) (g 41)).toNat = (g 33).toNat - (g 41).toNat := sub_toNat h41le
  refine At2.walkR hlift hk hA (hp.cut_in2N (Nd := Nd) hA rfl (by decide)) (cuts := Complete.cuts)
    (jt := jumpTable ProverX64V3Clmul.Commit.MerkleBuilderComplete.code) wXa ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨_, hc, _⟩ ↦ ?_, fun s ⟨hm, hc, hpc⟩ ↦ ?_, fun s ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hc1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 38) (g 44)) (g 31))) = true := hc.1
    rw [hcond] at hc1
    cases hc1
  · -- the unit's own climb
    have hc1 : (!(CmpOp.apply .eq .W64 (g 31) (BinOp.apply .shr .W64 ((cXa.envAt kq g st.data).load 1 256 8)
        (g 32)))) = true := hc.1
    rw [hwcond] at hc1
    have hnw : (g 31).toNat ≠ C.N >>> (g 24).toNat := by simpa using hc1
    have hnw' : C.n ≠ C.N >>> C.level := by rw [← h24, ← h31]; exact hnw
    obtain ⟨fuel, hG⟩ := hgr hnw'
    have hs := hp.frame_leaf hA rfl hm wXa_ww.2
    refine .done _ (.inl ⟨_, hA.nextF (B := c8) hm hpc (k0 := 18) (σ := σX8) (p := 2) (lim := Complete.limF)
      eX8_ok (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a ha ↦ ha.imp (covered_all (ex := []) (fun _ _ ↦ rfl) eX8_cov) id) ?_, h24, hsub.trans h33, h31, hnw'⟩)
    refine ⟨(df_leaf hm).trans hdf, l256, fuel, C.st, hp.mem_tr hN hM hs, PreC.fr_tr hF hs, ?_⟩
    show C.Group fuel C.st (g 24).toNat (BinOp.apply .sub .W64 (g 33) (g 41)).toNat (g 31).toNat
    rw [hsub, h24, h33, h31]
    exact hG
  · -- the whole level's climb
    have hc1 : (!(CmpOp.apply .eq .W64 (g 31) (BinOp.apply .shr .W64 ((cXa.envAt kq g st.data).load 1 256 8)
        (g 32)))) = false := hc.1
    rw [hwcond] at hc1
    have hwe : (g 31).toNat = C.N >>> (g 24).toNat := by simpa using hc1
    have hwe' : C.n = C.N >>> C.level := by rw [← h24, ← h31]; exact hwe
    have hs := hp.frame_leaf hA rfl hm wXa_ww.2
    refine .done _ (.inr ⟨_, hA.nextF (B := c2) hm hpc (k0 := 18) (σ := σX2) (p := 2) (lim := Complete.limF)
      eX2_ok (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a ha ↦ ha.imp (covered_all (ex := []) (fun _ _ ↦ rfl) eX2_cov) id)
      ⟨(df_leaf hm).trans hdf, l256, C.st, hp.mem_tr hN hM hs, PreC.fr_tr hF hs, ?_⟩, h24, h31, hwe'⟩)
    show C.Whole C.st (g 24).toNat (g 31).toNat
    rw [h24, h31]
    exact hwh hwe'

/-- `atNode_climbN` for the whole nodes' buffer. -/
theorem atNode_climbR [Host] {kq : Nat} {C : Complete.Call} {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Complete.Lift C tr) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    {st : MachineState} (h : AtNode kq C st) :
    Eventually tr (fun s ↦
      (∃ g, At2 kq C.m0 Complete.fsz C.Out C.Hx c8 C.P8 g s ∧ (g 21).toNat = C.level ∧ (g 22).toNat = C.first ∧
        (g 20).toNat = C.n ∧ C.n ≠ C.N >>> C.level) ∨
      ∃ g, At2 kq C.m0 Complete.fsz C.Out C.Hx c2 C.P2 g s ∧ (g 21).toNat = C.level ∧ (g 20).toNat = C.n ∧
        C.n = C.N >>> C.level) st :=
  atNode_climbN (Nd := C.buf) hlift hk h

end

/-! ## From a boundary -/

section
variable [Host] {rt : Runtime} {S Ss Sc S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **From a boundary `SinkClimb` with the task at a node, `complete` is entered again in the memory now.** The memory
represents the configuration `x`, in which the task is at the node. The call `C` is one of the sink call, for the
memory now, the builder of `x` and the node's group (`AtNode`). Its return is at `absorb`'s epilogue in some memory that
is as the memory now on `absorb`'s frame (`RetIn`). No machine step is made. -/
theorem sinkClimb_node {ka kq : Nat} (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hRI : ReadImage m0) {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp)
    (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSc : Sc + Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h3 : SinkClimb rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m st s)
    {fuel L F n : Nat} (hx : s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some (.node fuel L F n)) :
    ∃ (d0 : DataMem) (x : MerkleConf) (C : Complete.Call),
      Rep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut d0
        (keepArena σ0 T sc 4 m0 pin) (keepFree T sc) 0 (st.data.dmem, canonLs x.2) x ∧
      x.2 (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = .node fuel L F n ∧
      GroupOk keccakF1600 x.1.numLeaves x.1.cut fuel x.1 L F n ∧ fuel ≤ 64 ∧
      (C.st = x.1 ∧ C.pin = (· = x.1) ∧ C.level = L ∧ C.first = F ∧ C.n = n) ∧
      CallIn Sc S0 m0 pin cx m C ∧ AtNode kq C st ∧
      ∃ (d : DataMem) (σ₀ : RtState) (b : Builder) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool)
        (m1 : MachineData), (b.leaves = cx.lh ∧ b.cut = cx.sh.c ∧ b.numLeaves = 2 ^ cx.sh.h) ∧
        Sink.Tail { m with dmem := d } m1 ∧ reg m1 .rdi = frameAt m0 1344 ∧
        AbsorbPreW rt Ss 4 σ₀ b pin.np pin.up pin.ups fp done (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i)
          m1 ∧
        RetIn (AbsorbEnd rt Ss ka σ₀ m1 b pin fp done (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i)) C
          (fun q ↦ ¬ absorbFrame m q) st.data.dmem := by
  have hL := layout_of_pin h hS hps
  obtain ⟨σ, hc, -⟩ := id h3.call
  obtain ⟨pc, hpc, d, dc, σ₀, b, fp, done, m1, hsh, hT, h5, hA1, hcase⟩ := h3.loc
  obtain rfl : pc = .node fuel L F n := Option.some.inj (hpc.symm.trans hx)
  rcases hcase with ⟨C, B, hxC, hX, hRet, hag⟩ | ⟨he, -⟩
  swap
  · cases he
  have hrsp : rspOf m1 = rspOf m := (Sink.rspOf_tail hT).trans rfl
  -- the frame of `complete` is in the call's stack
  have hCS : Complete.fsz ≤ Sc := by
    have h2 := hxC.pre.stack
    rw [hxC.stack_eq] at h2
    exact Nat.le_trans (Nat.le_add_right _ _) h2
  have hsc : ∀ j < Complete.fsz + 8,
      scratchRet m Ss (rspOf C.m0 - BitVec.ofNat 64 Complete.fsz + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [hxC.rsp_eq, sub_two]; exact scratchRet_frame (by omega) (by omega)
  have hInv := inv_now h hS hps hfa h3.rep
  obtain ⟨d0, x, hR, hxn⟩ := samePRep_node hL h3.rep hx
  -- `absorb`'s precondition in the memory now
  have hfirst : callRow cx m0 msg pin w i ≤ 2 ^ codeLogOf m0 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hf, -⟩ := id hA1
    rw [hsh.2.2, hcx.hh] at hf
    exact hf
  have hlen : (callRows cx m0 msg pin w i).length = 2 ^ keepLog T m0 * rwOf m0 := by
    rw [← hcx.hb]
    show (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b _ _).length = _
    simp [blockRows]
  obtain ⟨hword, hap⟩ := apreW_now (m := { m with dmem := st.data.dmem }) h hS hRI hps hcx hc hInv hR hfirst hlen
  have h1 := hap { m1 with dmem := st.data.dmem } ⟨rfl, hT.2.1, h5.trans hword.symm, hT.2.2.2⟩
  dsimp only at h1
  rw [flagsOf_done h3.once] at h1
  have hpos : 0 < flagsLen (frameAt m0 1344) st.data.dmem := by
    rw [(samePRep_flags hL h3.rep h3.once).2]
    exact Nat.two_pow_pos _
  -- the node's group
  have hG := groupOk_of_rep hR hxn
  have hN : x.1.numLeaves = 2 ^ codeLogOf m0 := hR.1.numLeaves_eq
  have hcut : x.1.cut = (builder0 4 m0).cut := hR.1.cut_eq
  have hN' : x.1.numLeaves = 2 ^ cx.sh.h := hN.trans (by rw [hcx.hh])
  have hcut' : x.1.cut = cx.sh.c := hcut.trans hcx.hc.symm
  rw [← hN, ← hcut, hcx.hπ] at hG
  have hfl := fuel_le_of_rep hR (.inl hxn)
  have hnode := callIn_node (fl := (flagsPtr (frameAt m0 1344) st.data.dmem,
      flagsLen (frameAt m0 1344) st.data.dmem)) hxC hrsp h5 hX (fun j hj ↦ hag _ (hsc j hj)) h1 hpos hSc hN' hcut' hG
    hfl
  -- the return address
  have hret : word st.data.dmem (rspOf C.m0) = word C.m0.dmem (rspOf C.m0) := by
    obtain ⟨g, hA, -⟩ := id hX
    refine ((word_same fun j hj ↦ ?_).trans (cXa_ret hA)).trans hA.fixed.ret
    have h2 := hag _ (hsc (Complete.fsz + j) (by omega))
    rw [frame_ret] at h2
    exact h2
  refine ⟨d0, x, _, hR, hxn, hG, hfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, hnode, d, σ₀, b, fp, done, m1, hsh, hT, h5, hA1,
    hRet.move ?_ rfl (fun _ _ ↦ rfl) fun q hq ↦ ⟨hq, ?_⟩⟩
  · exact
      { stack_eq := hxC.stack_eq
        hashStack_eq := hxC.hashStack_eq
        p_eq := hxC.p_eq
        np_eq := hxC.np_eq
        up_eq := hxC.up_eq
        ups_eq := hxC.ups_eq
        rsp_eq := hxC.rsp_eq
        leaves_eq := hN'
        cut_eq := hcut'
        pre := hnode.pre }
  · exact retOf_same (m := C.m0) (m' := { C.m0 with dmem := st.data.dmem }) rfl hret
  · exact hag q (absorbFrame_stack (Nat.le_trans (Nat.le_add_left _ _) hSc)
      (Classical.byContradiction fun h' ↦ hq h'))

end

end

#guard_axioms rep_agree
#guard_axioms samePRep_node
#guard_axioms inv_now
#guard_axioms apreW_now
#guard_axioms preC_of_pre
#guard_axioms RetIn.move
#guard_axioms callIn_node
#guard_axioms atNode_climbN
#guard_axioms atNode_climbR
#guard_axioms sinkClimb_node

end ProverAsm.Commit.X64.Keep
