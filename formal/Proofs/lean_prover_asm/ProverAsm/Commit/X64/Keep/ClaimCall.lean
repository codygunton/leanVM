module

public import ProverAsm.Commit.X64.Keep.Place
public import ProverAsm.Commit.X64.Keep.SegAbsorb
public import ProverAsm.Commit.X64.Keep.SegXadd
public import ProverAsm.Commit.X64.Keep.SegStart
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.Fragment
public import ProverAsm.Runtime.X64.FinishGrow
import ProverAsm.Heavy

/-!
# `absorb`'s precondition at a call of a Merkle sink

`absorb`'s contract has a precondition at the closure's tail jump. A call of the sink (`SinkCallPre` of the
Merkle job at the place, `Place.keepJob`) gives the builder's state, the rows, the runtime and the flags; it does not speak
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

section
variable [Host] {rt : Runtime} {S : Nat} {P : Place} {lanes : Nat}

/-! ## What the call lacks -/

/-- **The Merkle sink's job at the place**: the flags' bytes `P.Arena`, the claims' effect with the model's flags at `a`, `Pre` `MerklePre` with the windows' tasks and the blocks' finished rows. -/
noncomputable abbrev Place.keepJob (P : Place) (cx : Ctx) (a : BitVec 64) : SinkJob :=
  merkleJob P.hdr P.np P.up P.uptr (2 ^ P.N) P.cut P.lh [] P.Arena P.Free (merkleEff cx P.hdr P.np P.uptr (2 ^ P.N) P.cut P.Arena a)
    (MerklePre cx P.hdr P.np P.uptr (2 ^ P.N) P.cut P.Arena P.Free (2 ^ (cx.sh.h - cx.sh.b - P.b)) P.blk)

/-- **The job's bytes** (`merkleJ`): the builder's header, its nodes, its units' slices and its counters, and the header words the claims write. -/
abbrev Place.keepJ (P : Place) : BitVec 64 → Prop := merkleJ P.hdr P.np P.up P.uptr (2 ^ P.N) P.cut []

/-- The builder's regions, without tables. -/
abbrev Place.regions (P : Place) : List (BitVec 64 × Nat) :=
  merkleRegions P.hdr P.np P.up P.uptr (2 ^ P.N) P.cut []

/-- **What `absorb` needs at a call `m` of the sink that `SinkCallPre` of `P.keepJob` does not give**, the call on the
rows `xs` with `S` bytes of stack and the runtime at `σ`; `sb` the bytes of the `call_mut` slot.
- `envm`, `env`: the closure's environment word holds the builder's address. The caller stores it; the job does not list it.
- `live`: the builder's nodes, slices and counters are live blocks (`malloc`'s and `calloc`'s, from `new`). The job's
  heap holds the flags' block only.
- `tab`, `tabs`, `tabB`, `align`, `vt`: `absorb`'s tables and the `call_mut` slot (`absorbTabs`) hold their bytes, off
  the call's stack, its rows, the runtime's memory, the flags' bytes, the scratch cells and the builder's regions. The
  loaded image.
- `errno`: the GOT slot of `__errno_location`. The loaded image. -/
structure ClaimImage (P : Place) (S : Nat)
    (σ : RtState) (xs : List K) (sb : List UInt8) (m : MachineData) : Prop where
  envm : Mapped m.dmem P.env 8
  env : word m.dmem P.env = P.hdr
  live : ∀ r ∈ P.regions.tail, r ∈ σ.live
  sbl : sb.length = 8
  tab : ∀ t ∈ absorbTabs sb, BytesAt m.dmem t.1 t.2 ∧ NoWrap t.1 t.2.length ∧ ∀ q, InRange t.1 t.2.length q →
    ¬ P.Arena q ∧ ¬ P.Free q ∧ Safe σ m S q ∧
      ¬ InRange (reg m .rdx) (8 * xs.length) q
  tabs : ((absorbTabs sb).map fun t ↦ (t.1, t.2.length)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  tabB : ∀ r ∈ P.regions, ∀ t ∈ absorbTabs sb, Apart r.1 r.2 t.1 t.2.length
  align : ∀ t ∈ absorbTables, (Kraken.label! t.1).toBitVec.toNat % ProverAsm.Statement.tableAlign t.1 = 0
  vt : ClaimOnceVtableAt m.dmem
  errno : OnceErrnoOk S m (off P.hdr 304) ∧ ∀ i < 8, ¬ σ.own (off (gotAddr "__errno_location") i)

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
theorem keepJ_region {r : BitVec 64 × Nat} (hr : r ∈ P.regions) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : P.keepJ q := by
  rcases merkleRegions_own hr hq with h | h
  · exact merkleJ_hdr ⟨_, h, eq_add_of_inRange h⟩
  · exact .inl h

/-! ## `absorb`'s precondition -/

/-- **`absorb`'s precondition at the tail jump of a call of `commit_keeping`'s sink**: from the sink's precondition for
the Merkle job at the pins and `ClaimImage`, for the builder and the flags the memory represents, whose block has not
begun. -/
theorem apreW_of_sinkCall (h : P.Ok)
    {cx : Ctx} (hcx : P.CtxOk cx lanes) {a : BitVec 64} {Ss : Nat} {σ : RtState} {k first : Nat}
    {xs : List K} {sb : List UInt8} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss P.sink (P.keepJob cx a) P.keepJ
      (merkleHeap P.hdr) σ k first xs m)
    (hI : ClaimImage P Ss σ xs sb m) :
    ∃ d0 x, Rep cx P.hdr P.np P.uptr (2 ^ P.N) P.cut d0
        P.Arena P.Free 0 (m.dmem, canonLs x.2) x ∧
      AtStart (x.2 (first / 2 ^ cx.sh.b)) ∧
      ∀ m1, Sink.Tail m m1 → AbsorbPreW rt Ss lanes σ x.1 P.np P.up P.ups (flagsOf P.hdr m.dmem)
        (flagsDone P.hdr m.dmem) first xs m1 := by
  obtain ⟨hrt, hrdi, hrsi, hrcx, hks, hInv, ⟨hxs, d0, x, hR, hst, -⟩, -, hfit, hdf, hal, hsJ, hJo, hHl, hoff, hrown,
    hrgot, hrJ, hrH, -, hHS⟩ := hpre
  refine ⟨d0, x, hR, hst, fun m1 ht => ?_⟩
  have hups := h.ups
  have h8 := h.rw8
  have hlen : xs.length = 2 ^ P.k * P.rw := by rw [hxs]; simp [Place.blk, blockRows]
  have hfirst : first ≤ 2 ^ P.N := by
    have h1 := hfit.2.2.1
    rw [inv_leaves hInv] at h1
    exact Nat.le_trans (Nat.le_add_right _ _) h1
  have hInvA := merkleInv_tabs hInv (fun t h => ⟨(hI.tab t h).1, (hI.tab t h).2.1, fun q hq =>
    ⟨((hI.tab t h).2.2 q hq).1, ((hI.tab t h).2.2 q hq).2.1⟩⟩) hI.tabs hI.tabB
  -- a byte of the builder's blocks is the job's
  have hB : ∀ r ∈ P.regions.tail, ∀ q, InRange r.1 r.2 q → P.keepJ q :=
    fun r hr q hq => keepJ_region (List.mem_of_mem_tail hr) hq
  -- the call with the tables among the job's bytes and the builder's blocks in its heap
  have hc : SinkCallAt rt Ss P.sink
      (fun q => P.keepJ q ∨ ∃ t ∈ absorbTabs sb, InRange t.1 t.2.length q)
      (fun d => merkleHeap P.hdr d ++ P.regions.tail) σ first xs m := by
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
  have hp1 : reg m1 .rdi = P.hdr := by
    rw [ht.2.2.1, show reg m .rdi = P.env from hrdi]
    exact hI.env
  obtain ⟨B0, C, B, φ, hrun⟩ := hR.2.2.2.2.2
  rw [← hcx.hl]
  refine apreW_of_call hc ht hp1 h.layout hInvA hR hcx.hlh h.leaf hI.sbl (fun _ => hI.vt)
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
  · rw [hlen]; exact h.words

end

end

#guard_axioms apreW_of_sinkCall

end ProverAsm.Commit.X64.Keep
