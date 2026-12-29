module

public import ProverAsm.Layout.X64.Build.Back.Facts
public import ProverAsm.Layout.X64.Build.Back.EndCuts

/-!
# The build's end (S6) (x86-64): its facts, and a `free` from its cuts

- `WitMem`: the model's buffers in memory without the windows. `EndF`: the facts from the windows' `free` on.
- `regF_cls`: what a byte of the regions `rsF` is.
- `free_call`: `free` of a live block that is no worker's line and holds no byte of the cut's regions.
- `WitMem.keep`, `EndF.next`: the facts across code that keeps the blocks' bytes.
- `arg_same`: a byte of the arguments that the build has not given back is as at the start.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Jobs
    ProverAsm.Layout.X64.Build.Disp
open ProverAsm.Statement (vtableRegions tlsIndexRegions)

set_option Elab.async false

@[expose] public section

/-- The witness's blocks: the two arrays of `Vec`s, the model's buffers. -/
def blocksW (g : Nat → BitVec 64) (ba : BufAddrs) (b : Bufs) : List (BitVec 64 × Nat) :=
    (g 98, 864) :: (g 99, 648) :: ba.blocks b

/-- **The model's buffers in memory**, as `BufMem` says, without the windows' words; the blocks `xs` are live and
apart
from the buffers' too. -/
structure WitMem [Kraken.Labels] (σ0 : RtState) (m0 : MachineData) (a : BuildArgs) (xs : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (ba : BufAddrs)
    (b : Bufs) (σ : RtState) (d : MachineData) : Prop where
  q : ba.q = g 95
  words : ∀ w < keccakOutputWords, VecX d.dmem (off (g 98) (24 * w)) (ba.words w) (stepsOf a)
  inputs : ∀ v < keccakInputWords, VecX d.dmem (off (g 99) (24 * v)) (ba.inputs v) (stepsOf a)
  fresh : ∀ x ∈ xs ++ blocksW g ba b, 0 < x.2 → FreshK σ0 σ m0 x d
  apart : (xs ++ blocksW g ba b).Pairwise BlockApart
  bufs : BufsAt d.dmem ba b

/-- **The facts of the end**: the blocks `fr` given back, `xs` still to give back besides the start's. -/
structure EndF [Host] (Q : BitVec 64 × BitVec 64) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat)
    (tb : BitVec 64)
    (m0 : MachineData) (xs fr : List (BitVec 64 × Nat)) (l : Nat → BitVec 64 × Nat) (σ : RtState) (g : Nat → BitVec 64)
    (d : MachineData) : Prop where
  base : PB cd (tb + addrOf inTaskDtpoffLabel) m0 g d
  con0 : g 87 = addrOf ".LCPI325_0"
  con1 : g 165 = addrOf ".LCPI325_1"
  mlog : g 100 = UnOp.apply .ctz .W64 (g 24)
  /-- The stack's length and address are those of `Q`, so the buffer is the one of 1856. -/
  sbuf : (g 94, g 95) = Q
  rows : g 214 = BitVec.ofNat 64 (nStepsLog a.trace.keccak.size)
  pub : g 91 = pubW m0
  qlen : committedLen a.stackLayout.mu a.stackLayout.nLanes = some (g 94).toNat
  addrs : ∀ j ∈ [95, 98, 99], g j ≠ 0 ∧ (g j).toNat % 8 = 0
  past : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d
  ex : ∃ wins b ba, ModelAt a (g 94).toNat wins b ∧ (∀ x ∈ xs ++ blocksW g ba (bcF a (winsB a wins) b), ∀ i < T, x ≠
      lineBlock (l i)) ∧
    WitMem σ0 m0 a xs g ba (bcF a (winsB a wins) b) σ d

end

public section

section
variable [Kraken.Labels] {rt₀ rt : Runtime} {S Sr : Nat} {σ0 σ σ' : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
  {m0 d d' : MachineData} {l : Nat → BitVec 64 × Nat} {fr xs ys : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop}
      {g g' : Nat → BitVec 64}
    {ba : BufAddrs}
  {b : Bufs} {q : BitVec 64}

/-- A byte of a block of the end. -/
theorem WitMem.byte (h : WitMem σ0 m0 a xs g ba b σ d) {x : BitVec 64 × Nat} (hx : x ∈ xs ++ blocksW g ba b)
    (hq : InRange x.1 x.2 q) :
    x ∈ σ.live ∧ (σ0.own q ∨ Unm m0 q) ∧ (d.dmem.get? q).isSome := by
  obtain ⟨i, hi, rfl⟩ := inRange_eq hq
  have hf := h.fresh x hx (by omega)
  exact ⟨hf.1, hf.2.2.2.2 i hi, hf.2.2.1 i hi⟩

omit [Kraken.Labels] in
theorem blockApart_symm {x y : BitVec 64 × Nat} (h : BlockApart x y) : BlockApart y x := fun q h1 h2 ↦ h q h2 h1

omit [Kraken.Labels] in
/-- The end's blocks before the first `free`: the windows', `g_powers`' buffer and the witness's are `blocksE`'s. -/
theorem blocksE_perm (g : Nat → BitVec 64) (ba : BufAddrs) (b : Bufs) :
    (blocksE g ba b).Perm ([(g 173, 16 * nCols), gbOf g] ++ blocksW g ba b) := by
  unfold blocksE blocksW
  rw [List.perm_iff_count]
  intro y
  simp only [List.count_append, List.count_cons, List.count_nil]
  omega

/-- **The end's facts of the buffers** from those with the windows. -/
theorem _root_.ProverAsm.Layout.X64.Build.BufMem.wit {wins : Array Win} (h : BufMem σ0 m0 a g ba b wins σ d) :
    WitMem σ0 m0 a [(g 173, 16 * nCols), gbOf g] g ba b σ d :=
  ⟨h.q, h.words, h.inputs, fun x hx ↦ h.fresh x ((blocksE_perm g ba b).mem_iff.2 hx),
    ((blocksE_perm g ba b).pairwise_iff fun h ↦ blockApart_symm h).1 h.apart, h.bufs⟩

/-- **The buffers across code that keeps the blocks' bytes.** -/
theorem WitMem.keep (hb : WitMem σ0 m0 a (ys ++ xs) g ba b σ d) (he : g' 95 = g 95 ∧ g' 98 = g 98 ∧ g' 99 = g 99)
    (hl : ∀ x ∈ xs ++ blocksW g ba b, 0 < x.2 → x ∈ σ'.live ∧ Mapped d'.dmem x.1 x.2)
    (hs : ∀ x ∈ blocksW g ba b, ∀ q, InRange x.1 x.2 q → d'.dmem.get? q = d.dmem.get? q) :
    WitMem σ0 m0 a xs g' ba b σ' d' := by
  obtain ⟨x1, x2, x3, x4, x5, y1, y2, y3⟩ := hb
  have h36 : keccakOutputWords = 36 := by decide
  have h27 : keccakInputWords = 27 := by decide
  have slot : ∀ {p : BitVec 64} {n : Nat}, (p, 8 * n) ∈ ba.blocks b → ∀ {j : Nat} {v : K}, j < n →
      KsAt d.dmem (off p (8 * j)) [v] →
      KsAt d'.dmem (off p (8 * j)) [v] := fun {p n} hx {j v} hj hk ↦ ProverAsm.Commit.X64.Keep.ksAt_agree hk fun q hq ↦
          by
    obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    rw [List.length_singleton] at hi
    refine hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) _ ?_
    rw [off, add_ofNat_add]
    exact inR _ (by omega)
  have ge : ∀ {l : Array (Array (Option K))} {w j : Nat} {v : K}, (l.getD w #[])[j]? = some (some v) → w < l.size ∧
      j < (l.getD w #[]).size :=
    fun {l w j v} h ↦ by
      have hj := (Array.getElem?_eq_some_iff.1 h).1
      refine ⟨?_, hj⟩
      rcases Nat.lt_or_ge w l.size with hw | hw
      · exact hw
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hw] at hj
        exact absurd hj (Nat.not_lt_zero _)
  have hbl : blocksW g' ba b = blocksW g ba b := by
    unfold blocksW
    rw [he.2.1, he.2.2]
  rw [List.append_assoc] at x4 x5
  refine ⟨x1.trans he.1.symm, fun w hw ↦ ?_, fun v hv ↦ ?_, fun x hx h0 ↦ ?_,
    by rw [hbl]; exact (List.pairwise_append.1 x5).2.1, fun j v h ↦ ?_, fun w j v h ↦ ?_, fun w j v h ↦ ?_⟩
  · rw [he.2.1]
    refine PadTail.vecX_of_eq (x2 w hw) fun i hi ↦ hs (g 98, 864) List.mem_cons_self _ ?_
    rw [off, add_ofNat_add]
    exact inR _ (by omega)
  · rw [he.2.2]
    refine PadTail.vecX_of_eq (x3 v hv) fun i hi ↦ hs (g 99, 648) (List.mem_cons_of_mem _ List.mem_cons_self) _ ?_
    rw [off, add_ofNat_add]
    exact inR _ (by omega)
  · rw [hbl] at hx
    obtain ⟨-, f2, -, f4, f5⟩ := x4 x (List.mem_append_right _ hx) h0
    exact ⟨(hl x hx h0).1, f2, (hl x hx h0).2, f4, f5⟩
  · exact slot (List.mem_append_left _ List.mem_cons_self) (Array.getElem?_eq_some_iff.1 h).1 (y1 j v h)
  · obtain ⟨h1, h2⟩ := ge h
    exact slot (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨w, List.mem_range.2 h1, rfl⟩))) h2
        (y2 w j v h)
  · obtain ⟨h1, h2⟩ := ge h
    exact slot (List.mem_append_right _ (List.mem_map.2 ⟨w, List.mem_range.2 h1, rfl⟩)) h2 (y3 w j v h)

/-- The pool's memory is of its bytes. -/
theorem late_bytes (hx : PoolLate σ0 pool wp T sc.tbs m0.dmem q) : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q :=
  hx.elim (fun hx ↦ .inl (.inl hx)) fun hx ↦ lateMem_bytes hx.1 hx.2

/-- **A byte that no part of the build writes** is as at the start: data memory at the start, off the runtime, the
stack, the pool, the scratches, the frame, `IN_TASK` and the blocks given back. -/
theorem byte_same (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d)
    (hm : (m0.dmem.get? q).isSome)
    (ho : ¬ σ0.own q) (hs : ¬ scratchRet m0 S q) (hp : ¬ PoolLate σ0 pool wp T sc.tbs m0.dmem q)
    (hsc : ¬ InRegions (sc.regions T) q)
    (hf : ¬ InRange (rspOf m0) 2888 q) (hit : ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) (hfr : ¬ InRegions fr q) :
    d.dmem.get? q = m0.dmem.get? q := by
  refine P.same q ?_
  rintro ((h1 | h1 | h1 | (h1 | h1) | ⟨i, hi, h1 | h1⟩ | h1 | h1) | h1 | h1 | h1 | h1)
  · refine hs ?_
    unfold scratch at h1
    unfold scratchRet
    exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
  · exact ho h1
  · exact unm_none h1 hm
  · exact hp (.inl h1)
  · exact hp (.inr h1)
  · exact hsc ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h1⟩
  · exact hsc ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
  · exact ho h1
  · exact unm_none h1 hm
  · refine hf ?_
    have h2 := h.frame.inFrag_iff.1 h1
    have h3 := h.rtPre.1.1
    have h4 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
    refine (frame_iff h).2 ?_
    by_cases hlt : (rspOf m0).toNat ≤ q.toNat
    · omega
    · refine absurd ?_ hs
      unfold scratchRet
      rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h3]; omega), Fragment.sub_toNat h3]
      omega
  · exact hit h1
  · exact hfr h1
  · exact h1

/-- What the fragment reads of its caller's memory, the constants with it: a region that `FragmentFrame` lists. -/
theorem given_listed {vr : List (BitVec 64 × Nat)} {r : BitVec 64 × Nat}
    (hr : r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++ traceBlocks m0.dmem
      (off (proveBuildLoc.exec m0) 56) ++ vr) :
    r ∈ proveBuildLoc.frame m0 ++ a.taken ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ buildReads proveBuildLoc m0 ++
      traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ++ vr := by
  simp only [List.mem_append] at hr ⊢
  rcases hr with (((hr | hr) | hr) | hr) | hr
  · exact .inl (.inl (.inr hr))
  · exact .inl (.inl (.inl (.inr hr)))
  · exact .inl (.inl (.inl (.inl (.inr hr))))
  · exact .inl (.inr hr)
  · exact .inr hr

/-- A byte that the fragment reads of its caller's memory or of the constants is off the runtime, the stack, the pool
with its statics and threads, the scratches and the frame. -/
theorem given_byte (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {r : BitVec 64 × Nat}
    (hr : r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++ traceBlocks m0.dmem
      (off (proveBuildLoc.exec m0) 56) ++
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod))
    (hq : InRange r.1 r.2 q) : ¬ σ0.own q ∧ ¬ scratchRet m0 S q ∧ ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q ∧
    ¬ InRegions (sc.regions T) q ∧
      ¬ InRange (rspOf m0) 2888 q := by
  have he := h.entry hr
  refine ⟨?_, Fragment.not_scratchRet_of_offStack h.rtPre.1 he.1 hq, fun hx ↦ ?_, fun hx ↦
      h.scratchPre q hx ⟨r, hr, hq⟩,
    fun hx ↦ h.apartFrame q ⟨_, List.mem_singleton_self _, hx⟩ ⟨r, hr, hq⟩⟩
  · obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    exact he.2.1 i hi
  · exact (h.frame.sharedApart.2.2.2.1 q hx).2.2.2 ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (given_listed hr))),
      hq⟩

/-- A byte of the arguments is off the runtime, the stack, the pool with its statics and threads, the scratches and
the
frame. -/
theorem arg_byte (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {r : BitVec 64 × Nat}
    (hr : r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++ traceBlocks m0.dmem
    (off (proveBuildLoc.exec m0) 56))
    (hq : InRange r.1 r.2 q) : ¬ σ0.own q ∧ ¬ scratchRet m0 S q ∧ ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q ∧
    ¬ InRegions (sc.regions T) q ∧
      ¬ InRange (rspOf m0) 2888 q := given_byte h (List.mem_append_left _ hr) hq

/-- **A byte of the arguments** that the build has not given back is as at the start. -/
theorem arg_same (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr (fun _ ↦ False) σ d)
    {r : BitVec 64 × Nat}
    (hr : r ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++ traceBlocks m0.dmem
    (off (proveBuildLoc.exec m0) 56))
    (hq : InRange r.1 r.2 q) (hm : (m0.dmem.get? q).isSome) (hfr : ¬ InRegions fr q)
    (hit : ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) :
    d.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := arg_byte h hr hq
  exact byte_same h hS8 P hm h1 h2 (fun hx ↦ h3 (late_bytes hx)) h4 h5 hit hfr

end

end

end ProverAsm.Layout.X64.Build.Back
