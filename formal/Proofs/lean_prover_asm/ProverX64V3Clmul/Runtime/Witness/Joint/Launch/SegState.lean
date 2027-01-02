import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.SegClaim
import ProverX64V3Clmul.Execute.SegRun.Worker.Steps30In
import ProverX64V3Clmul.Runtime.Ghost.OnceRun
import ProverX64V3Clmul.Execute.WalkRows
import ProverAsm.Heavy

/-!
# The worker at its call of `walk::<Segment>`, in a claim's run

From a claim's entry (`AtClaim`), its run starts in a memory of its own, where the library has each byte that the claim has not (`ghost_at`). No contract gives a run over an allocation without the end that it fails.
So the state at the walk's call for the first segment is built there: the blocks that the worker has by then, with their bytes, and the worker's frame (`frameB`).

- `gh`: the values of the cut's variables at the call (`Worker.Cuts.atW`); `frame_words`: the frame has the cut's words;
- `myB`: the bytes; **`built_of`**: there is a state with these bytes; **`Built.mid`**: the facts of the worker there (`Mid`).
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Worker
open ProverX64V3Clmul.Runtime (AllocAbort)
open Cells1216 (wf)

/-! ## The blocks and the frame -/

abbrev cbA : BitVec 64 := 0x12100000#64
abbrev cbB : BitVec 64 := 0x12100020#64
abbrev stB : BitVec 64 := 0x12100040#64
abbrev ctB : BitVec 64 := 0x12100080#64

/-- **The worker's blocks at the call**: the counts, the streams' copy, the two predictions' cursors. -/
def segB : List Region := [(ctB, 4), (stB, 40), (cbB, 8), (cbA, 8)]

theorem segB_at {q : BitVec 64} (h : InWords segB q) : 0x12060800 ≤ q.toNat ∧ q.toNat < 0x20000000 := by
  obtain ⟨b, hb, h⟩ := h
  simp only [segB, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> (unfold InRange at h; constructor <;> bv_omega)

theorem segB_ok : (∀ b ∈ segB, NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ b.2 < 2 ^ 56 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64) ∧ segB.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := by
  unfold segB NoWrap Apart
  decide

section
variable [Host]

/-- The values of the cut's variables at the call for the first segment; `v`: the return address. -/
def ghL (C : Call GPow) (v : BitVec 64) : List (Nat × BitVec 64) :=
  [(16, v), (26, BitVec.ofNat 64 0), (120, C.E.mc), (23, C.E.dc), (24, C.E.pr), (25, C.E.bp + BitVec.ofNat 64 (8 * 0)), (27, C.E.op), (33, C.E.plo), (35, C.E.sv), (36, C.E.cv), (28, C.E.bp),
    (29, BitVec.ofNat 64 C.bs.length), (32, C.E.pv), (34, C.E.ga), (37, C.E.pl), (30, BitVec.ofNat 64 (C.bs.getD 0 0)), (31, BitVec.ofNat 64 (C.bs.getD (0 + 1) 0)), (38, C.E.base),
    (39, BitVec.ofNat 64 C.nn), (108, BitVec.ofNat 64 C.p.at2.nextFree), (109, BitVec.ofNat 64 C.p.dnf), (110, BitVec.ofNat 64 C.p.at2.fp), (111, BitVec.ofNat 64 C.p.stride),
    (106, BitVec.ofNat 64 C.p.at2.fp), (107, BitVec.ofNat 64 C.p.stride), (41, cbA), (42, cbB),
    (61, addrOf Args.emptyGroupLabel), (62, BitVec.ofNat 64 0), (63, BitVec.ofNat 64 0), (64, BitVec.ofNat 64 0), (102, BitVec.ofNat 64 0), (103, BitVec.ofNat 64 0), (100, C.hp.ptr), (101, BitVec.ofNat 64 C.n),
    (104, pack32 (max (fp32 C.p (C.ka 0)) ProverAsm.Model.Segments.low) (max (fp32 C.p (C.kb 0)) ProverAsm.Model.Segments.low)),
    (105, pack32 (max (nf32 C.p (C.ka 0)) ProverAsm.Model.Segments.low) (max (nf32 C.p (C.kb 0)) ProverAsm.Model.Segments.low)),
    (140, BitVec.ofNat 64 (max (fp32 C.p (C.kb 0)) ProverAsm.Model.Segments.low)), (141, BitVec.ofNat 64 ((fp32 C.p (C.kb 0) + C.p.stride) % 2 ^ 32)),
    (142, BitVec.ofNat 64 (ProverAsm.Model.Segments.parLo C.p C.bs)), (128, BitVec.ofNat 64 C.ns), (134, stB), (148, ctB), (129, BitVec.ofNat 64 C.pcs), (147, BitVec.ofNat 64 C.p.pc), (173, BitVec.ofNat 64 C.p.pc),
    (170, BitVec.ofNat 64 (fp32 C.p (C.ka 0))), (171, BitVec.ofNat 64 (nf32 C.p (C.ka 0))), (172, BitVec.ofNat 64 C.p.stream)]

/-- The same as a function; the other variables have the entry's values. -/
def gh (C : Call GPow) (v : BitVec 64) (j : Nat) : BitVec 64 := ((ghL C v).lookup j).getD (gE C j)

/-- The cut's environment with these values. -/
abbrev ghE (C : Call GPow) (v : BitVec 64) : Env := atW.envAt 0 (gh C v) C.m0

/-- The word of the cut that has the frame's byte `o`. -/
def wordAtO (o : Nat) : Option Write := atW.words.find? fun w ↦ w.r == 0 && decide (w.off ≤ o) && decide (o < w.off + w.n)

/-- The byte `o` of the frame. -/
def frameB (E : Env) (o : Nat) : UInt8 :=
  match wordAtO o with
  | some w => Sym.byteOf (w.v.eval E) (o - w.off)
  | none => 0

omit [Host] in
/-- No two words of the frame overlap. -/
theorem words_once : ∀ w ∈ atW.words, w.r = 0 → ∀ i < w.n, wordAtO (w.off + i) = some w := by decide +kernel

theorem frameB_word {E : Env} {w : Write} (hw : w ∈ atW.words) (hr : w.r = 0) {i : Nat} (hi : i < w.n) : frameB E (w.off + i) = Sym.byteOf (w.v.eval E) i := by
  unfold frameB
  rw [words_once w hw hr i hi]
  show Sym.byteOf _ (w.off + i - w.off) = _
  rw [Nat.add_sub_cancel_left]

/-- A byte of a memory. -/
def byte (d : DataMem) (q : BitVec 64) : UInt8 := (d.get? q).getD 0

omit [Host] in
theorem some_byte {d : DataMem} {q : BitVec 64} (h : (d.get? q).isSome) : some (byte d q) = d.get? q := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  unfold byte
  rw [hv]
  rfl

open Classical in
/-- **The bytes at the call**: the worker's frame, the streams' copy, the counts (0), the first cursors (one, 5); the others as at the entry. -/
noncomputable def myB (C : Call GPow) (v : BitVec 64) (q : BitVec 64) : UInt8 :=
  if InRange C.fr.base 2096 q then frameB (ghE C v) (q - C.fr.base).toNat else
  if InRange stB 40 q then byte C.m0.dmem (C.hs.ptr + (q - stB)) else
  if InRange ctB 4 q then 0 else
  if InRange cbA 8 q then Sym.byteOf 5#64 (q - cbA).toNat else byte C.m0.dmem q

end

/-! ## The claim's own memory -/

/-- The claim of both segments. -/
abbrev bothC : Claim := ⟨0, 2, 0⟩

section
variable [Host] {rt : Runtime} {j : SegJob GPow} {e : DataMem} {J : BitVec 64 → Prop} {m : MachineData} {tb : BitVec 64} {g : DataMem} {σ : RtState}

/-- The runtime of the claim's run. -/
abbrev gRt (rt : Runtime) (j : SegJob GPow) (e : DataMem) (m : MachineData) (tb : BitVec 64) : Runtime := ghostRt rt j.Sd tb (j.Rd0 e) (j.W bothC) (tableCellZ j.Pages).B m

/-- The claim's run. -/
abbrev gRun (rt : Runtime) (j : SegJob GPow) (e : DataMem) (m : MachineData) (tb : BitVec 64) : RunCfg := Deployment.C6.Target.claimRun (j.F e) rt j.Sd tb (j.Rd0 e) (j.W bothC) j.Pages m

/-- **The claim's run at the worker's entry**: its memory `g`, the runtime at `σ`. -/
structure GhostAt (rt : Runtime) (j : SegJob GPow) (e : DataMem) (m : MachineData) (tb : BitVec 64) (g : DataMem) (σ : RtState) : Prop where
  at' : RtAt (gRt rt j e m tb) σ g
  live : σ.live = j.F e
  table : DlogTableAt σ g none
  same : ∀ q, AllocRd j.Sd (j.Rd0 e) (j.W bothC) m [] q ∨ AnyGot q ∨ InWords (j.F e) q → g.get? q = m.dmem.get? q
  full : ∀ q, (g.get? q).isSome

theorem ghost_at (A : AtClaim rt j e J m) (tb : BitVec 64) : ∃ g σ, GhostAt rt j e m tb g σ := by
  have hj := A.ok
  have hm := A.entry
  obtain ⟨g, σ, h1, h2, h3, h4, h5⟩ := (claimTable hj hm).start (tb := tb) rt (st := ⟨m, 0⟩) hm.got.1 hj.got (fun b hb ↦ by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hj.gOk b hb
    exact ⟨fun i hi ↦ hm.mapped _ (hj.job _ (.inl (.inr (.inr (.inr (.inl ⟨b, hb, inRange_of_lt _ hi⟩)))))), h1, h2, h3, h4, h5⟩) hj.gApart (shared_off hj hm) hj.gGot
  exact ⟨g, σ, h2, h3, h4, h5, h1.sim.full⟩

/-- The worker's call in the claim's run. -/
abbrev gCall (rt : Runtime) (j : SegJob GPow) (e : DataMem) (m : MachineData) (tb : BitVec 64) (g : DataMem) (σ : RtState) : Call GPow := j.call (gRt rt j e m tb) σ { m with dmem := g }

theorem GhostAt.entry (G : GhostAt rt j e m tb g σ) (A : AtClaim rt j e J m) : (gCall rt j e m tb g σ).Entry := workerPre_ghost A.ok A.entry G.at' G.live G.table G.same G.full

theorem GhostAt.on (G : GhostAt rt j e m tb g σ) (A : AtClaim rt j e J m) : On (gRun rt j e m tb) (gCall rt j e m tb g σ) :=
  on_ghost A.ok (by rw [A.stack]; omega) A.entry (P := AllocAbort) (fun _ h ↦ h) (.inr A.narrow) G.same

/-- The claim's bytes are the job's, its stack's or a GOT slot's. -/
theorem gbase_of (A : AtClaim rt j e J m) {q : BitVec 64} (h : GBase j.Sd (j.Rd0 e) (j.W bothC) (tableCellZ j.Pages).B m q ∨ InWords (j.F e) q) : J q ∨ scratchRet m j.Sd q ∨ AnyGot q := by
  rcases h with ((h | h | h | ⟨l, hl, -, h⟩ | ⟨_, h, -⟩) | h | h | h) | h
  · exact .inl (A.ok.job q (.inl h.1))
  · exact .inl (A.ok.job q (.inr (.inl (wr_sub (Nat.zero_le _) A.entry.le h))))
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨l, hl, h⟩)
  · cases h
  · exact .inr (.inr h)
  · exact .inl (A.ok.job q (.inr (.inr (.inr (tableCell_all.mp h)))))
  · exact .inl (A.ok.job q (.inr (.inr (.inl h))))
  · exact .inl (A.ok.job q (.inl (.inr (.inr (.inr (.inl h))))))

/-- The worker's new blocks are none of them. -/
theorem segB_free (A : AtClaim rt j e J m) {q : BitVec 64} (h : InWords segB q) :
    ¬ InHole q ∧ ¬ GBase j.Sd (j.Rd0 e) (j.W bothC) (tableCellZ j.Pages).B m q ∧ ¬ InWords (j.F e) q ∧ ¬ AnyGot q ∧ ¬ scratchRet m j.Sd q := by
  obtain ⟨h1, h2⟩ := segB_at h
  obtain ⟨f1, f2, f3⟩ := A.free q h1 h2
  exact ⟨fun h ↦ by unfold InHole at h; omega, fun h ↦ (gbase_of A (.inl h)).elim f1 fun h ↦ h.elim f2 f3, fun h ↦ (gbase_of A (.inr h)).elim f1 fun h ↦ h.elim f2 f3, f3, f2⟩

/-- The machine at the call, in the memory `d`. -/
def callM (C : Call GPow) (d : DataMem) : MachineData :=
  { C.m0 with
    regs := { C.m0.regs with rsp := ⟨C.fr.base⟩, rdi := ⟨C.fw 784⟩, rsi := ⟨C.E.pl⟩, rdx := ⟨C.fw 224⟩, rcx := ⟨C.fw 496⟩, r8 := ⟨C.fw 96⟩, r9 := ⟨C.fw 888⟩ }
    dmem := d }

/-- **The state at the call**: the runtime `σ'` and the memory `d`, which has the bytes `myB` but for the ghost memory's marks. -/
structure Built (rt : Runtime) (j : SegJob GPow) (e : DataMem) (m : MachineData) (tb : BitVec 64) (g : DataMem) (σ : RtState) (v : BitVec 64) (σ' : RtState) (d : DataMem) : Prop where
  now : (gCall rt j e m tb g σ).fr.RtNow σ' (segB ++ doneBlocks (fun _ ↦ []) (gCall rt j e m tb g σ).lo 0) (callM (gCall rt j e m tb g σ) d)
  bytes : ∀ q, ¬ InHole q → d.get? q = some (myB (gCall rt j e m tb g σ) v q)
  full : ∀ q, (d.get? q).isSome

/-- What the built state changes. -/
def Chg (C : Call GPow) (q : BitVec 64) : Prop := InHole q ∨ InRange C.fr.base 2096 q ∨ InWords segB q

theorem myB_off {C : Call GPow} {v q : BitVec 64} (h1 : ¬ InRange C.fr.base 2096 q) (h2 : ¬ InWords segB q) : myB C v q = byte C.m0.dmem q := by
  have n : ∀ b ∈ segB, ¬ InRange b.1 b.2 q := fun b hb h ↦ h2 ⟨b, hb, h⟩
  unfold myB
  rw [ite_eq_right h1, ite_eq_right (n (stB, 40) (by simp [segB])), ite_eq_right (n (ctB, 4) (by simp [segB])), ite_eq_right (n (cbA, 8) (by simp [segB]))]

/-- **There is such a state.** -/
theorem built_of (A : AtClaim rt j e J m) (G : GhostAt rt j e m tb g σ) (v : BitVec 64) : ∃ σ' d, Built rt j e m tb g σ v σ' d := by
  have he := G.entry A
  have hT := claimTable A.ok A.entry
  let C := gCall rt j e m tb g σ
  obtain ⟨d1, hd1⟩ := exists_mem fun q ↦ some (myB C v q)
  have hF := shared_off A.ok A.entry
  have jF : ∀ q, InWords (j.F e) q → (m.dmem.get? q).isSome := fun q h ↦ A.entry.mapped _ (A.ok.job q (.inl (.inr (.inr (.inr (.inl h))))))
  have hh : ∀ q, InWords (j.F e) q → ¬ InHole q := fun q h hq ↦ by
    have h1 := jF q h
    rw [Option.isNone_iff_eq_none.mp (A.entry.hole q hq)] at h1
    cases h1
  have fre := fun q h ↦ segB_free A (q := q) h
  have cross : ∀ b ∈ segB, ∀ b' ∈ j.F e, Apart b.1 b.2 b'.1 b'.2 := fun b hb b' hb' ↦ ProverAsm.Runtime.apart_of_bytes (segB_ok.1 b hb).2.2.2.1 (A.ok.gOk b' hb').2.2.2.1 fun i hi h ↦
    (fre _ ⟨b, hb, h⟩).2.2.1 ⟨b', hb', inRange_of_lt _ hi⟩
  obtain ⟨d, σ', -, hi, hla, hl, r1, r2, r3, r4⟩ := reghost (S := j.Sd) (tb := tb) (R' := j.Rd0 e) (W' := j.W bothC) (X' := (tableCellZ j.Pages).B) (m := m) (d := g) (st' := ⟨{ m with dmem := d1 }, 0⟩)
    (bs' := segB ++ j.F e) (List.Perm.refl _) G.full (fun q hq ↦ hT.not_hole q hq) (fun q hq ↦ (inWords_append.1 hq).elim (fun h ↦ ⟨(fre q h).1, (fre q h).2.1⟩) fun h ↦ ⟨hh q h, hF q h⟩)
    (fun q _ ↦ by show (d1.get? q).isSome; rw [hd1]; rfl) (List.pairwise_append.2 ⟨segB_ok.2, A.ok.gApart, cross⟩)
    fun b hb ↦ (List.mem_append.1 hb).elim (segB_ok.1 b) (A.ok.gOk b)
  have old := G.at'.1
  have own : ∀ q, σ'.own q → σ.own q := fun q hq ↦ by
    obtain ⟨h1, h2⟩ := (hi.own q).1 hq
    exact (old.own q).2 ⟨h1, fun h ↦ h2 (by rw [hl]; exact inWords_append.2 (.inr (G.live ▸ h)))⟩
  have bt : ∀ q, ¬ InHole q → d.get? q = some (myB C v q) := fun q hq ↦ by
    by_cases ha : AllocRd j.Sd (j.Rd0 e) (j.W bothC) m (segB ++ j.F e) q
    · exact (r1 q ha).trans (hd1 q)
    · have n1 : ¬ InRange C.fr.base 2096 q := fun h ↦ ha (.inr (.inr (.inl (scratch_ret (he.frame_scratch' h)))))
      have n2 : ¬ InWords segB q := fun h ↦ ha (.inr (.inr (.inr (.inr (inWords_append.2 (.inl h))))))
      rw [r3 q hq ha, myB_off n1 n2]
      exact (some_byte (G.full q)).symm
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, d.get? (gotAddr l + BitVec.ofNat 64 i) = g.get? (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi' ↦ by
    have hq : AnyGot (gotAddr l + BitVec.ofNat 64 i) := ⟨l, hl, inRange_of_lt _ hi'⟩
    have n0 : ¬ InHole (gotAddr l + BitVec.ofNat 64 i) := hT.not_hole _ (.inr (.inl hq))
    rw [bt _ n0, myB_off (fun h ↦ he.ok.2.2.2.2.2 l hl i hi' (scratch_ret (he.frame_scratch' h))) fun h ↦ (fre _ h).2.2.2.1 hq]
    exact some_byte (G.full _)
  refine ⟨σ', d, {
    now := {
      at' := ⟨hi, hla, ⟨fun l hl' ↦ ?_, fun b hb l hl' i hi' h ↦ ?_, G.at'.2.2.2.2⟩⟩
      own := fun p hp ↦ .inl (own p hp)
      live := fun b ↦ ?_
      handed := fun b hb ↦ ?_
      hole := fun p _ h ↦ ?_
      threads := ⟨funext fun i ↦ (hi.tls i).trans (old.tls i).symm, funext fun i ↦ (hi.thr i).trans (old.thr i).symm⟩ }
    bytes := bt
    full := r4 }⟩
  · obtain ⟨k1, k2, -⟩ := G.at'.2.2.1 l hl'
    exact ⟨wordAt_of_same k1 (hgot l hl'), k2, fun i hi' h ↦ ((hi.own _).1 h).1 (.inr (.inl ⟨l, hl', inRange_of_lt _ hi'⟩))⟩
  · rw [hl] at hb
    rcases List.mem_append.1 hb with hb | hb
    · exact (fre _ ⟨b, hb, h⟩).2.2.2.1 ⟨l, hl', inRange_of_lt _ hi'⟩
    · exact A.ok.gGot b hb l hl' i hi' h
  · show b ∈ σ'.live ↔ _ ∨ b ∈ σ.live
    rw [hl, G.live]
    simp [doneBlocks, segBlocks]
  · have hb : b ∈ segB := by simpa [doneBlocks, segBlocks] using hb
    obtain ⟨k1, -⟩ := segB_ok.1 b hb
    refine ⟨fun i _ ↦ r4 _, k1, fun i hi' ↦ ?_⟩
    have hq : InWords segB (b.1 + BitVec.ofNat 64 i) := ⟨b, hb, inRange_of_lt _ hi'⟩
    obtain ⟨-, f1, f2, -, f3⟩ := fre _ hq
    exact ⟨.inl ((old.own _).2 ⟨f1, G.live ▸ f2⟩), fun h ↦ ((hi.own _).1 h).2 (by rw [hl]; exact inWords_append.2 (.inl hq)), f3⟩
  · have h : (g.get? p).isNone := h
    have := G.full p
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

namespace Built
variable {v : BitVec 64} {σ' : RtState} {d : DataMem} (B : Built rt j e m tb g σ v σ' d) (A : AtClaim rt j e J m) (G : GhostAt rt j e m tb g σ)
include B A G

local notation "CC" => gCall rt j e m tb g σ

omit A in
/-- A byte that the built state keeps. -/
theorem off {q : BitVec 64} (h : ¬ Chg CC q) : d.get? q = g.get? q := by
  rw [B.bytes q fun hq ↦ h (.inl hq), myB_off (fun hq ↦ h (.inr (.inl hq))) fun hq ↦ h (.inr (.inr hq))]
  exact some_byte (G.full q)

/-- **The worker's facts inside the first segment.** -/
theorem mid : Mid CC 0 σ' (fun _ ↦ []) segB ((CC).x0 0).1.1.cells (callM CC d) := by
  have he := G.entry A
  have h0 : (CC).lo = 0 := A.entry.rsi
  have h2 : 0 < (CC).hi := by
    show 0 < (NativeRustcX64.reg m .rdx).toNat
    rw [A.entry.rdx]
    decide
  have B0 := Between.start he
  rw [h0] at B0
  have M0 := Mid.of_between he (Nat.le_of_eq h0) h2 B0
  refine M0.keep he (Nat.le_of_eq h0) h2 (fun q _ ↦ B.full q) (R := Chg CC) (fun q hq ↦ B.off G hq) (fun q hq ↦ ?_) (fun q hq hf ↦ ?_) B.now (fun b hb i hi hf ↦ ?_) ⟨⟨fun b hb ↦ (segB_ok.1 b hb).1, segB_ok.2⟩, fun b hb ↦ (segB_ok.1 b hb).2.2.2.1⟩
  · rcases hq with hq | hq | hq
    · exact .inl (.inl (G.at'.1.hole q hq))
    · exact .inr (he.frame_scratch' hq)
    · obtain ⟨-, f1, f2, -⟩ := segB_free A hq
      exact .inl (.inl ((G.at'.1.own q).2 ⟨f1, G.live ▸ f2⟩))
  · obtain ⟨-, n1, n2⟩ := foot_facts he (Nat.zero_le _) M0.rt M0.kept hf
    rcases hq with hq | hq | hq
    · exact n1 (G.at'.1.hole q hq)
    · exact n2 (scratch_ret (he.frame_scratch' hq))
    · obtain ⟨-, f1, f2, -⟩ := segB_free A hq
      exact n1 ((G.at'.1.own q).2 ⟨f1, G.live ▸ f2⟩)
  · obtain ⟨-, n1, -⟩ := foot_facts he (Nat.zero_le _) M0.rt M0.kept hf
    obtain ⟨-, f1, f2, -⟩ := segB_free A ⟨b, hb, inRange_of_lt _ hi⟩
    exact n1 ((G.at'.1.own _).2 ⟨f1, G.live ▸ f2⟩)

/-- A byte of the worker's frame. -/
theorem inFrame {o : Nat} (ho : o < 2096) : d.get? ((CC).fw o) = some (frameB (ghE CC v) o) := by
  have he := G.entry A
  have hin : InRange (CC).fr.base 2096 ((CC).fw o) := inRange_of_lt _ ho
  rw [B.bytes _ ((claimTable A.ok A.entry).not_hole _ (.inl (.inr (.inr (.inl (scratch_ret (he.frame_scratch' hin))))))), myB, ite_eq_left hin]
  have e : ((CC).fr.base + BitVec.ofNat 64 o - (CC).fr.base).toNat = o := by bv_omega
  rw [e]

/-- **The frame has the cut's words.** -/
theorem frame_words (hv : ∀ i < 8, g.get? ((CC).fw (2096 + i)) = some (Sym.byteOf v i)) : FW CC (ghE CC v) d := by
  intro w hw hr h8 i hi
  by_cases ho : w.off + i < 2096
  · rw [B.inFrame A G ho, frameB_word hw hr hi]
  · have hw' : w = ⟨0, 2096, 8, .var 16⟩ := (by decide +kernel : ∀ w ∈ atW.words, w.r = 0 → 2096 < w.off + w.n → w = ⟨0, 2096, 8, .var 16⟩) w hw hr (by omega)
    subst hw'
    have he := G.entry A
    have hi : i < 8 := hi
    have hs : scratchRet m j.Sd ((CC).fw (2096 + i)) := fw_scratchRet he (by show 2096 + i < 2104; omega)
    rw [B.off G fun h ↦ ?_]
    · have e : NativeRustcX64.Sym.eval (ghE CC v) (.var 16) = v := by
        simp only [NativeRustcX64.Sym.eval]
        rfl
      show _ = some (Sym.byteOf (NativeRustcX64.Sym.eval (ghE CC v) (.var 16)) i)
      rw [e]
      exact hv i hi
    · rcases h with h | h | h
      · exact (claimTable A.ok A.entry).not_hole _ (.inl (.inr (.inr (.inl hs)))) h
      · have e : ((CC).fr.base + BitVec.ofNat 64 (2096 + i) - (CC).fr.base).toNat = 2096 + i := by bv_omega
        unfold InRange at h
        rw [e] at h
        omega
      · exact (segB_free A h).2.2.2.2 hs

/-- A byte of a new block. -/
theorem inBlock {q : BitVec 64} (h : InWords segB q) : d.get? q = some (myB CC v q) ∧ ¬ InRange (CC).fr.base 2096 q := by
  obtain ⟨f0, -, -, -, f3⟩ := segB_free A h
  exact ⟨B.bytes q f0, fun hq ↦ f3 (scratch_ret ((G.entry A).frame_scratch' hq))⟩

/-- **The streams' copy.** -/
theorem copyAt {i : Nat} (hi : i < 40) : d.get? (stB + BitVec.ofNat 64 i) = g.get? ((CC).hs.ptr + BitVec.ofNat 64 i) := by
  have hin : InRange stB 40 (stB + BitVec.ofNat 64 i) := inRange_of_lt _ hi
  obtain ⟨h1, h2⟩ := B.inBlock A G (q := stB + BitVec.ofNat 64 i) ⟨(stB, 40), by simp [segB], hin⟩
  rw [h1, myB, ite_eq_right h2, ite_eq_left hin, show (stB + BitVec.ofNat 64 i - stB : BitVec 64) = BitVec.ofNat 64 i by bv_omega]
  exact some_byte (G.full _)

/-- The counts are 0. -/
theorem countAt {i : Nat} (hi : i < 4) : d.get? (ctB + BitVec.ofNat 64 i) = some 0 := by
  have hin : InRange ctB 4 (ctB + BitVec.ofNat 64 i) := inRange_of_lt _ hi
  obtain ⟨h1, h2⟩ := B.inBlock A G (q := ctB + BitVec.ofNat 64 i) ⟨(ctB, 4), by simp [segB], hin⟩
  rw [h1, myB, ite_eq_right h2, ite_eq_right (by unfold InRange; bv_omega), ite_eq_left hin]

/-- The first prediction's cursor. -/
theorem cursAt : WordAt d cbA 8 5 := by
  have h := wordAt_bytes0 (d := d) (a := cbA) (x := 5#64) (o := 0) (m := 8) (v := 5) rfl (by decide) fun i hi ↦ by
    rw [Nat.zero_add]
    have hin : InRange cbA 8 (cbA + BitVec.ofNat 64 i) := inRange_of_lt _ hi
    obtain ⟨h1, h2⟩ := B.inBlock A G (q := cbA + BitVec.ofNat 64 i) ⟨(cbA, 8), by simp [segB], hin⟩
    rw [h1, myB, ite_eq_right h2, ite_eq_right (by unfold InRange; bv_omega), ite_eq_right (by unfold InRange; bv_omega), ite_eq_left hin]
    have e : (cbA + BitVec.ofNat 64 i - cbA).toNat = i := by bv_omega
    rw [e]
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h

end Built

end

#guard_axioms built_of
#guard_axioms Built.mid
#guard_axioms Built.frame_words

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
