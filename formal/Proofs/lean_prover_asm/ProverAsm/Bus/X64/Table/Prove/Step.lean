module

public import ProverAsm.Bus.X64.Table.Prove.Home
public import ProverAsm.Bus.X64.Table.Prove.Keep
public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Contract.Bus.Rows.Table
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# A step of `table_sumcheck::prove`'s body

A stretch of the body goes from a cut to the next one by walks and calls. Here is what each of them keeps, for all stretches.

- `Stretch`: a stretch's statement. Its ends are the next cuts and the refused allocations of the function (`TableRefused`).
- `Stay L bs` (`StayW` for the regions `W`): what a step leaves: RBP, the frame but for the ranges `L`, the blocks `bs`, the regions that no call takes (the result, the transcript, the openings). `Stay.quiet` gives it for a walk that writes the
  frame alone, `Stay.after` for a call, `Stay.trans` for both.
- `Body.stay`: the shared part of a cut across it. `FW`, `Words0`, ..., `Rounds`, `Finals` have each such a lemma; the offsets that `L` has to be clear of are checked by `decide`.
- `table_walk`: a walk from a template whose ghost 18 is RBP and that writes the frame alone.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Statement.TranscriptTier (VecHdr ProverStateAt)
open ProverAsm.Contract.Prove.Cut ProverAsm.Model.Table ProverAsm.Bus.X64.BodyKit
open ProverAsm.Contract.Bus.Rows (tableCode)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The ends of a stretch besides the next cuts**: from `s0`, a refused allocation of the function or of a function that it calls. -/
abbrev TableRefused [Host] (k : Nat) (s0 st : MachineState) : Prop := StageStop (stageOf tableCode k 0 tableCode.length) s0 st

/-- The machine is at directive `i`, in a state of `P`. -/
def At [Host] (k i : Nat) (P : MachineData → Prop) (st : MachineState) : Prop := st.pc = Host.addrOf (k + i) ∧ P st.data

/-- **A stretch of the body**: from directive `i` in a state of `P`, the run comes to `Q` or an allocation was refused. -/
def Stretch [Host] (k i : Nat) (P : MachineData → Prop) (Q : MachineState → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe) (fun st ↦ Q st ∨ TableRefused k ⟨m, Host.addrOf (k + i)⟩ st) ⟨m, Host.addrOf (k + i)⟩

/-- **What a cut keeps of the call `c`**, RSP `f` below the entry's, with the blocks `own`. -/
abbrev KeptC [Host] (c : TCall) (f : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  KeptAt c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc f c.a.ps.proofBlock (c.a.written c.m0) c.m0 σ' lines own m

/-- The entry, for the steps of the kit. -/
abbrev HomeC [Host] (c : TCall) : Prop := Home c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.proofBlock (ownWrites c) (c.a.written c.m0) c.m0

/-- **What a step leaves as it was**, from `m` to `m'`: RBP, the frame but for the ranges `L`, the blocks `bs`, and the regions `W`. -/
structure StayW (c : TCall) (W : List (BitVec 64 × Nat)) (L : List (Nat × Nat)) (bs : List (BitVec 64 × Nat)) (m m' : MachineData) : Prop where
  rbp : reg m' .rbp = reg m .rbp
  frame : FrSame c.m0 L m.dmem m'.dmem
  blocks : OwnSame bs m.dmem m'.dmem
  own : ∀ q, InRegions W q → m'.dmem.get? q = m.dmem.get? q

/-- **What a step leaves as it was** that writes none of the regions that the body writes: not the transcript, not the result. -/
abbrev Stay (c : TCall) (L : List (Nat × Nat)) (bs : List (BitVec 64 × Nat)) (m m' : MachineData) : Prop := StayW c (ownWrites c) L bs m m'

/-- The words of the frame at `os` are in no range of `L`. -/
def clearAll (L : List (Nat × Nat)) (os : List Nat) : Bool := os.all fun o ↦ clear L o && Nat.ble (o + 8) 3840

/-- **The leaf writes the ranges `lim` of the frame and a callee's return address alone**, has RSP at offset `o` of region `0`, and RBP as the template has it (ghost 18). -/
def QuietAt (S : SState) (o : Nat) (lim : List (Nat × Nat)) : Bool := QuietLeaf S o lim && decide (S.reg .rbp = some (.var 18))

/-- The ghosts of a template: the frame, RBP, and `vs` from 19 on. -/
abbrev gh (c : TCall) (vs : List (BitVec 64)) : Nat → BitVec 64 := ghosts c.m0 ((rspOf c.m0 - 8#64) :: vs)

end

public section

section
variable {c : TCall} {W : List (BitVec 64 × Nat)} {L L' : List (Nat × Nat)} {bs bs' : List (BitVec 64 × Nat)} {m m' m'' : MachineData}

theorem StayW.refl : StayW c W [] bs m m := ⟨rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem StayW.trans (h : StayW c W L bs m m') (h' : StayW c W L' bs' m' m'') (hb : ∀ b ∈ bs', b ∈ bs) : StayW c W (L ++ L') bs' m m'' :=
  ⟨h'.rbp.trans h.rbp, h.frame.trans h'.frame, (h.blocks.sub hb).trans h'.blocks, fun q hq ↦ (h'.own q hq).trans (h.own q hq)⟩

theorem StayW.sub (h : StayW c W L bs m m') (hb : ∀ b ∈ bs', b ∈ bs) : StayW c W L bs' m m' := ⟨h.rbp, h.frame, h.blocks.sub hb, h.own⟩

/-- **The same without the regions**, for a step that writes the transcript. -/
theorem StayW.weak (h : StayW c W L bs m m') : StayW c [] L bs m m' := ⟨h.rbp, h.frame, h.blocks, fun _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil⟩

theorem StayW.more (h : StayW c W L bs m m') (hl : ∀ r ∈ L, r ∈ L') : StayW c W L' bs m m' := ⟨h.rbp, fun i hi hr ↦ h.frame i hi fun r hm ↦ hr r (hl r hm), h.blocks, h.own⟩

theorem clearAll_at {os : List Nat} (h : clearAll L os = true) {o : Nat} (ho : o ∈ os) : clear L o = true ∧ o + 8 ≤ 3840 := by
  have := List.all_eq_true.mp h o ho
  simpa only [Bool.and_eq_true, Nat.ble_eq] using this

/-- **A word of the frame** that the step leaves. -/
theorem StayW.word (h : StayW c W L bs m m') {os : List Nat} (hc : clearAll L os = true) {o v : Nat} (ho : o ∈ os) (hw : FW c m o v) : FW c m' o v :=
  h.frame.word (clearAll_at hc ho).1 (clearAll_at hc ho).2 hw

/-- The bytes of a block that the step leaves. -/
theorem _root_.ProverAsm.Bus.X64.BodyKit.OwnSame.same {d d' : DataMem} (h : OwnSame bs d d') {b : BitVec 64 × Nat} (hb : b ∈ bs) {n : Nat} (hn : n ≤ b.2) : Same d d' b.1 n := fun _ hi ↦
  h b hb _ (inRange_lt' (by omega))

/-! ## The parts of a cut -/

theorem Words0.stay (h : Words0 c m) (s : StayW c W L bs m m') (hc : clearAll L [632, 440, 1936] = true := by decide) : Words0 c m' :=
  ⟨s.word hc (by decide) h.n, s.word hc (by decide) h.ps, s.word hc (by decide) h.out⟩

theorem WordsZ.stay (h : WordsZ c m) (s : StayW c W L bs m m') (hc : clearAll L [1712, 672] = true := by decide) : WordsZ c m' :=
  ⟨s.word hc (by decide) h.ptr, s.word hc (by decide) h.len⟩

theorem Words1.stay {P : Ptrs} (h : Words1 c P m) (s : StayW c W L bs m m') (hc : clearAll L [1344, 1352, 1360, 1280, 1288, 312, 1264, 1904] = true := by decide) : Words1 c P m' :=
  ⟨⟨s.word hc (by decide) h.tables.1, s.word hc (by decide) h.tables.2.1, s.word hc (by decide) h.tables.2.2⟩, ⟨s.word hc (by decide) h.eqr.1, s.word hc (by decide) h.eqr.2⟩,
    ⟨s.word hc (by decide) h.chi.1, s.word hc (by decide) h.chi.2⟩, s.word hc (by decide) h.limit, h.align⟩

theorem Words2.stay [Kraken.Labels] (h : Words2 c m) (s : StayW c W L bs m m') (hc : clearAll L [88, 1912, 1920] = true := by decide) (hz : clearAll L [1712, 672] = true := by decide) : Words2 c m' :=
  ⟨s.word hc (by decide) h.inTask, s.word hc (by decide) h.fs, s.word hc (by decide) h.last, h.zeta.stay s hz⟩

theorem WordsC.stay [Kraken.Labels] {res : BitVec 64} (h : WordsC c res m) (s : StayW c W L bs m m') (hc : clearAll L [32, 224, 352, 1120] = true := by decide) : WordsC c res m' :=
  ⟨h.align, s.word hc (by decide) h.inTask, s.word hc (by decide) h.res, s.word hc (by decide) h.six, s.word hc (by decide) h.proof⟩

/-- A block of the frame is one that the step leaves, or it is empty. -/
theorem Ptrs.block_same {d d' : DataMem} {P : Ptrs} {n : Nat} (h : OwnSame bs d d') (hb : ∀ b ∈ P.blocks n, b ∈ bs) {b : BitVec 64 × Nat} (hm : b ∈ [(P.eqr.1, 24 * P.eqr.2), (P.chi, 24 * n)]) :
    Same d d' b.1 b.2 := same_filter (l := [(P.eqr.1, 24 * P.eqr.2), (P.chi, 24 * n)]) (fun _ hx ↦ h.same (hb _ (List.mem_append_right _ hx)) le_rfl) hm

/-- **The tables across a step.** -/
theorem tables_stay {P : Ptrs} {rows : Nat → Nat} {ts : List Table} (h : TablesAt m.dmem P.tables c.a P.bufs rows ts) (h6 : ts.length ≤ 6) (s : StayW c W L bs m m') (hb : ∀ b ∈ P.tabs, b ∈ bs) :
    TablesAt m'.dmem P.tables c.a P.bufs rows ts := h.keep h6 fun r hr ↦ s.blocks.same (hb r hr) le_rfl

/-- **The weights across a step.** -/
theorem eqr_stay {P : Ptrs} {eqr : Array E} (h : EqrAt c P eqr m) (s : StayW c W L bs m m') (hb : ∀ b ∈ P.blocks c.a.n, b ∈ bs) (hc : clearAll L [1296] = true := by decide) : EqrAt c P eqr m' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨s.word hc (by decide) h1, h2, es_keep h3 ((Ptrs.block_same s.blocks hb (List.mem_cons_self)).head ?_)⟩
  rw [Array.length_toList]
  exact Nat.mul_le_mul_left _ h2

/-- **The point across a step.** -/
theorem chi_stay {P : Ptrs} {chi : List E} (h : Statement.Bus.EsAt m.dmem P.chi chi) (hl : chi.length ≤ c.a.n) (s : StayW c W L bs m m') (hb : ∀ b ∈ P.blocks c.a.n, b ∈ bs) :
    Statement.Bus.EsAt m'.dmem P.chi chi :=
  es_keep h ((Ptrs.block_same s.blocks hb (List.mem_cons_of_mem _ List.mem_cons_self)).head (Nat.mul_le_mul_left _ hl))

theorem low_stay {o : Nat} {x : E} (h : LowAt m.dmem (tf c.m0 o) x) (s : StayW c W L bs m m') (hc : clearAll L [o, o + 8] = true := by decide) : LowAt m'.dmem (tf c.m0 o) x := by
  have e : tf c.m0 o + 8#64 = tf c.m0 (o + 8) := (gf_add c.m0 o 8).symm
  refine ⟨s.word hc List.mem_cons_self h.1, ?_⟩
  have h2 := h.2
  rw [e] at h2 ⊢
  exact s.word hc (List.mem_cons_of_mem _ List.mem_cons_self) h2

end

section
variable [Host] {c : TCall} {W : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} {bs bl bl' : List (BitVec 64 × Nat)} {m m' : MachineData} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {sp : Sponge}
  {bytes : List UInt8} {pv : VecHdr}

omit [Host] in
/-- The `ProverState` and its openings' blocks are among the regions that the body writes. -/
theorem psIn (c : TCall) : PsIn (ownWrites c) (reg c.m0 .r8) c.a.ps := ⟨.tail _ (.head _), fun _ hb ↦ .tail _ (.tail _ hb)⟩

/-- The openings' blocks are live at the entry. -/
theorem Entry.opens (he : Entry c) : ∀ b ∈ openBlocks c.a.ps.heap, b ∈ c.σ.live := fun b hb ↦ by
  have h := he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  refine ProverAsm.Transcript.X64Tier.ProverStateAt.live h b ?_
  unfold TranscriptTier.PsHeap.blocks
  rw [List.append_assoc]
  exact List.mem_append_right _ hb

theorem Body.keptC (H : HomeC c) (h : Body c σ' lines bl sp bytes pv m) : KeptC c (depth c.m0) σ' lines (bl ++ pv.block 1) m := (kept_body H).mp h.kept

/-- **The transcript across a step** that leaves the proof's block. -/
theorem StayW.transcript (he : Entry c) (H : HomeC c) {f : Nat} {own : List (BitVec 64 × Nat)} (hT : TranscriptIn σ' m.dmem (reg c.m0 .r8) c.a.ps sp bytes pv) (s : Stay c L bs m m')
    (hk : KeptC c f σ'' lines' own m') (hb : ∀ b ∈ pv.block 1, b ∈ bs ∧ b ∈ own) : TranscriptIn σ'' m'.dmem (reg c.m0 .r8) c.a.ps sp bytes pv := by
  have spl : ∀ b ∈ ({ c.a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks, b ∈ pv.block 1 ∨ b ∈ openBlocks c.a.ps.heap := fun b hb ↦ by
    unfold TranscriptTier.PsHeap.blocks at hb
    rw [List.append_assoc] at hb
    exact List.mem_append.mp hb
  refine hT.keep (fun q ⟨r, hr, hq⟩ ↦ ?_) fun b hm ↦ (spl b hm).elim (fun hx ↦ hk.own.live b (hb b hx).2) fun hx ↦ opens_live H (psIn c).opens he.opens hk b hx
  rcases List.mem_cons.mp hr with rfl | hr
  · exact s.own q ⟨_, (psIn c).state, hq⟩
  · exact (spl r hr).elim (fun hx ↦ s.blocks r (hb r hx).1 q hq) fun hx ↦ s.own q ⟨r, (psIn c).opens r hx, hq⟩

/-- **The shared part of a cut across a step.** -/
theorem Body.stay (he : Entry c) (H : HomeC c) (h : Body c σ' lines bl sp bytes pv m) (s : Stay c L bs m m') (hk : KeptC c (depth c.m0) σ'' lines' (bl' ++ pv.block 1) m') (hb : ∀ b ∈ pv.block 1, b ∈ bs) :
    Body c σ'' lines' bl' sp bytes pv m' := by
  have hT := s.transcript he H ⟨h.ground, h.ps⟩ hk fun b hx ↦ ⟨hb b hx, List.mem_append_right _ hx⟩
  exact ⟨s.rbp.trans h.rbp, (kept_body H).mpr hk, hT.1, hT.2⟩

/-- **What the cuts of the rounds share, across a step.** -/
theorem Rounds.stay {P : Ptrs} {rows : Nat → Nat} {ts : List Table} {eqr : Array E} {chi : List E} (h : Rounds c σ' lines P sp bytes pv rows ts eqr chi m)
    (hB : Body c σ'' lines' (P.blocks c.a.n) sp bytes pv m') (s : StayW c W L bs m m') (h6 : ts.length ≤ 6) (hl : chi.length ≤ c.a.n) (hb : ∀ b ∈ P.blocks c.a.n, b ∈ bs)
    (hc : (clearAll L [632, 440, 1936] && clearAll L [1344, 1352, 1360, 1280, 1288, 312, 1264, 1904] && clearAll L [88, 1912, 1920] && clearAll L [1712, 672] && clearAll L [1296]) = true := by decide) :
    Rounds c σ'' lines' P sp bytes pv rows ts eqr chi m' := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  exact ⟨hB, h.words0.stay s c1, h.words1.stay s c2, h.words2.stay s c3 c4, tables_stay h.tables h6 s fun b hx ↦ hb b (List.mem_append_left _ hx), eqr_stay h.eqr s hb c5, chi_stay h.chi hl s hb⟩

/-- **What the cuts after the rounds share, across a step.** -/
theorem Finals.stay {P : Ptrs} {d : Driver} (h : Finals c σ' lines P d bl sp bytes pv m) (hB : Body c σ'' lines' (P.blocks c.a.n ++ bl') sp bytes pv m') (s : StayW c W L bs m m') (h6 : d.tables.length ≤ 6)
    (hl : d.chi.length ≤ c.a.n) (hb : ∀ b ∈ P.blocks c.a.n, b ∈ bs) (hc : (clearAll L [632, 440, 1936] && clearAll L [1344, 1352, 1360, 1280, 1288, 312, 1264, 1904]) = true := by decide) :
    Finals c σ'' lines' P d bl' sp bytes pv m' := by
  simp only [Bool.and_eq_true] at hc
  exact ⟨hB, h.words0.stay s hc.1, h.words1.stay s hc.2, tables_stay h.tables h6 s fun b hx ↦ hb b (List.mem_append_left _ hx), chi_stay h.chi hl s hb⟩

/-- **A step that changes nothing off the stack.** -/
theorem Stay.quiet (H : HomeC c) {f : Nat} {own : List (BitVec 64 × Nat)} (hk : KeptC c f σ' lines own m) (hb : reg m' .rbp = reg m .rbp) (hf : FrSame c.m0 L m.dmem m'.dmem)
    (hs : ∀ q, ¬ scratchRet c.m0 c.S q → m'.dmem.get? q = m.dmem.get? q) : Stay c L own m m' :=
  ⟨hb, hf, fun _ hm q hq ↦ hs q (hk.own_stk H hm hq), fun q hq ↦ hs q fun hx ↦ H.stk_blocks hx (inl_reg hq)⟩

/-! ## The inputs and the constants -/

/-- A region that the call only reads is as at the entry. -/
theorem Entry.ro_seen (he : Entry c) (H : HomeC c) {f : Nat} {own : List (BitVec 64 × Nat)} (hk : KeptC c f σ' lines own m) {r : BitVec 64 × Nat} (hr : r ∈ inputs c ++ consts) (h0 : 0 < r.2) :
    Seen c.S c.m0 m.dmem r ∧ ∀ q, InRange r.1 r.2 q → m.dmem.get? q = c.m0.dmem.get? q := by
  have key := fun q (hq : InRange r.1 r.2 q) ↦ he.ro.now H hk ⟨r, hr, hq⟩
  exact ⟨⟨h0, (he.ro.off r hr).1, fun i hi ↦ (key _ (inRange_lt' hi)).2.1, fun q hq ↦ (key q hq).2.2.2.2.2⟩, fun q hq ↦ (key q hq).1⟩

theorem inputs_sub {r : BitVec 64 × Nat} (hr : r ∈ inputs c ++ consts) : r ∈ rwAll c ++ consts := by
  have hreg : c.a.regions c.m0 = c.a.written c.m0 ++ inputs c := List.append_assoc ..
  exact (List.mem_append.mp hr).elim (fun hr ↦ List.mem_append_left _ (List.mem_append_left _ (by rw [hreg]; exact List.mem_append_right _ hr))) (List.mem_append_right _)

/-- A region that the call only reads is apart from a GOT slot. -/
theorem Entry.ro_got (he : Entry c) (H : HomeC c) {f : Nat} {own : List (BitVec 64 × Nat)} (hk : KeptC c f σ' lines own m) {l : Label} (hl : l ∈ runtimeSyms) {r : BitVec 64 × Nat}
    (hr : r ∈ inputs c ++ consts) (h0 : 0 < r.2) : Apart (gotAddr l) 8 r.1 r.2 :=
  ProverAsm.Runtime.Fragment.apart_of_disjoint (by decide) h0 (got_seen H hk hl).noWrap (he.ro.off r hr).1 fun q hq hq' ↦ (he.regions.entry (inputs_sub hr)).2.2 l hl _ hq (by rw [eq_add_off]; exact hq')

/-- A region that the call only reads is apart from a held block. -/
theorem Entry.ro_own (he : Entry c) (H : HomeC c) {f : Nat} {own : List (BitVec 64 × Nat)} (hk : KeptC c f σ' lines own m) {r b : BitVec 64 × Nat} (hr : r ∈ inputs c ++ consts) (h0 : 0 < r.2) (hb : b ∈ own) :
    Apart r.1 r.2 b.1 b.2 :=
  ProverAsm.Runtime.Fragment.apart_of_disjoint h0 (own_live hk hb).2.2.2.2.1 (he.ro.off r hr).1 (own_live hk hb).2.1 fun q hq hq' ↦
    (he.ro.now H hk ⟨r, hr, hq⟩).2.2.1 |> fun _ ↦ by
      have h1 := he.ro.now H hk ⟨r, hr, hq⟩
      exact (live_byte hk.la (hk.own.live b hb) hq').2 |> fun _ ↦ absurd (hk.own_src hb hq') fun hx ↦ by
        obtain ⟨f1, f2, -, -⟩ := he.ro.free q ⟨r, hr, hq⟩
        rcases hx with (hx | hx | ⟨i, hi, hx⟩) | ⟨r', hr', hx⟩
        · exact f1 hx
        · exact not_none_of_some (h1.1 ▸ h1.2.1) hx
        · obtain ⟨r', hr', hx⟩ := line_region hi hx
          exact f2 ⟨r', List.mem_append_left _ hr', hx⟩
        · exact f2 ⟨r', List.mem_append_right _ (List.mem_append_right _ hr'), hx⟩

/-- The word at offset `o` of the constant `l` is `v`. -/
@[expose] def constWord (l : Label) (o : Nat) (v : BitVec 64) : Bool := match tableRodata.lookup l with
  | some bs => (List.range 8).all fun i ↦ bs[o + i]? == some (Sym.byteOf v i)
  | none => false

theorem lookup_mem {l : Label} {bs : List UInt8} : ∀ {ts : List (Label × List UInt8)}, ts.lookup l = some bs → (l, bs) ∈ ts
  | (l', b') :: ts, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i hb
      obtain rfl := beq_iff_eq.mp hb
      obtain rfl := Option.some.inj h
      exact .head _
    · exact .tail _ (lookup_mem h)

/-- **A word of a constant**: its region is one that the call only reads, and the word is there at each cut. -/
theorem Entry.const (he : Entry c) (H : HomeC c) {f : Nat} {own : List (BitVec 64 × Nat)} (hk : KeptC c f σ' lines own m) {l : Label} {o : Nat} {v : BitVec 64} (h : constWord l o v = true) :
    ByteWord m.dmem (addrOf l + BitVec.ofNat 64 o) 8 v ∧ ∃ n, o + 8 ≤ n ∧ (addrOf l, n) ∈ inputs c ++ consts := by
  unfold constWord at h
  cases hb : tableRodata.lookup l with
  | none => rw [hb] at h; cases h
  | some bs =>
    rw [hb] at h
    have hm := lookup_mem hb
    have hb8 : ∀ i < 8, bs[o + i]? = some (Sym.byteOf v i) := fun i hi ↦ beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    have hl : o + 7 < bs.length := (List.getElem?_eq_some_iff.mp (hb8 7 (by decide))).1
    have hr : (addrOf l, bs.length) ∈ inputs c ++ consts := by
      refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
      exact List.mem_map.mpr ⟨_, hm, rfl⟩
    refine ⟨fun i hi ↦ ?_, _, hl, hr⟩
    have hs := (he.ro_seen H hk hr (by simp only; omega)).2 (addrOf l + BitVec.ofNat 64 (o + i)) (inRange_lt' (by simp only; omega))
    have ht : BytesAt c.m0.dmem (addrOf l) bs := (he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ hm).1.1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hs, ht _ (by omega), ← List.getElem?_eq_getElem]
    exact hb8 i hi

/-- **A part of a constant** as a region of a template. -/
theorem Entry.const_seen (he : Entry c) (H : HomeC c) {f : Nat} {own : List (BitVec 64 × Nat)} (hk : KeptC c f σ' lines own m) {l : Label} {n k : Nat} (hr : (addrOf l, n) ∈ inputs c ++ consts) (h : k ≤ n) (h0 : 0 < k) :
    Seen c.S c.m0 m.dmem (addrOf l, k) := by
  have := (he.ro_seen H hk hr (by simp only; omega)).1.part (o := 0) (k := k) (by simpa using h) h0
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

end

section
variable [Host] {c : TCall} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st st' : MachineState} {R : MachineState → Prop}
  {rs : List (BitVec 64 × Nat)}

/-- **A call leaves** the frame but for `L`, the blocks `bs`, and the regions that no call takes. -/
theorem Stay.after {l : Label} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)} (h : After c.m0 (ownWrites c) s0 st l L bs st') : Stay c L bs st.data st'.data :=
  ⟨h.regs .rbp rfl, h.frame, h.blocks, fun q hq ↦ h.written q hq id⟩

/-- **A call that writes the bytes `V` of the transcript leaves** the frame but for `L` and the blocks `bs`. -/
theorem StayW.after {l : Label} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)} {V : BitVec 64 → Prop} (h : After c.m0 (ownWrites c) s0 st l L bs st' V) : StayW c [] L bs st.data st'.data :=
  ⟨h.regs .rbp rfl, h.frame, h.blocks, fun _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil⟩

/-- **A walk of the body whose leaves write the frame alone**, for a template with any bounds, from a template whose first registers are RSP and RBP. At each leaf: what the cut keeps, and what stays (`Stay`). -/
theorem table_walk_of (H : HomeC c) (h : KeptC c (depth c.m0) σ' lines own st.data) (hbp : reg st.data .rbp = rspOf c.m0 - 8#64) (hpl : Placed tableCode k) {vs : List (BitVec 64)}
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run tableCode jt cuts A.i A.S = some lv) (hrs : A.regions (gh c vs) = frameReg c.m0 :: rs) (hr : AllOf (Seen c.S c.m0 st.data.dmem) rs)
    (hp : SepRo A.ro 1 rs) (hpc : st.pc = Host.addrOf (k + A.i)) {rg : List (Reg64 × Sym)} (hA : A.regs = (.rsp, .ptr 0 8) :: (.rbp, .var 18) :: rg)
    (hregs : AllOf (fun p : Reg64 × Sym ↦ reg st.data p.1 = p.2.eval (A.envAt k (gh c vs) st.data)) rg)
    (hwords : AllOf (fun w : Write ↦ ByteWord st.data.dmem ((A.envAt k (gh c vs) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k (gh c vs) st.data))) A.words)
    (hlab : AllOf (fun p : Label × Nat ↦ (A.envAt k (gh c vs) st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) A.labels)
    (hal : AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (A.envAt k (gh c vs) st.data) = (A.envAt k (gh c vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k (gh c vs) st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k (gh c vs) st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k (gh c vs) st.data) k) lv) (hs : Reaches s0 st)
    (cont : AllOf (fun lf ↦ ∃ o lim f', QuietAt lf.S o lim = true ∧ o + f' = depth c.m0 + 8 ∧ ∀ st1, lf.Holds (A.envAt k (gh c vs) st.data) k st1 → Reaches s0 st1 →
      KeptC c f' σ' lines own st1.data → Stay c lim own st.data st1.data → Eventually (step1 Host.exe) R st1) lv) : Eventually (step1 Host.exe) R st := by
  refine quiet_walk_of H h hpl hw hrs (fun r hm ↦ mem_of_allOf hr hm) hp hpc (fun p hm ↦ ?_) (fun w hm ↦ mem_of_allOf hwords hm) (fun p hm ↦ mem_of_allOf hlab hm) (fun p hm ↦ mem_of_allOf hal hm) hv hb hret hs
    (allOf_imp (fun lf hc ↦ ?_) lv cont)
  · rw [hA] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (h.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hbp
    · exact mem_of_allOf hregs hm
  · obtain ⟨o, lim, f', hq, ho, hc⟩ := hc
    simp only [QuietAt, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact ⟨o, lim, f', hq.1, ho, fun st1 hl hr1 hk hf hs1 ↦ hc st1 hl hr1 hk (Stay.quiet H h ((tmpl_reg hl hq.2).trans hbp.symm) hf hs1)⟩

/-- **A walk of the body whose leaves write the frame alone**, from a template whose first registers are RSP and RBP. At each leaf: what the cut keeps, and what stays (`Stay`). -/
theorem table_walk (H : HomeC c) (h : KeptC c (depth c.m0) σ' lines own st.data) (hbp : reg st.data .rbp = rspOf c.m0 - 8#64) (hpl : Placed tableCode k) {vs : List (BitVec 64)}
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run tableCode jt cuts A.i A.S = some lv) (hrs : A.regions (gh c vs) = frameReg c.m0 :: rs) (hr : AllOf (Seen c.S c.m0 st.data.dmem) rs)
    (hp : SepRo A.ro 1 rs) (hpc : st.pc = Host.addrOf (k + A.i)) {rg : List (Reg64 × Sym)} (hA : A.regs = (.rsp, .ptr 0 8) :: (.rbp, .var 18) :: rg)
    (hregs : AllOf (fun p : Reg64 × Sym ↦ reg st.data p.1 = p.2.eval (A.envAt k (gh c vs) st.data)) rg)
    (hwords : AllOf (fun w : Write ↦ ByteWord st.data.dmem ((A.envAt k (gh c vs) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k (gh c vs) st.data))) A.words)
    (hlab : AllOf (fun p : Label × Nat ↦ (A.envAt k (gh c vs) st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) A.labels)
    (hal : AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (A.envAt k (gh c vs) st.data) = (A.envAt k (gh c vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k (gh c vs) st.data) p.2 (st.data.zmms.get512 p.1)) {bs : List (Nat × Nat)} (hb : A.bounds = frameBounds bs) (hbs : boundsOk bs = true)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k (gh c vs) st.data) k) lv) (hs : Reaches s0 st)
    (cont : AllOf (fun lf ↦ ∃ o lim f', QuietAt lf.S o lim = true ∧ o + f' = depth c.m0 + 8 ∧ ∀ st1, lf.Holds (A.envAt k (gh c vs) st.data) k st1 → Reaches s0 st1 →
      KeptC c f' σ' lines own st1.data → Stay c lim own st.data st1.data → Eventually (step1 Host.exe) R st1) lv) : Eventually (step1 Host.exe) R st := by
  exact table_walk_of H h hbp hpl hw hrs hr hp hpc hA hregs hwords hlab hal hv (hb ▸ frame_bounds H hrs hbs) hret hs cont

omit [Host] in
/-- The calls of `malloc` in the head, before the rounds, and in the claims. -/
theorem malloc_sites : ∀ i ∈ [33, 1211, 5077, 5399], ((callsIn tableCode 0 tableCode.length).contains (i, some "malloc@GOTPCREL")) = true :=
  List.all_eq_true.mp (by set_option maxRecDepth 100000 in decide +kernel : ([33, 1211, 5077, 5399].all fun i ↦ (callsIn tableCode 0 tableCode.length).contains (i, some "malloc@GOTPCREL")) = true)

/-- **`malloc` at directive `i` was refused.** -/
theorem refused_malloc {i : Nat} (hi : i ∈ [33, 1211, 5077, 5399]) (hx : RefusedExit st) (ha : AnsweredVia s0 "malloc" (Host.addrOf (k + (i + 1))) (· = 0) (fun _ _ ↦ True) st) : TableRefused k s0 st :=
  refused_of (malloc_sites i hi) rfl hx ha

/-- The machine is at `handle_error` with a layout. -/
theorem refused_raw (hpc : st.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error") (h0 : reg st.data .rdi ≠ 0) (hr : Host.refuses) : RefusedExit st := .inl ⟨hpc, h0, hr⟩

end

end

#guard_axioms Body.stay
#guard_axioms table_walk

end ProverAsm.Bus.X64.Table.Prove
