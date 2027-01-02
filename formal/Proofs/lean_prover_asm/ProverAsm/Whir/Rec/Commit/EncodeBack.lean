module

public import ProverAsm.Whir.Rec.Commit.Encode
public import ProverAsm.Whir.Rec.Commit.Walk0
public import ProverAsm.Whir.Rec.Kit.Heap
public import ProverAsm.Whir.Rec.Commit.SlotsBlock
public import ProverAsm.Commit.X64.Keep.Finish
import ProverAsm.Commit.X64.Keep.JInst
public import ProverAsm.Whir.Rec.Commit.WalksX
import all ProverAsm.Whir.Rec.Commit.WalksX
import ProverAsm.Heavy

/-!
# The encode: its start, the return of its callee, and its end (x86-64)

- `Planned`: the state at the plan's end, for both ways.
- `SinkDone`: the builder after the sink ran. `sink_back`: the state after `transform` or `with_message`, from the premise `RecSink`.
- `CodeAt`: the codeword's record in the frame. `Encoded`: the state at directive 2780, where the two ways meet.
- `refused_exit`: a refused allocation of the encode.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Model.Merkle ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Commit.X64.Finish (FlagsSet)
open ProverAsm.Model.Whir.Recursive (ligeroCommitExt wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

set_option linter.unusedSectionVars false
set_option Elab.async false

@[expose] public section

/-- Words of the frame that the encode keeps, each its place and its value. -/
def FrWords (m0 : MachineData) (ws : List (Nat × Nat)) (m : MachineData) : Prop := ∀ w ∈ ws, w.1 + 8 ≤ frN ∧ FrWord m0 w.1 w.2 m

/-- The ranges that the encode may write, from the plan's end to directive 2780. -/
def frsG : List (Nat × Nat) := [(0, 8), (120, 136), (168, 184), (280, 328), (392, 448), (960, 1032), (1168, 1496), (3128, 3464)]

/-- **The plan is made**, at the cut with memory `d1` and the blocks `own1`: the builder at 1168, the tables at 1504, the message in the buffer `q`. `ws`: the words that later steps read. -/
structure Planned [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (d1 : DataMem)
    (own1 : List (BitVec 64 × Nat)) (lanes L rate : Nat) (p : Array E) (q : BitVec 64) (ws : List (Nat × Nat)) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (ev tb' np up : BitVec 64) (ups : List (BitVec 64)) (m : MachineData) : Prop where
  mid : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines' (builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ++ (tabBlocks ev tb' (L + rate) ++ own1)) frsF m
  ntt : NttAt m.dmem (fr m0 1504) ev tb' (L + rate)
  builder : BuilderAt m.dmem (fr m0 1168) lanes (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) np up ups none
  apart : (builderRegions (fr m0 1168) np up ups none (Builder.new (2 ^ (L + rate)) 48 48 48 lanes)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  counters : ∀ u ∈ ups, u.toNat % 8 = 0
  words : FrWords m0 ws m
  w136 : FrWord m0 136 (fr m0 1168).toNat m
  w16 : FrWord m0 16 rate m
  w88 : FrWord m0 88 (2 ^ (L + 4)) m
  w96 : FrWord m0 96 q.toNat m
  rows : 1 ≤ L ∧ L ≤ 26
  rateOk : 1 ≤ rate ∧ rate ≤ 24
  small : L + rate ≤ 48
  size : p.size = 2 ^ (L + 4)
  rbx : reg m .rbx = BitVec.ofNat 64 (L + rate)
  rbp : reg m .rbp = BitVec.ofNat 64 2730
  r13 : reg m .r13 = BitVec.ofNat 64 48
  r15 : reg m .r15 = BitVec.ofNat 64 (planDeepStart T (L + rate) 48 rate)
  r8 : reg m .r8 = BitVec.ofNat 64 (3 * 2 ^ (L + 4))
  deep : planDeepStart T (L + rate) 48 rate < L + rate

/-- **The builder is full**: its flags, all set, are in the block `f` of `n` bytes, and `finish` gives the cut tree `t` of the committed word. -/
def SinkDone (m0 : MachineData) (lanes L rate : Nat) (p : Array E) (np up : BitVec 64) (ups : List (BitVec 64)) (f : BitVec 64) (n : Nat) (m : MachineData) : Prop :=
  ∃ (B' : Builder) (done : Nat → Bool) (t : CutTree), BuilderAt m.dmem (fr m0 1168) lanes B' np up ups (some (f, n)) ∧ FlagsAt m.dmem B' (some (f, n)) done ∧ FlagsSet m.dmem (some (f, n)) ∧ 0 < n ∧
    builderBlocks (fr m0 1168) np up ups B' = builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ∧ B'.finish = some t ∧ t.numLeaves = 2 ^ (L + rate) ∧ t.cut = cutOf (L + rate) ∧
      ∀ j i, t.cut ≤ j → j ≤ L + rate → i < 2 ^ (L + rate - j) → t.node j i = treeNode (L + rate) (ligeroCommitExt p L 4 rate) j i

/-- **The codeword's record at 968 of the frame**: the plan, and the words `xs` before the deep layers in the buffer `w` of `8 * n` bytes. -/
def CodeAt (m0 : MachineData) (L rate : Nat) (p : Array E) (w : BitVec 64) (n : Nat) (m : MachineData) : Prop :=
  ∃ (deep maxG e : Nat) (xs : List K), FrWord m0 968 (L + rate) m ∧ FrWord m0 976 48 m ∧ FrWord m0 984 rate m ∧ FrWord m0 992 deep m ∧ FrWord m0 1000 maxG m ∧ FrWord m0 1008 n m ∧ FrWord m0 1016 w.toNat m ∧
    FrWord m0 1024 n m ∧ rate ≤ deep ∧ deep ≤ L + rate ∧ L + rate - deep ≤ e ∧ n = 48 * 2 ^ e ∧ xs.length = n ∧ KsAt m.dmem w xs ∧ w ≠ 0 ∧ w.toNat % 8 = 0 ∧
    ∀ r < 2 ^ (L + rate), ∀ l < 48, xs.getD ((r * 48 + l) % n) 0 = beforeDeepAt (L + rate) rate deep (fun c ↦ (List.range (2 ^ L)).toArray.map fun x ↦ wordAt p (x * 48 + c)) r l

/-- **The encode is done** (directive 2780): the codeword before its deep layers in the new block `w`, the builder full, the tables as they were. -/
structure Encoded [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (d1 : DataMem)
    (own1 : List (BitVec 64 × Nat)) (lanes L rate : Nat) (p : Array E) (ws : List (Nat × Nat)) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (ev tb' np up : BitVec 64) (ups : List (BitVec 64)) (f : BitVec 64) (nf : Nat) (w : BitVec 64)
    (n : Nat) (m : MachineData) : Prop where
  mid : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines'
    ((f, nf) :: (w, 8 * n) :: (builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ++ (tabBlocks ev tb' (L + rate) ++ own1))) (frsF ++ frsG) m
  ntt : NttAt m.dmem (fr m0 1504) ev tb' (L + rate)
  built : SinkDone m0 lanes L rate p np up ups f nf m
  code : CodeAt m0 L rate p w n m
  words : FrWords m0 ws m
  rax : reg m .rax = 1
  r12 : reg m .r12 = (Kraken.label! "memcpy").toBitVec
  r14 : reg m .r14 = fr m0 288
  r15 : reg m .r15 = fr m0 3136

/-- The ghosts at directive 7567. -/
def gX (m0 : MachineData) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | _ => 0

end

public section

section
variable [Host] {rt : Runtime} {S Sr Ss : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {StpS : MachineState → Prop}
  {m0 m m' : MachineData} {d1 : DataMem} {own1 own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {L0 L1 : List (Nat × Nat)} {k : Nat} {st s0 : MachineState}

/-- The two forms of a contract with stops. -/
theorem spec_or {Stp : MachineState → Prop} {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : ProverAsm.Contract.Commit.Room.SpecVia Stp e P Q) : SpecOr Stp e P Q := h

theorem FrWords.keep {ws : List (Nat × Nat)} (h : FrWords m0 ws m) (hf : FrSame m0 recFrame frN L1 m.dmem m'.dmem) (hc : ∀ w ∈ ws, clear L1 w.1 = true) : FrWords m0 ws m' := fun w hw ↦
  ⟨(h w hw).1, hf.frWord (h w hw).2 (hc w hw) (h w hw).1⟩

/-- **The blocks held, in another order.** -/
theorem _root_.ProverAsm.Contract.Whir.CallKept.reorder (H : Home rt S σ T pool wp tb cell sc blocks ps m0) {f : Nat} (hk : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) {own' : List (BitVec 64 × Nat)}
    (hs : ∀ b ∈ own', b ∈ own) (hn : own'.Nodup) : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own' m :=
  { hk with
    old := fun b hb ↦ hk.old b (hs b hb)
    offLines := fun b hb ↦ hk.offLines b (hs b hb)
    own := ownOk_of H hk.la (fun b hb ↦ hk.own.live b (hs b hb)) hn fun b hb _ hq ↦ hk.own_src (hs b hb) hq }

/-- **The state after the encode's callee**, which wrote `W` beside the builder. `hW`: `W` is in the ranges `L1` of the frame or in held blocks that the cut did not have. -/
theorem sink_back (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S)
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines' own L0 m) {lanes L rate : Nat} {p : Array E} {np up : BitVec 64} {ups : List (BitVec 64)}
    (hown : ∀ b ∈ builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes), b ∈ own ∧ b ∉ own1) {W : BitVec 64 → Prop} {σ'' : RtState} {lines'' : Nat → BitVec 64 × Nat} {a : TransformArgs} {j : SinkJob}
    {Hp : DataMem → List (BitVec 64 × Nat)} (hran : SinkRan rt Sr σ' σ'' T pool wp cell { sc with lines := lines' } lines'' W a j Hp m m')
    (hW : ∀ q, W q → (∃ o n, InRange (fr m0 o) n q ∧ o + n + 48 ≤ recFrame ∧ (o, o + n) ∈ L1) ∨ ∃ c ∈ own, c ∉ own1 ∧ InRange c.1 c.2 q) (hL1 : (1168, 1496) ∈ L1) (hsp : rspOf m' = rspOf m + 8#64)
    (hdone : ∃ (B' : Builder) (f : BitVec 64) (n : Nat) (done : Nat → Bool) (t : CutTree), BuilderAt m'.dmem (fr m0 1168) lanes B' np up ups (some (f, n)) ∧ FlagsAt m'.dmem B' (some (f, n)) done ∧ FlagsSet m'.dmem (some (f, n)) ∧
          0 < n ∧ (f, n) ∈ σ''.live ∧ (f, n) ∉ σ'.live ∧ (f, n) ∉ ({ sc with lines := lines'' } : Scratches).blocks T ∧
          SameOutside m.dmem m'.dmem (fun q ↦ DispatchMem Sr σ' pool wp T { sc with lines := lines' } m q ∨ W q ∨
            InRegions (builderRegions (fr m0 1168) np up ups none (Builder.new (2 ^ (L + rate)) 48 48 48 lanes)) q) ∧
          builderBlocks (fr m0 1168) np up ups B' = builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) ∧ B'.finish = some t ∧ t.numLeaves = 2 ^ (L + rate) ∧ t.cut = cutOf (L + rate) ∧
          ∀ j i, t.cut ≤ j → j ≤ L + rate → i < 2 ^ (L + rate - j) → t.node j i = treeNode (L + rate) (ligeroCommitExt p L 4 rate) j i) :
    ∃ f n, Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines'' ((f, n) :: own) (L0 ++ L1) m' ∧ SinkDone m0 lanes L rate p np up ups f n m' ∧
      (∀ b ∈ own, (∀ q, InRange b.1 b.2 q → ¬ W q) → b ∉ builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes) → ∀ q, InRange b.1 b.2 q → m'.dmem.get? q = m.dmem.get? q) ∧
      ∀ r, calleeSaved r = true → reg m' r = reg m r := by
  obtain ⟨B', f, n, done, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hdone
  obtain ⟨-, -, -, -, ⟨hD, hsv, hdf, -⟩, -⟩ := hran
  have hk := hM.kept
  have hS : recFrame + 8 ≤ S := by omega
  have hreg : ∀ q, InRegions (builderRegions (fr m0 1168) np up ups none (Builder.new (2 ^ (L + rate)) 48 48 48 lanes)) q → InRange (fr m0 1168) 328 q ∨
      ∃ c ∈ builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes), InRange c.1 c.2 q := fun q ⟨r, hr, hq⟩ ↦ by
    have hr : r ∈ (fr m0 1168, builderBytes) :: (builderRegions (fr m0 1168) np up ups none (Builder.new (2 ^ (L + rate)) 48 48 48 lanes)).tail := hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inl hq
    · exact .inr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true (Nat.lt_of_le_of_lt (Nat.zero_le _) hq)⟩, hq⟩
  refine ⟨f, n, hM.disp H hAr hSr hD hsv hdf hsp h8 (fun q hq ↦ ?_) h5 h6 h7, ⟨B', done, t, h1, h2, h3, h4, h9, h10, h11, h12, h13⟩, fun b hb hnW hnb q hq ↦ ?_, hsv.1⟩
  · rcases hq with hq | hq
    · exact hW q hq
    · rcases hreg q hq with hq | ⟨c, hc, hq⟩
      · exact .inl ⟨1168, 328, hq, by decide, hL1⟩
      · exact .inr ⟨c, (hown c hc).1, (hown c hc).2, hq⟩
  · refine h8 q fun hx ↦ ?_
    rcases hx with hx | hx | hx
    · exact hk.own_keep_disp H hSr hb hq hx
    · exact hnW q hq hx
    · rcases hreg q hx with hx | ⟨c, hc, hx⟩
      · exact hk.own_stk H hb hq (frame_stk H hS (by decide) hx)
      · exact hnb (live_eq hk.la (hk.own.live _ hb) (hk.own.live _ (hown c hc).1) hq hx ▸ hc)

/-- **The full builder in a later state**: its record, its blocks and its flags' block are the same. -/
theorem SinkDone.keep {lanes L rate : Nat} {p : Array E} {np up : BitVec 64} {ups : List (BitVec 64)} {f : BitVec 64} {n : Nat} (h : SinkDone m0 lanes L rate p np up ups f n m) (hf : FrSame m0 recFrame frN L1 m.dmem m'.dmem)
    (hc : clear L1 1168 328 = true) (ho : OwnSame ((f, n) :: builderBlocks (fr m0 1168) np up ups (Builder.new (2 ^ (L + rate)) 48 48 48 lanes)) m.dmem m'.dmem) : SinkDone m0 lanes L rate p np up ups f n m' := by
  obtain ⟨B', done, t, h1, h2, h3, h4, h5, h6⟩ := h
  have hpos := ProverAsm.Commit.X64.Keep.builderRegions_pos h1 h2
  have htl : (builderRegions (fr m0 1168) np up ups (some (f, n)) B').tail = (builderRegions (fr m0 1168) np up ups none B').tail ++ [(f, n)] := by
    simp [builderRegions]
  have ht : ∀ r ∈ (builderRegions (fr m0 1168) np up ups (some (f, n)) B').tail, ∀ q, InRange r.1 r.2 q → m'.dmem.get? q = m.dmem.get? q := fun r hr q hq ↦ by
    have h0 := hpos r hr
    rw [htl] at hr
    rcases List.mem_append.mp hr with hr | hr
    · refine ho r (List.mem_cons_of_mem _ ?_) q hq
      rw [← h5]
      exact List.mem_filter.mpr ⟨hr, decide_eq_true h0⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact ho _ List.mem_cons_self q hq
  have ha : ∀ q, InRegions (builderRegions (fr m0 1168) np up ups (some (f, n)) B') q → m'.dmem.get? q = m.dmem.get? q := fun q ⟨r, hr, hq⟩ ↦ by
    have hr : r ∈ (fr m0 1168, builderBytes) :: (builderRegions (fr m0 1168) np up ups (some (f, n)) B').tail := hr
    rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact hf.fr hc (by decide) j hj
    · exact ht r hr q hq
  have hfl : ∀ i < n, m'.dmem.get? (off f i) = m.dmem.get? (off f i) := fun i hi ↦ ho _ List.mem_cons_self _ (inRange_lt' hi)
  refine ⟨B', done, t, ProverAsm.Commit.X64.Keep.builderAt_agree h1 ha (ProverAsm.Commit.X64.Keep.nodes_agree h1 fun q hq ↦ ha q ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hq⟩), ?_, ?_, h4, h5, h6⟩
  · obtain ⟨a1, b, a2, a3, a4, a5⟩ := h2
    exact ⟨a1, b, a2, a3, fun g hg ↦ (hfl g hg).trans (a4 g hg), a5⟩
  · obtain ⟨f', n', e, a1⟩ := h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨f, n, rfl, fun i hi ↦ by rw [hfl i hi]; exact a1 i hi⟩

/-- **A refused allocation of the encode** comes to `handle_error` with a size. -/
theorem refused_exit (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) (hpc : st.pc = Host.addrOf (k + 7567)) (r14 : reg st.data .r14 = 8) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', RefusedExit st' → Reaches s0 st' → R st') : Eventually (step1 Host.exe) R st := by
  refine walk0 (g := gX m0) H hAr hS hp hk wX rfl rfl rfl rfl rfl rfl hpc ?_ ?_ ⟨rfl, trivial⟩ hr ⟨fun st1 hl hr1 ↦ ?_, trivial⟩
  · intro p hp'
    simp only [atX, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr r14)
  · exact fun w hw ↦ absurd hw List.not_mem_nil
  refine .done _ (cont st1 (.inl ⟨hl.2.2.1, ?_⟩) hr1)
  rw [show reg st1.data .rdi = _ from hl.1.regs .rdi (.lit 8) rfl]
  exact (show BitVec.ofNat 64 8 ≠ 0 by decide)

/-- **`__rust_alloc` of `n` bytes at a cut**: refused, or the held block `p`. -/
theorem alloc_call (halloc : RustAllocSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S)
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines' own L0 st.data) (hpc : st.pc = Kraken.label! rustAllocLabel) {i : Nat} (hret : retOf st.data = Host.addrOf (k + (i + 1)))
    (hi : (i, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length) {n : Nat} (hdi : (reg st.data .rdi).toNat = n) (h0 : 0 < n) (hsi : reg st.data .rsi = 8) (hr : Reaches s0 st) {R : MachineState → Prop}
    (refused : ∀ st' σ'', CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ'' lines' own st'.data → FrSame m0 recFrame frN [] st.data.dmem st'.data.dmem → st'.pc = Host.addrOf (k + (i + 1)) → reg st'.data .rax = 0 → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      (∀ st'', Reaches st' st'' → RefusedExit st'' → StageStop (recStage k) s0 st'') → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ'' p, p ≠ 0 → p.toNat % 8 = 0 → Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines' ((p, n) :: own) L0 st'.data → OwnSame own st.data.dmem st'.data.dmem → st'.pc = Host.addrOf (k + (i + 1)) →
      reg st'.data .rax = p → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hk := hM.kept
  have hsi' : (reg st.data .rsi).toNat = 8 := by rw [hsi]; rfl
  refine lib_step (halloc σ') hpc ⟨hk.rtPre H (by decide) hSr, by omega, by rw [hsi']; exact ⟨3, rfl⟩, hk.rule H (by decide) (by omega)⟩ hr fun st2 hpc2 hsp2 hq2 hr12 hr2 ↦ ?_
  obtain ⟨⟨σ2, hal⟩, hdf2⟩ := hq2
  rw [hdi, hsi'] at hal
  obtain ⟨hf2, hs2, hsv2, hcase⟩ := alloc_back H hAr hk (by decide) hSr hal hdf2 (rsp_back H hk (by omega) hsp2)
  rcases hcase with ⟨e, hk2⟩ | ⟨e, hal8, hno, hk2⟩
  · exact refused st2 σ2 hk2 hf2 (hpc2.trans hret) e hsv2 (fun st'' h1 h2 ↦ rec_lib (fails := (· = 0)) hi rfl hr hpc hret hr12 hpc2 hsp2 e h1 h2) hr2
  · refine cont st2 σ2 _ e hal8 ⟨⟨hk2, ?_, hM.same.trans fun b hb ↦ hs2 b (List.mem_cons_of_mem _ (hM.sub b hb)), fun b hb ↦ List.mem_cons_of_mem _ (hM.sub b hb)⟩, fun q hq ↦ (hs2 _ List.mem_cons_self q hq).trans (hM.state q hq)⟩
      (fun b hb ↦ hs2 b (List.mem_cons_of_mem _ hb)) (hpc2.trans hret) rfl hsv2 hr2
    have := hM.frame.trans hf2
    rwa [List.append_nil] at this

end

end

#guard_axioms sink_back
#guard_axioms refused_exit
#guard_axioms alloc_call

end ProverAsm.Whir.Rec.Commit
