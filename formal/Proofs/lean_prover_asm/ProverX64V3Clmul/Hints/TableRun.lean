module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Heavy
public import ProverAsm.Runtime.OnceSlot
public import ProverX64V3Clmul.Hints.RunKit
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Hints.Hole
public import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public meta import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure0

/-!
# `TABLE`'s `Once` under a run (x86-64)

`bounded_dlog` and `OnceLock::initialize` read the `Once` word of `TABLE` and may call `Once::call`. What a run sees of the
word is not the same for the program's own run and for a claim: in the first the word is `3` or `0`, in the second another claim
may publish the table at each read. `TableRun` states the two moves for any run `C`, so that the proofs of the two functions are
one text:

- `TableView`: what the run knows of `TABLE`, `unseen` or `seen`;
- `TabAt`: that, with the table that a run which has seen it may read; its blocks may be another claim's, so no fact on
  `RtState.live`;
- `TableRun.load`: the atomic read of the word; `TableRun.call`: `Once::call` with `TABLE`'s closure (`ClosureIn`);
- `TableRun.word_read`: the read of the word from either state.
-/

namespace ProverX64V3Clmul.Hints

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.HintsGPowClosure0 (b0)

@[expose] public section

/-- The read of the `Once` word: `movl TABLE+656(%rip), %eax`. -/
def wordLoad : Program := (b0.drop 1).take 1

/-- **What a run knows of `TABLE`**: that its word is not yet seen complete, or that the table with these blocks is published;
`new h` is what of the blocks is live for the run after it has built the table or found it. -/
structure TableView where
  unseen : DataMem → Prop
  seen : GPowHdr → DataMem → Prop
  new : GPowHdr → List Region

/-- The blocks that a call which found `TABLE` as `tb` leaves in the run's hands. -/
def TableView.got (V : TableView) (tb : Option GPowHdr) (h : GPowHdr) : List Region :=
  match tb with
  | none => V.new h
  | some _ => []

variable [Kraken.Labels]

/-- Where `TABLE` is. -/
def TabPlace (σ : RtState) : Prop :=
  NoWrap (addrOf tableLabel) tableBytes ∧ NotOwned σ [(addrOf tableLabel, tableBytes)] ∧ GotApart (addrOf tableLabel) tableBytes

/-- **The table published at `TABLE`** in the blocks of `h`. -/
structure TabSeen (V : TableView) (σ : RtState) (d : DataMem) (h : GPowHdr) : Prop where
  view : V.seen h d
  map : Mapped d (addrOf tableLabel) tableBytes
  word : WordAt d (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 0
  gp : GPowAt d (addrOf tableLabel) h babyTable
  giant : WordAt d (addrOf tableLabel + BitVec.ofNat 64 giantOff) 8 giantStep.lane.toNat
  blk : ∀ b ∈ h.blocks babyTable, Mapped d b.1 b.2 ∧ NoWrap b.1 b.2 ∧ ∀ i < b.2, ¬ σ.own (b.1 + BitVec.ofNat 64 i)
  disj : Disjoint ((addrOf tableLabel, tableBytes) :: h.blocks babyTable)
  coff : ConstsOff (h.blocks babyTable)

/-- **`TABLE` as the run sees it.** -/
def TabAt (V : TableView) (σ : RtState) (d : DataMem) (tb : Option GPowHdr) : Prop :=
  TabPlace σ ∧ match tb with
    | none => V.unseen d
    | some h => TabSeen V σ d h

/-- **`TABLE` found published**: nothing else changed, and none of its blocks' bytes was the run's. A claim's view of the
runtime then has the blocks live, which the claim may only read (`σ'`). -/
structure TabCame (V : TableView) (rt : Runtime) (σ σ' : RtState) (d d' : DataMem) (h : GPowHdr) : Prop where
  seen : TabSeen V σ' d' h
  rt : RtAt rt σ' d'
  swap : LiveSwap σ σ' [] (V.new h)
  own : ∀ q, σ'.own q → σ.own q
  threads : SameThreads σ σ'
  kept : Kept d d'
  /-- Beside the table's bytes, only the runtime's own may change: a claim's ghost runtime marks its live blocks there. -/
  same : SameOutside d d' (fun q ↦ TableMem (some h) q ∨ σ.own q)
  fresh : ∀ q, InRegions (h.blocks babyTable) q → σ.own q ∨ (d.get? q).isNone
  hole : ∀ q, InHole q → (d.get? q).isNone → (d'.get? q).isNone

/-- What the read of the word did to `TABLE`'s state: nothing, or it found the table published. -/
def TabRead (V : TableView) (rt : Runtime) (σ σ' : RtState) (tb tb' : Option GPowHdr) (d d' : DataMem) : Prop :=
  (σ' = σ ∧ tb' = tb ∧ d' = d) ∨ tb = none ∧ ∃ h, tb' = some h ∧ TabCame V rt σ σ' d d' h

/-- **A run with `n` bytes of stack left `TABLE` published** in the blocks of `h`: built by this run, which then holds `V.got tb h`,
or by another. -/
structure TabOut (C : RunCfg) (V : TableView) (n : Nat) (σ σ' : RtState) (tb : Option GPowHdr) (h : GPowHdr)
    (m m' : MachineData) : Prop where
  tab : TabAt V σ' m'.dmem (some h)
  step : TableStep tb (some h)
  swap : LiveSwap σ σ' [] (V.got tb h)
  handed : HandedAll n σ σ' m m' (V.got tb h)
  fresh : tb = none → ∀ q, InRegions (h.blocks babyTable) q → σ.own q ∨ (m.dmem.get? q).isNone
  hole : HoleKept m m'

/-- **`TABLE`'s closure under the run `C`** with `S` bytes of stack below its frame. -/
def ClosureIn [Host] (C : RunCfg) (S : Nat) : Prop :=
  0 < (addrOf tableLabel).toNat → ∀ σ slot, C.FnS AllocAbort (S + closureFrame) (Kraken.label! tableClosureLabel)
    (fun m ↦ TableClosurePre C.rt S σ slot m ∧
      (∀ q, InRange slot 8 q ∨ InRange (addrOf tableLabel) (giantOff + 8) q → C.Mine q) ∧
      (∀ q, InRange (reg m .rdi) 8 q → ∀ d, C.Rd d q) ∧ ∀ q, ConstByte q → ∀ d, C.Rd d q)
    (TableClosurePost C.rt S σ slot)

/-- The stack of `Once::call`, for the closure with `S` bytes below its frame. -/
abbrev onceStack (S : Nat) : Nat := S + closureFrame + onceFrame

/-- **At `Once::call`'s entry in `OnceLock::initialize`**, `S` bytes of stack for the closure below its frame: the closure's data
at RSP `24` points to the slot at RSP `32`, which holds `TABLE`'s address; the 56 bytes from RSP are the caller's frame. -/
structure OnceSite (C : RunCfg) (V : TableView) (S : Nat) (σ : RtState) (m : MachineData) : Prop where
  rt : RtPre C.rt (onceStack S) σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  tab : TabAt V σ m.dmem none
  rdi : reg m .rdi = addrOf tableLabel + BitVec.ofNat 64 onceOff
  rsi : reg m .rsi = rspOf m + 24#64
  rdx : reg m .rdx = addrOf vtableLabel
  data : WordAt m.dmem (rspOf m + 24#64) 8 (rspOf m + 32#64).toNat
  slot : WordAt m.dmem (rspOf m + 32#64) 8 (addrOf tableLabel).toNat
  top : (rspOf m).toNat + 56 ≤ 2 ^ 64
  frame : ∀ q, InRange (rspOf m) 56 q → ¬ σ.own q ∧ (m.dmem.get? q).isSome ∧ C.Mine q
  frameGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange (rspOf m) 56 (gotAddr l + BitVec.ofNat 64 i)
  consts : HintsConsts σ m (onceStack S)
  constsOff : ∀ q, ConstByte q → ¬ InRange (rspOf m) 56 q
  tabOff : Apart (addrOf tableLabel) tableBytes (rspOf m - BitVec.ofNat 64 (onceStack S)) (onceStack S + 56)
  vt : VtableAt m.dmem
  vtOff : VtableOffStack σ m (onceStack S)
  off : ConstsOffTable
  rd : ∀ q, ConstByte q ∨ InRange (addrOf vtableLabel + 32#64) 8 q → ∀ d, C.Rd d q

/-- **`Once::call` has returned** from `m` to `m'` with `TABLE` published in the blocks of `h`: built by this run, which then holds
`V.new h`, or by another. -/
structure OnceOut (C : RunCfg) (V : TableView) (S : Nat) (σ σ' : RtState) (h : GPowHdr) (m m' : MachineData) : Prop where
  df : m'.df = false
  rt : RtPost C.rt (onceStack S) σ σ' (fun q ↦ InRange (rspOf m + 32#64) 8 q ∨ TableMem (some h) q) m m'
  slot : NotOwned σ' [(rspOf m + 32#64, 8)]
  tab : TabAt V σ' m'.dmem (some h)
  fresh : ∀ q, InRegions (h.blocks babyTable) q → σ.own q ∨ (m.dmem.get? q).isNone
  swap : LiveSwap σ σ' [] (V.new h)
  handed : HandedAll (onceStack S) σ σ' m m' (V.new h)
  hole : HoleKept m m'

/-- The state after the read of the word, `v` in EAX. -/
structure WordOut [Host] (n v : Nat) (st st' : MachineState) : Prop where
  pc : st'.pc = Host.addrOf (n + 1)
  rax : reg st'.data .rax = BitVec.ofNat 64 v
  regs : ∀ r, r ≠ .rax → reg st'.data r = reg st.data r
  df : st'.data.df = st.data.df

/-- **The moves at `TABLE`'s `Once` word under the run `C`**, `S` bytes of stack for the closure below its frame. -/
structure TableRun [Host] (C : RunCfg) (V : TableView) (S : Nat) : Prop where
  new_sub : ∀ h, ∀ b ∈ V.new h, b ∈ h.blocks babyTable
  /-- What the run knows is a fact of `TABLE`'s bytes, and of the published blocks'. -/
  unseen_keep : ∀ {d d' : DataMem}, (∀ q, TableMem none q → d'.get? q = d.get? q) → V.unseen d → V.unseen d'
  seen_keep : ∀ {h : GPowHdr} {d d' : DataMem}, (∀ q, TableMem (some h) q → d'.get? q = d.get? q) → V.seen h d → V.seen h d'
  /-- The published table is the run's to read. -/
  rd : ∀ {h : GPowHdr} {σ : RtState} {d : DataMem}, TabSeen V σ d h → RtAt C.rt σ d → ∀ q, TableMem (some h) q → C.Rd d q
  /-- The atomic read of a word not yet seen: not complete, or the table is published. -/
  load : ∀ {n : Nat} {σ : RtState} {st : MachineState} {R : MachineState → Prop}, wordLoad.IsInfixAt Host.prog n →
    st.pc = Host.addrOf n → RtAt C.rt σ st.data.dmem → TabAt V σ st.data.dmem none →
    (∀ st' v, v = 3 ∨ v = 1 ∨ v = 5 → WordOut n v st st' → st'.data.dmem = st.data.dmem → R st') →
    (∀ st' σ' h, WordOut n 0 st st' → TabCame V C.rt σ σ' st.data.dmem st'.data.dmem h → R st') → Eventually C.tr R st
  /-- `Once::call` with `TABLE`'s closure. The closure may run under a run of its own, with `TABLE`'s value among its bytes. -/
  call : (∀ C' : RunCfg, C'.OkW → C'.rt.budget = C.rt.budget → ClosureIn C' S) → ∀ {σ : RtState} {m : MachineData},
    OnceSite C V S σ m → C.OnStk (onceStack S) m →
    Eventually C.tr (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ∃ σ' h, OnceOut C V S σ σ' h m st.data) ∨
      AllocAbort st) ⟨m, Kraken.label! onceCallLabel⟩

/-- The table's 664 bytes. -/
def tabS : SState := init [664] [] [(tableLabel, 0)]

end

set_option Elab.async false

sym_part qw := exec wordLoad tabS

public section

theorem qw_exit : qw.exit = .fall := by decide +kernel
theorem qw_mem : qw.out.mem = [] := by decide +kernel
theorem qw_rax : qw.out.reg .rax = some (.load 0 656 4) := by decide +kernel
theorem qw_regs : ∀ r ∈ allRegs, r ≠ .rax → qw.out.reg r = some (.reg r) := by decide +kernel
theorem qw_ro : exec wordLoad { tabS with roRegions := [0] } = some ({ qw.out with roRegions := [0] }, qw.exit) ∧
    qw.out.roRegions = [] := by decide +kernel

theorem TabRead.congr [Kraken.Labels] {V : TableView} {rt : Runtime} {σ σ' : RtState} {tb tb' : Option GPowHdr} {d d' d'' : DataMem}
    (h : TabRead V rt σ σ' tb tb' d d') (hd : d'' = d') : TabRead V rt σ σ' tb tb' d d'' := hd ▸ h

/-- **The read of the word as a run's effect**: the table published in the blocks of `tb'`. -/
theorem TabRead.frame [Kraken.Labels] {V : TableView} {rt : Runtime} {n : Nat} {σ σ' : RtState} {tb tb' : Option GPowHdr} {m m' : MachineData}
    (h : TabRead V rt σ σ' tb tb' m.dmem m'.dmem) (hrt : RtPre rt n σ m) :
    Frame rt σ σ' (fun _ ↦ False) (TableMem tb') m m' := by
  rcases h with ⟨rfl, rfl, hd⟩ | ⟨rfl, h, rfl, H⟩
  · exact (Frame.refl hrt).congr hd
  · exact ⟨fun p _ ↦ H.kept p, H.rt.1, H.rt.2.1, fun p hp ↦ H.same p fun h' ↦ hp (h'.elim (fun h' ↦ .inr (.inr (.inl h'))) .inl),
      fun p h ↦ .inl (H.own p h), H.rt.2.2, H.threads⟩

/-- The read of the word changes no byte that was the run's or that is neither `TABLE`'s nor a block's. -/
theorem TabRead.get_eq [Kraken.Labels] {V : TableView} {rt : Runtime} {σ σ' : RtState} {tb tb' : Option GPowHdr} {d d' : DataMem}
    (h : TabRead V rt σ σ' tb tb' d d') {q : BitVec 64} (hT : ¬ InRange (addrOf tableLabel) tableBytes q) (ho : ¬ σ.own q)
    (hm : (d.get? q).isSome) : d'.get? q = d.get? q := by
  rcases h with ⟨-, -, hd⟩ | ⟨-, h, -, H⟩
  · rw [hd]
  · refine H.same q fun h' ↦ (h'.resolve_right ho).elim hT fun ⟨g, hg, hq⟩ ↦ ?_
    cases hg
    exact (H.fresh q hq).elim ho (not_isNone_of_isSome hm)

theorem TabRead.kept [Kraken.Labels] {V : TableView} {rt : Runtime} {σ σ' : RtState} {tb tb' : Option GPowHdr} {d d' : DataMem}
    (h : TabRead V rt σ σ' tb tb' d d') : Kept d d' := by
  rcases h with ⟨-, -, hd⟩ | ⟨-, h, -, H⟩
  · rw [hd]; exact fun _ h ↦ h
  · exact H.kept

variable [Host] {C : RunCfg} {V : TableView} {S : Nat}

theorem TabCame.at {rt : Runtime} {σ σ' : RtState} {d d' : DataMem} {h : GPowHdr} (H : TabCame V rt σ σ' d d' h) (hp : TabPlace σ) :
    TabAt V σ' d' (some h) := ⟨⟨hp.1, fun q hq ho ↦ hp.2.1 q hq (H.own q ho), hp.2.2⟩, H.seen⟩

/-- **The table found by the read of the word**, for the run's outcome. -/
theorem TabRead.out (T : TableRun C V S) {n : Nat} {σ σ' : RtState} {tb : Option GPowHdr} {h : GPowHdr} {m m' : MachineData}
    (H : TabRead V C.rt σ σ' tb (some h) m.dmem m'.dmem) (hrt : RtPre C.rt n σ m) (htab : TabAt V σ' m'.dmem (some h)) : TabOut C V n σ σ' tb h m m' := by
  refine ⟨htab, fun hs ↦ ?_, ?_, fun b hb ↦ ?_, fun hn ↦ ?_, ?_⟩
  · rcases H with ⟨-, h', -⟩ | ⟨rfl, -⟩
    · exact h'
    · cases hs
  · rcases H with ⟨rfl, h', -⟩ | ⟨rfl, g, hg, H⟩
    · cases h'; intro b; simp [TableView.got]
    · cases hg; exact H.swap
  · rcases H with ⟨-, h', -⟩ | ⟨rfl, g, hg, H⟩
    · cases h'; cases hb
    · cases hg
      have hb' := T.new_sub h b hb
      obtain ⟨hm, hnw, ho⟩ := H.seen.blk b hb'
      have hf := fun i (hi : i < b.2) ↦ H.fresh _ ⟨b, hb', inRange_off0 hi⟩
      exact ⟨hm, hnw, fun i hi ↦ ⟨(hf i hi).elim .inl fun h ↦ .inr (.inl h), ho i hi, fun hs ↦ (hf i hi).elim (hrt.2.2.2.1 _ hs)
        (not_isNone_of_isSome (stackOk_mapped hrt.1 hs))⟩⟩
  · rcases H with ⟨-, h', -⟩ | ⟨-, g, hg, H⟩
    · rw [hn] at h'; cases h'
    · cases hg; exact H.fresh
  · rcases H with ⟨-, -, hd⟩ | ⟨-, g, -, H⟩
    · intro q _ hn; rw [hd]; exact hn
    · exact H.hole

/-- **The read of the `Once` word**, `TABLE` as `tb`: EAX is `0` exactly if the table is then seen. -/
theorem TableRun.word_read (T : TableRun C V S) (hC : C.Ok) {n : Nat} (hk : wordLoad.IsInfixAt Host.prog n) {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hpc : st.pc = Host.addrOf n) (hrt : RtAt C.rt σ st.data.dmem)
    (htab : TabAt V σ st.data.dmem tb) {R : MachineState → Prop}
    (cont : ∀ st' σ' v tb', WordOut n v st st' → v < 2 ^ 32 → (v = 0 ↔ tb'.isSome) → TabAt V σ' st'.data.dmem tb' →
      TabRead V C.rt σ σ' tb tb' st.data.dmem st'.data.dmem → Eventually C.tr R st') : Eventually C.tr R st := by
  cases tb with
  | none =>
    refine Eventually.bindR (T.load (R := fun st' ↦ Eventually C.tr R st') hk hpc hrt htab (fun st' v hv hw hd ↦ ?_)
      fun st' σ' h hw H ↦ ?_) fun _ h ↦ h
    · refine cont st' σ v none hw (by rcases hv with rfl | rfl | rfl <;> decide) ?_ (by rw [hd]; exact htab) (.inl ⟨rfl, rfl, hd⟩)
      rcases hv with rfl | rfl | rfl <;> decide
    · exact cont st' σ' 0 (some h) hw (by decide) (by simp) (H.at htab.1) (.inr ⟨rfl, h, rfl, H⟩)
  | some h =>
    obtain ⟨hp, H⟩ := id htab
    set env := Env.ofMachine st.data [(addrOf tableLabel, 664)] (fun _ ↦ 0) 0 with henv
    have hwf : env.WF := Env.wf_of ⟨⟨H.map, hp.1⟩, trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
    have hm : Match env tabS st.data := match_ofMachine ⟨rfl, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial
    refine run_blkRo hC [0] hk qw_ro hwf rfl (.cons (.of_rd (by decide) fun i hi ↦ T.rd H hrt _ (.inl (inRange_off0 hi))) .nil)
      (fun _ h ↦ by rw [qw_exit] at h; cases h) hpc hm fun st' hm' hpc' hdf ↦ ?_
    rw [qw_exit] at hpc'
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf qw_mem
    refine cont st' σ 0 (some h) ⟨hpc', ?_, fun r hr ↦ hm'.regs _ _ (qw_regs r (mem_allRegs r) hr), hdf⟩ (by decide) (by simp) (by rw [hd]; exact htab)
      (.inl ⟨rfl, rfl, hd⟩)
    refine (hm'.regs _ _ qw_rax).trans ?_
    show env.load 0 656 4 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    exact congrArg _ H.word.2

/-- `TABLE`'s state after writes off it. -/
theorem TableRun.tab_keep (T : TableRun C V S) {σ : RtState} {tb : Option GPowHdr} {d d' : DataMem} {W : BitVec 64 → Prop}
    (h : TabAt V σ d tb) (hs : SameOutside d d' W) (hW : ∀ q, W q → ¬ TableMem tb q) : TabAt V σ d' tb := by
  obtain ⟨hp, H⟩ := h
  have hag : ∀ q, TableMem tb q → d'.get? q = d.get? q := fun q hq ↦ hs q fun h' ↦ hW q h' hq
  refine ⟨hp, ?_⟩
  cases tb with
  | none => exact T.unseen_keep hag H
  | some h =>
    have hT : ∀ q, InRange (addrOf tableLabel) tableBytes q → d'.get? q = d.get? q := fun q hq ↦ hag q (.inl hq)
    refine ⟨T.seen_keep hag H.view, mapped_of_agree H.map hT, WordAt.of_agreeIn H.word (by decide) hT,
      H.gp.of_agree fun q hq ↦ hag q (hq.imp (fun h' ↦ ?_) fun h' ↦ ⟨h, rfl, h'⟩), WordAt.of_agreeIn H.giant (by decide) hT,
      fun b hb ↦ ⟨mapped_of_agree (H.blk b hb).1 fun q hq ↦ hag q (.inr ⟨h, rfl, b, hb, hq⟩), (H.blk b hb).2⟩, H.disj, H.coff⟩
    unfold InRange at h' ⊢
    simp only [gpowBytes, tableBytes] at h' ⊢
    omega

end

end ProverX64V3Clmul.Hints
