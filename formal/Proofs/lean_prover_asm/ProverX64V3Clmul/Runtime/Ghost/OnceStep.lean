module

public import ProverX64V3Clmul.Runtime.Ghost.OnceRun
public import ProverX64V3Clmul.Runtime.Ghost.Cfg
import ProverAsm.Heavy

/-!
# A claim's ghost run that uses a shared `Once` cell (x86-64)

`OnceStep` is the step relation of such a run between its uses of the cell `O`, where no initializer of the claim runs. The ghost memory tells the mode (`O.ModeAt`):

- a step of the claim in its mode (`ClaimStep`);
- the atomic load of the cell's word, from each value that the word may have. Where the word is COMPLETE, the claim gets the published value (`Came`): the ghost
  memory takes the cell's bytes and the value's blocks, wherever they are, as live blocks that the claim may only read. Else the ghost memory is as before;
- the call of `Once::call`, as one step from its entry to its return: the claim runs the initializer, whose run (`ClaimStep` in the mode of the open call) is part of
  the step, and publishes its blocks (`GPub`); or another claim has published (`GDone`); or the initializer stops at a failed allocation
  (`AtAllocFailure` and `AbortStop`), so not at a capacity overflow of `raw_vec::handle_error`.

**`once_go`**: a run under `OnceStep` to `Q` is the claim's walk `OnceGo` in the machine, to the states that a state of `Q` stands for (`OEnds`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement (AtAllocFailure)

@[expose] public section

/-- **The published value comes** into the ghost memory: `d'` is `d` with the cell's bytes and the bytes of the value's blocks `hs`, and what a call wrote in its
stack `Y`. The blocks are live from then on. -/
structure Came [Kraken.Labels] (O : OnceCell) (S : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m : MachineData) (Y : BitVec 64 → Prop) (d d' : DataMem)
    (hs : List (BitVec 64 × Nat)) : Prop where
  built : O.Built hs d'
  same : ∀ q, ¬ InHole q → ¬ O.Val hs q → ¬ Y q → d'.get? q = d.get? q
  full : ∀ q, (d'.get? q).isSome
  got : ∀ b ∈ hs, GotApart b.1 b.2
  live : ∃ σ σ', GInv S tb R W O.B m σ d ∧ LiveApart σ d ∧ GInv S tb R W O.B m σ' d' ∧ LiveApart σ' d' ∧ σ'.live = σ.live ++ hs

/-- **The ghost run is at the entry of `Once::call`**, for the closure `f` with `S'` bytes of stack. -/
structure GEntry [Kraken.Labels] (O : OnceCell) (rt : Runtime) (S S' : Nat) (R W : BitVec 64 → Prop) (m : MachineData) (f : Int64) (g : MachineState) : Prop where
  pc : g.pc = Kraken.label! onceCallLabel
  budget : rt.budget ≤ S'
  stack : StackOk g.data (S' + onceFrame)
  sub : ∀ q, scratchRet g.data (S' + onceFrame) q → scratchRet m S q
  df : g.data.df = false
  align : (rspOf g.data).toNat % 16 = 8
  cell : reg g.data .rdi = O.a
  vt : WordAt g.data.dmem (reg g.data .rdx + 32#64) 8 f.toBitVec.toNat
  vtNoWrap : NoWrap (reg g.data .rdx + 32#64) 8
  vtOwn : ∀ q, InRange (reg g.data .rdx + 32#64) 8 q → GRd S R W m g.data.dmem q ∧ ¬ scratchRet g.data (S' + onceFrame) q

/-- **The initializer's entry** `g1`, from the entry `g` of `Once::call`. -/
structure GBegun [Kraken.Labels] (O : OnceCell) (S' : Nat) (f : Int64) (g g1 : MachineState) : Prop where
  pc : g1.pc = f
  rsp : ∃ j, j ≤ onceFrame ∧ rspOf g1.data = rspOf g.data - BitVec.ofNat 64 j
  align : (rspOf g1.data).toNat % 16 = 8
  rdi : reg g1.data .rdi = reg g.data .rsi
  df : g1.data.df = false
  stack : StackOk g1.data S'
  mem : ∀ q, ¬ onceFrameAt g.data q → ¬ O.V q → g1.data.dmem.get? q = g.data.dmem.get? q
  full : ∀ q, (g1.data.dmem.get? q).isSome

/-- **The initializer's return** `g2`: the value built, its blocks `hs` live and none of the shared ones. -/
structure GRet [Kraken.Labels] (O : OnceCell) (F : List (BitVec 64 × Nat)) (S : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m : MachineData) (g g1 g2 : MachineState)
    (hs : List (BitVec 64 × Nat)) : Prop where
  pc : g2.pc = retOf g1.data
  rsp : rspOf g2.data = rspOf g1.data + 8#64
  regs : ∀ r, calleeSaved r = true → g2.data.regs.get64 r = g1.data.regs.get64 r
  df : g2.data.df = false
  frame : ∀ q, InRange (rspOf g1.data) ((rspOf g.data - rspOf g1.data).toNat + 8) q → g2.data.dmem.get? q = g1.data.dmem.get? q
  blocks : O.H g2.data.dmem = hs
  value : O.I g2.data.dmem
  mine : ∀ σ, GInv S tb R W O.B m σ g2.data.dmem → LiveApart σ g2.data.dmem → ∀ b ∈ hs, b ∈ σ.live ∧ b ∉ F

/-- **`Once::call` has published and returned** to `g3`, from the initializer's return `g2`: the live blocks are the same, and the claim may only read the value's
from then on. -/
structure GPub [Kraken.Labels] (O : OnceCell) (S' : Nat) (g g2 g3 : MachineState) (hs : List (BitVec 64 × Nat)) : Prop where
  pc : g3.pc = retOf g.data
  rsp : rspOf g3.data = rspOf g.data + 8#64
  regs : ∀ r, calleeSaved r = true → g3.data.regs.get64 r = g.data.regs.get64 r
  df : g3.data.df = false
  built : O.Built hs g3.data.dmem
  same : ∀ q, ¬ InRange O.a 4 q → ¬ scratch g.data (S' + onceFrame) q → g3.data.dmem.get? q = g2.data.dmem.get? q
  full : ∀ q, (g3.data.dmem.get? q).isSome

/-- **`Once::call` has returned** to `g3`, the value published by another claim. -/
structure GDone [Kraken.Labels] (O : OnceCell) (S S' : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m : MachineData) (g g3 : MachineState)
    (hs : List (BitVec 64 × Nat)) : Prop where
  pc : g3.pc = retOf g.data
  rsp : rspOf g3.data = rspOf g.data + 8#64
  regs : ∀ r, calleeSaved r = true → g3.data.regs.get64 r = g.data.regs.get64 r
  df : g3.data.df = false
  came : Came O S tb R W m (scratch g.data (S' + onceFrame)) g.data.dmem g3.data.dmem hs

/-- **The ghost memory `d` stands for a machine's memory** of a claim that has no call of `Once::call` open, in the mode `md`. -/
structure ModeOk [Kraken.Labels] (O : OnceCell) (F : List (BitVec 64 × Nat)) (S : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m : MachineData) (md : OnceMode)
    (d : DataMem) : Prop where
  open_ : md.open? = none
  mode : O.ModeAt md d
  live : ∃ σ, GInv S tb R W O.B m σ d ∧ BlocksGood σ.live ∧ ∃ bs, σ.live.Perm (bs ++ md.blocks F)

/-- **A step of a claim's ghost run that uses the cell** (see the module's docstring). All claims share the blocks `F`. -/
inductive OnceStep [Host] (O : OnceCell) (F : List (BitVec 64 × Nat)) (rt : Runtime) (S : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m : MachineData) (g : MachineState)
    (mid : MachineState → Prop) : Prop
  /-- The ghost memory stands for none of the machine's: no claim is there. -/
  | never (h : ∀ md, ¬ ModeOk O F S tb R W m md g.data.dmem)
  | own {md : OnceMode} (hc : md.open? = none) (h : O.ModeAt md g.data.dmem)
      (step : ClaimStep rt S tb (O.Rg md R) (O.Wr md W) (O.Held md) (md.blocks F) m g mid)
  | load (closed : ¬ WordAt g.data.dmem O.a 4 0) (at_ : AtomicAt Host.exe [(O.a, 4)] g)
      (step : ∀ dv : DataMem, (∀ q, ¬ InRange O.a 4 q → dv.get? q = g.data.dmem.get? q) → (∀ q, (dv.get? q).isSome) →
        step1Acc (fun q ↦ GRd S R W m g.data.dmem q ∨ InRange O.a 4 q) (GWr S W F m g.data.dmem) Host.exe ⟨{ g.data with dmem := dv }, g.pc⟩ fun g' ↦
          g'.data.dmem = dv ∧
          (∀ v, (v = 3 ∨ v = 1 ∨ v = 5) → WordAt dv O.a 4 v → mid ⟨{ g'.data with dmem := g.data.dmem }, g'.pc⟩) ∧
          (WordAt dv O.a 4 0 → ∀ hs d', Came O S tb R W m (fun _ ↦ False) g.data.dmem d' hs → mid ⟨{ g'.data with dmem := d' }, g'.pc⟩))
  | call (closed : ¬ WordAt g.data.dmem O.a 4 0) {S' : Nat} {f : Int64} (entry : GEntry O rt S S' R W m f g)
      (begin : ∀ g1, GBegun O S' f g g1 →
        Eventually (ClaimStep rt S tb (fun q ↦ R q ∨ O.V q) (fun q ↦ W q ∨ O.V q) (fun q ↦ InRange O.a 4 q ∨ O.Z q) F m) (fun g2 ↦ (AtAllocFailure g2 ∧ AbortStop g2 ∧ mid g2) ∨
          ∃ hs, GRet O F S tb R W m g g1 g2 hs ∧ ∀ g3, GPub O S' g g2 g3 hs → mid g3) g1)
      (done : ∀ hs g3, GDone O S S' tb R W m g g3 hs → mid g3)

/-- **The machine's states that a state of `Q` stands for**, with the blocks `bs`: the claim's own bytes and blocks. -/
def OEnds [Kraken.Labels] (S : Nat) (tb : BitVec 64) (O : OnceCell) (F : List (BitVec 64 × Nat)) (R W : BitVec 64 → Prop) (m : MachineData) (Q : MachineState → Prop)
    (bs : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  ∃ g, Q g ∧ st.data = { g.data with dmem := st.data.dmem } ∧ st.pc = g.pc ∧ (∀ q, AllocRd S (RdF R F) W m bs q → st.data.dmem.get? q = g.data.dmem.get? q) ∧
    ∃ md σ, md.open? = none ∧ O.ModeAt md g.data.dmem ∧ GInv S tb R W O.B m σ g.data.dmem ∧ LiveApart σ g.data.dmem ∧ σ.live.Perm (bs ++ md.blocks F)

end

public section
variable [Kraken.Labels]

omit [Kraken.Labels] in
private theorem subNat {a : BitVec 64} {n : Nat} (h : n ≤ a.toNat) : (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
  have := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

omit [Kraken.Labels] in
/-- The bytes that a call may use, from RSP. -/
private theorem scratchRet_nat {m : MachineData} {n : Nat} (h : StackOk m n) {q : BitVec 64} :
    scratchRet m n q ↔ (rspOf m).toNat - n ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := by
  have h1 := h.1
  have h2 := h.2.1
  unfold scratchRet
  rw [inRange_nat (by rw [subNat h1]; omega), subNat h1]
  omega

omit [Kraken.Labels] in
private theorem ret_at {m : MachineData} {n : Nat} (h : StackOk m n) {i : Nat} (hi : i < 8) : scratchRet m n (rspOf m + BitVec.ofNat 64 i) := by
  have h2 := h.2.1
  rw [scratchRet_nat h, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  omega

omit [Kraken.Labels] in
/-- The return address is in the stack's bytes. -/
private theorem retOf_rd {m : MachineData} {n : Nat} (h : StackOk m n) {d : DataMem} (hd : ∀ q, scratchRet m n q → d.get? q = m.dmem.get? q) :
    retOf { m with dmem := d } = retOf m := by
  unfold retOf
  exact congrArg (fun x ↦ Int64.ofBitVec (BitVec.ofInt 64 (x.getD 0))) (loadInt_on fun i hi ↦ hd _ (ret_at h hi))

variable {O : OnceCell} {F : List (BitVec 64 × Nat)} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData}

/-- Each address of the ghost memory has a byte. -/
theorem Sim.full {X : BitVec 64 → Prop} {g st : MachineState} {bs : List (BitVec 64 × Nat)} (h : Sim S tb R W X m g st bs) (q : BitVec 64) :
    (g.data.dmem.get? q).isSome := by
  obtain ⟨σ, hi, hla, -⟩ := h.own
  by_cases hb : GBase S R W X m q
  · exact h.base q hb
  · by_cases hw : InWords σ.live q
    · obtain ⟨b, hb, hq⟩ := hw
      have := (hla.2.2 b hb).1 (q - b.1).toNat hq
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, show b.1 + (q - b.1) = q by bv_omega] at this
    · exact hi.full q ((hi.own q).mpr ⟨hb, hw⟩)

omit [Kraken.Labels] in
/-- The memory tells one mode where no call of `Once::call` is open. -/
theorem OnceCell.mode_eq {md md' : OnceMode} {d : DataMem} (h : O.ModeAt md d) (h' : O.ModeAt md' d) (hc : md.open? = none) (hc' : md'.open? = none) : md = md' := by
  cases md with
  | closed => cases md' with
    | closed => rfl
    | run o => exact nomatch hc'
    | seen hs => exact absurd h'.1 h
  | run o => exact nomatch hc
  | seen hs => cases md' with
    | closed => exact absurd h.1 h'
    | run o => exact nomatch hc'
    | seen hs' => rw [← h.2.1, ← h'.2.1]

omit [Kraken.Labels] in
theorem OnceCell.closed_of {md : OnceMode} {d : DataMem} (h : O.ModeAt md d) (hc : md.open? = none) (hw : ¬ WordAt d O.a 4 0) : md = .closed :=
  O.mode_eq h (md' := .closed) hw hc rfl

omit [Kraken.Labels] in
theorem OnceCell.rg_run (o : OnceRun) : O.Rg (.run o) R = fun q ↦ R q ∨ O.V q := rfl

omit [Kraken.Labels] in
theorem OnceCell.wr_run (o : OnceRun) : O.Wr (.run o) W = fun q ↦ W q ∨ O.V q := by
  funext q
  simp [OnceCell.Wr, OnceMode.open?]

/-- What the claim reads with a call of `Once::call` open is its own or the value's. -/
theorem OnceCell.rd_open {o : OnceRun} {L : List (BitVec 64 × Nat)} {q : BitVec 64} :
    AllocRd S (O.Rg (.run o) R) (O.Wr (.run o) W) m L q ↔ AllocRd S R W m L q ∨ O.V q := by
  simp only [AllocRd, OnceCell.Rg, OnceCell.Wr, OnceMode.open?, Option.isSome]
  tauto

/-- What a claim reads that sees the value published, without the value's blocks. -/
theorem OnceCell.rd_seen {hs L : List (BitVec 64 × Nat)} {q : BitVec 64} :
    AllocRd S (O.Rg (.seen hs) R) (O.Wr (.seen hs) W) m L q ↔ AllocRd S R W m L q ∨ O.A q := by
  simp only [AllocRd, OnceCell.Rg, OnceCell.Wr, OnceMode.open?, Option.isSome]
  tauto

/-- The claim's own blocks and the shared ones. -/
theorem allocRd_append {L L' : List (BitVec 64 × Nat)} {q : BitVec 64} : AllocRd S R W m (L ++ L') q ↔ AllocRd S R W m L q ∨ InWords L' q := by
  rw [allocRd_iff, allocRd_iff (bs := L), inWords_append, or_assoc]

/-- The ghost state of a claim, in the terms that no mode changes. -/
theorem OSim.state {md : OnceMode} {g st : MachineState} {bs : List (BitVec 64 × Nat)} (h : OSim O F S tb R W m md g st bs) :
    ∃ σ, GInv S tb R W O.B m σ g.data.dmem ∧ LiveApart σ g.data.dmem ∧ σ.live.Perm (bs ++ md.blocks F) := by
  obtain ⟨σ, hi, hla, hp⟩ := h.sim.own
  exact ⟨σ, OnceCell.ginv_mode.mp hi, hla, hp⟩

/-- **The published value comes** (`Came`), from the machine's memory at `st'` where the claim sees it, the claim's own bytes as before off the stack bytes `Y`. -/
theorem OSim.came (hO : O.Ok S R W m) {g st st' : MachineState} {bs hs : List (BitVec 64 × Nat)} {Y : BitVec 64 → Prop} (h : OSim O F S tb R W m .closed g st bs)
    (hb : O.Built hs st'.data.dmem) (hv : SeenOk O S (RdF R F) W m bs hs st'.data.dmem)
    (he : ∀ q, AllocRd S (RdF R F) W m bs q → ¬ Y q → st'.data.dmem.get? q = st.data.dmem.get? q)
    (hm : ∀ q, AllocRd S (RdF R F) W m bs q → (st'.data.dmem.get? q).isSome) :
    ∃ d', Came O S tb R W m Y g.data.dmem d' hs ∧ OSim O F S tb R W m (.seen hs) ⟨{ st'.data with dmem := d' }, st'.pc⟩ st' bs := by
  obtain ⟨σ, hi, hla, hp⟩ := h.state
  have hp : σ.live.Perm (bs ++ F) := hp
  have base_hole : ∀ q, GBase S R W O.B m q → ¬ InHole q := fun q hq hh ↦ ((hi.own q).mp (hi.hole q hh)).1 hq
  have rdF : ∀ q, AllocRd S (RdF R F) W m bs q ↔ AllocRd S R W m [] q ∨ InWords σ.live q := fun q ↦ by
    rw [show AllocRd S (RdF R F) W m bs q ↔ _ from allocRd_shared, allocRd_iff]
    exact or_congr .rfl ⟨fun h ↦ h.perm hp.symm, fun h ↦ h.perm hp⟩
  obtain ⟨hbp, hbb⟩ := hO.blocks _ hb.2.2
  rw [hb.2.1] at hbp hbb
  have offA : ∀ q, InWords hs q → ¬ O.A q := fun q hq ↦ hO.apart _ hb.2.2 q (hb.2.1.symm ▸ hq)
  have hs_base : ∀ q, InWords hs q → ¬ GBase S R W O.B m q := by
    rintro q hq (h' | ⟨l, hl, h'⟩ | h')
    · exact hv.off q hq ((rdF q).mpr (.inl h'))
    · obtain ⟨b, hb', hq'⟩ := hq
      obtain ⟨i, hi', rfl⟩ := range_idx h'
      exact hv.got b hb' l hl i hi' hq'
    · exact h'.elim (offA q hq) (hv.other q hq)
  have hs_live : ∀ q, InWords hs q → ¬ InWords σ.live q := fun q hq h' ↦ hv.off q hq ((rdF q).mpr (.inr h'))
  obtain ⟨d', σ', hs', hi', hla', hL, h1, -, h3, h4⟩ := reghost (tb := tb) (S := S) (R' := O.Rg (.seen hs) R) (W' := O.Wr (.seen hs) W) (X' := O.Held (.seen hs))
    (m := m) (d := g.data.dmem) (st' := st') (bs' := bs ++ OnceMode.blocks F (.seen hs)) (L' := σ.live ++ hs)
    (by rw [OnceMode.blocks, ← List.append_assoc]; exact hp.append_right hs) h.sim.full
    (fun q hq ↦ base_hole q (OnceCell.base_mode.mp hq))
    (fun q hq ↦ by
      rw [OnceMode.blocks, ← List.append_assoc, inWords_append] at hq
      rw [OnceCell.base_mode]
      rcases hq with hq | hq
      · have := hq.perm hp.symm
        exact ⟨fun hh ↦ ((hi.own q).mp (hi.hole q hh)).2 this, fun h' ↦ hi.base q h' this⟩
      · exact ⟨hv.hole q hq, hs_base q hq⟩)
    (fun q hq ↦ by
      rcases OnceCell.rd_seen.mp hq with hq | hq
      · rw [OnceMode.blocks, ← List.append_assoc, allocRd_append] at hq
        exact hq.elim (fun hq ↦ hm q (allocRd_shared.mpr hq)) (hv.mapped q)
      · exact hv.cell q hq)
    (List.pairwise_append.mpr ⟨hla.2.1, hbp, fun b hb' b' hb'' ↦ by
      have e1 := (hla.2.2 b hb').2
      have e2 := hbb b' hb''
      exact apart_of (Nat.le_of_lt e1.2.2.2.2) (Nat.le_of_lt e2.2.2.2.2) e1.2.2.2.1 e2.2.2.2.1 fun q hq hq' ↦ hs_live q ⟨b', hb'', hq'⟩ ⟨b, hb', hq⟩⟩)
    fun b hb' ↦ (List.mem_append.mp hb').elim (fun hb' ↦ (hla.2.2 b hb').2) (hbb b)
  have val : ∀ q, O.Val hs q → d'.get? q = st'.data.dmem.get? q := fun q hq ↦ h1 q (OnceCell.rd_seen.mpr (by
    rcases hq with hq | hq | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr hq)
    · exact .inl (allocRd_iff.mpr (.inr (inWords_append.mpr (.inr (inWords_append.mpr (.inr hq))))))))
  have hb' : O.ModeAt (.seen hs) d' := OnceCell.modeAt_congr hO.read (md := .seen hs) hb val
  refine ⟨d', ⟨hb', fun q hh hq hy ↦ ?_, h4, hv.got, σ, σ', hi, hla, OnceCell.ginv_mode.mp hi', hla', hL⟩, hs', hb'⟩
  by_cases hr : AllocRd S (O.Rg (.seen hs) R) (O.Wr (.seen hs) W) m (bs ++ OnceMode.blocks F (.seen hs)) q
  · have hr' : AllocRd S (RdF R F) W m bs q := by
      rcases OnceCell.rd_seen.mp hr with hr' | hr'
      · rw [OnceMode.blocks, ← List.append_assoc, allocRd_append] at hr'
        exact allocRd_shared.mpr (hr'.resolve_right fun h' ↦ hq (.inr (.inr h')))
      · exact absurd (hr'.imp_right .inl) hq
    rw [h1 q hr, he q hr' hy]
    exact h.own_rd hr'
  · exact h3 q hh hr

/-- **The initializer's entry**, from the machine's (`OnceBegun`). -/
theorem OSim.begun (hO : O.Ok S R W m) {S' : Nat} {f : Int64} {g st st1 : MachineState} {o : OnceRun} {bs : List (BitVec 64 × Nat)}
    (h : OSim O F S tb R W m .closed g st bs) (hb : OnceBegun O S S' (RdF R F) W m bs f o st st1) :
    ∃ d1, GBegun O S' f g ⟨{ st1.data with dmem := d1 }, st1.pc⟩ ∧ OSim O F S tb R W m (.run o) ⟨{ st1.data with dmem := d1 }, st1.pc⟩ st1 bs := by
  obtain ⟨σ, hi, hla, hp⟩ := h.state
  have hp : σ.live.Perm (bs ++ F) := hp
  have rd1 : ∀ q, AllocRd S (O.Rg (.run o) R) (O.Wr (.run o) W) m (bs ++ F) q → AllocRd S (RdF R F) W m bs q ∨ O.V q := fun q hq ↦
    (OnceCell.rd_open.mp hq).imp_left allocRd_shared.mpr
  obtain ⟨d1, σ1, hs1, -, -, -, h1, h2, h3, h4⟩ := reghost (tb := tb) (S := S) (R' := O.Rg (.run o) R) (W' := O.Wr (.run o) W) (X' := O.Held (.run o)) (m := m)
    (d := g.data.dmem) (st' := st1) hp h.sim.full (fun q hq hh ↦ ((hi.own q).mp (hi.hole q hh)).1 (OnceCell.base_mode.mp hq))
    (fun q hq ↦ ⟨fun hh ↦ ((hi.own q).mp (hi.hole q hh)).2 (hq.perm hp.symm), fun hq' ↦ hi.base q (OnceCell.base_mode.mp hq') (hq.perm hp.symm)⟩)
    (fun q hq ↦ by
      rw [hb.agree q (rd1 q hq)]
      exact hb.mapped q (rd1 q hq)) hla.2.1 fun b hb ↦ (hla.2.2 b hb).2
  have hreg : ∀ d, ({ st1.data with dmem := d } : MachineData) = { o.m1 with dmem := d } := fun d ↦ by rw [hb.regs]
  have hrsp : rspOf st.data = rspOf g.data := by rw [h.sim.data]; rfl
  have hsi : reg st.data .rsi = reg g.data .rsi := by rw [h.sim.data]
  refine ⟨d1, ⟨hb.pc, ?_, ?_, ?_, ?_, ?_, fun q hf hV ↦ ?_, h4⟩, hs1, fun hw ↦ ?_⟩
  · obtain ⟨j, hj, hr⟩ := hb.rsp
    refine ⟨j, hj, ?_⟩
    rw [← hrsp, ← hr]
    show rspOf ({ st1.data with dmem := d1 } : MachineData) = _
    rw [hreg]; rfl
  · show (rspOf ({ st1.data with dmem := d1 } : MachineData)).toNat % 16 = 8
    rw [hreg]; exact hb.align
  · show reg ({ st1.data with dmem := d1 } : MachineData) .rdi = _
    rw [hreg, ← hsi]; exact hb.rdi
  · show ({ st1.data with dmem := d1 } : MachineData).df = false
    rw [hreg]; exact hb.df
  · show StackOk ({ st1.data with dmem := d1 } : MachineData) S'
    rw [hreg]; exact ⟨hb.stack.1, hb.stack.2.1, fun i _ ↦ h4 _⟩
  · show d1.get? q = _
    by_cases hh : InHole q
    · rw [h2 q hh, hi.marks q hh]
    · by_cases hr : AllocRd S (O.Rg (.run o) R) (O.Wr (.run o) W) m (bs ++ F) q
      · have hr' := (rd1 q hr).resolve_right hV
        rw [h1 q hr, hb.agree q (.inl hr'), hb.mem q hr' (by unfold onceFrameAt; rw [hrsp]; exact hf)]
        exact h.own_rd hr'
      · exact h3 q hh hr
  · refine h.mode (LocalJob.wordAt_congr hw fun i hi' ↦ ?_)
    have hq : InRange O.a 4 (O.a + BitVec.ofNat 64 i) := inRange_at _ hi'
    refine (h3 _ (hO.hole _ (.inl hq)) fun hr ↦ ?_).symm
    rcases OnceCell.rd_open.mp hr with hr | hr
    · rcases allocRd_iff.mp hr with hr | hr
      · exact hO.off _ hr (.inl hq)
      · exact hi.base _ (.inr (.inr (.inl (.inl hq)))) (hr.perm hp.symm)
    · exact hO.word _ hq hr

/-- **The initializer's return in the machine** (`OnceRet`), from the ghost run's. -/
theorem OSim.ret (hO : O.Ok S R W m) {rt : Runtime} {S' : Nat} {f : Int64} {g st st1 g1 g2 st2 : MachineState} {o : OnceRun} {bs bs2 hs : List (BitVec 64 × Nat)}
    (h : OSim O F S tb R W m .closed g st bs) (hE : GEntry O rt S S' R W m f g) (hb : OnceBegun O S S' (RdF R F) W m bs f o st st1)
    (h1 : OSim O F S tb R W m (.run o) g1 st1 bs) (h2 : OSim O F S tb R W m (.run o) g2 st2 bs2) (hr : GRet O F S tb R W m g g1 g2 hs) :
    OnceRet O rt S m bs2 hs o st2 := by
  have hrsp : rspOf st.data = rspOf g.data := by rw [h.sim.data]; rfl
  have reg1 : ∀ r, g1.data.regs.get64 r = o.m1.regs.get64 r := fun r ↦ by
    have e1 : st1.data.regs = g1.data.regs := by rw [h1.sim.data]
    have e2 : st1.data.regs = o.m1.regs := by rw [hb.regs]
    rw [← e1, e2]
  have reg2 : ∀ r, st2.data.regs.get64 r = g2.data.regs.get64 r := fun r ↦ by rw [h2.sim.data]
  have r1 : rspOf g1.data = rspOf o.m1 := reg1 .rsp
  obtain ⟨j, hj, hrj⟩ := hb.rsp
  have hn1 := hE.stack.1
  have hn2 := hE.stack.2.1
  have rN : (rspOf o.m1).toNat = (rspOf g.data).toNat - j := by rw [hrj, hrsp, subNat (by omega)]
  -- The bytes from the closure's stack to the entry's return address are the claim's stack, as `o.m1` has them.
  have stk : ∀ L q, (rspOf g.data).toNat - j - S' ≤ q.toNat ∧ q.toNat < (rspOf g.data).toNat + 8 → AllocRd S (RdF R F) W m L q := fun L q hq ↦
    .inr (.inr (.inl (hE.sub q ((scratchRet_nat hE.stack).mpr ⟨by omega, hq.2⟩))))
  have at1 : ∀ q, (rspOf g.data).toNat - j - S' ≤ q.toNat ∧ q.toNat < (rspOf g.data).toNat + 8 → g1.data.dmem.get? q = o.m1.dmem.get? q := fun q hq ↦
    (h1.own_rd (stk bs q hq)).symm.trans (hb.agree q (.inl (stk bs q hq)))
  obtain ⟨σ2, hi2, hla2, hp2⟩ := h2.state
  have hp2 : σ2.live.Perm (bs2 ++ F) := hp2
  have mine : ∀ b ∈ hs, b ∈ bs2 := fun b hb' ↦ (List.mem_append.mp (hp2.mem_iff.mp (hr.mine σ2 hi2 hla2 b hb').1)).resolve_right (hr.mine σ2 hi2 hla2 b hb').2
  have hret : retOf g1.data = retOf o.m1 := by
    have : retOf { o.m1 with dmem := g1.data.dmem } = retOf o.m1 := retOf_rd hb.stack fun q hq ↦ at1 q (by
      rw [scratchRet_nat hb.stack, rN] at hq
      omega)
    rw [← this]
    unfold retOf
    rw [r1]; rfl
  obtain ⟨e1, e2⟩ := hO.read g2.data.dmem st2.data.dmem fun q hq ↦ h2.sim.rd q (OnceCell.rd_open.mpr (hq.symm.imp_left fun hq ↦ by
    rw [hr.blocks] at hq
    exact allocRd_iff.mpr (.inr (hq.imp fun b hb' ↦ ⟨List.mem_append_left _ (mine b hb'.1), hb'.2⟩))))
  refine ⟨hb.size ▸ hE.budget, h2.sim.pc.trans (hr.pc.trans hret), ?_, fun r hr' ↦ ?_, ?_, fun q hq ↦ ?_, fun q hq ↦ hE.sub q ?_, e1.trans hr.blocks, e2 hr.value, mine⟩
  · rw [← r1, ← hr.rsp]; exact reg2 .rsp
  · rw [reg2, hr.regs r hr', reg1]
  · rw [h2.sim.data]; exact hr.df
  · have hq' : InRange (rspOf g1.data) ((rspOf g.data - rspOf g1.data).toNat + 8) q := by rw [r1, ← hrsp, ← hb.entry]; exact hq
    have hw : (rspOf g.data - rspOf g1.data).toNat = j := by
      have hlt : j < 2 ^ 64 := by unfold onceFrame at hj; omega
      have e : ∀ a x : BitVec 64, a - (a - x) = x := fun a x ↦ by bv_omega
      rw [r1, hrj, hrsp, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hq2 := hq'
    rw [hw, r1, inRange_nat (by rw [rN]; omega), rN] at hq2
    have hs' : (rspOf g.data).toNat - j - S' ≤ q.toNat ∧ q.toNat < (rspOf g.data).toNat + 8 := by omega
    exact (h2.own_rd (stk bs2 q hs')).trans ((hr.frame q hq').trans (at1 q hs'))
  · rw [hb.entry, hb.size] at hq
    unfold scratchRet at hq ⊢
    rwa [hrsp] at hq

/-- **The publication**, from the machine's (`OncePub`). -/
theorem OSim.pub (hO : O.Ok S R W m) {rt : Runtime} {S' : Nat} {f : Int64} {g st st1 g1 g2 st2 st3 : MachineState} {o : OnceRun}
    {bs bs2 hs : List (BitVec 64 × Nat)} (h : OSim O F S tb R W m .closed g st bs) (hE : GEntry O rt S S' R W m f g)
    (hb : OnceBegun O S S' (RdF R F) W m bs f o st st1) (h2 : OSim O F S tb R W m (.run o) g2 st2 bs2) (hr : GRet O F S tb R W m g g1 g2 hs)
    (hq : OncePub O S (RdF R F) W m bs2 hs o st2 st3) :
    ∃ d3, GPub O S' g g2 ⟨{ st3.data with dmem := d3 }, st3.pc⟩ hs ∧
      OSim O F S tb R W m (.seen hs) ⟨{ st3.data with dmem := d3 }, st3.pc⟩ st3 (bs2.filter fun b ↦ decide (b ∉ hs)) := by
  obtain ⟨σ, hi, hla, hp⟩ := h2.state
  have hp : σ.live.Perm (bs2 ++ F) := hp
  have mine : ∀ b ∈ hs, b ∈ bs2 := fun b hb' ↦ (List.mem_append.mp (hp.mem_iff.mp (hr.mine σ hi hla b hb').1)).resolve_right (hr.mine σ hi hla b hb').2
  -- The claim's blocks are those that it keeps and the value's.
  have split : bs2.Perm (bs2.filter (fun b ↦ decide (b ∉ hs)) ++ hs) := by
    have nd2 : bs2.Nodup := (List.nodup_append.mp (hp.nodup_iff.mp (live_nodup hla))).1
    obtain ⟨hbp, hbb⟩ := hO.blocks _ hq.built.2.2
    rw [hq.built.2.1] at hbp hbb
    have ndh : hs.Nodup := List.Pairwise.imp_of_mem (R := fun b b' : BitVec 64 × Nat ↦ Apart b.1 b.2 b'.1 b'.2) (S := (· ≠ ·))
      (fun {b b'} hb' _ ha he ↦ apart_self (hbb b hb').2.2.2.1 (by subst he; exact ha)) hbp
    refine (List.perm_ext_iff_of_nodup nd2 (List.nodup_append.mpr ⟨nd2.filter _, ndh, fun a ha b hb' e ↦ ?_⟩)).mpr fun b ↦ ?_
    · exact of_decide_eq_true (List.mem_filter.mp ha).2 (e ▸ hb')
    · rw [List.mem_append, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h' ↦ (Classical.em (b ∈ hs)).elim .inr fun hn ↦ .inl ⟨h', hn⟩, fun h' ↦ h'.elim (·.1) (mine b)⟩
  have hp3 : σ.live.Perm (bs2.filter (fun b ↦ decide (b ∉ hs)) ++ OnceMode.blocks F (.seen hs)) := by
    rw [OnceMode.blocks]
    refine hp.trans ((split.append_right F).trans ?_)
    rw [List.append_assoc]
    exact List.perm_append_comm.append_left _
  have rd3 : ∀ q, AllocRd S (O.Rg (.seen hs) R) (O.Wr (.seen hs) W) m (bs2.filter (fun b ↦ decide (b ∉ hs)) ++ OnceMode.blocks F (.seen hs)) q →
      ¬ InRange O.a 4 q → AllocRd S (RdF R F) W m bs2 q ∨ O.V q := fun q hq' hw ↦ by
    rcases OnceCell.rd_seen.mp hq' with hq' | hq' | hq'
    · exact .inl (allocRd_shared.mpr (allocRd_iff.mpr ((allocRd_iff.mp hq').imp_right fun h' ↦ (h'.perm hp3.symm).perm hp)))
    · exact absurd hq' hw
    · exact .inr hq'
  obtain ⟨d3, σ3, hs3, -, -, -, h1, h2', h3, h4⟩ := reghost (tb := tb) (S := S) (R' := O.Rg (.seen hs) R) (W' := O.Wr (.seen hs) W) (X' := O.Held (.seen hs)) (m := m)
    (d := g2.data.dmem) (st' := st3) hp3 h2.sim.full (fun q hq hh ↦ ((hi.own q).mp (hi.hole q hh)).1 (OnceCell.base_mode.mp hq))
    (fun q hq ↦ ⟨fun hh ↦ ((hi.own q).mp (hi.hole q hh)).2 (hq.perm hp3.symm), fun hq' ↦ hi.base q (OnceCell.base_mode.mp hq') (hq.perm hp3.symm)⟩)
    (fun q hq' ↦ by
      by_cases hw : InRange O.a 4 q
      · obtain ⟨i, hi', rfl⟩ := range_idx hw
        exact hq.built.1.1 i hi'
      · have hq2 := rd3 q hq' hw
        refine hq.mapped q hq2 ?_
        rw [h2.sim.rd q (OnceCell.rd_open.mpr (hq2.imp_left allocRd_shared.mp))]
        exact h2.sim.full q) hla.2.1 fun b hb' ↦ (hla.2.2 b hb').2
  have val : ∀ q, O.Val hs q → d3.get? q = st3.data.dmem.get? q := fun q hq ↦ h1 q (OnceCell.rd_seen.mpr (by
    rcases hq with hq | hq | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr hq)
    · exact .inl (allocRd_iff.mpr (.inr (inWords_append.mpr (.inr (inWords_append.mpr (.inr hq))))))))
  have hb' : O.ModeAt (.seen hs) d3 := OnceCell.modeAt_congr hO.read (md := .seen hs) hq.built val
  have em : o.m = { g.data with dmem := st.data.dmem } := by rw [hb.entry]; exact h.sim.data
  refine ⟨d3, ⟨?_, ?_, fun r hr' ↦ ?_, hq.df, hb', fun q hw hs' ↦ ?_, h4⟩, hs3, hb'⟩
  · refine hq.pc.trans ?_
    rw [em]
    exact retOf_rd hE.stack fun q hq' ↦ h.own_rd (.inr (.inr (.inl (hE.sub q hq'))))
  · refine (hq.rsp : _).trans ?_
    rw [em]; rfl
  · refine (hq.regs r hr').trans ?_
    rw [em]
  · show d3.get? q = _
    by_cases hh : InHole q
    · rw [h2' q hh, hi.marks q hh]
    · by_cases hr' : AllocRd S (O.Rg (.seen hs) R) (O.Wr (.seen hs) W) m (bs2.filter (fun b ↦ decide (b ∉ hs)) ++ OnceMode.blocks F (.seen hs)) q
      · have hq2 := rd3 q hr' hw
        rw [h1 q hr', hq.mem q hq2 (by rw [em, hb.size]; exact hs')]
        exact h2.sim.rd q (OnceCell.rd_open.mpr (hq2.imp_left allocRd_shared.mp))
      · exact h3 q hh hr'

end

public section
variable [Host] {O : OnceCell} {F : List (BitVec 64 × Nat)} {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData}
  {stop : MachineState → Prop}

/-- A failed allocation is one in each state with the same PC and RDI. -/
theorem AbortStop.of_eq {s st : MachineState} (hpc : st.pc = s.pc) (hr : reg st.data .rdi = reg s.data .rdi) (h : AbortStop s) : AbortStop st := by
  unfold AbortStop at h ⊢
  rw [hpc, hr]
  exact h

/-- **A claim's ghost run that uses the cell is its walk in the machine** (see the module's docstring). -/
theorem once_go (hO : O.Ok S R W m) (hst : ∀ st, AtAllocFailure st → AbortStop st → stop st) {Q : MachineState → Prop} {g : MachineState}
    (h : Eventually (OnceStep O F rt S tb R W m) Q g) : ∀ (bs : List (BitVec 64 × Nat)) (md : OnceMode) (st : MachineState), md.open? = none →
      OSim O F S tb R W m md g st bs → ∃ k, OnceGo O rt S tb (RdF R F) W m stop (OEnds S tb O F R W m Q) k bs md st := by
  have hE : ∀ bs st d', OEnds S tb O F R W m Q bs st → (∀ q, AllocRd S (RdF R F) W m bs q → d'.get? q = st.data.dmem.get? q) →
      OEnds S tb O F R W m Q bs ⟨{ st.data with dmem := d' }, st.pc⟩ := fun bs st d' ⟨g, hq, h1, h2, h3, h4⟩ hd ↦
    ⟨g, hq, by show ({ st.data with dmem := d' } : MachineData) = { g.data with dmem := d' }; rw [h1], h2, fun q hq ↦ (hd q hq).trans (h3 q hq), h4⟩
  induction h with
  | done g hq =>
    refine fun bs md st hc hs ↦ ⟨0, ?_⟩
    rw [OnceGo]
    obtain ⟨σ, hi, hla, hp⟩ := hs.state
    exact .done _ (.inr ⟨.refl _, hc, g, hq, hs.sim.data, hs.sim.pc, fun q hq ↦ hs.own_rd hq, md, σ, hc, hs.mode, hi, hla, hp⟩)
  | step g mid hstep _ ih =>
    intro bs md st hc hs
    -- A number of segment ends for all states at once.
    have all : ∀ (α : Type) (hB : Bdd α) (P : α → Prop) (φ : α → List (BitVec 64 × Nat) × OnceMode × MachineState),
        (∀ a, P a → ∃ k, OnceGo O rt S tb (RdF R F) W m stop (OEnds S tb O F R W m Q) k (φ a).1 (φ a).2.1 (φ a).2.2) →
        ∃ K, ∀ a, P a → OnceGo O rt S tb (RdF R F) W m stop (OEnds S tb O F R W m Q) K (φ a).1 (φ a).2.1 (φ a).2.2 := fun α hB P φ hk ↦
      hB (fun a k ↦ P a → OnceGo O rt S tb (RdF R F) W m stop (OEnds S tb O F R W m Q) k (φ a).1 (φ a).2.1 (φ a).2.2)
        (fun a k j h h' ↦ .more hE j k _ _ _ (h h')) fun a ↦ by
          by_cases h' : P a
          · exact (hk a h').imp fun _ h _ ↦ h
          · exact ⟨0, fun h ↦ absurd h h'⟩
    cases hstep with
    | never h =>
      obtain ⟨σ, hi, hla, hp⟩ := hs.state
      exact absurd ⟨hc, hs.mode, σ, hi, .of_live hla, bs, hp⟩ (h md)
    | own hc' hm step =>
      obtain rfl := O.mode_eq hs.mode hm hc hc'
      exact once_run hO hE (.step _ _ step fun g' h ↦ .done _ h) (fun g' bs' st' hq hs' ↦ ih g' hq bs' _ st' hc hs') bs st hs
    | load closed at_ step =>
      obtain rfl := O.closed_of hs.mode hc closed
      obtain ⟨σ, hi, hla, hp⟩ := hs.state
      obtain ⟨K1, hK1⟩ := all MachineState state_bdd (fun a ↦ ∃ g', mid g' ∧ OSim O F S tb R W m .closed g' a bs) (fun a ↦ (bs, .closed, a))
        fun a ⟨g', h1, h2⟩ ↦ ih g' h1 bs _ a rfl h2
      obtain ⟨K2, hK2⟩ := all MachineState state_bdd (fun a ↦ ∃ g', mid g' ∧ OSim O F S tb R W m (.seen (O.H a.data.dmem)) g' a bs)
        (fun a ↦ (bs, .seen (O.H a.data.dmem), a)) fun a ⟨g', h1, h2⟩ ↦ ih g' h1 bs _ a rfl h2
      have est : st = ⟨{ g.data with dmem := st.data.dmem }, g.pc⟩ :=
        (show ∀ (s : MachineState) d p, s.data = d → s.pc = p → s = ⟨d, p⟩ by rintro ⟨_, _⟩ _ _ rfl rfl; rfl) st _ _ hs.sim.data hs.sim.pc
      have rd : ∀ q, AllocRd S (RdF R F) W m bs q → st.data.dmem.get? q = g.data.dmem.get? q := fun q hq ↦ hs.own_rd hq
      have offw : ∀ q, AllocRd S (RdF R F) W m bs q → ¬ InRange O.a 4 q := fun q hq hw ↦ (allocRd_iff.mp (allocRd_shared.mp hq)).elim (fun h ↦ hO.off q h (.inl hw))
        fun h ↦ hi.base q (.inr (.inr (.inl (.inl hw)))) (h.perm hp.symm)
      have grd : ∀ q, GRd S R W m g.data.dmem q → AllocRd S (RdF R F) W m bs q := fun q hq ↦ allocRd_shared.mpr (allocRd_iff.mpr (hq.imp_right fun h ↦ (hi.marked.mp h).perm hp))
      refine ⟨K1 + K2 + 1, ?_⟩
      rw [OnceGo]
      refine .done _ (.inr ⟨.refl _, .cell (.load ?_ fun hA ↦ ?_)⟩)
      · obtain ⟨k, i, sz, h1, h2, h3, a, ha, hf⟩ := at_
        refine ⟨k, i, sz, h1, h2, h3.trans hs.sim.pc.symm, a, ha, ?_⟩
        rw [hs.sim.data]
        exact hf
      classical
      obtain ⟨dv, hdv⟩ := exists_mem fun q ↦ if InRange O.a 4 q then st.data.dmem.get? q else g.data.dmem.get? q
      have v1 : ∀ q, InRange O.a 4 q → dv.get? q = st.data.dmem.get? q := fun q hq ↦ by rw [hdv, ite_eq_left hq]
      have v2 : ∀ q, ¬ InRange O.a 4 q → dv.get? q = g.data.dmem.get? q := fun q hq ↦ by rw [hdv, ite_eq_right hq]
      have v3 : ∀ q, AllocRd S (RdF R F) W m bs q ∨ InRange O.a 4 q → st.data.dmem.get? q = dv.get? q := fun q hq ↦ hq.elim
        (fun h ↦ (rd q h).trans (v2 q (offw q h)).symm) fun h ↦ (v1 q h).symm
      have hstep := step dv v2 fun q ↦ by
        by_cases hw : InRange O.a 4 q
        · rw [v1 q hw]; exact hA q (.inl hw)
        · rw [v2 q hw]; exact hs.sim.full q
      have hf : MemPair (fun q ↦ GRd S R W m g.data.dmem q ∨ InRange O.a 4 q) (GWr S W F m g.data.dmem) (fun q ↦ AllocRd S (RdF R F) W m bs q ∨ InRange O.a 4 q)
          (AllocWr S W m bs) dv st.data.dmem dv st.data.dmem := .init (fun q hq _ ↦ hq.imp_left (grd q))
        (fun q hq _ ↦ hq.2.imp_right (Or.imp_right fun h ↦ (inWords_append.mp ((hi.marked.mp h.1).perm hp)).resolve_right h.2)) v3 fun q hq hm ↦ by
          rw [v3 q (.inl (allocWr_rd hq))]; exact hm
      have r := (congrArg (fun s ↦ step1Acc (fun q ↦ AllocRd S (RdF R F) W m bs q ∨ InRange O.a 4 q) (AllocWr S W m bs) Host.exe s _) est).mpr (step1Acc_ghost (m := { g.data with dmem := dv }) (pc := g.pc) hf hstep)
      refine allIn_mono (fun _ h ↦ h) (fun _ h ↦ h) (fun st' ⟨d₁, hf', hd, h1, h2⟩ ↦ ?_) _ (step1Acc_iff.mp r)
      replace hd : d₁ = dv := hd
      subst hd
      have same : st'.data.dmem = st.data.dmem := mem_ext fun q ↦ by
        by_cases hw : AllocWr S W m bs q
        · exact (hf'.rd q (.inl (allocWr_rd hw))).trans (v3 q (.inl (allocWr_rd hw))).symm
        · exact (hf'.out q hw).2
      have word : ∀ v, WordAt st.data.dmem O.a 4 v → WordAt d₁ O.a 4 v := fun v hv ↦ LocalJob.wordAt_congr hv fun i hi' ↦ v1 _ (inRange_at _ hi')
      refine ⟨same, fun v hv hw d' hd' ↦ ?_, fun hs0 hb d' hd' hb' hseen ↦ ?_⟩
      · exact .more hE K2 K1 _ _ _ (hK1 ⟨{ st'.data with dmem := d' }, st'.pc⟩ ⟨_, h1 v hv (word v hw), ⟨rfl, rfl, fun q hq ↦
          by
            have hq' := (OnceCell.rd_ghost (md := .closed) (R := R) (F := F)).mpr hq
            have hq'' : AllocRd S (RdF R F) W m bs q := by
              simpa only [AllocRd, OnceCell.Rd, OnceCell.Wr, OnceMode.open?, Option.isSome, or_false, Bool.false_eq_true, false_and] using hq'
            exact (hd' q hq'').trans (rd q hq''), hs.sim.base, hs.sim.own⟩, hs.mode⟩)
      · obtain ⟨dd, hc', os⟩ := hs.came hO (st' := ⟨{ st'.data with dmem := d' }, st'.pc⟩) (Y := fun _ ↦ False) hb' hseen (fun q hq _ ↦ hd' q hq)
          fun q hq ↦ by
            show (d'.get? q).isSome
            rw [hd' q hq, rd q hq]; exact hs.sim.full q
        have e : O.H d' = hs0 := hb'.2.1
        have := hK2 ⟨{ st'.data with dmem := d' }, st'.pc⟩ ⟨_, h2 (word 0 hb.1) hs0 dd hc', by
          show OSim O F S tb R W m (.seen (O.H d')) _ _ bs
          rw [e]; exact os⟩
        rw [Nat.add_comm]
        refine .more hE K1 K2 _ _ _ ?_
        rw [← e]
        exact this
    | call closed entry begin done =>
      rename_i S' f
      obtain rfl := O.closed_of hs.mode hc closed
      obtain ⟨σ, hi, hla, hp⟩ := hs.state
      have rd : ∀ q, AllocRd S (RdF R F) W m bs q → st.data.dmem.get? q = g.data.dmem.get? q := fun q hq ↦ hs.own_rd hq
      have some' : ∀ q, AllocRd S (RdF R F) W m bs q → (st.data.dmem.get? q).isSome := fun q hq ↦ by rw [rd q hq]; exact hs.sim.full q
      have grd : ∀ q, GRd S R W m g.data.dmem q → AllocRd S (RdF R F) W m bs q := fun q hq ↦ allocRd_shared.mpr (allocRd_iff.mpr (hq.imp_right fun h ↦ (hi.marked.mp h).perm hp))
      have rg : ∀ r, reg st.data r = reg g.data r := fun r ↦ by rw [hs.sim.data]
      have hrsp : rspOf st.data = rspOf g.data := by rw [hs.sim.data]; rfl
      have hsr : ∀ q, scratchRet st.data (S' + onceFrame) q → scratchRet g.data (S' + onceFrame) q := fun q hq ↦ by
        unfold scratchRet at hq ⊢; rwa [hrsp] at hq
      have hen : OnceEntry O rt S S' (RdF R F) W m bs f st := by
        refine ⟨hs.sim.pc.trans entry.pc, entry.budget, ⟨by rw [hrsp]; exact entry.stack.1, by rw [hrsp]; exact entry.stack.2.1, fun i hi' ↦ ?_⟩,
          fun q hq ↦ entry.sub q (hsr q hq), by rw [hs.sim.data]; exact entry.df, by rw [hrsp]; exact entry.align, by rw [rg]; exact entry.cell, ?_,
          by rw [rg]; exact entry.vtNoWrap, fun q hq ↦ ?_⟩
        · exact some' _ (.inr (.inr (.inl (entry.sub _ (hsr _ (inRange_at _ hi'))))))
        · rw [rg]
          exact LocalJob.wordAt_congr entry.vt fun i hi' ↦ rd _ (grd _ (entry.vtOwn _ (inRange_at _ hi')).1)
        · rw [rg] at hq
          exact ⟨grd q (entry.vtOwn q hq).1, fun h ↦ (entry.vtOwn q hq).2 (hsr q h)⟩
      -- The initializer's run, then the publication.
      obtain ⟨K1, hK1⟩ := all (MachineState × MachineState) (state_bdd.prod state_bdd) (fun x ↦ OnceBegun O S S' (RdF R F) W m bs f ⟨S', st.data, x.1.data⟩ st x.2)
        (fun x ↦ (bs, .run ⟨S', st.data, x.1.data⟩, x.2)) fun x hb ↦ by
          obtain ⟨d1, gb, os1⟩ := hs.begun hO hb
          have b := begin _ gb
          rw [← O.wr_run (W := W) ⟨S', st.data, x.1.data⟩, ← O.rg_run (R := R) ⟨S', st.data, x.1.data⟩] at b
          refine once_run hO hE (md := .run ⟨S', st.data, x.1.data⟩) b (fun g2 bs2 st2 hq os2 ↦ ?_) bs x.2 os1
          rcases hq with ⟨⟨l, hl, he⟩, ha, -⟩ | ⟨hs', hr, hpub⟩
          · refine ⟨0, ?_⟩
            rw [OnceGo]
            exact .done _ (.inl (hst _ ⟨l, hl, os2.sim.pc.trans he⟩ (ha.of_eq os2.sim.pc (by rw [os2.sim.data]))))
          · obtain ⟨K3, hK3⟩ := all MachineState state_bdd (fun a ↦ OncePub O S (RdF R F) W m bs2 hs' ⟨S', st.data, x.1.data⟩ st2 a)
              (fun a ↦ (bs2.filter fun b ↦ decide (b ∉ hs'), .seen hs', a)) fun a ha ↦ by
                obtain ⟨d3, gp, os3⟩ := hs.pub hO entry hb os2 hr ha
                exact ih _ (hpub _ gp) _ _ _ rfl os3
            refine ⟨K3 + 1, ?_⟩
            rw [OnceGo]
            exact .done _ (.inr ⟨.refl _, .cell (.publish (hs.ret hO entry hb os1 os2 hr) hK3)⟩)
      -- Another claim's publication.
      obtain ⟨K2, hK2⟩ := all MachineState state_bdd (fun a ↦ CallBack S (S' + onceFrame) (RdF R F) W m bs (fun _ ↦ False) st a ∧
          O.Built (O.H a.data.dmem) a.data.dmem ∧ SeenOk O S (RdF R F) W m bs (O.H a.data.dmem) a.data.dmem)
        (fun a ↦ (bs, .seen (O.H a.data.dmem), a)) fun a ⟨cb, hb, hv⟩ ↦ by
          obtain ⟨d', hc', os⟩ := hs.came hO (st' := a) (Y := scratch g.data (S' + onceFrame)) hb hv
            (fun q hq hy ↦ cb.mem q hq (by unfold scratch at hy ⊢; rwa [hrsp]) id) fun q hq ↦ cb.mapped q hq (some' q hq)
          refine ih _ (done _ ⟨{ a.data with dmem := d' }, a.pc⟩ ⟨?_, ?_, fun r hr ↦ ?_, cb.df, hc'⟩) bs _ a rfl os
          · refine cb.pc.trans ?_
            rw [hs.sim.data]
            exact retOf_rd entry.stack fun q hq ↦ rd q (.inr (.inr (.inl (entry.sub q hq))))
          · exact cb.rsp.trans (by rw [hrsp])
          · exact (cb.regs r hr).trans (by rw [hs.sim.data])
      refine ⟨K1 + K2 + 1, ?_⟩
      rw [OnceGo]
      refine .done _ (.inr ⟨.refl _, .cell (.call hen (fun o st' hb ↦ ?_) fun hs0 st' cb hb hv ↦ ?_)⟩)
      · obtain ⟨oS, om, om1⟩ := o
        obtain rfl : oS = S' := hb.size
        obtain rfl : om = st.data := hb.entry
        exact .more hE K2 K1 _ _ _ (hK1 (⟨om1, 0⟩, st') hb)
      · obtain rfl : O.H st'.data.dmem = hs0 := hb.2.1
        rw [Nat.add_comm]
        exact .more hE K1 K2 _ _ _ (hK2 st' ⟨cb, hb, hv⟩)

end

#guard_axioms once_go

end ProverAsm.Runtime
