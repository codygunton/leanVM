module

public import ProverX64V3Clmul.Execute.ExecOnce.CallEnds
public import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughMid
import ProverAsm.Contract.Prove.RunSizes
import ProverAsm.Heavy

/-!
# What one given execution comes to from directive 23 of `cpu::prove` (x86-64)

`CallEnds` starts at the call of `cpu::prove`. **`After23`** starts at a given place `p` of the execution `r`, which is directive 23 with the published run: so the executor's states before it and what follows it are on one path. It says what comes first:

- `ends`: an end after `prove_execution`'s entry (`EndFrom`): the build's start, or `cpu::prove`'s return with 17 or 18; no listed stop is between 23 and it;
- `layoutStop`: a failed allocation in the call of `layout_of`; it is the first listed stop after 23, and no end is at or before it;
- `stopped`: the first listed stop after 23, with no end at or before it.

**`after_23`**: one of them holds from each state with `AtPublished` and `EntryAt` ahead (`MidOf`). The tail from `prove_execution`'s entry on is `end_from_entry`, as in `call_ends`.

**`TOPOLOGY`** (`cell`): it is set at the end's return with 17 or 18. If it is not, a return with it, or a listed stop, comes at a later place: the published run set it, and nothing is asked of it at the call of `cpu::prove`. No proof here excludes this second case. "No end" is
meant without `TOPOLOGY`: no return with 17 or 18 at all.

**Not said**: how `r` goes from 23 to `prove_execution`'s entry (`q`); from there on it is said outside the calls (`Own`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (ValidInput)
open ProverAsm.Model.End (HeapBlock EntryTypes ReplayFacts)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit (Trace)

@[expose] public section

/-- **An end at the place `e` after 23 at `p`**, by some entry of `prove_execution`, with nothing of what the caller adds. `tp`: as in `EndFrom`. -/
def EndAfter [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (Block : Type) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (H0 : BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData)
    (y : WalkState GPow) (es : List Emit) (P : Nat) (ebl kbl : List HeapBlock) (p e : Nat) (tp : Bool := false) : Prop :=
  ∃ q, p ≤ q ∧ PlainEnd r Block kp ke b tb off H0 x σ program bl m tp y es P ebl kbl q e

/-- **What the execution `r` comes to from its place `p`, directive 23 of `cpu::prove`**, for the run `y`, `es` published in `P` pages in the blocks `ebl`, `kbl`. The cases are at the top of the file. `Et`, `Ep`: the ends of the two setups that are listed stops. `X`, `Y`: as in `EndFrom`. -/
inductive After23 [ProverAsm.Model.End.Repr.CallShape] [Host] (r : Nat → MachineState) (Block : Type) (Et Ep : MachineState → Prop) (kp ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (H0 : BitVec 64 → Prop) (X : Nat → Nat → Prop)
    (Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop) (x : ProverAsm.Statement.Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData)
    (y : WalkState GPow) (es : List Emit) (P : Nat) (ebl kbl : List HeapBlock) (p : Nat) : Prop
  /-- **The first end, at `e`**, after `prove_execution`'s entry at `q`. -/
  | ends {q e : Nat} (order : p ≤ q) (end_ : EndFrom r Block kp ke b tb off H0 X Y x σ program bl m false y es P ebl kbl q e) (first : ∀ i < e, ¬ EndAfter r Block kp ke b tb off H0 x σ program bl m y es P ebl kbl p i) (clean : CleanTo r Et Ep b tb off p e)
      (cell : EndAfter r Block kp ke b tb off H0 x σ program bl m y es P ebl kbl p e true ∨ ∃ g, e ≤ g ∧ (EndAfter r Block kp ke b tb off H0 x σ program bl m y es P ebl kbl p g true ∨ ListedStop Et Ep b tb off (r g)))
  /-- **A failed allocation in the call of `layout_of`** at `z`, after 69 at `d`. -/
  | layoutStop {q d z : Nat} {σL : RtState} {HL : BitVec 64 → Prop} (order : p ≤ q) (at69 : EntryAt69 r Block kp ke b tb off x σ program bl m q d y es P ebl kbl σL HL) (after : d ≤ z) (stop : LayoutStop r b.rt (execStack b) ke (r d).data d z)
      (first : CleanTo r Et Ep b tb off p z) (before : ∀ i ≤ z, ¬ EndAfter r Block kp ke b tb off H0 x σ program bl m y es P ebl kbl p i)
  /-- **The first listed stop after 23, at `n`.** -/
  | stopped {n : Nat} (order : p ≤ n) (stop : ListedStop Et Ep b tb off (r n)) (first : CleanTo r Et Ep b tb off p n) (before : ∀ i ≤ n, ¬ EndAfter r Block kp ke b tb off H0 x σ program bl m y es P ebl kbl p i)

end

public section

variable [Host] {r : Nat → MachineState} {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {tb : BitVec 64} {off Sw So kp ke p P : Nat} {Block : Type}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {Hm : DataMem → BitVec 64 → Prop} {X : Nat → Nat → Prop} {Y : Nat → RtState → BitVec 64 → List (BitVec 64 × Nat) → BuildArgs → (BitVec 64 → Prop) → Prop} {Et Ep : MachineState → Prop}
  {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {m : MachineData} {m1 : ProverAsm.Model.Execute.Mem GPow} {y : WalkState GPow} {es : List Emit}

/-- **From 23 at the place `p` of the execution `r`**, for a valid input and a rate of 1 to 4. -/
theorem after_23 [ProverAsm.Model.End.Repr.CallShape] {tpr : Bool} (hPp : (serialExec (Block := Block) program y es).mem.pages ≤ P)
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks.
    (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution; the call of `cpu::prove` was at `m`.
    (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (htab : TablesBuilt m.dmem) (hser : SerialRun x program m1 y es)
    -- The run is published at `p`, and `prove_execution`'s entry follows.
    (h23 : ∃ σO HO, AtPublished kp b.rt (publishVocab tb off σ m m.dmem) bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σO HO (r p))
    (hgo : Eventually (step1 Host.exe) (fun st ↦ EntryAt b.rt tb off b.S (b.S - 1024) b.σ₀ σ b.m0 m (Hm m.dmem) x program bl x.rho (serialExec (Block := Block) program y es) (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl st tpr ∧
      TablesBuilt st.data.dmem) (r p))
    -- Where nothing is known of `TOPOLOGY` at `cpu::prove`'s return, a listed stop follows.
    (hcell : tpr = false → ∃ s, p ≤ s ∧ ListedStop Et Ep b tb off (r s))
    -- The statement's executor halts, or the run read a cell that is never written; and the replay of an execution.
    (hrd : (y.1.unwrittenReads ≠ #[] ∧ x.ReadsUnwritten ∧ ∃ pc ft, x.execution = .error (pc, ft)) ∨ (y.1.unwrittenReads = #[] ∧ ∃ ex, x.execution = .ok ex))
    (hrep : ∀ ex, x.execution = .ok ex → ∃ Rp : ReplayFacts x.prog x.input ex, ReplayParts x.prog x.input x.adv ex Rp.steps)
    -- What the caller does after each error return at the place `f`.
    (next17 : ∀ {f : Nat}, y.1.unwrittenReads ≠ #[] → x.ReadsUnwritten → CpuLateReturn (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m (r f) → X 17 f)
    (next18 : ∀ {f : Nat} {ex : LeanVM.Semantics.Execution x.prog}, y.1.unwrittenReads = #[] → x.execution = .ok ex → StackTooLarge Block program y es →
      CpuLateReturn (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m (r f) → X 18 f)
    -- What is known at the build's start at the place `z`.
    (start : ∀ {z : Nat} {σB : RtState} {pi : BitVec 64} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {M : BitVec 64 → Prop}, (r z).pc = Host.addrOf (ke + 118) → BuildKnown b tb off x σB pi hold a (r z).data →
      ReadyState σB tb (tb + addrOf workerIdDtpoffLabel) off M (r z).data.dmem → MemSafe proveImageAll σB M → Y z σB pi hold a M) :
    After23 r Block Et Ep kp ke b tb off (Hm m.dmem) X Y x σ program bl m y es P ebl kbl p := by
  have b1 := B.build
  have hS : execStack b = b.S - 3968 := rfl
  have hP : ProverX64V3Clmul.Shim.ProveExec.hF.P = 2936 := rfl
  have hb : execStack b + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8 = b.S - 1024 := by omega
  -- `prove_execution`'s entry
  obtain ⟨_, _, h23⟩ := h23
  obtain ⟨q, hpq, ⟨hpc, σ1, H1, he, hat, hkb, ha, hsz, hback⟩, -⟩ := hgo.along_trace hr hbase rfl
  have hpc : (r q).pc = Host.addrOf ke := hpc.trans (hke.label (j := 0) rfl)
  obtain ⟨mx, hq⟩ : ∃ mx, r q = ⟨mx, Host.addrOf ke⟩ := ⟨(r q).data, by rw [← hpc]⟩
  rw [hq] at he hat hkb ha hsz hback
  -- the sizes of the program and of the run
  obtain ⟨p1, p2, p3⟩ := prog_size hv A.made
  have hlog : program.decoded.prog.length.log2 ≤ 31 := by
    have h0 : program.decoded.prog.length ≠ 0 := by rw [p2]; exact Nat.ne_of_gt (Nat.two_pow_pos _)
    exact Nat.le_of_lt_succ ((Nat.log2_lt h0).2 (by omega))
  obtain ⟨hml, hrl⟩ := run_sizes hv A.made hser (Array.replicate program.decoded.prog.length 0) (Array.replicate (ProverAsm.Model.Segments.toExecution y).mem.len 0)
  have E0 := hsz hlog hml (hrl _ rfl)
  -- from an error's return the run comes to `cpu::prove`'s return with it
  have hafter : ∀ u, LateError (OwnBlocks σ (Hm m.dmem)) m b.rt (b.S - 1024) σ1 H1 (withPages (serialExec (Block := Block) program y es) P) ebl kbl mx u →
      Eventually (step1 Host.exe) (CpuLateReturn ((publishVocab tb off σ m m.dmem).topoIf tpr) b.rt b.S σ (Hm m.dmem) x program (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩ m) u := by
    rintro u ⟨k1, k2, err, σ', F, rbl, hL, -⟩
    have hE1 := he.1
    rw [← hb] at hE1
    have hfit : FitsLayout (lateCallees (serialExec (Block := Block) program y es) ⟨y.2.2.toList⟩) program (withPages (serialExec (Block := Block) program y es) P) mx := lateCallees_fits hE1
    exact (hback u k1 k2 (hL.shared E0.shared (fun c hc ↦ E0.apart c (List.mem_append_right _ hc)) (fun h ↦ h) (hL.late.model hfit x.prog x.input ⟨y.2.2.toList⟩ x.rho))).mono
      fun _ ⟨c1, c2, c3⟩ ↦ ⟨c1, c2, c3, hL.late.result hfit x ⟨y.2.2.toList⟩⟩
  -- the first end or listed stop
  have first : ∀ {n}, p ≤ n → (∀ k, k ≤ n → CleanTo r Et Ep b tb off p k → EndAfter r Block kp ke b tb off (Hm m.dmem) x σ program bl m y es P ebl kbl p k true ∨ ∃ g, k ≤ g ∧ (EndAfter r Block kp ke b tb off (Hm m.dmem) x σ program bl m y es P ebl kbl p g true ∨ ListedStop Et Ep b tb off (r g))) → (EndAfter r Block kp ke b tb off (Hm m.dmem) x σ program bl m y es P ebl kbl p n ∨ ListedStop Et Ep b tb off (r n)) →
      (CleanTo r Et Ep b tb off p n → (∀ i ≤ n, ¬ EndAfter r Block kp ke b tb off (Hm m.dmem) x σ program bl m y es P ebl kbl p i) → After23 r Block Et Ep kp ke b tb off (Hm m.dmem) X Y x σ program bl m y es P ebl kbl p) →
      After23 r Block Et Ep kp ke b tb off (Hm m.dmem) X Y x σ program bl m y es P ebl kbl p := fun {n} hn cell h last ↦ by
    obtain ⟨k, h1, h2, h3, h4⟩ := first_place (A := EndAfter r Block kp ke b tb off (Hm m.dmem) x σ program bl m y es P ebl kbl p) (B := fun k ↦ ListedStop Et Ep b tb off (r k)) hn h
    have early : ∀ i < k, ¬ EndAfter r Block kp ke b tb off (Hm m.dmem) x σ program bl m y es P ebl kbl p i := fun i hi ⟨q, hq, h⟩ ↦ (h4 i (hq.trans h.le) hi).1 ⟨q, hq, h⟩
    have clean : CleanTo r Et Ep b tb off p k := fun j hj hlt ↦ (h4 j hj hlt).2
    rcases h3 with ⟨q, hq, h3⟩ | ⟨h3, h5⟩
    · exact .ends hq (h3.fill next17 next18 start) early clean (cell k h2 clean)
    have before : ∀ i ≤ k, ¬ EndAfter r Block kp ke b tb off (Hm m.dmem) x σ program bl m y es P ebl kbl p i := fun i hi h ↦ (Nat.lt_or_eq_of_le hi).elim (fun hlt ↦ early i hlt h) fun e ↦ h5 (e ▸ h)
    rcases Nat.lt_or_eq_of_le h2 with - | rfl
    · exact .stopped h1 h3 clean before
    · exact last clean before
  rcases end_from_entry (tp := tpr) hPp hl hm hke hkp L E B hv hρ hr hbase A htab hser hq h23.nodup ha he hat E0 hkb hafter hrd hrep with ⟨e, h⟩ | ⟨d, z, σL, HL, h69, hdz, h⟩
  · refine first (hpq.trans h.le) (fun k hk clean ↦ ?_) (.inl ⟨q, hpq, h.plain⟩) fun _ h1 ↦ absurd ⟨q, hpq, h.plain⟩ (h1 e (Nat.le_refl _))
    cases tpr with
    | true =>
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · exact .inr ⟨e, Nat.le_of_lt hk, .inl ⟨q, hpq, h⟩⟩
      · exact .inl ⟨q, hpq, h⟩
    | false =>
      obtain ⟨s, hs, stop⟩ := hcell rfl
      exact .inr ⟨s, Nat.le_of_not_lt fun hlt ↦ clean s hs hlt stop, .inr stop⟩
  · have stop : ListedStop Et Ep b tb off (r z) := .inl (layoutStop_abort h)
    exact first (hpq.trans (h69.order.trans hdz)) (fun _ hk _ ↦ .inr ⟨z, hk, .inr stop⟩) (.inr stop) (.layoutStop hpq h69 hdz h)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.after_23
