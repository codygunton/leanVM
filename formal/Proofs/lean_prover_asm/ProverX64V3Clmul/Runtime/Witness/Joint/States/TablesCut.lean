import ProverX64V3Clmul.Runtime.Witness.Joint.States.TablesFacts

/-!
# `prove_execution` at its call of the table sumcheck, with two threads

**`tables_at_two`**: all clauses of `TablesAt` (`Shim/ProveJoin/Rows/Tables.lean`) hold together at one state, with a ready pool of two threads whose second worker is there. The process is that of `BodyState.lean` with the bytes of
`TablesCutBytes.lean`, on the input of `SmallInput.lean`. The library is `holeLib`, which is code on the host `host2`, with the prover's functions placed.

The bus's state and its bytes are those of the specification's run from the commitment's transcript (`TVals`). The callee's precondition (`TableCall`) comes from `BusTables.table_call`, which the proof of the stretch before uses too.

**What it does not show**: that a run of the prover comes to this state. The state is built.
-/

namespace ProverAsm.Witness.TablesCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Bus.Balance (BusForm)
open ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Model.OrchA.BusFollows (widthOf)
open ProverAsm.Contract.Bus.Callees (fieldOf_of_usizeAt)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.DropGlue (vecFree ptrOf arrayFree)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.EntryProve ProverAsm.Witness.BusCut
open ProverAsm.Witness.BusTwo hiding At
open ProverAsm.Witness.BusEntry (hdr HdrOk length_hdr length_w vecAt_of holdsAt_append es)
open ProverAsm.Witness.Commit (Ent w LayOk usizeAt_of noWrap_of)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.Grown hiding At
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverX64V3Clmul.Shim.ProveJoin.BusTables hiding fw
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

/-! ## The state -/

/-- The registers of the call. -/
def regsT : Reg64s := { rsp := 0x3FE488, rdi := 0x3FEB40, rsi := ⟨aIn⟩, rdx := ⟨uP 6⟩, rcx := 15, r8 := 0x3FE850, r14 := ⟨aIn⟩ }

/-- The transcript of the call, with the proof `pf`. -/
def psT (sp1 : Sponge) (pf : List UInt8) : PsArgs := ⟨sp1, pf, [], ⟨⟨0x100000#64, aPf⟩, ⟨0, 8⟩, []⟩⟩

theorem filterT : (restB.filter fun c ↦ c.1 = aQ ∨ c.1 = aZ) = [(aQ, 409600), (aZ, 384)] := by
  unfold restB
  rw [List.filter_append, filterD]
  decide +kernel

/-- The blocks that the opening takes. -/
def takT : List (BitVec 64 × Nat) := [(aPf, 0x100000), (aEv, 528), (aTb, 67584), (aNodes, 131040), (aCw, 917504), (aQ, 409600), (aZ, 384)]

theorem takT_ok : takT.Nodup ∧ (∀ c ∈ takT, c ∈ busB ∨ c ∈ takP) ∧ ∀ c ∈ busB, 0x11245990 ≤ c.1.toNat := by decide +kernel

/-- Of the bus's blocks the opening takes only the proof's. -/
theorem takT_bus : ∀ c ∈ busB, c ∈ takT → c = (aPf, 0x100000) := by decide +kernel

section
variable [Host] [End] {G C : Label → Nat} {σ : RtState} {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp sp1 : Sponge} {q : List K} {s : BusState} {xi : E} {bytes : List UInt8} {ret : Nat}

/-- The memory. -/
abbrev dmT (d : DataMem) (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (s : BusState) (xi : E) (sp1 : Sponge) (bytes : List UInt8) (ret : Nat) : DataMem :=
  dmB d W (restT W z ps q (argsE W ps sp) s xi ret sp1 (ps.proof ++ bytes))

/-- **The state**, on the values `V`. -/
structure Now (G C : Label → Nat) (σ : RtState) (d : DataMem) (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (s : BusState) (xi : E) (sp1 : Sponge) (bytes : List UInt8) (ret : Nat) : Prop where
  vals : TVals W z ps sp q s xi sp1 bytes
  proc : Proc G C σ d W sizesT ownT (restT W z ps q (argsE W ps sp) s xi ret sp1 (ps.proof ++ bytes))

variable (P : Now G C σ d W z ps sp q s xi sp1 bytes ret)
include P

local notation "dM" => dmT d W z ps sp q s xi sp1 bytes ret
local notation "mM" => mB regsT (dmT d W z ps sp q s xi sp1 bytes ret)
local notation "aM" => argsE W ps sp

theorem Now.inMem : InMem dM W z ps q := fun _ he ↦ P.proc.now.holds ((List.mem_append.1 he).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_left _ h))

theorem Now.inLive : InLive dM W := fun _ he ↦ P.proc.holds (List.mem_append_right _ (List.mem_append_left _ he))

theorem Now.inCall {e : Ent} (he : e ∈ callE ret sp1 (ps.proof ++ bytes)) : HoldsAt dM e.1 e.2.2 := P.proc.holds (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))

theorem Now.inBus : ∀ e ∈ busE aM s, HoldsAt dM e.1 e.2.2 := fun _ he ↦ P.proc.holds (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he))))

theorem Now.inInputs : ∀ e ∈ inputE aM s xi, HoldsAt dM e.1 e.2.2 := fun _ he ↦ P.proc.holds (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he))))

/-- The proof's length. -/
theorem Now.proof_le : (ps.proof ++ bytes).length ≤ 0x100000 := by
  rw [List.length_append, P.vals.base.proof, P.vals.len]
  decide +kernel

theorem Now.psPre : PsPre (held σ) (fA 960) (psT sp1 (ps.proof ++ bytes)) dM :=
  ps_in P.inMem (cap := 0x100000#64) (p := aPf) (fun _ he ↦ P.inCall (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))) (pad_at (P.inCall (e := (aPf, 0x100000, _)) (List.mem_cons_of_mem _ List.mem_cons_self))) P.vals.good.2 P.vals.good.1
    ⟨P.proof_le, by decide, by decide, by decide⟩ (P.proc.live.2 (.inl ((ownT_iff _).2 (.inr (by decide +kernel))))) (P.proc.mapped (by decide)) (P.proc.now.file.table _ ProverAsm.Witness.TwoState.rc_table).1

theorem Now.taken : takenLater restB (psT sp1 (ps.proof ++ bytes)).heap ⟨aEv, aTb, aNodes⟩ aQ aZ (mxC (dxC G C W)) mM = takT := by
  unfold takenLater
  rw [xf_eq, show (mM).dmem = dM from rfl, data_blocks P.inMem, filterT]
  rfl

theorem Now.live : LiveWords restB (takenLater restB (psT sp1 (ps.proof ++ bytes)).heap ⟨aEv, aTb, aNodes⟩ aQ aZ (mxC (dxC G C W)) mM) sInput W aM (mxC (dxC G C W)) (liveE dM) mM := by
  rw [P.taken]
  refine live_at P.vals.base P.inMem P.inLive rfl ⟨rfl, rfl⟩ (fun _ h ↦ List.mem_append_left _ h) ⟨takT_ok.1, fun c hc hx ↦ ?_⟩
  rcases takT_ok.2.1 c hc with h | h
  · have h1 := takT_ok.2.2 c h
    have h2 := (live_le P.inMem c hx).2
    omega
  · exact tak_off P.inMem c h hx

theorem Now.after {own : List (BitVec 64 × Nat)} (h1 : ∀ c ∈ ownD, c ∈ own) (h2 : ∀ c ∈ busB, c ∈ own) : AfterBus own 2 sInput W z (mxC (dxC G C W)) aM s aQ q ⟨aEv, aTb, aNodes⟩ aZ mM := by
  have V := P.vals.base
  have ncol : (colsP W).length = 210 := (colsP_ok V.honest).1
  exact {
    data := ⟨rfl, colsA_E W ps sp⟩
    views := views_at V h1
    columns := fun i hi ↦ by
      have hi : i < 210 := by rw [← ncol]; exact hi
      rw [show (aM).colBufs.getD i 0 = bufP W i from bufs_get hi]
      exact (col_mem V P.inMem hi).1
    commitment := commitment_at P.inMem V (P.proc.mapped (by decide +kernel)) rfl fun b hb ↦ h1 _ (List.mem_append_left _ (List.mem_append_right _ (cols_ok.2.2.2 b hb).1))
    claims := by rw [xf_eq]; exact claims_in P.inBus P.vals.point h2
    point := by rw [xf_eq]; exact ⟨_, (point_in P.inBus P.vals.point h2).1, (point_in P.inBus P.vals.point h2).2.1⟩ }

theorem Now.busHeld : BusHeld busB (mxC (dxC G C W)) aM s mM := by
  have h := P.vals.base.honest
  have ho : ∀ b ∈ busB, b ∈ busB := fun _ h ↦ h
  refine ⟨by rw [xf_eq]; exact claims_in P.inBus P.vals.point ho, by rw [xf_eq]; exact ⟨_, (point_in P.inBus P.vals.point ho).1, (point_in P.inBus P.vals.point ho).2.1⟩, fun l hl ↦ by rw [xf_eq]; exact forms_in P.inBus h rfl P.vals.point ho hl, ?_, by rw [xf_eq]; exact claims_own P.inBus⟩
  rw [xf_eq, xf_eq, show (mM).dmem = dM from rfl, free_in P.inBus h rfl P.vals.point]
  have hp : proofFree dM (fA 960) = [aPf] := by
    have hw : ∀ {i o v : Nat}, (trE sp1 0x100000 aPf (ps.proof ++ bytes).length)[i]? = some (fA o, 8, w v) → v < 2 ^ 64 → WordAt dM (fA o) 8 v := fun hi hv ↦
      ProverAsm.Bus.X64.wordAt_of_usizeAt (usizeAt_of (P.inCall (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_of_getElem? hi)))) hv)
    unfold proofFree
    rw [fo, show 960 + TranscriptTier.proofOff = 1200 from rfl, vecFree_at (cap := 0x100000) (ptr := aPf) (hw (i := 1) rfl (by decide)) (by rw [fo]; exact hw (i := 2) rfl (by decide))]
    rfl
  rw [hp]
  exact ⟨(aPf, 0x100000) :: freeP.map fun i ↦ (uP i, uN), by rw [List.map_cons, List.map_map]; rfl, freeP_ok.1, freeP_ok.2⟩

theorem Now.now : BusNow restB busB (psT sp1 (ps.proof ++ bytes)).heap (liveE dM) 2 sInput W z (mxC (dxC G C W)) aM s aQ q ⟨aEv, aTb, aNodes⟩ aZ mM where
  after := P.after (fun _ h ↦ List.mem_append_left _ h) fun _ h ↦ List.mem_append_right _ h
  live := P.live
  held := P.busHeld
  sub c hc := ⟨List.mem_append_right _ hc, fun hx ↦ by
    rw [show (aM).cols.length = 210 from (colsP_ok P.vals.base.honest).1] at hx
    have h1 := takT_ok.2.2 c hc
    have h2 := (live_le P.inMem c hx).2
    omega, fun hx ↦ by
    rw [P.taken] at hx
    rw [takT_bus c hc hx]
    exact List.mem_singleton_self _⟩

theorem Now.values : BusValues W aM s where
  honest := ⟨_, _, _, P.vals.base.honest.witness⟩
  layout := rfl
  cols := colsA_E W ps sp
  count := (colsP_ok P.vals.base.honest).1.trans (places_len P.vals.base.honest).symm
  point := P.vals.point.trans (depth_eq P.vals.base.honest).symm
  bounded := P.vals.base.honest.bounded

theorem Now.cut : ProverX64V3Clmul.Shim.ProveJoin.BusTables.Cut ProverAsm.Witness.States.holeLib sC (held σL) none 2 pE wE tbP cellW (C scratchDtpoffLabel) (scW C) [] [] (mxC (dxC G C W)) (held σ) 2 pE wE (scW C) ownT 8 mM where
  kept := P.proc.kept (by show (0x3FE488#64 : BitVec 64) = _; decide)
  image := ⟨_, _, _, _, P.proc.callImage⟩
  room := by decide

theorem Now.done : Done (loopP aM s xi (liveE dM)) aIn gP 6 dM := inputs_in P.vals.base.honest rfl P.vals.point P.inInputs rfl

/-- The call's arguments. -/
abbrev argsT (W : Witness) (ps : ProverState) (sp : Sponge) (s : BusState) (xi : E) (sp1 : Sponge) (bytes : List UInt8) (d : DataMem) : TableArgs := callArgs (argsE W ps sp) s xi (liveE d) gP (psT sp1 (ps.proof ++ bytes))

/-- **The callee's whole precondition.** -/
theorem Now.call : TableCall ProverAsm.Witness.States.holeLib (sC - 2944) (held σ) 2 pE wE tbP cellW (scW C) (argsT W ps sp s xi sp1 bytes dM) mM := by
  have hb : (psT sp1 (ps.proof ++ bytes)).heap.blocks = [(aPf, 0x100000)] := rfl
  have hq : ∀ c ∈ busB, c.1 ≠ aQ := by decide +kernel
  refine table_call P.cut P.values P.now xi (P := fun _ ↦ 0) (pow := 0) (arr := aIn) (by rw [widP]; rfl) P.done (by rw [xf_eq]; exact P.psPre.1) P.vals.good.1 (Nat.lt_of_le_of_lt P.proof_le (by decide)) (by unfold FewThreads; decide) (fun c hc ↦ ?_)
    (fun c hc hn ↦ absurd hc hn) hq (by rw [xf_eq]; rfl) rfl ?_ (by rw [P.vals.point]; rfl) (by rw [xf_eq]; rfl)
      (fun q hq ↦ Option.isNone_iff_eq_none.mpr (have ⟨_, _, _, h⟩ := P.cut.kept.ready.1.1; h q hq))
  · rw [hb] at hc
    obtain rfl := List.mem_singleton.1 hc
    exact List.mem_append_right _ List.mem_cons_self
  · rw [xf_eq]
    obtain ⟨⟨⟨-, -, h1, -⟩, -⟩, -⟩ := point_in P.inBus P.vals.point (own := busB) fun _ h ↦ h
    rw [fo] at h1
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt h1

end

section
variable [Host] [End] {G C : Label → Nat} {σ : RtState} {d : DataMem} {W : Witness} {z : List E × E} {ps : ProverState} {sp sp1 : Sponge} {q : List K} {s : BusState} {xi : E} {bytes : List UInt8}

/-- The return address, as a word. -/
abbrev retW (cd : Nat) : Nat := (Host.addrOf (cd + (tableCall + 1))).toBitVec.toNat

/-- **All clauses of `TablesAt` hold at the state.** -/
theorem Now.tablesAt (cd : Nat) (P : Now G C σ d W z ps sp q s xi sp1 bytes (retW cd)) :
    TablesAt cd sInput ProverAsm.Witness.States.holeLib sC (held σL) none 2 pE wE tbP cellW (C scratchDtpoffLabel) (scW C) [] [] (mxC (dxC G C W)) W z ps sp (held σ) 2 pE wE (scW C) ownT (argsE W ps sp) s xi sp1 bytes
      (argsT W ps sp s xi sp1 bytes (dmT d W z ps sp q s xi sp1 bytes (retW cd))) aQ q ⟨aEv, aTb, aNodes⟩ aZ ⟨mB regsT (dmT d W z ps sp q s xi sp1 bytes (retW cd)), Kraken.label! tableProveLabel⟩ := by
  have sub : ∀ c ∈ restB, c ∈ ownT := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_append_right _ h)
  have hb : ∀ c ∈ (psT sp1 (ps.proof ++ bytes)).heap.blocks, c ∈ restB := fun c hc ↦ by
    obtain rfl := List.mem_singleton.1 (show c ∈ [(aPf, 0x100000)] from hc)
    exact List.mem_append_right _ List.mem_cons_self
  refine ⟨rfl, ?_, P.vals.base.start, P.vals.base.holds, ?_, P.cut.kept, P.call, rfl, callArgs_inputs P.values _ _ _ _, fun t ht ↦ ?_, ⟨rfl, rfl, rfl, by rw [xf_eq]; rfl, fun c hc ↦ sub c (hb c hc)⟩, by rw [xf_eq]; rfl,
    afterBus_mono P.now.after sub, rfl, restB, busB, _, ?_, P.now.after, hb, P.now.live, P.now.held, P.now.sub⟩
  · have h1 := usizeAt_of (P.inCall (e := (0x3FE488#64, 8, w (retW cd))) List.mem_cons_self) (BitVec.isLt _)
    exact ProverAsm.Runtime.LibcWitness.retOf_word (m := mB regsT (dmT d W z ps sp q s xi sp1 bytes (retW cd))) (ProverAsm.Bus.X64.wordAt_of_usizeAt h1)
  · rw [colsA_E]
    exact P.vals.run
  · have e1 : (argsT W ps sp s xi sp1 bytes (dmT d W z ps sp q s xi sp1 bytes (retW cd))).bufs.getD t default = callBufs (argsE W ps sp) (liveE (dmT d W z ps sp q s xi sp1 bytes (retW cd))) gP t := getD_range _ ht
    have e2 : (argsT W ps sp s xi sp1 bytes (dmT d W z ps sp q s xi sp1 bytes (retW cd))).ts.getD t default = callTable (argsE W ps sp) s xi t := getD_range _ ht
    have e3 : (callTable (argsE W ps sp) s xi t).cols.length = widthOf t := part_length (P.values.span ht).2
    rw [e1, e2, e3]
    rfl
  · have := inputs_own (rest := restB) P.done fun t ht ↦ ⟨(widths_ok t ht).1, Nat.lt_of_le_of_lt (widths_ok t ht).2.2.2 (by decide)⟩
    rw [widP] at this
    exact this

end

/-! ## On the host -/

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **There is such a state**, for each return address. -/
theorem now_exists [End] (ret : Nat) : ∃ σ d W z ps sp q s xi sp1 bytes, Now slotOf (startOf cellsAt) σ d W z ps sp q s xi sp1 bytes ret := by
  obtain ⟨W, z, ps, sp, q, s, xi, sp1, bytes, V⟩ := tvals_exist
  have hp : (ps.proof ++ bytes).length ≤ 0x100000 := by
    rw [List.length_append, V.base.proof, V.len]
    decide +kernel
  have T := partsT (a := argsE W ps sp) (xi := xi) (ret := ret) V.base rfl V.point V.good hp
  obtain ⟨σ, d, h⟩ := heap_exists hostFacts2 T.args
  exact ⟨σ, d, W, z, ps, sp, q, s, xi, sp1, bytes, V, hostFacts2, ProverAsm.Witness.ColdFill.threads2, T, h⟩

/-- **`TablesAt` can hold**: with the library `holeLib`, whose contracts hold, on a host with the prover's code, and with a ready pool of two threads whose second worker is there. -/
theorem tables_at_two : ∃ cd S σ pool wp tb cell off sc mx W z ps sp0 σ' pool' wp' sc' own a s xi sp bytes ta q stack bufs zb st, Placed execCode cd ∧
    TablesAt cd sInput ProverAsm.Witness.States.holeLib S σ none 2 pool wp tb cell off sc [] [] mx W z ps sp0 σ' 2 pool' wp' sc' own a s xi sp bytes ta q stack bufs zb st ∧
    PoolReady σ' 2 pool' wp' cell sc' st.data.dmem ∧ σ'.tls 1 ≠ 0 := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨cd, hc⟩ : ∃ cd, Placed execCode cd := execution2
  obtain ⟨σ, d, W, z, ps, sp, q, s, xi, sp1, bytes, P⟩ := now_exists (retW cd)
  exact ⟨cd, _, _, _, _, _, _, _, _, _, W, z, ps, sp, _, _, _, _, _, _, s, xi, sp1, bytes, _, _, _, _, _, _, hc, P.tablesAt cd, P.proc.now.ready, P.proc.now.second⟩

#guard_axioms tables_at_two

end ProverAsm.Witness.TablesCut
