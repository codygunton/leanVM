module

public import ProverAsm.Bus.X64.Table.Prove.Form.New
public import ProverAsm.Bus.X64.Table.Prove.Open.Proof
public import ProverAsm.Bus.X64.Table.Prove.Mix.Proof
public import ProverAsm.Bus.X64.Table.Prove.Bind.Whole
public import ProverAsm.Bus.X64.Table.Prove.Evals.Proof
public import ProverAsm.Bus.X64.Table.Prove.Send.Proof
public import ProverAsm.Bus.X64.Table.Prove.Claim.Proof
public import ProverAsm.Bus.X64.Table.Prove.Done.Proof
import ProverAsm.Bus.X64.Table.Prove.Start.Proof
import ProverAsm.Bus.X64.Table.Prove.Head.Proof
import ProverAsm.Bus.X64.Table.Prove.Spread.Proof
import ProverAsm.Bus.X64.Table.Prove.Eval.Proof
import ProverAsm.Bus.X64.Table.Prove.Final.Proof
import ProverAsm.Bus.X64.Table.Prove.Join
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# `table_sumcheck::prove`, its stretches one after the other

`TableLib`: what the stretches need of the C library and of the prover's other functions. `Messages`: the loop over the tables' messages of a round, from 1331 to 2931.

- `to_round`: from the entry to the head of the loop over the rounds (1303) with `r` rounds done, for each round.
- `to_final`: from the entry to the place after the last round (5066).
- `to_end`: from the entry to the return.

Each ends there, or at a refused allocation: of the function or of one that it calls (`TableRefused`), or of a claim (`ClaimNull`).
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr duplexStack addScalarStack DuplexSpec)
open ProverAsm.Runtime.X64.ReserveFs (ReserveFull)
open ProverX64V3Clmul.Field.Inv (InvPre InvPost invStack)
open ProverX64V3Clmul.Runtime (AllocAbort)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **What the stretches need**, with `S0` bytes of stack for the library and `Sd` for a claim: the contracts, the stack that they ask for, and the claims' code, placed. -/
structure TableLib [Host] (c : TCall) (S0 Sd : Nat) : Prop where
  forms : Form.FormCallees c S0
  eq : ∃ Sc, EqTableAbort c.rt Sc c.tb c.cell c.sc.off ∧ 160 ≤ Sc ∧ eqStack Sc + 3840 + 112 ≤ c.S
  tls : TlsGetAddrSpec c.rt S0 c.tb
  plt : PltJmp "__tls_get_addr"
  inv : Spec (Kraken.label! Mix.invSym) InvPre InvPost
  invS : invStack + 3840 + 112 ≤ c.S
  add : ∃ Sx, AddScalarAbort c.rt Sx ∧ addScalarStack Sx + 3840 + 112 ≤ c.S
  duplex : DuplexSpec
  duplexS : duplexStack + 3840 + 112 ≤ c.S
  small : ∃ Sm, Bind.SmallMsg c.rt Sm ∧ Sm + 3840 + 128 ≤ c.S
  drain : DrainSpecMachine c.rt Sd c.cell c.sc.off
  foldS : Bind.foldStack c ≤ Sd
  evalsS : Evals.evalsStack c ≤ Sd
  stack : Sd + drainFrame + 3840 + 120 ≤ c.S
  lone : LoneLib c.rt (c.sc.tbs 0)
  memalign : PosixMemalignSpec c.rt S0
  mle : ∃ Sm, MleTaskSpec c.rt Sm ∧ Sm + 3840 + 112 ≤ c.S
  reserve : ∃ Sm, ReserveFull AllocAbort c.rt Sm ∧ Sm + 3840 + 112 ≤ c.S
  drop : ∃ Sm, TableVecDropSpec c.rt Sm ∧ FreeSpec c.rt Sm ∧ Sm + 3840 + 112 ≤ c.S
  fold : ∃ k, Placed ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1.code k
  evals : ∃ k, Placed ProverX64V3Clmul.Bus.Closure0Closure0Closure02.code k
  ladder : ∃ k, Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code k
  fill : ∃ k, Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code k
  doubling : ∃ k, Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code k

/-- **The messages of a round's tables** (1331 to 2931), `calls` the allocations of the claims. -/
def Messages [Host] (c : TCall) (k : Nat) (calls : List LibSite) : Prop :=
  ∀ (r : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr),
    Stretch k 1331 (MsgCut c r 0 σ' lines P d sp bytes pv) fun st ↦ At k 2931 (fun m ↦ ∃ σ'' lines' P', MsgsCut c r σ'' lines' P' d sp bytes pv m) st ∨ ClaimNull calls st

/-- The head of the loop over the rounds, `r` done. -/
def AtRound [Host] (c : TCall) (k r : Nat) : MachineState → Prop := At k 1303 fun m ↦ ∃ σ' lines P d sp bytes pv, RoundCut c r σ' lines P d sp bytes pv m

/-- The place after the last round. -/
def AtFinal [Host] (c : TCall) (k : Nat) : MachineState → Prop := At k 5066 fun m ↦ ∃ σ' lines P d sp bytes pv, FinalCut c σ' lines P d sp bytes pv m

/-- The return. -/
def AtEnd [Host] (c : TCall) (st : MachineState) : Prop :=
  ∃ σ' d res cb sp bytes pv, cb.length = 6 ∧ res ≠ 0 ∧ res.toNat % 8 = 0 ∧ (Done.outBlocks res cb pv).Nodup ∧ transcriptRun (sentAt c.a 6 0) c.a.ps.sponge = some (d, sp, bytes) ∧ Done.Ended c d res cb sp bytes pv σ' st

end

public section
variable [Host] {c : TCall} {k S0 Sd : Nat} {calls : List LibSite}

omit [Host] in
theorem TableLib.room [Host] (L : TableLib c S0 Sd) : S0 + 3840 + 112 ≤ c.S := by have := L.forms.stack; omega

/-- **A round**: to the next one, or to the place after the last. -/
theorem round (he : Entry c) (hp : Placed tableCode k) (L : TableLib c S0 Sd) (hm : Messages c k calls) {r : Nat} :
    Stretch k 1303 (fun m ↦ ∃ σ' lines P d sp bytes pv, RoundCut c r σ' lines P d sp bytes pv m) fun st ↦ (AtRound c k (r + 1) st ∨ r + 1 = c.a.n ∧ AtFinal c k st) ∨ ClaimNull calls st := by
  rintro m ⟨σ', lines, P, d, sp, bytes, pv, h⟩
  have hS := L.room
  have hS' : 3952 ≤ c.S := by omega
  obtain ⟨Sx, ha, haS⟩ := L.add
  obtain ⟨Sm, hs, hsS⟩ := L.small
  obtain ⟨ke, hf⟩ := L.fold
  refine stretch_then (Head.head he hp hS') (fun st h ↦ from_at (stretch_then (hm r _ _ _ _ _ _ _) fun st h ↦ h.elim (fun h ↦ ?_) fun h ↦ stretch_end (.inr h)) h) m h
  obtain ⟨hpc, σ1, l1, P1, h⟩ := h
  refine from_at (stretch_then (Mix.mix he hp L.inv L.invS ha haS L.duplex L.duplexS) fun st h ↦ ?_) ⟨hpc, h⟩
  obtain ⟨hpc, σ2, rk, sp2, bytes2, pv2, h⟩ := h
  refine from_at (stretch_then (Spread.spread he hp hS') fun st h ↦ from_at (stretch_then (Bind.bind_tables he hp hf hs hsS L.drain L.foldS L.stack L.lone L.memalign hS L.forms.free hS he.hole) fun st h ↦ ?_) h) ⟨hpc, h⟩
  obtain ⟨hpc, σ3, l3, h⟩ := h
  refine from_at (stretch_then (Eval.evaluate he hp hS') fun st h ↦ stretch_end (.inl ?_)) ⟨hpc, h⟩
  exact h.imp (fun ⟨a, b⟩ ↦ ⟨a, _, _, _, _, _, _, _, b⟩) fun ⟨e, a, b⟩ ↦ ⟨e, a, _, _, _, _, _, _, _, b⟩

/-- From the entry to the first round, or to the place after the last where there is none. -/
theorem to_first (he : Entry c) (hp : Placed tableCode k) (L : TableLib c S0 Sd) : Stretch k 0 (· = c.m0) fun st ↦ AtRound c k 0 st ∨ c.a.n = 0 ∧ AtFinal c k st := by
  have hS := L.room
  obtain ⟨Sc, h1, h2, h3⟩ := L.eq
  refine stretch_then (Start.head he hp L.forms.malloc hS) fun st ⟨hpc, σ', P, pv, h⟩ ↦ from_at (stretch_then (Form.forms he hp L.forms) fun st ⟨hpc, σ', P, h⟩ ↦
    from_at (stretch_then (Open.opening he hp h1 h2 h3 L.forms.malloc L.tls L.plt hS) fun st h ↦ stretch_end ?_) ⟨hpc, h⟩) ⟨hpc, h⟩
  exact h.imp (fun ⟨a, σ', lines, P, b⟩ ↦ ⟨a, σ', lines, P, _, _, _, _, b⟩) fun ⟨e, a, σ', lines, P, b⟩ ↦ ⟨e, a, σ', lines, P, _, _, _, _, b⟩

/-- **To the head of each round.** -/
theorem to_round (he : Entry c) (hp : Placed tableCode k) (L : TableLib c S0 Sd) (hm : Messages c k calls) : ∀ r < c.a.n, Stretch k 0 (· = c.m0) fun st ↦ AtRound c k r st ∨ ClaimNull calls st
  | 0, h0 => stretch_then (to_first he hp L) fun st h ↦ h.elim (fun h ↦ stretch_end (.inl h)) fun h ↦ absurd h.1 (by omega)
  | r + 1, hr => stretch_then (to_round he hp L hm r (by omega)) fun st h ↦ h.elim (fun h ↦ from_at (stretch_then (round he hp L hm) fun st h ↦ h.elim
      (fun h ↦ h.elim (fun h ↦ stretch_end (.inl h)) fun h ↦ absurd h.1 (by omega)) fun h ↦ stretch_end (.inr h)) h) fun h ↦ stretch_end (.inr h)

/-- **To the place after the last round.** -/
theorem to_final (he : Entry c) (hp : Placed tableCode k) (L : TableLib c S0 Sd) (hm : Messages c k calls) : Stretch k 0 (· = c.m0) fun st ↦ AtFinal c k st ∨ ClaimNull calls st := by
  have from_ : ∀ e r, r + e + 1 = c.a.n → Stretch k 1303 (fun m ↦ ∃ σ' lines P d sp bytes pv, RoundCut c r σ' lines P d sp bytes pv m) fun st ↦ AtFinal c k st ∨ ClaimNull calls st := by
    intro e
    induction e with
    | zero => exact fun r hr ↦ stretch_then (round he hp L hm) fun st h ↦ h.elim (fun h ↦ h.elim (fun ⟨_, _, _, _, _, _, _, _, h⟩ ↦ absurd h.lt (by omega)) fun h ↦ stretch_end (.inl h.2)) fun h ↦ stretch_end (.inr h)
    | succ e ih => exact fun r hr ↦ stretch_then (round he hp L hm) fun st h ↦ h.elim (fun h ↦ h.elim (from_at (ih (r + 1) (by omega))) fun h ↦ stretch_end (.inl h.2)) fun h ↦ stretch_end (.inr h)
  refine stretch_then (to_first he hp L) fun st h ↦ h.elim (fun h ↦ ?_) fun h ↦ stretch_end (.inl h.2)
  obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := id h
  have := h1.lt
  exact from_at (from_ (c.a.n - 1) 0 (by omega)) h

/-- **The claims of the six tables**, and the return. -/
theorem finish {km kp : Nat} (he : Entry c) (hp : Placed tableCode k) (L : TableLib c S0 Sd) (hkm : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code km) (hkp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp) :
    Stretch k 5066 (fun m ↦ ∃ σ' lines P d sp bytes pv, FinalCut c σ' lines P d sp bytes pv m) fun st ↦ AtEnd c st ∨ ClaimNull (evalsCalls km kp) st := by
  have hS := L.room
  obtain ⟨Sm, hmle, hmS⟩ := L.mle
  obtain ⟨Sv, hres, hvS⟩ := L.reserve
  obtain ⟨Sd', hdr, hfr, hdS⟩ := L.drop
  obtain ⟨ke, h1⟩ := L.evals
  obtain ⟨kl, h2⟩ := L.ladder
  obtain ⟨kf, h3⟩ := L.fill
  obtain ⟨kd, h4⟩ := L.doubling
  have loop : ∀ e i, i + e = 6 → Stretch k 5090 (fun m ↦ ∃ σ' lines P d res cb sp bytes pv, ClaimCut c i σ' lines P d res cb sp bytes pv m) fun st ↦ AtEnd c st ∨ ClaimNull (evalsCalls km kp) st := by
    intro e
    induction e with
    | zero => exact fun i hi m ⟨_, _, _, _, _, _, _, _, _, h⟩ ↦ absurd h.lt (by omega)
    | succ e ih =>
      rintro i hi m ⟨σ', lines, P, d, res, cb, sp, bytes, pv, h⟩
      refine stretch_then (Evals.values he hp L.forms.malloc hS hmle hmS h1 hkm hkp h2 h3 h4 L.drain L.evalsS L.stack) (fun st h ↦ h.elim (fun h ↦ ?_) fun h ↦ stretch_end (.inr h)) m h
      obtain ⟨hpc, σ1, l1, evp, h⟩ := h
      refine from_at (stretch_then (Send.send he hp hres L.duplex hvS L.duplexS) fun st h ↦ ?_) ⟨hpc, h⟩
      obtain ⟨hpc, σ2, sp2, bytes2, pv2, h⟩ := h
      refine from_at (stretch_then (Claim.claim he hp L.forms.malloc L.forms.memcpy hS) fun st h ↦ h.elim (fun h ↦ ?_) fun h ↦ ?_) ⟨hpc, h⟩
      · obtain ⟨hpc, σ3, cb3, h⟩ := h
        exact from_at (ih (i + 1) (by omega)) ⟨hpc, _, _, _, _, _, _, _, _, _, h⟩
      · obtain ⟨hpc, σ3, cb3, h⟩ := h
        have hk := h.finals.body.keptC (he.home (by omega))
        have hnd := own_nodup hk
        rw [List.append_assoc] at hnd
        have hr := own_live hk (b := (res, 6 * claimsBytes)) (List.mem_append_left _ (List.mem_append_right _ (.head _)))
        exact from_at (stretch_then (Done.done he hp hfr hdr hdS) fun st ⟨σ4, h4⟩ ↦ stretch_end (.inl ⟨σ4, _, _, _, _, _, _, h.count, hr.2.2.1, h.align, (List.nodup_append.mp hnd).2.1, h.run, h4⟩)) ⟨hpc, h⟩
  rintro m ⟨σ', lines, P, d, sp, bytes, pv, h⟩
  refine stretch_then (Final.final he hp L.forms.malloc L.tls L.plt hS) (fun st ⟨hpc, σ1, res, h⟩ ↦ from_at (loop 6 0 rfl) ⟨hpc, _, _, _, _, _, _, _, _, _, h⟩) m h

/-- **The whole function**, to its return. -/
theorem to_end {km kp : Nat} (he : Entry c) (hp : Placed tableCode k) (L : TableLib c S0 Sd) (hm : Messages c k calls) (hkm : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code km) (hkp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp) :
    Stretch k 0 (· = c.m0) fun st ↦ AtEnd c st ∨ ClaimNull calls st ∨ ClaimNull (evalsCalls km kp) st :=
  stretch_then (to_final he hp L hm) fun _ h ↦ h.elim (fun h ↦ from_at (stretch_then (finish he hp L hkm hkp) fun _ h ↦ stretch_end (h.imp_right .inr)) h) fun h ↦ stretch_end (.inr (.inl h))

end

#guard_axioms to_round
#guard_axioms to_final
#guard_axioms to_end

end ProverAsm.Bus.X64.Table.Prove
