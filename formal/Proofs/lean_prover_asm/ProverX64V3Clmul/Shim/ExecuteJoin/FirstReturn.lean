import ProverX64V3Clmul.Execute.ExecOnce.ExitUnmask
import ProverX64V3Clmul.Runtime.FirstArrival
import ProverX64V3Clmul.Shim.ExecuteJoin.Texts
import ProverX64V3Clmul.Shim.P08.ExitSetups
import ProverAsm.Heavy

/-!
# The first return of `leanvm_prover_execute` is right (x86-64)

`CallComes` says that an execution of a call comes to an end with a name, or to a right return, and nothing of the places before. **`first_return_of_comes`**: if it holds for each host, then before the place that it names nothing is at the return address of the call. So the first return is right, or the
call ended before it.

It is `CallComes` at the host with data at the return address (`exitOf`). No part of the proof of `CallComes` is asked for a first arrival, and `FirstArrival` of `Texts.lean` is not needed.

**The premises at that host** (`AtExit`), none of which follows from the same contract at the first host, as a contract does not say through which addresses a call runs:

- `contracts`: `RuntimeContracts`: the C library, `drain` and the two setups;
- `library`: `LibDf`: `bcmp` and the two setups return with the direction flag clear;
- `profile`: `getenv` of `DBG_PROF`;
- `random`: the five functions for random bytes, on the execution: while one runs, the execution is not at the return address (`CallOff`).

`atExit_of`: the first three from the premises of P.08 (`LibraryPassesNoExit`, `EnvironmentUnset`, `ThreadsPassNoExit`), which are less: the two setups are proved there. All else is proved at that host: the placed code, as the return address is in none of it (`Call.Legal.outside`), and the facts of
the call, which speak of labels and of memory.

**The ends** (`EndIn`) are those of `End`, but for what `End` says of the whole future: at that host the execution stands still at the return address, so "never returns" is said there only up to the first place at this address (`NoneUpTo`). This concerns `processors`, `threads` and `silent`. And where a request
of `TOPOLOGY`'s setup has no answer, it may be one that comes to the return address before it is answered (`RequestIn`).
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open Frozen.P08 (exitHost Clear LibraryPassesNoExit EnvironmentUnset ThreadsPassNoExit)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Runtime.Hrk (HrkCallsOn HrkCallsWith Seen)
open ProverAsm.Runtime.Spawn (Attrs PthreadKeys)
open ProverAsm.Statement.Closed (End NoMemory AsksMemory AtHandler randomCalls)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.ExecOnce

/-! ## The texts -/

section
variable [H : Host] (c : Call)

/-- **A right return of the call** at the place `j`, as `EntryReturn` has it. -/
structure RightReturn (r : Nat → MachineState) (j : Nat) : Prop where
  back : BackFrom c.m (r j)
  outcome : ExecuteOutcome c.x (reg c.m .rsi) c.buf c.cap (r j).data.dmem (status (r j).data)
  refused : status (r j).data = 4 → NoMemory r 0 j
  way : Way c r j
  returned : Returned c (r j).data

/-- **Each execution of the call comes to an end with a name or to a right return.** Nothing is said of the places before. -/
def CallComes (V : Seen) : Prop := ∀ (r : Nat → MachineState) (e : BitVec 64), Trace r → HrkCallsOn r c.rt c.rt.budget e V → r 0 = c.start → ∃ j, End e r j ∨ RightReturn c r j

/-- The host with data at the return address of the call. -/
@[reducible] noncomputable def exitOf : Host := exitHost [retOf c.m]

/-- **No return of the call that `r` makes at the place `i`**, up to the first place at the address `a`, and there neither. -/
def NoneUpTo (a : Int64) (r : Nat → MachineState) (i : Nat) : Prop := ∀ b, i < b → (∀ l < b, (r l).pc ≠ a) → ¬ BackFrom (r i).data (r b)

/-- **The ends of an execution `r` of a call with the return address `a`**: those of `End`, where "never returns" is said up to the first place at `a`. -/
inductive EndIn (a : Int64) (e : BitVec 64) (r : Nat → MachineState) (j : Nat) : Prop
  | memory (none : NoMemory r 0 j) (at_ : AtHandler (r j))
  | taskMemory {i : Nat} (call : i ≤ j ∧ (r i).pc = Kraken.label! drainLabel) (inside : ∀ b, i < b → b ≤ j → ¬ BackFrom (r i).data (r b)) (at_ : AtHandler (r j))
  | processors {i : Nat} (first : PoolUninit (r 0).data.dmem) (call : i ≤ j ∧ (r i).pc = Kraken.label! topologyInitLabel) (never : NoneUpTo a r i)
      (at_ : TopologyInitEnd (fun st ↦ AtHandler st ∧ NoMemory r i j) (r j) ∨ RequestIn (· ∈ [a]) (r j))
  | threads {i : Nat} (first : PoolUninit (r 0).data.dmem) (call : i ≤ j ∧ (r i).pc = Kraken.label! poolInitLabel) (never : NoneUpTo a r i) (at_ : PoolInitEnd (r i) (r j))
  | refused {k : Nat} (code : Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
      (at_ : ((r j).pc = Kraken.label! "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt" ∧ retOf (r j).data = Host.addrOf (k + 182)) ∨
        ((r j).pc = Kraken.label! "_RNvNtCskADBYZwJmSU_4core6result13unwrap_failed" ∧ retOf (r j).data = Host.addrOf (k + 202)))
  | silent {l : Label} (call : l ∈ randomCalls ∧ (r j).pc = Kraken.label! l) (never : NoneUpTo a r j)
  | again (often : ∀ N, ∃ i, N ≤ i ∧ ∃ k, i < k ∧ ∃ l ∈ randomCalls, (r i).pc = Kraken.label! l ∧ BackFrom (r i).data (r k) ∧ ProverAsm.Runtime.Hrk.Asks e l (r k).data) (never : ∀ i, ¬ BackFrom (r 0).data (r i))

/-- **The premises at the host with data at the return address**, for the execution `r`. -/
structure AtExit (r : Nat → MachineState) (V : Seen) (e : BitVec 64) : Prop where
  contracts : @RuntimeContracts (exitOf c) c.rt c.rt.budget c.Sw c.tb c.cell c.off
  library : @LibDf (exitOf c) c.rt c.rt.budget c.tb c.off
  profile : @GetenvDbgProfSpec (exitOf c) c.rt c.rt.budget
  random : @HrkCallsWith (exitOf c) c.rt (CallOff (· ∈ [retOf c.m]) r) (fun _ _ _ _ ↦ True) c.rt.budget e V

end

/-! ## The call at that host -/

/-- Each listed function begins with a label. -/
private theorem list_labels : ((ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain).all fun f ↦ match f.2[0]? with | some (Kraken.Directive.label _) => true | _ => false) = true := by heavy_decide

section
variable [H : Host] {N : Nat → Prop} [DecidablePred N] {c : Call}

/-- **A function that begins with a label is placed at one place.** -/
private theorem placed_one {F : List Directive} {k k' : Nat} {l : Label} (h0 : F[0]? = some (.label l)) (h : Placed F k) (h' : Placed F k') : k = k' := by
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.1 h0
  have h1 := h.2 0 hl
  have h2 := h'.2 0 hl
  rw [e] at h1 h2
  exact Nat.add_right_cancel (Option.some.inj ((show Host.prog.findIdx? _ = _ from h1).symm.trans h2))

private theorem kept_mask {σ : RtState} {tb : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {m : MachineData} : @KeptState (H.mask N) σ tb off M t m ↔ KeptState σ tb off M t m := by
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
    refine ⟨?_, ?_, a3, ?_, a5, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [mask_inst] at *; assumption
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
    refine @KeptState.mk (H.mask N) _ _ _ _ _ _ ?_ ?_ a3 ?_ a5 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rwa [mask_inst]

private theorem byte_mask : @KeptByte (H.mask N) = @KeptByte H := by
  funext σ tb M t q
  unfold KeptByte
  rw [mask_inst]

private theorem free_mask : @Free (H.mask N) c = @Free H c := by
  funext q
  unfold Free
  rw [mask_inst]

private theorem frame_mask : @Frame (H.mask N) c = @Frame H c := by
  funext q
  unfold Frame
  rw [mask_inst]

private theorem noMemory_mask : @NoMemory (H.mask N) = @NoMemory H := by
  funext r i j
  unfold NoMemory AsksMemory
  rw [mask_inst]

private theorem returned_unmask {d : MachineData} (h : @Returned (H.mask N) c d) : Returned c d := by
  obtain ⟨h1, h2, h3, h4, σ, M, t, k1, k2, k3, k4, k5, k6⟩ := h
  rw [frame_mask] at h3
  rw [mask_inst] at h4 k1
  rw [free_mask] at k3 k5 k6
  rw [mask_inst, byte_mask] at k4
  rw [byte_mask] at k6
  exact ⟨h1, h2, h3, h4, σ, M, t, k1, kept_mask.1 k2, k3, k4, k5, k6⟩

private theorem way_unmask {r : Nat → MachineState} {j : Nat} (h : @Way (H.mask N) c r j) : Way c r j := by
  cases h with
  | refused order call back slot cause status words =>
    rw [mask_inst] at call
    rw [noMemory_mask] at cause
    exact .refused order call back slot cause status words
  | ran order call back made run result words =>
    rw [mask_inst] at call
    exact .ran order call back made run result words
  | faulted order call back made run result status words =>
    rw [mask_inst] at call
    exact .faulted order call back made run result status words

end

section
variable [H : Host] {c : Call}

/-- No instruction of a listed function is at the return address. -/
private theorem list_exit (hc : c.Legal) {f : String × Program} (hf : f ∈ ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain) {k : Nat} (h : Placed f.2 k) : @Placed (exitOf c) f.2 k :=
  h.mask fun i hi _ hb ↦ hc.outside f hf k h i hi (List.mem_singleton.1 hb).symm

theorem placed_exit (hl : AllPlaced) (hc : c.Legal) : @AllPlaced (exitOf c) :=
  ⟨fun f hf ↦ (hl.1 f hf).imp fun _ ↦ list_exit hc (List.mem_append_left _ hf), fun f hf ↦ (hl.2 f hf).imp fun _ ↦ list_exit hc (List.mem_append_right _ hf)⟩

/-- **A call is legal at the host with data at its return address**, if the runtime's contracts hold there. -/
theorem legal_exit (hl : AllPlaced) (hc : c.Legal) {r : Nat → MachineState} {V : Seen} {e : BitVec 64} (A : AtExit c r V e) : @Call.Legal (exitOf c) c := by
  have out : ∀ f ∈ ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain, ∀ k, @Placed (exitOf c) f.2 k → ∀ i < f.2.length, retOf c.m ≠ @Host.addrOf (exitOf c) (k + i) := fun f hf k hk i hi ↦ by
    obtain ⟨k', hk'⟩ : ∃ k, Placed f.2 k := (List.mem_append.1 hf).elim (hl.1 f) (hl.2 f)
    obtain ⟨l, h0⟩ : ∃ l, f.2[0]? = some (.label l) := by
      have h := List.all_eq_true.1 list_labels f hf
      split at h
      · next l e => exact ⟨l, e⟩
      · cases h
    obtain rfl := @placed_one (exitOf c) _ _ _ _ h0 hk (list_exit hc hf hk')
    rw [show @Host.addrOf (exitOf c) (k + i) = Host.addrOf (k + i) from mask_addrOf _]
    exact hc.outside f hf k hk' i hi
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, -, -, -, a23, a24, a25, a26, a27, a28, a29, -⟩ := hc
  have hcell : @Call.cell (@instLabelsOfHost (exitOf c)) c = c.cell := by
    unfold Call.cell
    rw [mask_inst]
  refine @Call.Legal.mk (exitOf c) c a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ?_ a12 ?_ a14 a15 a16 ?_ (kept_mask.2 a18) ?_ (by rw [hcell]; exact A.contracts) A.library A.profile ?_ ?_ ?_ ?_ ?_ ?_ a29 out
  · rwa [mask_inst]
  · rwa [byte_mask]
  all_goals rwa [mask_inst]

/-! ## Back to the execution itself -/

/-- **A right return at that host is one at the first host.** -/
private theorem right_unmask {r : Nat → MachineState} {j : Nat} (h : @RightReturn (exitOf c) c r j) : RightReturn c r j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [noMemory_mask] at h3
  exact ⟨h1, h2, h3, way_unmask h4, returned_unmask h5⟩

end

/-- The places of an execution that stands still, as places of the first one. -/
private structure Places (a : Int64) (r u : Nat → MachineState) (φ : Nat → Nat) : Prop where
  at_ : ∀ p, u p = r (φ p)
  mono : ∀ p q, p ≤ q → φ p ≤ φ q
  le : ∀ p, φ p ≤ p
  own : ∀ p q, q ≤ φ p → φ q = q
  off : ∀ p, ∀ l < φ p, (r l).pc ≠ a

section
variable [Host] {a : Int64} {r u : Nat → MachineState} {φ : Nat → Nat} {c : Call} {i j : Nat} {e : BitVec 64}

omit [Host] in
private theorem Places.lt (h : Places a r u φ) (hij : i < j) (hb : BackFrom (u i).data (u j)) : φ i < φ j := by
  refine Nat.lt_of_le_of_ne (h.mono _ _ (Nat.le_of_lt hij)) fun he ↦ ?_
  have h2 := hb.2
  rw [h.at_ i, h.at_ j, he] at h2
  bv_omega

private theorem Places.noMemory (h : Places a r u φ) (hn : NoMemory u i j) : NoMemory r (φ i) (φ j) := by
  obtain ⟨p, q, h1, h2, h3, h4, h5, h6⟩ := hn
  have hlt := h.lt h2 h5
  rw [h.at_] at h4 h6
  rw [h.at_ p, h.at_ q] at h5
  exact ⟨φ p, φ q, h.mono _ _ h1, hlt, h.mono _ _ h3, h4, h5, h6⟩

private theorem Places.noMemory0 (h : Places a r u φ) (hn : NoMemory u 0 j) : NoMemory r 0 (φ j) := by
  have h := h.noMemory hn
  rwa [Nat.le_zero.1 (‹Places a r u φ›.le 0)] at h

private theorem Places.right (h : Places a r u φ) (hr : RightReturn c u j) : RightReturn c r (φ j) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  rw [h.at_] at h1 h2 h3 h5
  refine ⟨h1, h2, fun h4 ↦ h.noMemory0 (h3 h4), ?_, h5⟩
  cases h4 with
  | refused order call back slot cause status words =>
    rw [h.at_] at call status words
    rw [h.at_, h.at_] at back slot
    exact .refused ⟨h.mono _ _ order.1, h.mono _ _ order.2⟩ call back slot (h.noMemory cause) status words
  | ran order call back made run result words =>
    rw [h.at_] at call words
    rw [h.at_, h.at_] at back result
    exact .ran ⟨h.mono _ _ order.1, h.mono _ _ order.2⟩ call back made run result words
  | faulted order call back made run result status words =>
    rw [h.at_] at call status words
    rw [h.at_, h.at_] at back result
    exact .faulted ⟨h.mono _ _ order.1, h.mono _ _ order.2⟩ call back made run result status words

omit [Host] in
/-- No return on the execution that stands still: none on the first one, up to the first place at `a`. -/
private theorem Places.none (h : Places a r u φ) (hu : (∃ n, (r n).pc = a ∧ ∀ p, φ p = min p n) ∨ ∀ p, φ p = p) (hn : ∀ b, i < b → ¬ BackFrom (u i).data (u b)) : NoneUpTo a r (φ i) := fun b hb hl hx ↦ by
  have e : φ b = b := by
    rcases hu with ⟨n, hn, e⟩ | e
    · rw [e]
      exact Nat.min_eq_left (Nat.le_of_not_lt fun hlt ↦ hl n hlt hn)
    · exact e b
  have hib : i < b := Nat.lt_of_not_le fun hle ↦ by
    have := h.mono _ _ hle
    omega
  exact hn b hib (by rw [h.at_ i, h.at_ b, e]; exact hx)

end

section
variable [H : Host] {c : Call} {r u : Nat → MachineState} {φ : Nat → Nat} {j : Nat} {e : BitVec 64}

omit H in
private theorem random_noData : noData ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code = true := by decide +kernel

/-- **An end at that host is an end of the first one**, with "never" up to the first place at the return address. -/
private theorem end_unmask (h : Places (retOf c.m) r u φ) (hu : (∃ n, (r n).pc = retOf c.m ∧ ∀ p, φ p = min p n) ∨ ∀ p, φ p = p) (hE : @End (exitOf c) e u j) : EndIn (retOf c.m) e r (φ j) := by
  have z : φ 0 = 0 := Nat.le_zero.1 (h.le 0)
  have addr : ∀ n, @Host.addrOf (exitOf c) n = Host.addrOf n := fun n ↦ mask_addrOf n
  have handler : ∀ {st : MachineState}, @AtHandler (exitOf c) st → AtHandler st := fun {st} hs ↦ by
    unfold AtHandler at hs ⊢
    rwa [mask_inst] at hs
  cases hE with
  | memory none at_ =>
    rw [noMemory_mask] at none
    rw [h.at_] at at_
    exact .memory (h.noMemory0 none) (handler at_)
  | @taskMemory i call inside at_ =>
    rw [mask_inst, h.at_] at call
    rw [h.at_] at at_
    refine .taskMemory ⟨h.mono _ _ call.1, call.2⟩ (fun b h1 h2 hx ↦ ?_) (handler at_)
    have e := h.own j b h2
    have hib : i < b := Nat.lt_of_not_le fun hle ↦ by
      have := h.mono _ _ hle
      omega
    exact inside b hib (Nat.le_trans h2 (h.le j)) (by rw [h.at_ i, h.at_ b, e]; exact hx)
  | @processors i first call never at_ =>
    rw [mask_inst, h.at_, z] at first
    rw [mask_inst, h.at_] at call
    rw [h.at_] at at_
    exact .processors first ⟨h.mono _ _ call.1, call.2⟩ (h.none hu never) (topologyEnd_unmask (fun st hs ↦ ⟨handler hs.1, h.noMemory (by have h := hs.2; rwa [noMemory_mask] at h)⟩) at_)
  | @threads i first call never at_ =>
    rw [mask_inst, h.at_, z] at first
    rw [mask_inst, h.at_] at call
    rw [h.at_ i, h.at_ j] at at_
    exact .threads first ⟨h.mono _ _ call.1, call.2⟩ (h.none hu never) (poolInitEnd_unmask at_)
  | refused code at_ =>
    rw [mask_inst, h.at_, addr, addr] at at_
    exact .refused (placed_unmask random_noData code) at_
  | silent call never =>
    rw [mask_inst, h.at_] at call
    exact .silent call (h.none hu never)
  | again often never =>
    rcases hu with ⟨n, -, e⟩ | e
    · -- an execution that stands still makes no more requests
      obtain ⟨i, hi, k, hk, _, _, _, hb, _⟩ := often n
      have := h.lt hk hb
      rw [e, e] at this
      omega
    · have hr : u = r := funext fun p ↦ by rw [h.at_, e]
      rw [hr, mask_inst] at often
      rw [hr] at never
      exact .again often never

end

/-! ## The first return -/

section
variable [H : Host] {c : Call} {V : Seen} {r : Nat → MachineState} {e : BitVec 64}

/-- **The premises at the host with data at the return address**, from those of P.08 there: the C library passes the return address on no way, the environment has the two variables not set, and the pool's dispatch and the start of a new thread do not pass the address. The setups of `TOPOLOGY` and `POOL`
are proved. -/
theorem atExit_of {Sb Sc kl : Nat} {At : Attrs} {Ks : PthreadKeys} {W : MachineState → Prop} (hl : AllPlaced) (hc : c.Legal) (hk : Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code kl) (ht : addrOf topologyLabel ≠ 0) (hP : addrOf poolLabel ≠ 0)
    (hS : Clear Frozen.P08.setupBodies [retOf c.m]) (L : LibraryPassesNoExit [retOf c.m] c.rt Sb Sc c.Sw At Ks c.tb c.off) (E : EnvironmentUnset [retOf c.m] c.rt Sb) (T : ThreadsPassNoExit [retOf c.m] c.rt Sc c.Sw Ks c.tb c.off W)
    (R : @HrkCallsWith (exitOf c) c.rt (CallOff (· ∈ [retOf c.m]) r) (fun _ _ _ _ ↦ True) c.rt.budget e V) : AtExit c r V e where
  contracts := Frozen.P08.runtime_exitHost hS hl.1 hk ht hP (Nat.le_trans (Nat.le_add_right _ _) hc.room.worker) L E T
  library := Frozen.P08.libDf_exitHost hS hl.1 hk ht hP L E T
  profile := E.dbgProf
  random := R

/-- **The first return of a legal call is right, or the call came to an end with a name before**: if each host has `CallComes` for each legal call, then an execution of the call comes to a place with an end or a right return, and no place before is at the return address. -/
theorem first_return_of_comes (h : ∀ [Host] (c : Call), AllPlaced → c.Legal → CallComes c V) (hl : AllPlaced) (hc : c.Legal) (A : AtExit c r V e) (ht : Trace r) (h0 : r 0 = c.start) :
    ∃ j, (∀ i < j, (r i).pc ≠ retOf c.m) ∧ (EndIn (retOf c.m) e r j ∨ RightReturn c r j) := by
  let u := haltAt (· ∈ [retOf c.m]) r
  have hH : @HrkCallsOn (exitOf c) u c.rt c.rt.budget e V := by
    obtain ⟨R0, R1, R2, R3, R4⟩ := A.random
    exact @HrkCallsWith.mk (exitOf c) _ _ _ _ _ _ R0 (fun σ m hm ↦ (R1 σ m hm).haltAt) (fun σ m hm ↦ (R2 σ m hm).haltAt) (fun σ m hm ↦ (R3 σ m hm).haltAt) fun σ m hm ↦ (R4 σ m hm).haltAt
  obtain ⟨φ, p1, p2, p3⟩ := haltAt_places (· ∈ [retOf c.m]) r
  have hu : (∃ n, (r n).pc = retOf c.m ∧ ∀ p, φ p = min p n) ∨ ∀ p, φ p = p := p3.imp_left fun ⟨n, h1, h2⟩ ↦ ⟨n, List.mem_singleton.1 h1, h2⟩
  have P : Places (retOf c.m) r u φ := ⟨p1, fun p q h ↦ by rcases hu with ⟨n, -, e⟩ | e <;> rw [e, e] <;> omega, fun p ↦ hu.elim (fun ⟨n, _, e⟩ ↦ e p ▸ Nat.min_le_left _ _) fun e ↦ (e p).le,
    fun p q h ↦ by
      rcases hu with ⟨n, -, e⟩ | e
      · rw [e] at h ⊢
        omega
      · exact e q, fun p l hlt e ↦ p2 p l hlt (List.mem_singleton.2 e)⟩
  obtain ⟨j, hj⟩ := @h (exitOf c) c (placed_exit hl hc) (legal_exit hl hc A) u e ht.haltAt hH (by
    show haltAt _ r 0 = _
    rw [haltAt_zero, h0]
    unfold Call.start
    rw [mask_inst])
  exact ⟨φ j, fun i hi ↦ P.off j i hi, hj.imp (end_unmask P hu) fun hr ↦ P.right (right_unmask hr)⟩

/-- **The same from `EntryReturn`**, the text of the join. -/
theorem first_return (h : ∀ [Host], EntryReturn) (hl : AllPlaced) (hc : c.Legal) (A : AtExit c r V e) (ht : Trace r) (h0 : r 0 = c.start) :
    ∃ j, (∀ i < j, (r i).pc ≠ retOf c.m) ∧ (EndIn (retOf c.m) e r j ∨ RightReturn c r j) :=
  first_return_of_comes (fun c hl hc r e ht hH h0 ↦ let ⟨j, _, h⟩ := h c hl hc r V e ht hH h0; ⟨j, h.imp_right fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩) hl hc A ht h0

end

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.legal_exit
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.atExit_of
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.first_return
