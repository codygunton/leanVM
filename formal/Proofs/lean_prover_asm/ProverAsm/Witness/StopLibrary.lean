module

public import ProverAsm.Runtime.LibcWitness.ContractHost
public import ProverAsm.Runtime.X64.Topology.All
public import ProverAsm.Witness.PlacedLists
public import ProverAsm.Witness.StopConditions
public import ProverAsm.Witness.StopLibFacts
public import ProverAsm.Witness.StopPoolLibrary
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import ProverX64V3Clmul.Runtime.SetupEndMask
public import ProverX64V3Clmul.Runtime.TraceBack
import ProverAsm.Runtime.LibcWitness.AnswersCold
import ProverAsm.Runtime.LibcWitness.AnyHost
import ProverAsm.Runtime.LibcWitness.Pinned.Getenv
import ProverAsm.Runtime.LibcWitness.Pinned.Kernel
import ProverAsm.Runtime.X64.OnceCall
import ProverAsm.Runtime.X64.PoolInit.SpecOf
import ProverAsm.Witness.ModelLibrary
import ProverAsm.Heavy
public meta import ProverAsm.Runtime.LibcWitness.ContractHost
public meta import ProverAsm.Witness.StopLib
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun

/-!
# The host with the smallest kernel, with a C library beside it (x86-64)

`hostN B tb` is the program of `StopLib.hostS` beside the library that does what its contracts allow (`contractHost`), for the runtime `wrt B`, whose thread's block is at `tb`. Of the answers that the contracts allow it gives these (`GivesN`):

- each `malloc` is refused. So each run of `POOL`'s setup stops at its first allocation;
- a call of which no contract says anything returns `0`, or `3` if it is an `open64`, and writes nothing. So `TOPOLOGY`'s setup has the kernel that its contract asks for (`setupLibcN`).

**What is shown there**, each with no premise:

- `placedN`, `listN`, `moreN`: each pinned function is placed;
- `answersN`, `codeN`, `traceN`: the library's answers, `RuntimeCode`, and an execution from each state;
- `partsN`: the code and the library of both setups (`SetupParts`);
- **`poolN_cut`**: those of `POOL`'s setup also at the host with data at a place of `segments::run` (`PoolCodeAt`): neither the setup nor its library nor a thread's start passes there.

**It is a model.** No thread is made on it, and no allocation succeeds.
-/

namespace ProverAsm.Witness.StopLib

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.Threads
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Witness ProverAsm.Witness.Place ProverAsm.Witness.Place.All ProverAsm.Witness.StopRun
open ProverAsm.Witness.PlaceHost ProverAsm.Witness.LibHost ProverAsm.Witness.CallLabels ProverAsm.Witness.SeqHost
open ProverAsm.Witness.ColdCall (PoolLibrary)
open ProverX64V3Clmul.DispKit (LibraryAnswers RuntimeCode SetupParts PoolCodeAt Trace cutHost siteOk placed_cut trace_exists)

@[expose] public section

/-- No contract says anything of an answer to the call at `s`. -/
def Unsaid [Kraken.Labels] (rt : Runtime) (tb e : BitVec 64) (s : MachineState) : Prop := ∀ (f : LibcWitness.Fn) (u : MachineState), s.pc = Kraken.label! f.label → f.Ok rt tb e s.data u

/-- **The answers that are given**: a `malloc` is refused, and a call with no contract returns `0`, or `3` from `open64`, and writes nothing. -/
def GivesN [Kraken.Labels] (rt : Runtime) (tb e : BitVec 64) (s t : MachineState) : Prop :=
  (s.pc = Kraken.label! "malloc" → t = back s.data 0#64 s.data.dmem) ∧
    (Unsaid rt tb e s → ∃ v, (s.pc = Kraken.label! "open64" → v = 3#64) ∧ (s.pc ≠ Kraken.label! "open64" → v = 0#64) ∧ t = back s.data v s.data.dmem)

/-- **`hostS`'s program beside this library.** -/
@[instance_reducible] noncomputable def hostN (B : Nat) (tb : BitVec 64) : Host := contractHost hostS (wrt B) tb bumpW (@GivesN (@instLabelsOfHost hostS) (wrt B) tb bumpW)

end

public section

/-! ## The kernel of `TOPOLOGY`'s setup -/

section
variable [Host] {B S : Nat} {tb : BitVec 64}

/-- **The C library and the kernel of `TOPOLOGY`'s setup, beside a library that gives these answers.** `hz`, `hs`: the functions of the kernel that are no entries of the library. -/
theorem setupLibc_beside (M : Meets (wrt B) tb bumpW) (hR : Host.refuses) (hne : ∀ f g : LibcWitness.Fn, Kraken.label! f.label = Kraken.label! g.label → f = g)
    (hA : ∀ s t, Host.library.entry s.pc → Host.library.ans s t → GivesN (wrt B) tb bumpW s t) (hdf : DfKept) (hz : ∀ l ∈ zeroLabels, l ≠ "read" → ∃ k, NativeRustcX64.Placed (zeroCode l) k) (hs : ∃ k, NativeRustcX64.Placed Threads.sysconfCode k) :
    SetupLibc (wrt B) S tb bumpW := by
  have C := fun S ↦ ((M.answers (S := S) hne hR).contracts M.plt).1
  have D := fun S ↦ ((M.answers (S := S) hne hR).contracts M.plt).2
  have call : ∀ (f : LibcWitness.Fn) {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}, (∀ m, P m → ∀ t, Host.library.ans ⟨m, Kraken.label! f.label⟩ t → Ret Q m t) → CallSpec OnRuns f.label P Q := fun f P Q h ↦
    onRuns_of fun m hm ↦ .step _ (Ret Q m) (fun _ ↦ .inl ⟨M.entry f, fun t ht ↦ h m hm t ht⟩) fun _ h ↦ .done _ h
  exact {
    hrk := ⟨M.errno, fun σ ↦ call .read fun m h t ht ↦ by
      by_cases hL : LenOk (reg m .rdx)
      · obtain ⟨a, b, c, d, -⟩ := M.ans .read _ t rfl ht S σ ⟨h.1, hL, h.2.2⟩
        exact ⟨a, b, c.mono fun _ _ _ _ _ ↦ trivial, d⟩
      · obtain ⟨v, -, hv, rfl⟩ := (hA _ t (M.entry .read) ht).2 fun f u hf ↦ by
          obtain rfl : LibcWitness.Fn.read = f := hne .read f hf
          exact fun _ _ h ↦ absurd h.2.1 hL
        obtain rfl := hv fun e ↦ nomatch hne .read .open64 e
        have r0 : reg (back m 0#64 m.dmem).data .rax = 0#64 := back_rax
        exact ret_back ⟨(io_back h.1 fun h ↦ by have := h.1; rw [r0] at this; exact absurd this (by decide)).mono fun _ _ _ _ _ ↦ trivial, .inr (by rw [r0]; exact Nat.zero_le _)⟩,
      fun σ ↦ call .open64 fun m ⟨h, n, hc, hn⟩ t ht ↦ by
      by_cases hL : BytesAt m.dmem (reg m .rdi) urandomPath ∧ reg m .rsi = 524288#64 ∧ reg m .rdx = 438#64
      · have h13 : 13 ≤ n + 1 := by
          by_contra hx
          have h1 := hL.1 n (by show n < 13; omega)
          rw [hn] at h1
          have : ∀ i : Fin 12, urandomPath[i.val]'(Nat.lt_trans i.isLt (by decide)) ≠ 0 := by decide
          exact this ⟨n, by omega⟩ (Option.some.inj h1).symm
        obtain ⟨a, b, c, -⟩ := M.ans .open64 _ t rfl ht S σ ⟨h, ⟨fun i hi ↦ hc.1 i (Nat.lt_of_lt_of_le hi h13), Nat.le_trans (Nat.add_le_add_left h13 _) hc.2.1, fun i hi ↦ hc.2.2 i (Nat.lt_of_lt_of_le hi h13)⟩, hL⟩
        exact ⟨a, b, c.mono fun _ _ _ _ _ ↦ trivial⟩
      · obtain ⟨v, hv, -, rfl⟩ := (hA _ t (M.entry .open64) ht).2 fun f u hf ↦ by
          obtain rfl : LibcWitness.Fn.open64 = f := hne .open64 f hf
          exact fun _ _ h ↦ absurd h.2.2 hL
        obtain rfl := hv rfl
        have r0 : reg (back m 3#64 m.dmem).data .rax = 3#64 := back_rax
        exact ret_back ((io_back h fun h ↦ by have := h.1; rw [r0] at this; exact absurd this (by decide)).mono fun _ _ _ _ _ ↦ trivial)⟩
    keys := ⟨seenE, fun _ ht _ ↦ M.callsOn ht⟩
    libc := topoLibc_parts hdf hz hs fun σ ↦ call .syscall fun m h t ht ↦ by
      obtain ⟨v, -, hv, rfl⟩ := (hA _ t (M.entry .syscall) ht).2 fun f u hf ↦ by
        obtain rfl : LibcWitness.Fn.syscall = f := hne .syscall f hf
        have h1 := h.2.1
        exact ⟨fun _ _ h ↦ absurd h.2.1 (by dsimp only; omega), fun _ h ↦ absurd h.1.2.1 (by dsimp only; omega)⟩
      obtain rfl := hv fun e ↦ nomatch hne .syscall .open64 e
      exact ret_back ⟨once_ok h.1 rfl (back_saved kept_self) h.1.2.1, fun h ↦ h⟩
    malloc := (C _).malloc
    realloc := (C _).realloc
    memalign := (C _).memalign
    free := (C _).free
    memcpy := (C _).memcpy
    memset := (C _).memset
    bcmp := D _
    tls := (C _).tls
    plt := M.plt }

/-- **All of `RuntimeCode`, with a setup of `TOPOLOGY` that returns.** -/
theorem runtimeCode_beside {Sw kl : Nat} {rt : Runtime} (T : PoolPieces kl) (hC : SetupCode) {Sc : Nat} {e : BitVec 64} (hL : SetupLibc rt Sc tb e) (hS : 2400 + Sc ≤ rt.budget) (hd : ∃ i, NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelDrain.code i)
    (L : ∀ S, LibraryAnswers rt S tb) (hplt : PltJmp "__tls_get_addr") (hcur : rt.current = addrOf currentDtpoffLabel) (hpre : ∀ σ, rt.pre σ) (hown : OwnFixed rt) (ht0 : addrOf topologyLabel ≠ 0)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hP : addrOf poolLabel ≠ 0) (h2 : rt.budget ≤ 2096688) (off : Nat) : RuntimeCode rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off := by
  obtain ⟨_, hon⟩ := T.once
  obtain ⟨_, hdr⟩ := hd
  obtain ⟨Sp, S0, k0, k1, St, lib, P⟩ := poolLibrary_beside T L hplt hP (by omega) h2 off
  have hD := fun S' ↦ drain_answers (S := S') (off := off) (L rt.budget) hplt hown hon hdr htn
  exact ⟨⟨Nat.le_refl _, hcur, hpre⟩, rfl, hplt, fun σ m hm ↦ (topology_init_ends hC hL hS ht0 σ m hm).mono fun _ h ↦ h.imp_right fun h ↦ h.imp TopoStop.stop,
    (poolInitEnds_of_spawn P.entry P.once P.loop hP P.spawn P.stack P.stack' P.malloc P.realloc P.memalign P.memcpy P.cxa P.tls P.plt).up P.budget, hD _, fun S' _ _ ↦ hD S', fun _ ↦ OnceWalk.onceCall_spec hon⟩

end

/-! ## The entries of the library -/

theorem spotsS : spotsOk libS = true := by heavy_decide

theorem libS_in : ∃ k, @NativeRustcX64.Placed hostS libS k := libS_part (self_infix _)

theorem differS : ∀ f g : LibcWitness.Fn, @Kraken.Labels.label! (@instLabelsOfHost hostS) f.label = @Kraken.Labels.label! (@instLabelsOfHost hostS) g.label → f = g :=
  let ⟨_, hG⟩ := libS_in; @entries_differ hostS _ _ hG spotsS

private theorem libS_head : ∃ l, libS[0]? = some (Kraken.Directive.label l) := by
  have h : (match libS[0]? with | some (Kraken.Directive.label _) => true | _ => false) = true := by decide +kernel
  split at h
  · next l e => exact ⟨l, e⟩
  · cases h

section
variable {B : Nat} {tb : BitVec 64}

/-! ## The program -/

theorem labelsN : @instLabelsOfHost (hostN B tb) = @instLabelsOfHost hostS := contract_labels

theorem addrN (k : Nat) : @Host.addrOf (hostN B tb) k = @Host.addrOf hostS k := contract_addrOf k

/-- **Each pinned function is placed**, where it is at `hostS`. -/
theorem placedN_at {f : SeqHost.Fn} (hf : f ∈ functions) {k : Nat} (h : @NativeRustcX64.Placed hostS f.code k) : @NativeRustcX64.Placed (hostN B tb) f.code k :=
  let ⟨_, hG⟩ := libS_in; contract_placed h fun _ hi hz ↦ @entries_off hostS _ _ hG spotsS _ _ h (ColdLib.fn_apart_of libS_head labelsS.code hf) _ hi hz

theorem placedN {f : SeqHost.Fn} (hf : f ∈ functions) : ∃ k, @NativeRustcX64.Placed (hostN B tb) f.code k := (placedS hf).imp fun _ ↦ placedN_at hf

theorem listN : @ListPlaced (hostN B tb) := @PlacedLists.list_of (hostN B tb) fun _ h ↦ placedN h

theorem moreN : @MorePlaced (hostN B tb) := @PlacedLists.more_of (hostN B tb) fun _ h ↦ placedN h

/-- **A part of `hostS`'s library with no entry in it is placed.** -/
theorem partN {F : List Directive} {j : Nat} (hj : F.IsInfixAt libS j) (ho : spotsOff libS j F.length = true) : ∃ k, @NativeRustcX64.Placed (hostN B tb) F k := by
  obtain ⟨b, hG⟩ : ∃ b, @NativeRustcX64.Placed hostS libS b := libS_in
  have hG1 : libS.IsInfixAt (placeProg codes callLabels ++ libS) b := hG.1
  have hi : F.IsInfixAt (placeProg codes callLabels ++ libS) (b + j) := by
    rcases eq_or_ne F [] with rfl | h0
    · exact List.nil_prefix
    · exact hj.trans hG1 h0
  have hp : @NativeRustcX64.Placed hostS F (b + j) := seq_placed (hb := lib_lt (Nat.le_trans (joined_bytes codes) size_ok) few_ok libS_size) (lib_nodup labelsS) hi
  exact ⟨b + j, contract_placed hp fun i hi hz ↦ @entries_off_part hostS _ _ hG spotsS _ _ ho _ hi hz⟩

private theorem kernelN {F : List Directive} {j : Nat} (h : F.IsInfixAt kernelCode j) (ho : spotsOff libS ((libcOf libNames ++ Common.Memcpy.code).length + (Common.Memset.code.length + (getenvCode.length + j))) F.length = true) :
    ∃ k, @NativeRustcX64.Placed (hostN B tb) F k := partN (infix_right (infix_right (infix_left (infix_right h)))) ho

private theorem threadsN {F : List Directive} {j : Nat} (h : F.IsInfixAt threadsCode j) (ho : spotsOff libS ((libcOf libNames ++ Common.Memcpy.code).length + (Common.Memset.code.length + ((getenvCode ++ kernelCode).length + j))) F.length = true) :
    ∃ k, @NativeRustcX64.Placed (hostN B tb) F k := partN (infix_right (infix_right (infix_right (infix_left (infix_left h))))) ho

private theorem zeros_at {l : Label} : ∀ {L : List Label} {n : Nat}, L[n]? = some l → (zeroCode l).IsInfixAt (L.flatMap zeroCode) ((L.take n).flatMap zeroCode).length
  | a :: L, 0, h => by
    obtain rfl : a = l := by simpa using h
    exact infix_left (self_infix _)
  | a :: L, n + 1, h => by
    have h1 := infix_right (p := zeroCode a) (zeros_at (L := L) (n := n) (by simpa using h))
    rw [List.take_succ_cons, List.flatMap_cons, List.length_append, List.flatMap_cons]
    exact h1

private theorem zeroN {l : Label} (n : Nat) (hn : zeroLabels[n]? = some l)
    (ho : spotsOff libS ((libcOf libNames ++ Common.Memcpy.code).length + (Common.Memset.code.length + (getenvCode.length + ((zeroLabels.take n).flatMap zeroCode).length))) (zeroCode l).length = true) : ∃ k, @NativeRustcX64.Placed (hostN B tb) (zeroCode l) k :=
  kernelN (infix_left (zeros_at hn)) ho

/-- **The kernel's functions that are no entries of the library are placed.** -/
theorem zerosN : ∀ l ∈ zeroLabels, l ≠ "read" → ∃ k, @NativeRustcX64.Placed (hostN B tb) (zeroCode l) k := by
  intro l hl hr
  simp only [zeroLabels, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact zeroN 0 rfl (by heavy_decide)
  · exact zeroN 1 rfl (by heavy_decide)
  · exact zeroN 2 rfl (by heavy_decide)
  · exact zeroN 3 rfl (by heavy_decide)
  · exact zeroN 4 rfl (by heavy_decide)
  · exact zeroN 5 rfl (by heavy_decide)
  · exact absurd rfl hr

theorem attrInitN : ∃ k, @NativeRustcX64.Placed (hostN B tb) attrInitCode k := threadsN (infix_left (infix_left (self_infix _))) (by heavy_decide)
theorem attrStackN : ∃ k, @NativeRustcX64.Placed (hostN B tb) attrStackCode k := threadsN (infix_left (infix_right (self_infix _))) (by heavy_decide)
theorem attrDestroyN : ∃ k, @NativeRustcX64.Placed (hostN B tb) attrDestroyCode k := threadsN (infix_right (infix_left (infix_left (self_infix _)))) (by heavy_decide)
theorem sysconfN : ∃ k, @NativeRustcX64.Placed (hostN B tb) sysconfCode k := threadsN (infix_right (infix_right (infix_left (infix_left (self_infix _))))) (by heavy_decide)

/-- **The code of `POOL`'s setup is placed**, the closure's where it is at `hostS`. -/
theorem piecesN {kl : Nat} (hl : @NativeRustcX64.Placed hostS ProverX64V3Clmul.Pool.ParallelPoolClosure02.code kl) : @PoolPieces (hostN B tb) kl :=
  @PoolPieces.mk (hostN B tb) kl (placedN (f := Place.Pool1.fParallelPoolClosure0) (inPool1 _ (by simp [Place.Pool1.fns]))) (placedN (f := Place.Isa1.fOnceCall) (inIsa1 _ (by simp [Place.Isa1.fns])))
    (@loop_of (hostN B tb) kl (placedN_at (f := Place.Pool1.fParallelPoolClosure02) (inPool1 _ (by simp [Place.Pool1.fns])) hl) fun h ↦ placedN (setup_in h))
    ⟨attrInitN, attrStackN, attrDestroyN, sysconfN, threadsN (infix_right (infix_right (infix_left (infix_right (self_infix _))))) (by heavy_decide), threadsN (infix_right (infix_right (infix_right (infix_left (self_infix _))))) (by heavy_decide),
      threadsN (infix_right (infix_right (infix_right (infix_right (self_infix _))))) (by heavy_decide)⟩
    (partN (infix_right (infix_right (infix_left (infix_left (self_infix _))))) (by heavy_decide)) (partN (infix_right (infix_right (infix_right (infix_left (infix_right (infix_left (self_infix _))))))) (by heavy_decide))

/-! ## The library -/

theorem meetsN : @Meets (hostN B tb) (wrt B) tb bumpW := contract_meets

theorem differN : ∀ f g : LibcWitness.Fn, @Kraken.Labels.label! (@instLabelsOfHost (hostN B tb)) f.label = @Kraken.Labels.label! (@instLabelsOfHost (hostN B tb)) g.label → f = g := by
  rw [labelsN]; exact differS

theorem refusesN : @Host.refuses (hostN B tb) := trivial

/-- **The library answers each call with its return, as the contract of the function says**, for calls with any stack. -/
theorem answersN (S : Nat) : @LibraryAnswers (hostN B tb) (wrt B) S tb := @Meets.answers (hostN B tb) _ _ _ _ meetsN differN refusesN

theorem pltN : @PltJmp (hostN B tb) "__tls_get_addr" := @Meets.plt (hostN B tb) _ _ _ meetsN

/-- **The library's answers**: what the contracts allow, and `GivesN` leaves. -/
theorem givesN (s t : MachineState) (h : (@Host.library (hostN B tb)).ans s t) : @GivesN (@instLabelsOfHost (hostN B tb)) (wrt B) tb bumpW s t := by
  rw [labelsN]; exact h.2

/-- **A `malloc` is refused.** -/
theorem mallocN (s : MachineState) (h : s.pc = @Kraken.Labels.label! (@instLabelsOfHost (hostN B tb)) "malloc") :
    (@Host.library (hostN B tb)).entry s.pc ∧ ∀ t, (@Host.library (hostN B tb)).ans s t → t = back s.data 0#64 s.data.dmem :=
  ⟨by rw [h]; exact @Meets.entry (hostN B tb) _ _ _ meetsN .malloc, fun t ht ↦ (givesN s t ht).1 h⟩

/-- **There is an execution from each state.** -/
theorem traceN (s : MachineState) : ∃ r, @Trace (hostN B tb) r ∧ r 0 = s := by
  refine @trace_exists (hostN B tb) (fun s hs ↦ contract_answers (K := hostS) differS wrt_erase wrt_errno (fun s ⟨t, ht⟩ ↦ ?_) s hs) s
  by_cases hm : s.pc = @Kraken.Labels.label! (@instLabelsOfHost hostS) "malloc"
  · refine ⟨back s.data 0#64 s.data.dmem, ⟨rfl, fun f hf ↦ ?_⟩, fun _ ↦ rfl, fun _ ↦ ⟨0#64, fun e ↦ nomatch differS .malloc .open64 (hm.symm.trans e), fun _ ↦ rfl, rfl⟩⟩
    obtain rfl : LibcWitness.Fn.malloc = f := differS .malloc f (hm.symm.trans hf)
    exact @malloc_refused (@instLabelsOfHost hostS) _ _ _ _
  by_cases hU : @Unsaid (@instLabelsOfHost hostS) (wrt B) tb bumpW s
  · by_cases ho : s.pc = @Kraken.Labels.label! (@instLabelsOfHost hostS) "open64"
    · exact ⟨back s.data 3#64 s.data.dmem, ⟨rfl, fun f hf ↦ hU f _ hf⟩, fun h ↦ absurd h hm, fun _ ↦ ⟨3#64, fun _ ↦ rfl, fun h ↦ absurd ho h, rfl⟩⟩
    · exact ⟨back s.data 0#64 s.data.dmem, ⟨rfl, fun f hf ↦ hU f _ hf⟩, fun h ↦ absurd h hm, fun _ ↦ ⟨0#64, fun h ↦ absurd h ho, fun _ ↦ rfl, rfl⟩⟩
  · exact ⟨t, ht, fun h ↦ absurd h hm, fun h ↦ absurd h hU⟩

/-! ## The two setups -/

/-- **The C library and the kernel of `TOPOLOGY`'s setup.** -/
theorem setupLibcN (S : Nat) : @SetupLibc (hostN B tb) (wrt B) S tb bumpW :=
  @setupLibc_beside (hostN B tb) B S tb meetsN refusesN differN (fun s t _ h ↦ givesN s t h) (@DfKept.mask hostS _ _ dfKeptS) zerosN sysconfN

theorem setupCodeN : @SetupCode (hostN B tb) := @setupCode_of (hostN B tb) fun h ↦ placedN (setup_in h)

private theorem topologyN : @addrOf (@instLabelsOfHost (hostN B tb)) topologyLabel ≠ 0 := by rw [labelsN]; exact topology_ne

private theorem poolN : @addrOf (@instLabelsOfHost (hostN B tb)) poolLabel ≠ 0 := by rw [labelsN]; exact poolS_ne

/-- **The code and the library of both setups**, for each budget from `2400` bytes on that a thread's stack can hold. -/
theorem partsN {kl : Nat} (hl : @NativeRustcX64.Placed hostS ProverX64V3Clmul.Pool.ParallelPoolClosure02.code kl) (h1 : 2400 ≤ B) (h2 : B ≤ 2096688) (off : Nat) : @SetupParts (hostN B tb) (wrt B) tb off kl (@StartRefused (@instLabelsOfHost (hostN B tb))) :=
  @SetupParts.mk (hostN B tb) _ _ _ _ _ setupCodeN topologyN ⟨0, bumpW, setupLibcN 0, h1⟩
    (let ⟨Sp, S0, k0, k1, St, lib, h⟩ := @poolLibrary_beside (hostN B tb) (wrt B) tb kl (piecesN hl) answersN pltN poolN (Nat.le_trans (by decide) h1) h2 off; ⟨Sp, S0, k0, k1, St, lib, refAttrs, noKeys, h⟩)

/-- **What the end theorems ask of the runtime beside the C library.** -/
theorem codeN (h1 : 2400 ≤ B) (h2 : B ≤ 2096688) (Sw off : Nat) : @RuntimeCode (hostN B tb) (wrt B) B Sw tb (tb + @addrOf (@instLabelsOfHost (hostN B tb)) workerIdDtpoffLabel) off := by
  obtain ⟨_, hl⟩ := loopS
  exact @runtimeCode_beside (hostN B tb) tb Sw _ (wrt B) (piecesN hl.closure) setupCodeN 0 bumpW (setupLibcN 0) h1 (placedN (f := Place.Pool1.fParallelDrain) (inPool1 _ (by simp [Place.Pool1.fns]))) answersN pltN
    (by rw [labelsN]; exact currentS B) (fun _ ↦ trivial) (DrainWalk.ownFixed_witness _) topologyN (by rw [labelsN]; exact topology_wrapS) poolN h2 off

private theorem setup_apart : (setupFns.all fun f ↦ apart f.code ProverX64V3Clmul.Execute.SegmentsRun.code) = true := by heavy_decide

/-- **`POOL`'s setup with its library also where a directive of `segments::run` is data.** -/
theorem poolN_cut {kl ks n : Nat} (hl : @NativeRustcX64.Placed hostS ProverX64V3Clmul.Pool.ParallelPoolClosure02.code kl) (hks : @NativeRustcX64.Placed (hostN B tb) ProverX64V3Clmul.Execute.SegmentsRun.code ks) (hn : siteOk ProverX64V3Clmul.Execute.SegmentsRun.code n = true)
    (h1 : 1312 ≤ B) (h2 : B ≤ 2096688) (off : Nat) : @PoolCodeAt (hostN B tb) (ks + n) (wrt B) tb off kl := by
  have cut : ∀ {F : List Directive}, apart F ProverX64V3Clmul.Execute.SegmentsRun.code = true → (∃ k, @NativeRustcX64.Placed (hostN B tb) F k) → ∃ k, @NativeRustcX64.Placed (@cutHost (hostN B tb) (ks + n)) F k := fun ha h ↦ h.imp fun _ h ↦ @placed_cut (hostN B tb) _ _ _ _ _ hks hn ha h
  have fn : ∀ {f : SeqHost.Fn}, f ∈ setupFns → apart f.code ProverX64V3Clmul.Execute.SegmentsRun.code = true := fun h ↦ List.all_eq_true.1 setup_apart _ h
  have cf : ∀ {f : SeqHost.Fn}, f ∈ setupFns → ∃ k, @NativeRustcX64.Placed (@cutHost (hostN B tb) (ks + n)) f.code k := fun h ↦ cut (fn h) (placedN (setup_in h))
  have inP : ∀ {f : SeqHost.Fn}, f ∈ Place.Pool1.fns → f ∈ setupFns := fun h ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))
  have inI : ∀ {f : SeqHost.Fn}, f ∈ Place.Isa1.fns → f ∈ setupFns := fun h ↦ List.mem_append_right _ (List.mem_append_left _ h)
  obtain ⟨-, -, hL, ⟨a1, a2, a3, a4, a5, a6, a7⟩, hg, hs⟩ := piecesN (B := B) (tb := tb) hl
  have T : @PoolPieces (@cutHost (hostN B tb) (ks + n)) kl := @PoolPieces.mk (@cutHost (hostN B tb) (ks + n)) kl (cf (f := Place.Pool1.fParallelPoolClosure0) (inP (by simp [Place.Pool1.fns]))) (cf (f := Place.Isa1.fOnceCall) (inI (by simp [Place.Isa1.fns])))
    (@loop_of (@cutHost (hostN B tb) (ks + n)) kl (@placed_cut (hostN B tb) _ _ _ _ _ hks hn (fn (f := Place.Pool1.fParallelPoolClosure02) (inP (by simp [Place.Pool1.fns]))) (placedN_at (f := Place.Pool1.fParallelPoolClosure02) (inPool1 _ (by simp [Place.Pool1.fns])) hl)) cf)
    ⟨cut (by decide +kernel) a1, cut (by decide +kernel) a2, cut (by decide +kernel) a3, cut (by decide +kernel) a4, cut (by decide +kernel) a5, cut (by decide +kernel) a6, cut (by decide +kernel) a7⟩ (cut (by decide +kernel) hg) (cut (by decide +kernel) hs)
  obtain ⟨Sp, S0, k0, k1, St, lib, h⟩ := @poolLibrary_beside (@cutHost (hostN B tb) (ks + n)) (wrt B) tb kl T (fun S ↦ @LibraryAnswers.masked (hostN B tb) _ _ _ _ _ (answersN S)) (@Meets.plt (@cutHost (hostN B tb) (ks + n)) _ _ _ (@Meets.mask (hostN B tb) _ _ _ meetsN _))
    (by rw [mask_inst]; exact poolN) h1 h2 off
  exact ⟨Sp, S0, k0, k1, St, lib, refAttrs, noKeys, h⟩

/-! ## The ends of a run with no memory -/

theorem endsN : @EndsPlaced (hostN B tb) :=
  @EndsPlaced.mk (hostN B tb) (placedN (f := Place.Isa1.fRawVecHandleError) (inIsa1 _ (by simp [Place.Isa1.fns]))) (kernelN (infix_right (infix_right (infix_right (infix_right (infix_right (infix_left (self_infix _))))))) (by heavy_decide)) attrInitN attrStackN attrDestroyN

theorem chainN : ∃ k0 k1 k2 k3 k4, @Abort.ChainPlaced (hostN B tb) k0 k1 k2 k3 k4 :=
  let ⟨k0, h0⟩ := placedN (f := Place.Isa1.fRawVecHandleError) (inIsa1 _ (by simp [Place.Isa1.fns]))
  let ⟨k1, h1⟩ := placedN (f := Place.Isa1.fAllocHandleAllocError) (inIsa1 _ (by simp [Place.Isa1.fns]))
  let ⟨k2, h2⟩ := placedN (f := Place.Isa1.fRustcRustAllocErrorHandler) (inIsa1 _ (by simp [Place.Isa1.fns]))
  let ⟨k3, h3⟩ := placedN (f := Place.Isa1.fAllocRustOom) (inIsa1 _ (by simp [Place.Isa1.fns]))
  let ⟨k4, h4⟩ := kernelN (infix_right (infix_right (infix_right (infix_right (infix_left (self_infix _)))))) (by heavy_decide)
  ⟨k0, k1, k2, k3, k4, @Abort.ChainPlaced.mk (hostN B tb) k0 k1 k2 k3 k4 h0 h1 h2 h3 h4⟩

theorem abortN : @AbortApart (@instLabelsOfHost (hostN B tb)) := by rw [labelsN]; exact abortS

/-- **No entry of the library is where a function or this part of `hostS`'s library begins.** -/
theorem headN {F : List Directive} {l : Label} {d : Directive} (hF : ∃ k, @NativeRustcX64.Placed (hostN B tb) F k) (h0 : F[0]? = some (.label l)) (h1 : F[1]? = some d) (hz : ∀ k : Nat, @NativeRustcX64.Placed (hostN B tb) F k → 0 < @Kraken.Layout.size _ _ (@Host.prog (hostN B tb)) (@Host.layout (hostN B tb)) (k + 1))
    (hd : ¬ IsData d) : ¬ (@Host.library (hostN B tb)).entry (@Kraken.Labels.label! (@instLabelsOfHost (hostN B tb)) l) := by
  obtain ⟨k, hk⟩ := hF
  intro he
  have e : @Kraken.Labels.label! (@instLabelsOfHost (hostN B tb)) l = @Host.addrOf (hostN B tb) (k + 1) := @Abort.label_next (hostN B tb) _ _ _ _ hk h0
  rw [e] at he
  exact hd ((@Host.library (hostN B tb)).off (k + 1) d (hk.1.getElem?_of h1 rfl) (hz k hk) he)

end

end

#guard_axioms setupLibc_beside
#guard_axioms traceN
#guard_axioms codeN
#guard_axioms partsN
#guard_axioms poolN_cut

end ProverAsm.Witness.StopLib
