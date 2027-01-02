import ProverX64V3Clmul.Shim.ExecuteJoin.StartCause
import ProverX64V3Clmul.Shim.ExecuteJoin.EntryToStart
import ProverX64V3Clmul.Shim.ExecuteJoin.Closed
import ProverX64V3Clmul.Runtime.Witness.Joint.TwoCalls
import ProverAsm.Runtime.LibcWitness.ContractGrant
import ProverAsm.Witness.ColdLibFacts
import ProverAsm.Heavy

/-!
# The cause of a failure of `start`, beside a library and with a pool of two threads (x86-64)

`host2` (`Witness/ColdLib.lean`) has each of the prover's functions, the handlers of a failed allocation too, and a C library as code. `hostC` is its program beside the library that does what its contracts allow (`contractHost`): each request for memory can be granted or refused there.

**`start_cause_two`**: what `start_cause_at` asks for holds together at the call of `start` in `leanvm_prover_execute`, where a pool of two threads is ready. So in each execution from there `start` returns with a program, or a request of this execution was refused
before the failure; with no refused request the failure is excluded; and the library grants each `malloc` that its heap has room for.

It is a model: one input of one instruction. That no request of an execution is refused is not shown: the heap has 256 MB, and how much `start` asks for is not said. `calloc`, `realloc` and `posix_memalign` may refuse in this model where there is room.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Cause ProverAsm.Runtime.LibcWitness ProverAsm.Statement ProverAsm.Statement.Closed
open Frozen.P08 (Clear exitHost)
open Frozen.P06 (RandomBytesEnd)
open ProverAsm.Runtime.Hrk (HrkCallsOn PathMaskAt)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.DispKit (BackFrom InBody LibraryAnswers Trace noStops off_site offOk_mk siteOk site_in trace_exists)
open ProverX64V3Clmul.Shim.StartK
open ProverAsm.Witness ProverAsm.Witness.ColdLib ProverAsm.Witness.LibHost ProverAsm.Witness.Place ProverAsm.Witness.Place.All

/-- The code of `host2`'s own C library. -/
def LibCode (a : Int64) : Prop := ∃ k, @NativeRustcX64.Placed host2 (libcOf libNames) k ∧ @InBody host2 k (libcOf libNames).length a

/-- **Each `malloc` that has room is granted**, if it returns outside the library. -/
def Granted (s t : MachineState) : Prop := @Grants host2 (400 + 1312) LibCode s t

/-- **`host2` beside the library of contracts** for the runtime `rt`, whose thread's block is at `tb`. It grants each `malloc` that its heap has room for. -/
@[instance_reducible] noncomputable def hostC (rt : Runtime) (tb : BitVec 64) : Host := contractHost host2 rt tb bumpW Granted

/-- The code where the call of `start` ends: the entry that called it, and the handlers of a failed allocation, each with its label. -/
def exitCodes : List (Kraken.Label × List Directive) :=
  [("_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error", Isa.AllocHandleAllocError.code), ("_RNvCs5fGHjzWXRav_7___rustc26___rust_alloc_error_handler", Isa.RustcRustAllocErrorHandler.code),
    ("_RNvNtCs8ZKwes1zzDd_3std5alloc8rust_oom", Isa.AllocRustOom.code), ("_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error", Isa.RawVecHandleError.code)]

/-! ## The places -/

private theorem spots2 : spotsOk lib2 = true := by heavy_decide

private theorem bodies_lib : ((Prove.LeanvmProverExecute.code :: startBodies ++ exitCodes.map Prod.snd).all fun F ↦ apart F lib2) = true := by heavy_decide

private theorem bodies_exit : (startBodies.all fun F ↦ apart F Prove.LeanvmProverExecute.code && exitCodes.all fun G ↦ apart F G.2) = true := by heavy_decide

private theorem exit_first : (exitCodes.all fun G ↦ siteOk G.2 0 && match G.2[0]? with | some (Kraken.Directive.label l) => l == G.1 | _ => false) = true := by decide +kernel

private theorem exit_call : siteOk Prove.LeanvmProverExecute.code 12 = true := by decide +kernel

private theorem exit_labels : ∀ l ∈ allocFailureEntries, ∃ G ∈ exitCodes, G.1 = l := by decide +kernel

private theorem lib2_in : ∃ k, @Placed host2 lib2 k := lib2_part (self_infix _)

private theorem code_off {F : List Directive} {k : Nat} (hF : F ∈ Prove.LeanvmProverExecute.code :: startBodies ++ exitCodes.map Prod.snd) (hp : @Placed host2 F k) :
    ∀ i < F.length, 0 < @Kraken.Layout.size _ _ (@Host.prog host2) (@Host.layout host2) (k + i) → ¬ @LibEntry (@instLabelsOfHost host2) (@Host.addrOf host2 (k + i)) :=
  let ⟨_, hG⟩ := lib2_in; fun _ hi hz ↦ @entries_off host2 _ _ hG spots2 _ _ hp (List.all_eq_true.1 bodies_lib F hF) _ hi hz

private theorem differ2 : ∀ f g : Fn, @Kraken.Labels.label! (@instLabelsOfHost host2) f.label = @Kraken.Labels.label! (@instLabelsOfHost host2) g.label → f = g :=
  let ⟨_, hG⟩ := lib2_in; @entries_differ host2 _ _ hG spots2

private theorem exit_placed : ∀ G ∈ exitCodes, ∃ k, @Placed host2 G.2 k := by
  intro G hG
  simp only [exitCodes, List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl | rfl | rfl
  · exact placed2 (f := Place.Isa1.fAllocHandleAllocError) (in_Isa1 (by simp [Place.Isa1.fns]))
  · exact placed2 (f := Place.Isa1.fRustcRustAllocErrorHandler) (in_Isa1 (by simp [Place.Isa1.fns]))
  · exact placed2 (f := Place.Isa1.fAllocRustOom) (in_Isa1 (by simp [Place.Isa1.fns]))
  · exact placed2 (f := Place.Isa1.fRawVecHandleError) (in_Isa1 (by simp [Place.Isa1.fns]))

/-- **An address where the call of `start` ends** is that of an instruction of the entry or of a handler. -/
private theorem exit_at [Host] {s : MachineState} {k : Nat} (hk : Placed Prove.LeanvmProverExecute.code k) (he : ∀ G ∈ exitCodes, ∃ k, Placed G.2 k) (hr : retOf s.data = Host.addrOf (k + 12)) {a : Int64} (ha : a ∈ startExits s) :
    ∃ G ∈ Prove.LeanvmProverExecute.code :: exitCodes.map Prod.snd, ∃ b i, Placed G b ∧ siteOk G i = true ∧ a = Host.addrOf (b + i) := by
  rcases List.mem_cons.1 ha with rfl | ha
  · exact ⟨_, List.mem_cons_self, k, 12, hk, exit_call, hr⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    obtain ⟨G, hG, rfl⟩ := exit_labels l hl
    obtain ⟨b, hb⟩ := he G hG
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 exit_first G hG)
    refine ⟨G.2, List.mem_cons_of_mem _ (List.mem_map_of_mem hG), b, 0, hb, h1, ?_⟩
    split at h2
    · next l' e => exact hb.label (j := 0) (by rw [e, beq_iff_eq.1 h2])
    · cases h2

/-- **`start`'s code is clear of them.** -/
private theorem clear_of [Host] {s : MachineState} {k : Nat} (hk : Placed Prove.LeanvmProverExecute.code k) (he : ∀ G ∈ exitCodes, ∃ k, Placed G.2 k) (hr : retOf s.data = Host.addrOf (k + 12)) : Clear startBodies (startExits s) := fun F hF kF hp a ha hb ↦ by
  obtain ⟨G, hG, b, i, h1, h2, rfl⟩ := exit_at hk he hr ha
  obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 bodies_exit F hF)
  have hap : apart F G = true := by
    rcases List.mem_cons.1 hG with rfl | hG
    · exact h3
    · obtain ⟨G', hG', rfl⟩ := List.mem_map.1 hG
      exact List.all_eq_true.1 h4 G' hG'
  exact off_site (offOk_mk hap h2 (Nat.le_refl _)) hp h1 hb

section
variable {rt : Runtime} {tb : BitVec 64}

private theorem code_c {F : List Directive} {k : Nat} (hF : F ∈ Prove.LeanvmProverExecute.code :: startBodies ++ exitCodes.map Prod.snd) (hp : @Placed host2 F k) : @Placed (hostC rt tb) F k := contract_placed hp (code_off hF hp)

private theorem body_c {F : List Directive} {k : Nat} (hF : F ∈ startBodies) (hp : @Placed host2 F k) : @Placed (hostC rt tb) F k := code_c (List.mem_append_left _ (List.mem_cons_of_mem _ hF)) hp

private theorem exit_c : ∀ G ∈ exitCodes, ∃ k, @Placed (hostC rt tb) G.2 k := fun G hG ↦ (exit_placed G hG).imp fun _ h ↦ code_c (List.mem_append_right _ (List.mem_map_of_mem hG)) h

/-- The same data as at the first host. -/
private theorem sameData_contract {K : Host} {e : BitVec 64} {more : MachineState → MachineState → Prop} (h : ∀ k, @NativeRustcX64.Placed K Prove.LeanvmProverPinDecodeOp.code k → @NativeRustcX64.Placed (contractHost K rt tb e more) Prove.LeanvmProverPinDecodeOp.code k) :
    SameData K (contractHost K rt tb e more) :=
  ⟨contract_labels, contract_addrOf, fun k ↦ ⟨fun hk ↦ Execute.ExecOnce.placed_unmask (H := K) decode_noData (contract_unplaced hk), h k⟩⟩

private theorem sameData_c : SameData host2 (hostC rt tb) := sameData_contract fun _ h ↦ body_c (List.mem_of_getElem? (i := 7) rfl) h

private theorem meets_c : @Meets (hostC rt tb) rt tb bumpW := contract_meets

/-- **What `start` needs of the host**, beside the library. -/
private theorem startHost_c {S : Nat} (L : @StartHost host2 rt S tb) : @StartHost (hostC rt tb) rt S tb := by
  have M := @meets_c rt tb
  have hR : @Host.refuses (hostC rt tb) := trivial
  let _ := hostC rt tb
  refine startHost_same L contract_labels (fun i F hi h ↦ h.imp fun _ h ↦ body_c (List.mem_of_getElem? hi) h) ?_ M.tls M.plt
  rintro ⟨kO, hO⟩
  exact ⟨M.memcpy, M.memmove, M.memset, M.malloc hR, M.calloc hR, M.realloc hR, M.memalign hR, M.free, fun _ ↦ ProverAsm.Runtime.OnceWalk.onceCall_spec hO⟩

/-- **The library beside an execution** from the call of `start` at `s`. -/
private theorem beside_c {S : Nat} {s : MachineState} {k : Nat} (hk : @Placed host2 Prove.LeanvmProverExecute.code k) (hr : retOf s.data = @Host.addrOf host2 (k + 12)) {r : Nat → MachineState} (ht : @Trace (hostC rt tb) r) :
    @LibraryBeside (hostC rt tb) rt S tb (@startExits (@instLabelsOfHost (hostC rt tb)) s) r ProverAsm.Runtime.LibcWitness.seenE bumpW := by
  have M := @meets_c rt tb
  have back : ∀ a ∈ @startExits (@instLabelsOfHost (hostC rt tb)) s, ¬ (@Host.library (hostC rt tb)).entry a := fun a ha he ↦ by
    rw [show @instLabelsOfHost (hostC rt tb) = _ from contract_labels] at ha
    have he := contract_entry.1 he
    let _ := host2
    obtain ⟨G, hG, b, i, h1, h2, rfl⟩ := exit_at hk exit_placed hr ha
    obtain ⟨p, -, -, h3, h4, h5⟩ := site_in h2 h1
    rw [h5] at he
    exact code_off (by
      rcases List.mem_cons.1 hG with rfl | hG
      · exact List.mem_append_left _ List.mem_cons_self
      · exact List.mem_append_right _ hG) h1 p h3 h4 he
  have dif : ∀ f g : Fn, @Kraken.Labels.label! (@instLabelsOfHost (hostC rt tb)) f.label = @Kraken.Labels.label! (@instLabelsOfHost (hostC rt tb)) g.label → f = g := by
    rw [show @instLabelsOfHost (hostC rt tb) = _ from contract_labels]; exact differ2
  let _ := hostC rt tb
  have N : @Meets (exitHost (startExits s)) rt tb bumpW := M.mask
  exact ⟨M.alloc dif, @Meets.memcpy (exitHost (startExits s)) _ _ _ _ N, @Meets.memmove (exitHost (startExits s)) _ _ _ _ N, @Meets.memset (exitHost (startExits s)) _ _ _ _ N, @Meets.free (exitHost (startExits s)) _ _ _ _ N,
    @Meets.tls (exitHost (startExits s)) _ _ _ _ N, @Meets.plt (exitHost (startExits s)) _ _ _ N, M.calls ht back, back⟩

end

/-- **The premises of `start_cause_at` at one state, beside a library**: what `start` needs of the host and of the state, and, for each execution from there, the library beside it. The call `c` is one of `leanvm_prover_execute` that is legal at `host2`. -/
structure AtCall (c : Call) (s : MachineState) : Prop where
  host : @StartHost (hostC c.rt c.tb) c.rt c.rt.budget c.tb
  room : c.rt.budget + 10608 + Start.fsz ≤ c.S
  valid : ValidInput c.x
  base : s.data.fsBase = @Host.tp (hostC c.rt c.tb)
  pc : s.pc = @Kraken.Labels.label! (@instLabelsOfHost (hostC c.rt c.tb)) startLabel
  pre : @StartPreK (hostC c.rt c.tb) c.rt c.S (InRegions (@startWrites (@instLabelsOfHost (hostC c.rt c.tb)) c.tb)) c.tb c.σ c.x c.R c.buf c.cap s.data
  mask : @PathMaskAt (@instLabelsOfHost (hostC c.rt c.tb)) s.data.dmem
  clear : @Clear (hostC c.rt c.tb) startBodies (@startExits (@instLabelsOfHost (hostC c.rt c.tb)) s)
  answers : @LibraryAnswers (hostC c.rt c.tb) c.rt c.rt.budget c.tb
  library : ∀ r, @Trace (hostC c.rt c.tb) r → @HrkCallsOn (hostC c.rt c.tb) r c.rt c.rt.budget bumpW seenE ∧ @LibraryBeside (hostC c.rt c.tb) c.rt c.rt.budget c.tb (@startExits (@instLabelsOfHost (hostC c.rt c.tb)) s) r seenE bumpW

attribute [local instance] host2 in
/-- **The premises hold together**, where a pool of two threads is ready at the call of `leanvm_prover_execute`, and there is an execution from that state. -/
theorem atCall_two : ∃ (c : Call) (s : MachineState), AtCall c s ∧ c.σ.tls 1 ≠ 0 ∧ @ProverAsm.Runtime.TopologyAt (@instLabelsOfHost host2) 2 c.m.dmem ∧ ¬ @ProverAsm.Runtime.PoolUninit (@instLabelsOfHost host2) c.m.dmem ∧ ∃ r, @Trace (hostC c.rt c.tb) r ∧ r 0 = s := by
  obtain ⟨p, σ, K, m, a, r, hl, hL, hB, hI, hC, hr, h0, ert, hU, hT, h1⟩ := ProverX64V3Clmul.Runtime.Witness.Joint.execute_warm_rt
  have hlc := letI : Host := host2; legal_of (p := p) (σ := σ) (K := K) (m := m) (a := a) hL hB hI hC
  obtain ⟨c, hc, em, ec, eσ, -⟩ := hlc
  have hAll : @AllPlaced host2 := ⟨fun f hf ↦ hl f (List.mem_append_left _ hf), fun f hf ↦ hl f (List.mem_append_right _ hf)⟩
  obtain ⟨k, hk⟩ : ∃ k, @Placed host2 Prove.LeanvmProverExecute.code k := hl (_, _) (List.mem_append_left _ (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 9) (a := X64.proveFns) rfl, List.mem_of_getElem? (i := 5) rfl⟩))
  have hb : m.fsBase = @Host.tp host2 := by
    let _ := host2
    exact hC.thread
  have hgo := by
    let _ := host2
    exact (entry_to_start c k hAll hk hc).along_trace hr (by rw [h0]; exact hb) (i := 0) (by rw [h0, ← em]; rfl)
  obtain ⟨i, -, A⟩ := hgo
  have L := startHost_c (@Call.Legal.startHost host2 c hAll hc)
  have ew : c.rt = wrt (400 + 1312) := ec.trans ert
  refine ⟨c, r i, ⟨L, hc.startRoom, hc.valid, ?_, ?_, ?_, ?_, ?_, ?_, fun t ht ↦ ⟨?_, ?_⟩⟩, eσ ▸ h1, em ▸ hT, em ▸ hU, ?_⟩
  · exact (@Trace.base host2 r hr i).trans (by rw [h0]; exact hb)
  · rw [contract_labels]; exact A.pc
  · rw [contract_labels]; exact startPre_same sameData_c A.pre
  · rw [contract_labels]; exact A.mask
  · exact @clear_of (hostC c.rt c.tb) _ _ (code_c (List.mem_append_left _ List.mem_cons_self) hk) exit_c (A.frame.ret.trans (contract_addrOf _).symm)
  · refine @Meets.answers (hostC c.rt c.tb) _ _ _ _ meets_c ?_ trivial
    rw [contract_labels]; exact differ2
  · exact @Meets.callsOn (hostC c.rt c.tb) _ _ _ _ meets_c _ ht
  · exact beside_c hk A.frame.ret ht
  · exact @trace_exists (hostC c.rt c.tb) (fun s hs ↦ by
      refine contract_answers (K := host2) differ2 ?_ ?_ ?_ s hs
      · rw [ew]; exact wrt_erase
      · rw [ew]; exact wrt_errno
      · rw [ew]
        obtain ⟨kl, hp⟩ := libc_in
        exact @grants_exists host2 _ kl _ _ _ _ (fun _ h ↦ h.elim) dfKept2 hp (fun i hi hz ↦ ⟨kl, hp, i, hi, hz, rfl⟩) differ2) (r i)

/-- **The library grants**: in each execution the answer to a `malloc` that has room is a block. -/
theorem granted_step {rt : Runtime} {tb : BitVec 64} {r : Nat → MachineState} (hr : @Trace (hostC rt tb) r) {i : Nat} (h : (r i).pc = @Kraken.Labels.label! (@instLabelsOfHost host2) "malloc") : Granted (r i) (r (i + 1)) :=
  (@trace_ans (hostC rt tb) r hr i (contract_entry.2 ⟨.malloc, h⟩)).2

/-- **`start` beside a library, with a pool of two threads.** There is a call of it with these premises, and an execution from there. In each one:

- `start` returns with a program, or random bytes do not come, or it fails and a request for memory of this execution was refused before;
- if no request was refused, it does not fail for want of memory;
- each `malloc` that the heap has room for was granted. -/
theorem start_cause_two : ∃ (c : Call) (s : MachineState), AtCall c s ∧ c.σ.tls 1 ≠ 0 ∧ (∃ r, @Trace (hostC c.rt c.tb) r ∧ r 0 = s) ∧
    ∀ r, @Trace (hostC c.rt c.tb) r → r 0 = s → (∃ j, 0 ≤ j ∧ @StartCaused (hostC c.rt c.tb) c r (@RandomBytesEnd (hostC c.rt c.tb) r seenE bumpW 0) 0 j) ∧
      ((∀ j, ¬ @ProverAsm.Statement.Closed.NoMemory (hostC c.rt c.tb) r 0 j) → ∃ j, 0 ≤ j ∧ ((BackFrom (r 0).data (r j) ∧
        @StartPostK (hostC c.rt c.tb) shimRepr c.rt c.S (InRegions (@startWrites (@instLabelsOfHost (hostC c.rt c.tb)) c.tb)) c.tb c.σ c.x (r 0).data (r j).data ∧ fieldOf (r j).data.dmem (reg (r 0).data .rdi) 0 ≠ 2 ^ 64 - 1) ∨
          @RandomBytesEnd (hostC c.rt c.tb) r seenE bumpW 0 j)) ∧
      ∀ i, (r i).pc = @Kraken.Labels.label! (@instLabelsOfHost host2) "malloc" → Granted (r i) (r (i + 1)) := by
  obtain ⟨c, s, A, h1, -, -, he⟩ := atCall_two
  refine ⟨c, s, A, h1, he, fun r hr h0 ↦ ?_⟩
  subst h0
  obtain ⟨h2, h3⟩ := A.library r hr
  have h := @start_cause_at (hostC c.rt c.tb) c A.host A.room A.valid r _ _ hr A.base h2 0 A.pc A.pre A.mask A.clear h3
  exact ⟨h, @StartCaused.granted (hostC c.rt c.tb) c r _ 0 h, fun _ ↦ granted_step hr⟩

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.start_cause_two
