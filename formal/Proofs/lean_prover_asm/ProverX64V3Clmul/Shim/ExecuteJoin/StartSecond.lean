import ProverX64V3Clmul.Shim.ExecuteJoin.StartEnds
import ProverX64V3Clmul.Shim.P08.ExitHost
import ProverX64V3Clmul.Execute.ExecOnce.ExitUnmask
import ProverAsm.Runtime.X64.Cause.Library
import ProverAsm.Runtime.X64.OnceCall
import ProverAsm.Heavy

/-!
# `start` at the second host (x86-64)

The cause of a failure of `start` is found at a second host (`Host.second`, `Runtime/X64/Cause`): the same program with data at the addresses `A` where the call ends, and a library without the refused requests. Here is what `start` needs there, from the same things at the host of the execution.

- `startBodies`: the code of `start` and of all that it calls. `startHost_second`: this code is there, as no address of `A` is in it (`Clear`), and so are the library's contracts;
- `startPre_second`, `startPost_second`: `start`'s precondition and postcondition speak of labels, of memory and of the placed code only;
- `entropy_second`: an end in a request for random bytes, back at the first host.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open Frozen.P08 (Clear exitHost)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Cause ProverAsm.Statement
open ProverAsm.Runtime.Hrk (CallAt EntropyAt HrkCallsWith LeafSite PathMaskAt Seen)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.DispKit (BackFrom CallOff InBody noStops off_site off_stops offOk_mk siteOk site_in stopLabels)
open ProverX64V3Clmul.Execute.ExecOnce (noData placed_unmask)
open ProverX64V3Clmul.Shim.StartK

/-! ## The code -/

/-- **The code of `start` and of all that it calls**, but the library's: `start`, the functions of `StartPlaced`, and those of `RandomPlaced`, in the order of the two. -/
def startBodies : List (List Directive) :=
  [Prove.LeanvmProverPinStart.code, Isa.RawVecInnerFinishGrow3.code, Isa.RawVecInnerFinishGrow.code, Prove.IsaOp.code, Prove.IsaRHint.code, Prove.VecVec.code, Prove.VecWithU32.code, Prove.LeanvmProverPinDecodeOp.code,
    Isa.ConvertsFromUtf8.code, Isa.IsaRHintClosure0.code, Isa.IsaRHintInsert.code, Prove.LeanvmProverPinDecodeHint.code, Prove.LeanvmProverPinStringOf.code, Prove.DecodeClosure7Map.code, Isa.IsaRHintPushMut.code, Field.Gf264x3F192PushMut.code,
    Field.Gf264x3F192PushMut2.code, Isa.IsaRHintRHint.code, Isa.IsaRHintOption.code, Isa.IsaRHintVec.code, Field.Gf264x3F192Vec.code, Field.Gf264x3F192Vec4.code, Isa.IsaRHintHashMap.code, Isa.ProgramNew.code,
    Isa.ProgramGPow.code, Verifier.FieldClmul.code, Isa.RawVecGrowOne2.code, Isa.RawVecInnerFinishGrow2.code, Isa.FieldKVec2.code, Isa.FieldKClosure02.code, Isa.FieldKClosure03.code, Isa.FieldKClosure04.code,
    Isa.RustcRustAlloc.code, Isa.FieldKClosure0.code, Isa.FieldKClosure05.code, Isa.FieldKFromIter.code, Runtime.ReserveIsa.code, Runtime.FinishGrowIsa.code, Isa.IsaCompiledProgramCompiledProgram.code, Isa.HashKeccakHash.code,
    Verifier.HashKeccakF.code, Isa.RandomRandomState.code, Isa.LinuxHashmapRandomKeys.code, Isa.ErrorError.code, Runtime.DeviceInit.code, Runtime.FileOpenC.code, Runtime.IsInterrupted.code, Isa.OnceCall.code]

private theorem bodies_apart : ((startBodies.all fun F ↦ noStops F && apart F Prove.LeanvmProverExecute.code) && siteOk Prove.LeanvmProverExecute.code 12) = true := by heavy_decide

private theorem random_sites : (noData Isa.LinuxHashmapRandomKeys.code && noData Runtime.FileOpenC.code && siteOk Isa.LinuxHashmapRandomKeys.code 33 && siteOk Isa.LinuxHashmapRandomKeys.code 68 && siteOk Isa.LinuxHashmapRandomKeys.code 142 &&
    siteOk Runtime.FileOpenC.code 95) = true := by decide +kernel

/-- **The addresses where the call of `start` at `s` ends**: its return address, and the entries of a failed allocation. -/
def startExits [Kraken.Labels] (s : MachineState) : List Int64 := retOf s.data :: allocFailureEntries.map fun l ↦ Kraken.label! l

/-- **`start`'s code is clear of them**, for a call from directive 11 of the entry's code. `hs`: no other code is at a stop entry. -/
theorem start_clear [Host] {s : MachineState} {k : Nat} (hs : LabelsAlone stopLabels) (hk : Placed Prove.LeanvmProverExecute.code k) (hr : retOf s.data = Host.addrOf (k + 12)) : Clear startBodies (startExits s) := fun F hF kF hp a ha hb ↦ by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 bodies_apart
  obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 h1 F hF)
  rcases List.mem_cons.1 ha with rfl | ha
  · rw [hr] at hb
    exact off_site (offOk_mk h4 h2 (Nat.le_refl _)) hp hk hb
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    exact off_stops hs h3 (Nat.le_refl _) hp hb l (List.mem_append_right _ hl) rfl

section
variable {K : Host} {A : List Int64} {no : MachineState → MachineState → Prop} {why : Prop}

private theorem op_second (hA : @Clear K startBodies A) (i : Nat) {F : List Directive} (hi : startBodies[i]? = some F) (h : ∃ k, @Placed K F k) : ∃ k, @Placed (K.second (· ∈ A) no why) F k :=
  h.imp fun k hp ↦ second_placed hp fun j hj hz hc ↦ hA F (List.mem_of_getElem? hi) k hp _ hc ⟨j, hj, hz, rfl⟩

/-- **The library beside one execution**, for the cause of a failure of a call that ends at the addresses `A`:

- `alloc`: each answer to a request for memory is the request's return, as its contract says;
- `memcpy` to `plt`, `random`: while one of these functions runs, the execution is at no address of `A`. In Lean: their contracts hold also at the host with data at `A`, where no step can start;
- `back`: no address of `A` is an entry of the library.

They are facts on the C library, which is no code of the program. The contracts at the first host do not give them: they say what a call comes to in the end, and not that the library's first answer is this. -/
structure LibraryBeside [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (A : List Int64) (r : Nat → MachineState) (V : Seen) (e : BitVec 64) : Prop where
  alloc : AllocAnswers rt S
  memcpy : @MemcpySpec (exitHost A) rt S
  memmove : @MemmoveSpec (exitHost A) rt S
  memset : @MemsetSpec (exitHost A) rt S
  free : @FreeSpec (exitHost A) rt S
  tls : @TlsGetAddrSpec (exitHost A) rt S tb
  plt : @PltJmp (exitHost A) "__tls_get_addr"
  random : @HrkCallsWith (exitHost A) rt (CallOff (· ∈ A) r) (fun _ _ _ _ ↦ True) S e V
  back : ∀ a ∈ A, ¬ Host.library.entry a

/-- **What `start` needs of a host `H'` that has the same labels and the code of `start`**: the library's contracts there. -/
theorem startHost_same {H' : Host} {rt : Runtime} {S : Nat} {tb : BitVec 64} (L : @StartHost K rt S tb) (hlab : @instLabelsOfHost H' = @instLabelsOfHost K)
    (op : ∀ (i : Nat) {F : List Directive}, startBodies[i]? = some F → (∃ k, @Placed K F k) → ∃ k, @Placed H' F k) (hm : (∃ k, @Placed H' Isa.OnceCall.code k) → @MemLibc H' rt S) (ht : @TlsGetAddrSpec H' rt S tb) (hp : @PltJmp H' "__tls_get_addr") :
    @StartHost H' rt S tb := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := L
  have hO := op 47 rfl (@RandomPlaced.once K l3)
  refine @StartHost.mk H' _ _ _ (op 0 rfl l1) ?_ ?_ (hm hO) ht hp (by rw [hlab]; exact l7)
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40⟩ := l2
    exact @StartPlaced.mk H' (op 1 rfl a1) (op 2 rfl a2) (op 3 rfl a3) (op 4 rfl a4) (op 5 rfl a5) (op 6 rfl a6) (op 7 rfl a7) (op 8 rfl a8) (op 9 rfl a9) (op 10 rfl a10) (op 11 rfl a11) (op 12 rfl a12) (op 13 rfl a13) (op 14 rfl a14)
      (op 15 rfl a15) (op 16 rfl a16) (op 17 rfl a17) (op 18 rfl a18) (op 19 rfl a19) (op 20 rfl a20) (op 21 rfl a21) (op 22 rfl a22) (op 23 rfl a23) (op 24 rfl a24) (op 25 rfl a25) (op 26 rfl a26) (op 27 rfl a27) (op 28 rfl a28) (op 29 rfl a29) (op 30 rfl a30)
      (op 31 rfl a31) (op 32 rfl a32) (op 33 rfl a33) (op 34 rfl a34) (op 35 rfl a35) (op 36 rfl a36) (op 37 rfl a37) (op 38 rfl a38) (op 39 rfl a39) (op 40 rfl a40)
  · obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := l3
    exact @RandomPlaced.mk H' (op 41 rfl b1) (op 42 rfl b2) (op 43 rfl b3) (op 44 rfl b4) (op 45 rfl b5) (op 46 rfl b6) hO

/-- **What `start` needs of the second host.** -/
theorem startHost_second {rt : Runtime} {S : Nat} {tb : BitVec 64} {r : Nat → MachineState} {V : Seen} {e : BitVec 64} (L : @StartHost K rt S tb) (B : @LibraryBeside K rt S tb A r V e) (hA : @Clear K startBodies A)
    (hno : ∀ s t, @Refused (@instLabelsOfHost K) s t → ¬ no s t → why) : @StartHost (K.second (· ∈ A) no why) rt S tb := by
  obtain ⟨m1, m2, m3, m4⟩ := B.alloc.second (B := (· ∈ A)) (no := no) (why := why) hno
  refine startHost_same L second_labels (fun i _ hi h ↦ op_second hA i hi h) ?_ (fun σ m hm ↦ run_second (B.tls σ m hm)) (fun m hm ↦ run_second (B.plt m hm))
  rintro ⟨kO, hO⟩
  exact @MemLibc.mk (K.second (· ∈ A) no why) _ _ (fun m hm ↦ run_second (B.memcpy m hm)) (fun m hm ↦ run_second (B.memmove m hm)) (fun m hm ↦ run_second (B.memset m hm)) m1 m2 m3 m4 (fun σ n m hm ↦ run_second (B.free σ n m hm))
    fun _ ↦ letI := K.second (· ∈ A) no why; ProverAsm.Runtime.OnceWalk.onceCall_spec hO

/-! ## The data -/

/-- What the data hold speaks of labels, of memory, and of where `decode_op` is. -/
private theorem table_same {H H' : Host} (e : @instLabelsOfHost H' = @instLabelsOfHost H) (ha : ∀ k, @Host.addrOf H' k = @Host.addrOf H k) {d : DataMem} {k : Nat} : @DecodeOp.TableAt H' d k = @DecodeOp.TableAt H d k := by
  unfold DecodeOp.TableAt DecodeOp.tab
  simp only [ha]
  rw [e]

private theorem decode_noData : noData Prove.LeanvmProverPinDecodeOp.code = true := by decide +kernel

/-- The data in one host are the data in another one with the same labels, if each place of `decode_op` in the second is one in the first. -/
private theorem contentK_of {H H' : Host} {σ : RtState} {d : DataMem} (e : @instLabelsOfHost H' = @instLabelsOfHost H) (ht : ∀ k, @Placed H' Prove.LeanvmProverPinDecodeOp.code k → @Placed H Prove.LeanvmProverPinDecodeOp.code k)
    (he : ∀ k, @DecodeOp.TableAt H' d k = @DecodeOp.TableAt H d k) (h : @StartK.StaticsContent H σ d) : @StartK.StaticsContent H' σ d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk ↦ he k ▸ h9 k (ht k hk), ?_, ?_, ?_, ?_⟩
  · rw [e]; exact h1
  · rw [e]; exact h2
  · rw [e]; exact h3
  · rw [e]; exact h4
  · rw [e]; exact h5
  · rw [e]; exact h6
  · rw [e]; exact h7
  · rw [e]; exact h8
  · rw [e]; exact h10
  · rw [e]; exact h11
  · rw [e]; exact h12
  · rw [e]; exact h13

/-- **Two hosts with the same labels, the same addresses, and `decode_op` at the same places.** -/
structure SameData (H H' : Host) : Prop where
  labels : @instLabelsOfHost H' = @instLabelsOfHost H
  addr : ∀ k, @Host.addrOf H' k = @Host.addrOf H k
  decode : ∀ k, @Placed H' Prove.LeanvmProverPinDecodeOp.code k ↔ @Placed H Prove.LeanvmProverPinDecodeOp.code k

/-- **The second host is such a one.** -/
theorem sameData_second (hA : @Clear K startBodies A) : SameData K (K.second (· ∈ A) no why) where
  labels := second_labels
  addr := second_addrOf
  decode k := ⟨fun hk ↦ placed_unmask (H := K) decode_noData hk, fun hp ↦ second_placed hp fun j hj hz hc ↦ hA _ (List.mem_of_getElem? (i := 7) rfl) k hp _ hc ⟨j, hj, hz, rfl⟩⟩

/-- So is the program with data at the addresses `B`, where `decode_op` has none of them. -/
theorem sameData_mask {H' : Host} {B : Int64 → Prop} (h1 : @instLabelsOfHost H' = @instLabelsOfHost K) (h2 : ∀ k, @Host.addrOf H' k = @Host.addrOf K k) (h3 : ∀ k, @Placed H' Prove.LeanvmProverPinDecodeOp.code k → @Placed (K.mask (AtBad B)) Prove.LeanvmProverPinDecodeOp.code k)
    (h4 : ∀ k, @Placed K Prove.LeanvmProverPinDecodeOp.code k → @Placed H' Prove.LeanvmProverPinDecodeOp.code k) : SameData K H' := ⟨h1, h2, fun k ↦ ⟨fun hk ↦ placed_unmask (H := K) decode_noData (h3 k hk), h4 k⟩⟩

section
variable {H' : Host}

private theorem contentK_same (D : SameData K H') {σ : RtState} {d : DataMem} : @StartK.StaticsContent H' σ d ↔ @StartK.StaticsContent K σ d :=
  ⟨contentK_of D.labels.symm (fun k ↦ (D.decode k).2) fun _ ↦ (table_same D.labels D.addr).symm, contentK_of D.labels (fun k ↦ (D.decode k).1) fun _ ↦ table_same D.labels D.addr⟩

private theorem content_of {H H' : Host} {σ : RtState} {d : DataMem} (e : @instLabelsOfHost H' = @instLabelsOfHost H) (ht : ∀ k, @Placed H' Prove.LeanvmProverPinDecodeOp.code k → @Placed H Prove.LeanvmProverPinDecodeOp.code k)
    (he : ∀ k, @DecodeOp.TableAt H' d k = @DecodeOp.TableAt H d k) (h : @Shim.StaticsContent H σ d) : @Shim.StaticsContent H' σ d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk ↦ he k ▸ h8 k (ht k hk), ?_, ?_, ?_, ?_⟩
  · rw [e]; exact h1
  · rw [e]; exact h2
  · rw [e]; exact h3
  · rw [e]; exact h4
  · rw [e]; exact h5
  · rw [e]; exact h6
  · rw [e]; exact h7
  · rw [e]; exact h9
  · rw [e]; exact h10
  · rw [e]; exact h11
  · rw [e]; exact h12

private theorem content_same (D : SameData K H') {σ : RtState} {d : DataMem} : @Shim.StaticsContent K σ d → @Shim.StaticsContent H' σ d :=
  content_of D.labels (fun k ↦ (D.decode k).1) fun _ ↦ table_same D.labels D.addr

private theorem ro_same (D : SameData K H') : @StartK.startRo H' = @StartK.startRo K := by
  unfold StartK.startRo
  rw [D.labels]

private theorem regions_same (D : SameData K H') : @StartK.staticRegions H' = @StartK.staticRegions K := by
  unfold StartK.staticRegions
  rw [ro_same D, D.labels]

private theorem staticsK_same (D : SameData K H') {σ : RtState} {d : DataMem} {stk : BitVec 64 × Nat} {objs : List (BitVec 64 × Nat)} : @StartK.StartStatics H' σ d stk objs ↔ @StartK.StartStatics K σ d stk objs := by
  unfold StartK.StartStatics StartK.staticsIn
  simp only [regions_same D, contentK_same D]
  rw [D.labels]

private theorem statics_same (D : SameData K H') {σ : RtState} {d : DataMem} {stk : BitVec 64 × Nat} {objs : List (BitVec 64 × Nat)} (h : @Shim.StartStatics K σ d stk objs) : @Shim.StartStatics H' σ d stk objs := by
  obtain ⟨h1, gb, h2, h3, h4⟩ := h
  refine ⟨content_same D h1, gb, fun d' hd ↦ content_same D (h2 d' ?_), ?_, ?_⟩
  · rwa [D.labels] at hd
  all_goals rwa [D.labels]

/-- **`start`'s precondition** goes over to a host with the same data. -/
theorem startPre_same (D : SameData K H') {rt : Runtime} {S : Nat} {SM R : BitVec 64 → Prop} {tb buf : BitVec 64} {σ : RtState} {x : Input} {cap : Nat} {m : MachineData} (h : @StartPreK K rt S SM tb σ x R buf cap m) : @StartPreK H' rt S SM tb σ x R buf cap m := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, g1, g2, ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩, g4, g5⟩ := h
  refine ⟨⟨?_, h2, h3, h4, h5, h6, ?_, ?_, h9, statics_same D h10, ?_⟩, (staticsK_same D).2 g1, ?_, ⟨?_, ?_, ?_, ?_, fun σs stk objs hs d' hd ↦ ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [D.labels]; exact h1
  · rw [D.labels]; exact h7
  · rw [D.labels]; exact h8
  · unfold StartSMApart at h11 ⊢
    rw [D.labels]; exact h11
  · rw [ro_same D]; exact g2
  · rw [D.labels]; exact k1
  · rw [D.labels]; exact k2
  · rw [D.labels]; exact k3
  · rw [D.labels]; exact k4
  · refine (staticsK_same D).2 (k5 σs stk objs ((staticsK_same D).1 hs) d' ?_)
    rwa [D.labels] at hd
  · unfold StartK.staticsIn at k6 ⊢
    rw [regions_same D, D.labels]; exact k6
  · rw [D.labels]; exact k7
  · rw [D.labels]; exact k8
  · unfold TailPre at g4 ⊢
    rw [D.labels]; exact g4
  · rw [D.labels]; exact g5

end

/-- **`start`'s precondition** goes over to the second host. -/
theorem startPre_second (hA : @Clear K startBodies A) {rt : Runtime} {S : Nat} {SM R : BitVec 64 → Prop} {tb buf : BitVec 64} {σ : RtState} {x : Input} {cap : Nat} {m : MachineData} (h : @StartPreK K rt S SM tb σ x R buf cap m) :
    @StartPreK (K.second (· ∈ A) no why) rt S SM tb σ x R buf cap m := startPre_same (sameData_second hA) h

/-- **`start`'s postcondition** comes back, where a request can be refused at the first host. -/
theorem startPost_second (href : @Host.refuses K) {rt : Runtime} {S : Nat} {SM : BitVec 64 → Prop} {tb : BitVec 64} {σ : RtState} {x : Input} {m m' : MachineData} (h : @StartPostK (K.second (· ∈ A) no why) shimRepr rt S SM tb σ x m m') : @StartPostK K shimRepr rt S SM tb σ x m m' := by
  obtain ⟨σ', h1, h2, h3, h4, h5, -⟩ := h
  refine ⟨σ', ?_, h2, h3, h4, ?_, fun _ ↦ href⟩
  · rwa [second_labels] at h1
  · rwa [second_labels] at h5

/-- **An end in a request for random bytes**, on an execution `u` of the second host that is `r` from its place `i` up to the place `i + n`, where it stays. `hn`: there it is at an address of `A`. -/
theorem entropy_second (hA : @Clear K startBodies A) {r u : Nat → MachineState} {i n h p : Nat} (hu : ∀ j, u j = r (i + min j n)) (hn : (r (i + n)).pc ∈ A) {V : Seen} {e : BitVec 64} {m : MachineData}
    (E : @EntropyAt (K.second (· ∈ A) no why) u h V e m p) : @EntropyAt K r (i + min h n) V e m (i + min p n) := by
  obtain ⟨⟨⟨⟨⟨d1, d2⟩, s33⟩, s68⟩, s142⟩, s95⟩ : ((((noData Isa.LinuxHashmapRandomKeys.code = true ∧ noData Runtime.FileOpenC.code = true) ∧ siteOk Isa.LinuxHashmapRandomKeys.code 33 = true) ∧ siteOk Isa.LinuxHashmapRandomKeys.code 68 = true) ∧
      siteOk Isa.LinuxHashmapRandomKeys.code 142 = true) ∧ siteOk Runtime.FileOpenC.code 95 = true := by simpa only [Bool.and_eq_true] using random_sites
  let _ := K
  have off : ∀ {kh ko : Nat}, Placed Isa.LinuxHashmapRandomKeys.code kh → Placed Runtime.FileOpenC.code ko → ∀ {l a}, LeafSite kh ko l a → a ∉ A := fun {kh ko} h1 h2 {l a} hs ha ↦ by
    have g1 := hA _ (List.mem_of_getElem? (i := 42) rfl) kh h1 a ha
    have g2 := hA _ (List.mem_of_getElem? (i := 45) rfl) ko h2 a ha
    have put : ∀ {F : List Directive} {k j : Nat}, siteOk F j = true → Placed F k → InBody k F.length (Host.addrOf (k + j)) := fun hs hp ↦ let ⟨q, _, _, h3, h4, h5⟩ := site_in hs hp; ⟨q, h3, h4, h5⟩
    rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact g1 (put s33 h1)
    · exact g1 (put s68 h1)
    · exact g1 (put s142 h1)
    · exact g2 (put s95 h2)
  have sites : ∀ kh ko, @LeafSite (K.second (· ∈ A) no why) kh ko = LeafSite kh ko := fun kh ko ↦ by
    funext l a
    unfold LeafSite
    simp only [second_addrOf]
  have le : ∀ {kh ko : Nat}, Placed Isa.LinuxHashmapRandomKeys.code kh → Placed Runtime.FileOpenC.code ko →
      ProverAsm.Runtime.Hrk.Seen.Le (@ProverAsm.Runtime.Hrk.Seen.placed (K.second (· ∈ A) no why) V u h (@LeafSite (K.second (· ∈ A) no why) kh ko) p) (V.placed r (i + min h n) (LeafSite kh ko) (i + min p n)) := fun h1 h2 ↦ by
    rw [sites]
    refine ProverAsm.Runtime.Hrk.sat_mono fun l c c' hx ↦ ?_
    unfold CallAt at hx ⊢
    rw [second_labels] at hx
    obtain ⟨g1, a, b, g2, g3, g4, g5, g6⟩ := hx
    have hb : b < n := Nat.lt_of_not_le fun hle ↦ off h1 h2 g1 (by
      rw [hu, Nat.min_eq_right hle] at g6
      rwa [g6] at hn)
    rw [hu] at g5 g6
    exact ⟨g1, _, _, by omega, by omega, by omega, g5, g6⟩
  cases E with
  | fatal code openC entry pc ret cause =>
    have c1 := placed_unmask (H := K) d1 code
    have c2 := placed_unmask (H := K) d2 openC
    rw [second_labels] at entry pc
    rw [second_addrOf] at ret
    rw [hu] at entry pc ret
    exact .fatal c1 c2 entry pc ret (cause.mono (le c1 c2))
  | device code openC entry pc ret cause =>
    have c1 := placed_unmask (H := K) d1 code
    have c2 := placed_unmask (H := K) d2 openC
    rw [second_labels] at entry pc cause
    rw [second_addrOf] at ret
    rw [hu] at entry pc ret
    exact .device c1 c2 entry pc ret (cause.mono (le c1 c2))

end

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.start_clear
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.startHost_second
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.startPre_second
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.startPost_second
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.entropy_second
