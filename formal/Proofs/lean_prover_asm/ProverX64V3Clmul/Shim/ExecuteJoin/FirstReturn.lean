import ProverX64V3Clmul.Execute.ExecOnce.ExitUnmask
import ProverX64V3Clmul.Runtime.FirstArrival
import ProverX64V3Clmul.Shim.ExecuteJoin.Texts
import ProverX64V3Clmul.Shim.P08.ExitSetups
import ProverAsm.Heavy

/-!
# The first return of `leanvm_prover_execute` is right (x86-64)

`EntryReturn` says that an execution of a call comes to an end with a name, or to a right return, and nothing of the places before. **`first_return`**: if it holds for each host, then `FirstReturn` holds: before the place that it names the execution was not at the return address of the call. So the first
return is right, or the call ended before it.

It is `EntryReturn` at the host with data at the return address (`exitOf`). No part of the proof of `EntryReturn` is asked for a first arrival.

**The premises at that host** (`AtExit`) do not follow from the same contracts at the first host, as a contract does not say through which addresses a call runs. `atExit_of`: the first three from the premises of P.08 (`LibraryPassesNoExit`, `EnvironmentUnset`, `ThreadsPassNoExit`), which are less: the two
setups of the thread pool are proved there. All else is proved at that host: the placed code, as the return address is in none of it (`Call.Legal.outside`), and the facts of the call, which speak of labels and of memory (`legal_exit`).

**The ends come back** (`end_unmask`), as `End` says "never" only up to the place where the execution leaves the call: at that host it stands still there.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open Frozen.P08 (exitHost Clear LibraryPassesNoExit EnvironmentUnset ThreadsPassNoExit)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Runtime.Hrk (HrkCallsOn HrkCallsWith Seen LeafSite CallAt EntropyAt)
open ProverAsm.Runtime.Spawn (Attrs PthreadKeys)
open ProverAsm.Statement.Closed (GotNone End NoMemory AsksMemory AtHandler NotLeft Inside Stays Silent AskedAgain RandomRequest CountEnd anyAnswer)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.ExecOnce

/-! ## The call at that host -/

/-- **The address `a` is not in the prover's own code.** -/
def OffCode [Host] (a : Int64) : Prop := ∀ f ∈ ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain, ∀ k, Placed f.2 k → ∀ i < f.2.length, a ≠ Host.addrOf (k + i)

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

theorem kept_mask {σ : RtState} {tb : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {m : MachineData} : @KeptState (H.mask N) σ tb off M t m ↔ KeptState σ tb off M t m := by
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
    refine ⟨?_, ?_, a3, ?_, a5, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [mask_inst] at *; assumption
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
    refine @KeptState.mk (H.mask N) _ _ _ _ _ _ ?_ ?_ a3 ?_ a5 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rwa [mask_inst]

theorem byte_mask : @KeptByte (H.mask N) = @KeptByte H := by
  funext σ tb M t q
  unfold KeptByte
  rw [mask_inst]

private theorem poolMem_mask : @ProverAsm.Contract.Prove.EntryImage.PoolSt.mem (H.mask N) = @ProverAsm.Contract.Prove.EntryImage.PoolSt.mem H := by
  funext σ d P q
  cases P with
  | cold line => rfl
  | warm T pool wp sc =>
    unfold ProverAsm.Contract.Prove.EntryImage.PoolSt.mem
    rw [mask_inst]

private theorem poolAt_mask : @ProverAsm.Contract.Prove.EntryImage.PoolSt.At (H.mask N) = @ProverAsm.Contract.Prove.EntryImage.PoolSt.At H := by
  funext σ tb cell off d P
  cases P <;> unfold ProverAsm.Contract.Prove.EntryImage.PoolSt.At <;> rw [mask_inst]

private theorem returnW_mask : @ProverAsm.Contract.Prove.EntryImage.ReturnW (H.mask N) = @ProverAsm.Contract.Prove.EntryImage.ReturnW H := by
  funext σ tb P d q
  unfold ProverAsm.Contract.Prove.EntryImage.ReturnW
  rw [poolMem_mask, mask_inst]

private theorem free_mask : @Free (H.mask N) c = @Free H c := by
  funext q
  unfold Free
  rw [mask_inst]

private theorem frame_mask : @Frame (H.mask N) c = @Frame H c := by
  funext q
  unfold Frame
  rw [returnW_mask, mask_inst]

theorem noMemory_mask : @NoMemory (H.mask N) = @NoMemory H := by
  funext r i j
  unfold NoMemory AsksMemory GotNone
  rw [mask_inst]

private theorem returned_unmask {d : MachineData} (h : @Returned (H.mask N) c d) : Returned c d := by
  obtain ⟨h1, h2, h3, h4, σ, M, t, k1, k2, k3, k4, k5, k6⟩ := h
  rw [frame_mask] at h3
  rw [poolMem_mask] at h4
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

/-- No instruction of a listed function is at the address `a`. -/
theorem list_mask {a : Int64} (ha : OffCode a) {f : String × Program} (hf : f ∈ ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain) {k : Nat} (h : Placed f.2 k) : @Placed (exitHost [a]) f.2 k :=
  h.mask fun i hi _ hb ↦ ha f hf k h i hi (List.mem_singleton.1 hb).symm

/-- So at the host with data at `a` too no listed function is at `a`. -/
theorem offCode_mask (hl : AllPlaced) {a : Int64} (ha : OffCode a) : @OffCode (exitHost [a]) a := fun f hf k hk i hi ↦ by
  obtain ⟨k', hk'⟩ : ∃ k, Placed f.2 k := (List.mem_append.1 hf).elim (hl.1 f) (hl.2 f)
  obtain ⟨l, h0⟩ : ∃ l, f.2[0]? = some (.label l) := by
    have h := List.all_eq_true.1 list_labels f hf
    split at h
    · next l e => exact ⟨l, e⟩
    · cases h
  obtain rfl := @placed_one (exitHost [a]) _ _ _ _ h0 hk (list_mask ha hf hk')
  rw [show @Host.addrOf (exitHost [a]) (k + i) = Host.addrOf (k + i) from mask_addrOf _]
  exact ha f hf k hk' i hi

theorem placed_exit (hl : AllPlaced) (hc : c.Legal) : @AllPlaced (exitOf c) :=
  ⟨fun f hf ↦ (hl.1 f hf).imp fun _ ↦ list_mask hc.outside (List.mem_append_left _ hf), fun f hf ↦ (hl.2 f hf).imp fun _ ↦ list_mask hc.outside (List.mem_append_right _ hf)⟩

/-- **A call is legal at the host with data at its return address**, if the runtime's contracts hold there. -/
theorem legal_exit (hl : AllPlaced) (hc : c.Legal) {r : Nat → MachineState} {V : Seen} {e : BitVec 64} (A : AtExit c r V e) : @Call.Legal (exitOf c) c := by
  have out := offCode_mask hl hc.outside
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, -, -, -, a23, a24, a25, a26, a27, a28, a29, -, a31, a32⟩ := hc
  have hcell : @Call.cell (@instLabelsOfHost (exitOf c)) c = c.cell := by
    unfold Call.cell
    rw [mask_inst]
  refine @Call.Legal.mk (exitOf c) c a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ?_ a12 ?_ a14 a15 a16 ?_ (kept_mask.2 a18) ?_ (by rw [hcell]; exact A.contracts) A.library A.profile ?_ ?_ ?_ ?_ ?_ ?_ a29 out a31 a32
  · rwa [mask_inst]
  · rwa [byte_mask]
  · rwa [mask_inst]
  · rwa [poolAt_mask, hcell]
  all_goals rwa [mask_inst]

/-! ## Back to the execution itself -/

/-- **A right return at that host is one at the first host.** -/
private theorem right_unmask {r : Nat → MachineState} {j : Nat} (h : @RightReturn (exitOf c) c r j) : RightReturn c r j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [noMemory_mask] at h3
  exact ⟨h1, h2, h3, way_unmask h4, returned_unmask h5⟩

end

section
variable [Host] {a : Int64} {r u : Nat → MachineState} {φ : Nat → Nat} {c : Call} {i j : Nat}

private theorem _root_.ProverX64V3Clmul.DispKit.Halted.noMemory (h : Halted (· = a) r u φ) (hn : NoMemory u i j) : NoMemory r (φ i) (φ j) := by
  obtain ⟨p, q, h1, h2, h3, h4, h5, h6⟩ := hn
  have hlt := h.lt h2 h5
  rw [h.at_] at h4
  rw [h.at_ p, h.at_ q] at h6
  rw [h.at_ p, h.at_ q] at h5
  exact ⟨φ p, φ q, h.mono h1, hlt, h.mono h3, h4, h5, h6⟩

theorem _root_.ProverX64V3Clmul.DispKit.Halted.noMemory0 (h : Halted (· = a) r u φ) (hn : NoMemory u 0 j) : NoMemory r 0 (φ j) := by
  have z := h.zero
  have h := h.noMemory hn
  rwa [z] at h

private theorem _root_.ProverX64V3Clmul.DispKit.Halted.right (h : Halted (· = a) r u φ) (hr : RightReturn c u j) : RightReturn c r (φ j) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  rw [h.at_] at h1 h2 h3 h5
  refine ⟨h1, h2, fun h4 ↦ h.noMemory0 (h3 h4), ?_, h5⟩
  cases h4 with
  | refused order call back slot cause status words =>
    rw [h.at_] at call status words
    rw [h.at_, h.at_] at back slot
    exact .refused ⟨h.mono order.1, h.mono order.2⟩ call back slot (h.noMemory cause) status words
  | ran order call back made run result words =>
    rw [h.at_] at call words
    rw [h.at_, h.at_] at back result
    exact .ran ⟨h.mono order.1, h.mono order.2⟩ call back made run result words
  | faulted order call back made run result status words =>
    rw [h.at_] at call status words
    rw [h.at_, h.at_] at back result
    exact .faulted ⟨h.mono order.1, h.mono order.2⟩ call back made run result status words

end

section
variable [H : Host] {c : Call} {r u : Nat → MachineState} {φ : Nat → Nat} {i j : Nat} {e : BitVec 64}

omit H in
private theorem random_noData : noData ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code = true ∧ noData ProverX64V3Clmul.Runtime.FileOpenC.code = true := by decide +kernel

omit H in
private theorem random_length : 142 < ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code.length ∧ 95 < ProverX64V3Clmul.Runtime.FileOpenC.code.length := by decide +kernel

private theorem leafSite_mask {N : Nat → Prop} [DecidablePred N] : @LeafSite (H.mask N) = @LeafSite H := by
  funext k ko l a
  unfold LeafSite
  simp only [mask_addrOf]

omit H in
/-- The body at place `j` of the directory at place `i` is listed. -/
private theorem listed (i j : Nat) {F : List (String × Program)} {f : String × Program} (hF : ProverAsm.Statement.X64.proverDirs[i]? = some F) (hf : F[j]? = some f) : f ∈ ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain :=
  List.mem_append_left _ (List.mem_flatten.2 ⟨F, List.mem_of_getElem? hF, List.mem_of_getElem? hf⟩)

/-- A request for random bytes does not return to the return address of the call. -/
private theorem site_off {R : Int64} (hc : OffCode R) {kh ko : Nat} (h1 : Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code kh) (h2 : Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko) {l : Label} {a : Int64} (h : LeafSite kh ko l a) : a ≠ R := by
  have l1 := random_length.1
  have g1 := hc _ (listed 4 25 rfl rfl) kh h1
  have g2 := hc _ (listed 10 10 rfl rfl) ko h2
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact (g1 33 (Nat.lt_trans (by decide) l1)).symm
  · exact (g1 68 (Nat.lt_trans (by decide) l1)).symm
  · exact (g1 142 l1).symm
  · exact (g2 95 random_length.2).symm

/-! Each word of the ends, on the execution itself. -/

section
variable (h : Halted (· = retOf (r 0).data) r u φ)
include h

omit H in
private theorem zero_at : u 0 = r 0 := by rw [h.at_, h.zero]

omit H in
private theorem notLeft_back {b : Nat} (hb : ∀ l < b, ¬ (u l).pc = retOf (r 0).data) : NotLeft u b := fun l hl ↦ by
  rw [zero_at h]
  exact hb l hl

omit H in
private theorem whole (hn : ∀ b, NotLeft u b) : u = r := h.whole fun n hx ↦ hn (n + 1) n (Nat.lt_succ_self n) (by rw [zero_at h]; exact hx)

private theorem inside_back {f : Label} (hi : Inside u f i j) : Inside r f (φ i) (φ j) := by
  obtain ⟨h1, h2, h3⟩ := hi
  rw [h.at_] at h2
  exact ⟨h.mono h1, h2, h.between (Q := fun s ↦ s.pc ≠ retOf (r (φ i)).data) fun b b1 b2 ↦ h.at_ i ▸ h3 b b1 b2⟩

omit H in
private theorem stays_back (hi : Stays u i) : Stays r (φ i) := h.after (Q := fun s ↦ s.pc ≠ retOf (r (φ i)).data) fun b b1 b2 ↦ h.at_ i ▸ hi b b1 (notLeft_back h b2)

omit H in
theorem silent_back (hi : Silent u j) : Silent r (φ j) := h.after (Q := fun s ↦ ¬ BackFrom (r (φ j)).data s) fun b b1 b2 ↦ h.at_ j ▸ hi b b1 (notLeft_back h b2)

theorem request_back {l : Label} (hi : RandomRequest u i j l) : RandomRequest r (φ i) (φ j) l := by
  obtain ⟨kh, ko, h1, h2, h3, h4, h5, h6, h7⟩ := hi
  rw [h.at_] at h4 h5 h6
  rw [h.at_, h.at_] at h7
  exact ⟨kh, ko, h1, h2, h.mono h3, h4, h5, h6, h7⟩

/-- A request whose return address is not the one of the call, with its return, stands at two places of the execution itself. -/
private theorem callAt_back {A : Label → Int64 → Prop} (hA : ∀ l a, A l a → a ≠ retOf (r 0).data) {l : Label} {m m' : MachineData} (hi : CallAt u i j A l m m') : CallAt r (φ i) (φ j) A l m m' := by
  obtain ⟨h1, p, q, h2, h3, h4, h5, h6⟩ := hi
  have hq : ¬ (u q).pc = retOf (r 0).data := by rw [h6]; exact hA _ _ h1
  have hpq : φ p < φ q := by
    rw [h.fix hq]
    exact Nat.lt_of_le_of_lt (h.le p) h3
  rw [h.at_] at h5 h6
  exact ⟨h1, φ p, φ q, h.mono h2, hpq, h.strict h4 hq, h5, h6⟩

theorem entropy_back {R : Int64} (hc : OffCode R) (hr : retOf (r 0).data = R) {V : Seen} {m : MachineData} (hi : EntropyAt u i V e m j) : EntropyAt r (φ i) V e m (φ j) := by
  have le : ∀ {kh ko : Nat}, Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code kh → Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko → ProverAsm.Runtime.Hrk.Seen.Le (V.placed u i (LeafSite kh ko) j) (V.placed r (φ i) (LeafSite kh ko) (φ j)) :=
    fun h1 h2 ↦ ProverAsm.Runtime.Hrk.sat_mono fun _ _ _ ↦ callAt_back h fun _ _ hs ↦ hr ▸ site_off hc h1 h2 hs
  cases hi with
  | fatal code openC entry pc ret cause =>
    rw [h.at_] at entry pc ret
    exact .fatal code openC entry pc ret (cause.mono (le code openC))
  | device code openC entry pc ret cause =>
    rw [h.at_] at entry pc ret
    exact .device code openC entry pc ret (cause.mono (le code openC))

private theorem count_back (hi : CountEnd e u i j) : CountEnd e r (φ i) (φ j) := by
  cases hi with
  | memory none at_ =>
    rw [h.at_] at at_
    exact .memory (h.noMemory none) at_
  | request call kind no =>
    rcases no with no | ⟨no, never⟩
    · rw [h.at_] at call kind
      exact .request call kind (.inl (silent_back h no))
    · obtain rfl := whole h never
      have hj : φ j = j := h.own_off fun l hl ↦ never j l hl
      rw [hj]
      exact .request call kind (.inr ⟨no, never⟩)
  | mounts at_ code reads never =>
    obtain rfl := whole h never
    have hj : φ j = j := h.own_off fun l hl ↦ never j l hl
    rw [hj]
    exact .mounts at_ code reads never
  | mount at_ noName =>
    rw [h.at_] at at_ noName
    exact .mount at_ noName

/-- **An end of the execution that stands still is one of the execution itself.** -/
theorem end_back {R : Int64} (hc : OffCode R) (hr : retOf (r 0).data = R) (hi : End e u j) : End e r (φ j) := by
  cases hi with
  | memory none at_ =>
    rw [h.at_] at at_
    exact .memory (h.noMemory0 none) at_
  | taskMemory inside at_ =>
    rw [h.at_] at at_
    exact .taskMemory (inside_back h inside) at_
  | processors first inside never at_ =>
    rw [zero_at h] at first
    exact .processors first (inside_back h inside) (stays_back h never) (count_back h at_)
  | threads first inside never at_ asked =>
    rw [zero_at h] at first
    rw [h.at_ j] at asked
    rw [h.at_, h.at_ j] at at_
    exact .threads first (inside_back h inside) (stays_back h never) at_ fun ha ↦ ⟨(asked ha).1, h.noMemory (asked ha).2⟩
  | refused order at_ =>
    rw [h.at_] at at_
    exact .refused (h.mono order) (entropy_back h hc hr at_)
  | silent request no => exact .silent (request_back h request) (silent_back h no)
  | again request no never =>
    obtain rfl := whole h never
    have hj : φ j = j := h.own_off fun l hl ↦ never j l hl
    rw [hj]
    exact .again request no never

end

/-! Each word at the masked host, at the first one. -/

section
variable {N : Nat → Prop} [DecidablePred N]

private theorem handler_unmask {st : MachineState} (h : @AtHandler (H.mask N) st) : AtHandler st := by
  unfold AtHandler at h ⊢
  rwa [mask_inst] at h

private theorem inside_unmask {f : Label} (h : @Inside (H.mask N) u f i j) : Inside u f i j := by
  unfold Inside at h ⊢
  rwa [mask_inst] at h

theorem request_unmask {l : Label} (h : @RandomRequest (H.mask N) u i j l) : RandomRequest u i j l := by
  obtain ⟨kh, ko, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [mask_inst] at h4 h5
  rw [leafSite_mask] at h6
  exact ⟨kh, ko, placed_unmask random_noData.1 h1, placed_unmask random_noData.2 h2, h3, h4, h5, h6, h7⟩

theorem entropy_unmask {V : Seen} {m : MachineData} (h : @EntropyAt (H.mask N) u i V e m j) : EntropyAt u i V e m j := by
  have le : ∀ {kh ko : Nat}, ProverAsm.Runtime.Hrk.Seen.Le (@ProverAsm.Runtime.Hrk.Seen.placed (H.mask N) V u i (@LeafSite (H.mask N) kh ko) j) (V.placed u i (LeafSite kh ko) j) := fun {kh ko} ↦ by
    rw [leafSite_mask]
    refine ProverAsm.Runtime.Hrk.sat_mono fun _ _ _ hx ↦ ?_
    unfold ProverAsm.Runtime.Hrk.CallAt at hx ⊢
    rwa [mask_inst] at hx
  cases h with
  | fatal code openC entry pc ret cause =>
    rw [mask_inst] at entry pc
    rw [mask_addrOf] at ret
    exact .fatal (placed_unmask random_noData.1 code) (placed_unmask random_noData.2 openC) entry pc ret (cause.mono le)
  | device code openC entry pc ret cause =>
    rw [mask_inst] at entry pc
    rw [mask_addrOf] at ret
    rename_i kh ko
    have cause : ProverAsm.Runtime.Hrk.NoDevice (@ProverAsm.Runtime.Hrk.Seen.placed (H.mask N) V u i (@LeafSite (H.mask N) kh ko) j) e m := by
      unfold ProverAsm.Runtime.Hrk.NoDevice at cause ⊢
      rwa [mask_inst] at cause
    exact .device (placed_unmask random_noData.1 code) (placed_unmask random_noData.2 openC) entry pc ret (cause.mono le)

private theorem count_unmask (h : @CountEnd (H.mask N) e u i j) : CountEnd e u i j := by
  have addr : ∀ n, @Host.addrOf (H.mask N) n = Host.addrOf n := fun n ↦ mask_addrOf n
  cases h with
  | memory none at_ =>
    rw [noMemory_mask] at none
    exact .memory none (handler_unmask at_)
  | request call kind no =>
    rw [mask_inst] at call
    exact .request call kind no
  | mounts at_ code reads never =>
    rw [mask_inst] at at_ reads
    simp only [addr] at reads
    exact .mounts at_ (label_unmask code) reads never
  | mount at_ noName =>
    rw [mask_inst] at at_
    exact .mount at_ noName

/-- **An end at the masked host is an end at the first one.** -/
theorem end_unmask (h : @End (H.mask N) e u j) : End e u j := by
  cases h with
  | memory none at_ =>
    rw [noMemory_mask] at none
    exact .memory none (handler_unmask at_)
  | taskMemory inside at_ => exact .taskMemory (inside_unmask inside) (handler_unmask at_)
  | processors first inside never at_ =>
    rw [mask_inst] at first
    exact .processors first (inside_unmask inside) never (count_unmask at_)
  | threads first inside never at_ asked =>
    rw [mask_inst] at first asked
    rw [noMemory_mask] at asked
    exact .threads first (inside_unmask inside) never (poolInitEnd_unmask at_) fun ha ↦ ⟨handler_unmask (asked ha).1, (asked ha).2⟩
  | refused order at_ => exact .refused order (entropy_unmask at_)
  | silent request no => exact .silent (request_unmask request) no
  | again request no never => exact .again (request_unmask request) no never

end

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

end

/-- **The execution that stands still at the return address of the call** is one of the host with data there, with the premises on it. -/
theorem stands_still [H : Host] {c : Call} {r : Nat → MachineState} {V : Seen} {e : BitVec 64} (ht : Trace r) (hb : ¬ Host.library.entry (retOf c.m)) (A : AtExit c r V e) (h0 : r 0 = c.start) :
    ∃ (u : Nat → MachineState) (φ : Nat → Nat), Halted (· = retOf c.m) r u φ ∧ @Trace (exitOf c) u ∧ @HrkCallsOn (exitOf c) u c.rt c.rt.budget e V ∧ u 0 = @Call.start (@instLabelsOfHost (exitOf c)) c := by
  have hH : @HrkCallsOn (exitOf c) (haltAt (· ∈ [retOf c.m]) r) c.rt c.rt.budget e V := by
    obtain ⟨R0, R1, R2, R3, R4⟩ := A.random
    exact @HrkCallsWith.mk (exitOf c) _ _ _ _ _ _ R0 (fun σ m hm ↦ (R1 σ m hm).haltAt) (fun σ m hm ↦ (R2 σ m hm).haltAt) (fun σ m hm ↦ (R3 σ m hm).haltAt) fun σ m hm ↦ (R4 σ m hm).haltAt
  obtain ⟨φ, P⟩ := haltAt_places (· ∈ [retOf c.m]) r
  refine ⟨_, φ, P.congr fun _ ↦ List.mem_singleton, ht.haltAt fun _ ha ↦ List.mem_singleton.1 ha ▸ hb, hH, ?_⟩
  rw [haltAt_zero, h0]
  unfold Call.start
  rw [mask_inst]

/-- **The first return of a legal call is right, or the call came to an end with a name before**, if each host has `EntryReturn`. -/
theorem first_return (h : ∀ [Host], EntryReturn) [H : Host] : FirstReturn := by
  intro c hl hc r V e ht A h0
  have hr : retOf (r 0).data = retOf c.m := by rw [h0]; rfl
  obtain ⟨u, φ, P, hu, hH, hu0⟩ := stands_still ht hc.back A h0
  obtain ⟨j, hj⟩ := @h (exitOf c) c (placed_exit hl hc) (legal_exit hl hc A) u V e hu hH hu0
  exact ⟨φ j, fun l hl' ↦ hr ▸ P.off j l hl', hj.imp (fun hE ↦ end_back (hr ▸ P) hc.outside hr (end_unmask hE)) fun hR ↦ P.right (right_unmask hR)⟩

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.legal_exit
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.atExit_of
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.first_return
