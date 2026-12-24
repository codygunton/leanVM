module

public import ProverAsm.Runtime.X64.GrowOne
public import ProverAsm.Runtime.X64.ReserveFs
public import ProverAsm.Runtime.X64.ReserveVerifier
public import Bridge.ProverAsm.Statement.RawVecAlloc

/-!
# `grow_one` and `do_reserve_and_handle` stop only on an allocation failure

The proofs of `GrowOne.lean` and `Reserve.lean` show that `grow_one` and `do_reserve_and_handle`
stop only at `raw_vec::handle_error`, and there with an `AllocError` (RDI not `0`) when the new
block passes `Layout::array`'s test (`SpecOrHe`, `AtHandleError`). `handle_error` is an allocation
failure's entry (`AtAllocFailure`), so the contracts `GrowOneSpecForAlloc` and `ReserveSpecForAlloc`
follow (`SpecOrHe.toAlloc`), and `GrowOneSpecFor` and `ReserveSpecFor` follow from the same proofs
(`SpecOrHe.toStop`). The proofs of `do_reserve_and_handle` (`Reserve.lean`, `ReserveFs.lean` for
`fiat_shamir_prover`'s copy) also bound the new capacity above (`Reserve.ReservePostR`), which
gives `ReservePostForAlloc` for elements of at most `1024` bytes.

`SpecOrHe.toAlloc` asks that the contract's precondition give the bound `B` of `SpecOrHe` though it
does not use it now: once `AtAllocFailure`'s `handle_error` member asks RDI ≠ 0 (decision 14(c),
pending), it uses it, and its callers do not change.
-/

namespace ProverAsm.Runtime.X64.RawVecAlloc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
  ProverAsm.Statement.RawVec
open ProverAsm.Runtime.X64.Reserve (AtHandleError SpecOrHe handleErrorSym minCapR BR ReservePostR)

public section

/-- **`SpecOrAlloc` from `SpecOrHe`**, for a precondition `P'` that gives `P` and the bound `B`. -/
theorem SpecOrHe.toAlloc [Host] {entry : Int64} {P P' : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} {B : MachineData → Prop} (h : SpecOrHe entry P Q B)
    (hP : ∀ m, P' m → P m ∧ B m) : SpecOrAlloc entry P' Q := fun m hm =>
  (h m (hP m hm).1).mono fun _ h' => h'.imp_right fun he =>
    ⟨handleErrorSym, by unfold handleErrorSym; simp [allocFailureEntries], he.1⟩

/-- **`GrowOneSpecForAlloc` from `grow_one`'s proof** (`GrowOne.grow_one_he`). -/
theorem growOneSpecForAlloc_of_he [Host] {sym : Label} {size align : Nat} {rt : Runtime} {S : Nat}
    (h : ∀ σ h, SpecOrHe (Kraken.label! sym) (GrowOnePreFor size rt S σ h)
      (GrowOnePostFor size align rt S σ h)
      fun _ ↦ max (2 * h.cap.toNat) (minCap size) * size + align ≤ 2 ^ 63) :
    GrowOneSpecForAlloc sym size align rt S := fun σ hv =>
  SpecOrHe.toAlloc (h σ hv) fun _ hm => hm

/-- The least capacity the code of `do_reserve_and_handle` takes is `RawVec`'s for elements of at
most `1024` bytes. -/
theorem minCapR_eq {size : Nat} (hsz : size ≤ 1024) : minCapR size = minCap size := by
  simp [minCapR, minCap, hsz]

/-- **`ReservePostForAlloc` from `ReservePostR`**, for elements of at most `1024` bytes. -/
theorem ReservePostR.toAlloc [Kraken.Labels] {size align : Nat} {rt : Runtime} {S : Nat}
    {σ : RtState} {h : TranscriptTier.VecHdr} {m m' : MachineData} (hsz : size ≤ 1024)
    (hq : ReservePostR size align rt S σ h m m') : ReservePostForAlloc size align rt S σ h m m' := by
  unfold ReservePostR at hq
  unfold ReservePostForAlloc
  rwa [← minCapR_eq hsz]

/-- **`ReserveSpecForAlloc` from `do_reserve_and_handle`'s proof**
(`Reserve.reserve_spec_relabel_he`), for elements of at most `1024` bytes. -/
theorem reserveSpecForAlloc_of_he [Host] {sym : Label} {size align : Nat} {la : Bool} {rt : Runtime}
    {S : Nat} (hsz : size ≤ 1024)
    (h : ∀ σ h, SpecOrHe (Kraken.label! sym) (ReservePreFor size align la rt S σ h)
      (ReservePostR size align rt S σ h) (BR size align h)) :
    ReserveSpecForAlloc sym size align la rt S := fun σ hv =>
  SpecOrHe.toAlloc ((h σ hv).post_mono fun _ _ => ReservePostR.toAlloc hsz) fun _ ⟨hp, hb⟩ =>
    ⟨hp, by unfold BR; rwa [minCapR_eq hsz]⟩

/-- **A copy of `grow_one` that passes the alignment in R8 and the size in R9 meets
`GrowOneSpecForAlloc`** (`GrowOne.grow_one_fg_he`). -/
theorem grow_one_fg_alloc [Host] {code : List Directive} {k n : Nat} {jt : List (Nat × Nat)}
    {fgL sym : Label} {rt : Runtime} {S Sf size align : Nat} (hp : Placed code k)
    (hsym : code[0]? = some (.label sym))
    (hE : run code jt [] (GrowOne.entry n).i (GrowOne.entry n).S =
      some [GrowOne.callLeaf fgL align (some size) n])
    (hP : run code jt [] (GrowOne.post n).i (GrowOne.post n).S = some (GrowOne.postLeaves n))
    (hfg : FinishGrow.FgSpec fgL rt Sf size) (hS : Sf + 48 ≤ S) (hsz : 2 ≤ size)
    (hsz64 : size < 2 ^ 64) (hdvd : align ∣ 8) (h0 : 0 < align)
    (hmin : minCap size = 4 := by decide +kernel) :
    GrowOneSpecForAlloc sym size align rt S :=
  growOneSpecForAlloc_of_he (GrowOne.grow_one_fg_he hp hsym hE hP hfg hS hsz hsz64 hdvd h0 hmin)

/-- **`do_reserve_and_handle` of `lean_vm_core` meets `ReserveSpecForAlloc`**, from the allocator's
contracts, for elements of at most `1024` bytes (`Reserve.reserve_core_spec_he`). -/
theorem reserve_core_spec_alloc [Host] {k kf : Nat} (hp : Placed ProverX64V3Clmul.Runtime.ReserveCore.code k)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) {rt : Runtime} {S Sr size : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) (hsize : 0 < size)
    (hsz : size ≤ 1024) {align : Nat} (hdvd : align ∣ 8) (h0 : 0 < align) :
    ReserveSpecForAlloc coreReserveSym size align true rt S :=
  reserveSpecForAlloc_of_he hsz (Reserve.reserve_core_spec_he hp hpf hmal hre hS hsize hdvd h0)

/-- **`do_reserve_and_handle` of `isa` meets `ReserveSpecForAlloc`**, from the allocator's
contracts, for elements of at most `1024` bytes (`Reserve.reserve_isa_spec_he`). -/
theorem reserve_isa_spec_alloc [Host] {k kf : Nat}
    (hp : Placed ProverX64V3Clmul.Runtime.ReserveIsa.code k)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowIsa.code kf) {rt : Runtime} {S Sr size : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) (hsize : 0 < size)
    (hsz : size ≤ 1024) {align : Nat} (hdvd : align ∣ 8) (h0 : 0 < align) :
    ReserveSpecForAlloc Reserve.isaReserveSym size align true rt S :=
  reserveSpecForAlloc_of_he hsz (Reserve.reserve_isa_spec_he hp hpf hmal hre hS hsize hdvd h0)

/-- **`do_reserve_and_handle` of `fiat_shamir_prover` meets `ReserveSpecForAlloc`** for bytes, from
the allocator's contracts (`ReserveFs.reserve_fs_spec_he`): the transcript's `ReserveSpec` when
only an allocation failure may stop it. -/
theorem reserve_fs_spec_alloc [Host] {k kf : Nat}
    (hp : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code k)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) {rt : Runtime}
    {S Sr : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) :
    ReserveSpecForAlloc TranscriptTier.reserveSym 1 1 false rt S :=
  reserveSpecForAlloc_of_he (by decide) (ReserveFs.reserve_fs_spec_he hp hpf hmal hre hS)

/-- **`do_reserve_and_handle` of `verifier` when only an allocation failure may stop it**, from the
allocator's contracts (`ReserveVerifier.reserve_verifier_spec_he`), for elements of `2` to `1024`
bytes aligned to `8`: `ReservePreForAlloc` with RCX the size, `ReservePostForAlloc`. -/
theorem reserve_verifier_spec_alloc [Host] {k kf : Nat}
    (hp : Placed ProverX64V3Clmul.Runtime.ReserveVerifier.code k)
    (hpf : Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf) {rt : Runtime}
    {S Sr size : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S)
    (hsize : 2 ≤ size) (hsz : size ≤ 1024) (σ : RtState) (h : TranscriptTier.VecHdr) :
    SpecOrAlloc (Kraken.label! ReserveVerifier.verifierReserveSym)
      (fun m ↦ ReservePreForAlloc size 8 false rt S σ h m ∧ (reg m .rcx).toNat = size)
      (ReservePostForAlloc size 8 rt S σ h) :=
  SpecOrHe.toAlloc ((ReserveVerifier.reserve_verifier_spec_he hp hpf hmal hre hS hsize σ h).post_mono
      fun _ _ => ReservePostR.toAlloc hsz)
    fun _ ⟨⟨hpre, hb⟩, hc⟩ => ⟨⟨hpre, hc⟩, by unfold BR; rwa [minCapR_eq hsz]⟩

end

end ProverAsm.Runtime.X64.RawVecAlloc
