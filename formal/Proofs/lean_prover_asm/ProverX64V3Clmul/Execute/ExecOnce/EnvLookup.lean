module

public import ProverAsm.Runtime.X64.EnvLookup.Shared
public import ProverX64V3Clmul.Execute.ExecOnce.EnvSteps
public import ProverX64V3Clmul.Execute.ExecOnce.OnceCalls
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the lookup of `DBG_PROF` (1192)

`envLookup_call`: the call `std::env::var::inner(&res, "DBG_PROF", 8)` returns `Err(NotPresent)` (`EnvLookupP`), from the lookup's contract at this site (`EnvLookupSite`) and
what it reads of the image (`EnvReads`): the key and the GOT slots of `getenv` and `strlen`. `ENV_LOCK` is shared memory, and the shared state says that it is free (`LockShared`).

- `EnvLookupSite.of_spec`: the site's contract from the function's own (`EnvVarDbgProfSpec`).
- `KeyConst`: the key's 8 bytes at the start of the run, which never writes them. No list of `ImageLists.lean` has them.
- `envReads_shared`: `EnvReads` at a call of the run, from the image at the start and `KeyConst`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr)

@[expose] public section

/-- The read-only regions that the lookup reads: the key, and the GOT slots of `getenv` and `strlen`. -/
def envRegions [Kraken.Labels] : List Region := [(addrOf profKeyLabel, 8), (gotAddr "getenv", 8), (gotAddr "strlen", 8)]

/-- **What the lookup reads at the entry**: its regions are areas, the slots hold their functions and the key is there. -/
structure EnvReads [Kraken.Labels] (c : Call) : Prop where
  area : ∀ r ∈ envRegions, c.fr.Area r.1 r.2
  slots : ∀ l ∈ (["getenv", "strlen"] : List Label), WordAt c.m0.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat
  key : BytesAt c.m0.dmem (addrOf profKeyLabel) dbgProfKey

/-- **The key's bytes at the start `m0` of the run**, which never writes them. -/
structure KeyConst [Kraken.Labels] (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) : Prop where
  bytes : BytesAt m0.dmem (addrOf profKeyLabel) dbgProfKey
  noWrap : NoWrap (addrOf profKeyLabel) 8
  off : ∀ q, InRange (addrOf profKeyLabel) 8 q → ¬ HeapByte Z σ0 m0 q

/-- **The lookup of `DBG_PROF` at its site in `execute_once`**, at the runtime `rt` with `S` bytes of stack: for every shared memory that has `ENV_LOCK`, free, a call with the
result at `216` of the frame of a call from `m0`, and the image in memory, returns `Err(NotPresent)`. -/
def EnvLookupSite [Host] (rt : Runtime) (S off : Nat) : Prop :=
  ∀ Sh, LockShared Sh → ∀ (σ : RtState) (d m0 : MachineData), EnvVarCall (plainRt rt Sh) S σ d → reg d .rsi = addrOf profKeyLabel →
    rspOf d = rspOf m0 - BitVec.ofNat 64 frameSize → reg d .rdi = rspOf d + 216#64 → FileAt proveImage d.dmem → LoaderAt proveImage off d →
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf d ∧ rspOf st.data = rspOf d + 8#64 ∧ st.data.df = false ∧
      (∃ σ', RtPost (plainRt rt Sh) S σ σ' (InRange (reg d .rdi) 32) d st.data ∧ NoGift σ σ' d ∧ σ'.live = σ.live ∧ HoleKept d st.data) ∧
      WordAt st.data.dmem (reg d .rdi) 8 1 ∧ WordAt st.data.dmem (reg d .rdi + 8#64) 8 (2 ^ 64 - 1)) ⟨d, Kraken.label! envInnerLabel⟩

end

public section

/-! ## From the image -/

section
variable [Kraken.Labels] {V : ExecVocab} {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {PR : ProgramRepr} {rt : Runtime} {S n : Nat} {H : BitVec 64 → Prop}
  {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} {tb : BitVec 64} {off : Nat}

/-- **A region that the run never writes is an area of the call**, with its bytes of the start. -/
theorem still_area (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m) {a : BitVec 64} {k : Nat} (hk : 0 < k) (hm : Mapped m0.dmem a k)
    (hw : NoWrap a k) (ho : ∀ q, InRange a k q → ¬ HeapByte Z σ0 m0 q) :
    (onceCall V rt S σ H program m).fr.Area a k ∧ ∀ i < k, m.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  have hoff : ∀ i < k, ¬ HeapByte Z σ0 m0 (a + BitVec.ofNat 64 i) := fun i hi ↦ ho _ (inRange_add hi)
  have hs : ∀ i < k, m.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) := fun i hi ↦ h.run.1.same _ (hoff i hi)
  refine ⟨area_of_bytes hk hw fun i hi ↦ ⟨?_, fun hx ↦ ?_, fun hx ↦ hoff i hi (h.run.2 _ (.inl hx))⟩, hs⟩
  · rw [hs i hi]
    exact hm i hi
  · exact hx.elim (fun hx ↦ hoff i hi (h.run.1.back (.inl hx))) fun hx ↦ hoff i hi (h.held _ (hx.resolve_right id))

/-- **What the lookup reads, at a call of the run** from `m0`, where the image is `hI`; the run never writes the bytes that the image fixes. -/
theorem envReads_shared (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m) (hI : ImageHere proveImage n σ0 tb off m0)
    (hf : ∀ q, InRegions proveImage.fixed q → ¬ HeapByte Z σ0 m0 q) (hk : KeyConst Z σ0 m0) : EnvReads (onceCall V rt S σ H program m) := by
  obtain ⟨k1, k2⟩ := still_area h (by decide) (fun i hi ↦ by rw [hk.bytes i hi]; rfl) hk.noWrap hk.off
  have got : ∀ l ∈ (["getenv", "strlen"] : List Label), (onceCall V rt S σ H program m).fr.Area (gotAddr l) 8 ∧
      WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat := fun l hl ↦ by
    have hg : l ∈ proveImage.got := hI.sub.got (List.mem_append_left _ (List.mem_append_right _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> decide)))
    have hr : (gotAddr l, 8) ∈ proveImage.fixed := List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, List.mem_append_left _ hg, rfl⟩))
    have hw := hI.loader.got l hg
    obtain ⟨g1, g2⟩ := still_area h (by decide) hw.1 (hI.link.link.noWrap _ (List.mem_append_left _ hr)) fun q hq ↦ hf q ⟨_, hr, hq⟩
    exact ⟨g1, hw.of_agree g2⟩
  refine ⟨fun r hr ↦ ?_, fun l hl ↦ (got l hl).2, fun i hi ↦ (k2 i hi).trans (hk.bytes i hi)⟩
  simp only [envRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [k1, (got "getenv" (by simp)).1, (got "strlen" (by simp)).1]

/-- **`ENV_LOCK` does not wrap around.** -/
theorem envLock_noWrap (hI : ImageHere proveImage n σ0 tb off m0) : NoWrap (addrOf envLockLabel) 12 :=
  hI.link.link.noWrap (addrOf envLockLabel, 12) (List.mem_append_right _ (List.mem_map.mpr
    ⟨(envLockLabel, 12), hI.sub.statics (by decide +kernel), rfl⟩))

end

/-! ## The call -/

/-- **The shared state of the walk after the dispatch has the lock, free.** -/
theorem lockShared_call [Host] {tb cell : BitVec 64} {off : Nat} {σs σ : RtState} {ms m : MachineData} {w0 w : DataMem} {H : BitVec 64 → Prop}
    {h0 : HistPre (onceVocab tb cell off σs ms w0).whole σ H m (· ∈ onceBuf m)} : LockShared (callVocab tb cell off σs ms w0 σ H m h0 w).Sh := by
  rintro r d Hq ⟨⟨H1, h1, -, -, h4⟩, -, -⟩
  obtain ⟨a, b⟩ := lockShared_vocab h1.1
  exact ⟨a, fun q hq ↦ (h4.held q).2 (.inl (.inl (b q hq)))⟩

/-- **The caller's part of the lookup's precondition**, at the call's state `d`. The result is at `216` of the frame. -/
theorem envVarCall_site [Host] {c : Call} (he : Entry c) {d : MachineData} {σ' : RtState} {bs : List Region} (hp : EnvCallPre c σ' bs d) (hr : EnvReads c) :
    EnvVarCall c.rt c.S σ' d := by
  obtain ⟨hs1, -, hs4, hsb⟩ := stack_facts he
  have hF : frameSize = 2896 := rfl
  have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
  have area : ∀ r ∈ envRegions, ∀ i < r.2, ¬ σ'.own (r.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet d c.S (r.1 + BitVec.ofNat 64 i) := fun r hm i hi ↦
    ⟨Fr.not_own_clean hp.rt.own (he.ok.clean_of_area (hr.area r hm)) hi, ((readOk_area he hp.rsp hp.kept (hr.area r hm) (Nat.le_refl _)).2.2 i hi).2.1⟩
  have hc : c.fr.Clean (c.fr.base + BitVec.ofNat 64 216) 32 := he.ok.frame_clean.sub (show 216 + 32 ≤ frameSize + 8 by decide) (by decide)
  have h216 : (c.fr.base + 216#64).toNat = c.fr.base.toNat + 216 := frame_off he (o := 216) (by decide)
  have hkey : (addrOf profKeyLabel, 8) ∈ envRegions := by simp [envRegions]
  -- the result is in the frame, so it is off what is off the frame
  have hin : ∀ q, InRange (c.fr.base + 216#64) 32 q → InRange c.fr.base (frameSize + 8) q := fun q hq ↦ by
    unfold NoWrap at hfn
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), h216] at hq
    rw [ProverX64V3Clmul.Runtime.inRange_iff hfn]
    omega
  refine ⟨he.ok.rtPre_call hp.rt hp.rsp hp.kept, ?_, hp.df, hp.rdx, ?_, hp.rsi ▸ (hr.area _ hkey).2.1, hp.rsi ▸ area _ hkey, ?_, hp.rdi ▸ hc.1, ?_, ?_,
    fun l hl ↦ ?_⟩
  · have := he.align
    rw [hp.rsp, hs4]
    omega
  · rw [hp.rsi]
    exact fun i hi ↦ (hp.areas _ _ (hr.area _ hkey) i hi).trans (hr.key i hi)
  · rw [hp.rdi]
    exact fun i hi ↦ hp.kept.getRt (fun ho ↦ hc.2.2 i hi (.inl ho)) (hc.2.1 i hi)
  · rw [hp.rdi]
    exact fun l hl i hi hq ↦ Apart.not_inRange (Apart.symm' (he.ok.frame_got hl)) (he.ok.2.2.2.2.1.1 l hl).2.1 hfn hi (hin _ hq)
  · rw [hp.rdi]
    refine fun i hi ↦ ⟨Fr.not_own_clean hp.rt.own hc hi, fun hs ↦ ?_⟩
    have hx := frame_off he (o := 216 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hx
    unfold scratchRet at hs
    rw [hp.rsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb]; omega), hsb, hx] at hs
    omega
  · have hm : (gotAddr l, 8) ∈ envRegions := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [envRegions]
    refine ⟨(hr.slots l hl).of_agree (hp.areas _ _ (hr.area _ hm)), (hr.area _ hm).2.1, ?_, area _ hm⟩
    have hap := he.ok.area_frame (hr.area _ hm)
    rw [hp.rdi]
    unfold Apart at hap ⊢
    have hF' : c.fr.F = 2896 := rfl
    rw [hF'] at hap
    rw [h216]
    simp only at hap
    omega

/-- **The site's contract from the function's.** -/
theorem EnvLookupSite.of_spec [Host] {rt : Runtime} {S off : Nat} (h : EnvVarDbgProfSpec rt S) (hnw : NoWrap (addrOf envLockLabel) 12) : EnvLookupSite rt S off :=
  fun _ hSh σ d _ hc _ _ _ _ _ ↦ (h.plain hSh hnw σ d hc).mono fun _ ⟨a, b, ⟨σ', hp, hg, hl, hh, w1, w8⟩, hdf⟩ ↦ by
    have hG : ∀ q, InRange (reg d .rdi) 16 q → InRange (reg d .rdi) 32 q := fun q hq ↦ Nat.lt_trans hq (by decide)
    exact ⟨a, b, hdf, ⟨σ', ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1.mono fun _ h ↦ h.imp_right (Or.imp_right (Or.imp_left (hG _))),
      fun _ h ↦ (hp.2.2.2.2.1 _ h).imp_right (Or.imp_right (hG _)), hp.got, hp.threads⟩, hg, hl, hh⟩, w1, w8⟩

/-- **The lookup finds no `DBG_PROF`** (`EnvLookupP`), at each call of the walk after the dispatch, in the run from `m0` whose image is `hI`. -/
theorem envLookup_call [Host] {tb cell tb' : BitVec 64} {off off' S n : Nat} {σs σ0 σ : RtState} {ms m0 m m' : MachineData} {w0 w : DataMem} {rt : Runtime}
    {Z H Hc : BitVec 64 → Prop} {PR : ProgramRepr} {x : Input} {bl : List HeapBlock} {seg : Bool} {program : ProverAsm.Model.Shim.Program}
    {h0 : HistPre (onceVocab tb cell off σs ms w0).whole σ H m (· ∈ onceBuf m)} (hget : EnvLookupSite rt S off')
    (he : Entry (onceCall (callVocab tb cell off σs ms w0 σ H m h0 w) rt S σ Hc program m'))
    (h : ExecuteOncePre (callVocab tb cell off σs ms w0 σ H m h0 w) Z σ0 m0 PR rt (S + frameSize) σ Hc x program bl seg m') (hI : ImageHere proveImage n σ0 tb' off' m0)
    (hf : ∀ q, InRegions proveImage.fixed q → ¬ HeapByte Z σ0 m0 q) (hk : KeyConst Z σ0 m0) :
    EnvLookupP (onceCall (callVocab tb cell off σs ms w0 σ H m h0 w) rt S σ Hc program m') := fun σ' bl d hp ↦ by
  have same : ∀ r ∈ proveImage.fixed, ∀ q, InRange r.1 r.2 q → d.dmem.get? q = m0.dmem.get? q := fun r hr q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_exists hq
    obtain ⟨g1, g2⟩ := still_area h (Nat.zero_lt_of_lt hi) (hI.image r (fixed_region hr)).1 (hI.link.link.noWrap _ (List.mem_append_left _ hr)) fun q hq ↦ hf q ⟨r, hr, hq⟩
    exact (hp.areas _ _ g1 i hi).trans (g2 i hi)
  refine (hget _ lockShared_call σ' d m' (envVarCall_site he hp (envReads_shared h hI hf hk)) hp.rsi hp.rsp (hp.rdi.trans (by rw [hp.rsp]))
    (hI.file.of_same same) (hI.loader.of_same same)).mono fun st ⟨a, b, hdf, hpost, w1, w8⟩ ↦ ⟨a, b, hdf, ?_, ?_, ?_⟩
  · rwa [hp.rdi] at hpost
  · rwa [hp.rdi] at w1
  · rw [hp.rdi, BitVec.add_assoc] at w8
    exact w8

end

#guard_axioms envReads_shared
#guard_axioms EnvLookupSite.of_spec
#guard_axioms envLookup_call

end ProverX64V3Clmul.Execute.ExecOnce
