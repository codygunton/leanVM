module

public import ProverX64V3Clmul.Hints.RunKit
public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Runtime.Ghost.Fns
public import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Runtime.X64.GrowOne
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowCore
import all ProverAsm.Runtime.X64.FinishGrow
import ProverAsm.Heavy

/-!
# `RawVec<T>::grow_one` and `lean_vm_core`'s `finish_grow` under a run (x86-64)

The walks and the leaves' lemmas are `Runtime/X64/FinishGrow.lean`'s and `Runtime/X64/GrowOne.lean`'s, for any run `C : RunCfg`.

- `fg_run`: `lean_vm_core`'s `finish_grow` under `C`, for every alignment of at most `8` and at most the new block's size;
- `grow_one_run`: a copy of `RawVec<T>::grow_one` under `C`, from its two walks and the contract of the `finish_grow` it calls; its
  error stops at `handle_error`.

`realloc` writes the old block, so no byte of it may be frozen at the call (`FgIn.thaw`, `Thaw`).
-/

namespace ProverX64V3Clmul.Runtime.GrowRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Runtime.X64 ProverAsm.Runtime.X64.FinishGrow
open ProverX64V3Clmul.Runtime.FinishGrowCore (code)
open ProverX64V3Clmul.KeccakGkr (inRange_num)

set_option Elab.async false

public section

variable [Host] {C : RunCfg} {k : Nat} {S Sr size : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The run's bytes in `finish_grow`**: its stack and `out`. -/
structure FgMine (C : RunCfg) (S : Nat) (m : MachineData) : Prop where
  stk : C.OnStk S m
  out : ∀ q, InRange (reg m .rdi) 24 q → C.Mine q

/-- **A cut's regions are the run's**: the frame, `out`, and the GOT slots of `malloc` and `realloc` (read only). -/
theorem cut_in (hC : C.Ok) (hM : FgMine C S m0) (hpre : FgPreAl C.rt S size σ0 m0) (hS : 80 ≤ S) {c : Cut2} {g : Nat → BitVec 64}
    (hrs : c.regions g = frameRs 80 m0) (hro : c.ro = [2, 3]) (d : DataMem) : c.In (C.Rd d) (C.Wr d) g := by
  intro r b n hb i hi
  obtain ⟨hT, htop, -⟩ := hpre.2.1.1
  rw [hrs] at hb
  match r, hb with
  | 0, hb =>
    cases hb
    have h80 : (rspOf m0 - BitVec.ofNat 64 80).toNat = (rspOf m0).toNat - 80 := KeccakGkr.toNat_sub_of_le (by omega)
    have hm : C.Mine (rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 i) := hC.stk_mine (hM.stk _ (by
      rw [KeccakGkr.scratchRet_iff hT htop, KeccakGkr.toNat_add_of_lt (by rw [h80]; omega), h80]; omega))
    exact ⟨(hm d).1, fun _ ↦ (hm d).2⟩
  | 1, hb => cases hb; exact ⟨(hM.out _ (inRange_lt hi) d).1, fun _ ↦ (hM.out _ (inRange_lt hi) d).2⟩
  | 2, hb =>
    cases hb
    exact ⟨hC.got d "malloc" (by decide) (by decide) _ (inRange_lt hi), fun h ↦ absurd (by rw [hro]; decide) h⟩
  | 3, hb =>
    cases hb
    exact ⟨hC.got d "realloc" (by decide) (by decide) _ (inRange_lt hi), fun h ↦ absurd (by rw [hro]; decide) h⟩
  | r + 4, hb => simp [frameRs] at hb

/-- **What `finish_grow` takes of the run**: its bytes, and nothing frozen in what it may write, the old block included. -/
structure FgIn (C : RunCfg) (σ : RtState) (S size : Nat) (m : MachineData) : Prop where
  mine : FgMine C S m
  thaw : Thaw C σ S m fun q ↦ InRange (reg m .rdi) 24 q ∨ InRegions (old size m) q

omit [Host] in
/-- No byte of the old block is frozen after writes in the frame. -/
theorem FgIn.thaw_old (hM : FgIn C σ0 S size m0) (hS : 80 ≤ S) (hT : S ≤ (rspOf m0).toNat) {b : BitVec 64} {n : Nat}
    (hold : old size m0 = [(b, n)]) {m : MachineData} {a : BitVec 64} (ha : a = b)
    (hso : SameOutside m0.dmem m.dmem (InRange (rspOf m0 - BitVec.ofNat 64 80) 80)) (q : BitVec 64) (hq : InRange a n q) :
    ¬ C.Frozen m.dmem q := by
  subst ha
  refine hM.thaw _ (fun p hp ↦ hso p fun h ↦ hp (.inr (.inl ?_))) q (.inr (.inr (.inl (.inr ⟨(a, n), ?_, hq⟩))))
  · have h' : scratch m0 80 p := h
    rw [KeccakGkr.scratch_iff (by omega)] at h'
    rw [KeccakGkr.scratch_iff hT]; omega
  · rw [hold]; exact List.mem_singleton_self _

/-! ## `lean_vm_core`'s `finish_grow` -/

/-- **The entry's walk**: an overflowing size returns the error; capacity `0` goes to `mal`; else the call of `realloc`. The
`posix_memalign` paths and the dangling block need a size below `8`. -/
theorem entry_step (hC : C.Ok) (hp : NativeRustcX64.Placed code k) (hSb : C.rt.budget ≤ Sr) (hS : Sr + 80 ≤ S)
    (hpre : FgPreAl C.rt S size σ0 m0) (hM : FgIn C σ0 S size m0) :
    Eventually C.tr (fun st' ↦ Done C.rt S size σ0 m0 st' ∨
      (∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH mal (MalP C.rt σ0 size m0) g' st') ∨
      (∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH postR (PostP C.rt σ0 S size m0) g' st' (rtRel (Rls σ0 size m0))))
      ⟨m0, Host.addrOf k⟩ := by
  have hS80 : 80 ≤ S := by omega
  have hT := hpre.2.1.1.1
  have hA := entry_at (k := k) hpre hS80 72
  refine At2.walkE hC hp hA (cut_in hC hM.mine hpre hS80 (entry_regions 80 72 m0) rfl _) (cuts := [82]) (jt := jumpTable code) wEntry
    ⟨trivial, trivial, trivial, rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro _ ⟨_, hc, _⟩
    exact (no_dangling hpre.args hA.fixed rfl hc.1 hc.2.2.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (.inr (.inl ⟨_, entry_mal (regs := midRegs) (words := frameWords) hpre hS80 hA hm
      hpc hc.2.2.1 hc.2.2.2.1 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩))
  · intro _ ⟨_, hc, _⟩
    exact (no_posix hpre.args hA.fixed rfl hc.1 hc.2.2.2.1).elim
  · intro st1 ⟨hm, hc, hpc⟩
    have hold := old_of_ne (size := size) (of_decide_eq_false (cap_spec hpre.args hA.fixed rfl hc.2.1).symm)
    exact (entry_realloc (regs := midRegs) (words := frameWords) (hC.realloc Sr hSb σ0 _)
      (fun m h hr hdi hso ↦ ⟨⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, hM.thaw_old hS80 hT hold hdi hso⟩,
        hM.mine.stk.below hr hS hT hpre.2.1.1.2.1⟩) hS hpre hA hm hpc hc.2.1
      hc.2.2.1 rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)).monoR
      fun _ h ↦ .inr (.inr h)
  · intro _ ⟨_, hc, _⟩
    exact (no_posix hpre.args hA.fixed rfl hc.1 hc.2.2.1).elim
  · intro _ ⟨hm, hc, hpc⟩
    exact .done _ (.inl (entry_err hpre hS80 hA hm hpc hc.1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)))

/-- **The call of `malloc`**, capacity `0`. -/
theorem mal_step (hC : C.Ok) (hp : NativeRustcX64.Placed code k) (hSb : C.rt.budget ≤ Sr) (hS : Sr + 80 ≤ S)
    (hpre : FgPreAl C.rt S size σ0 m0) (hM : FgMine C S m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH mal (MalP C.rt σ0 size m0) g st) :
    Eventually C.tr
      (fun st' ↦ ∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH postM (PostP C.rt σ0 S size m0) g' st' (rtRel (Rls σ0 size m0)))
      st := by
  refine At2.walkE hC hp hA (cut_in hC hM hpre (by omega) (mid_regions hA) rfl _) (cuts := []) (jt := jumpTable code) wMal
    ⟨rfl, trivial⟩ ?_
  exact ⟨fun st1 ⟨hm, _, hpc⟩ ↦ mal_call (hC.malloc Sr hSb σ0)
    (fun m h hr ↦ ⟨h, hM.stk.below hr hS hpre.2.1.1.1 hpre.2.1.1.2.1⟩) hS hpre hA hm hpc rfl rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel), trivial⟩

/-- **After `realloc`.** -/
theorem postR_step (hC : C.Ok) (hp : NativeRustcX64.Placed code k) (hS : 80 ≤ S) (hpre : FgPreAl C.rt S size σ0 m0)
    (hM : FgMine C S m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH postR (PostP C.rt σ0 S size m0) g st (rtRel (Rls σ0 size m0))) :
    Eventually C.tr (Done C.rt S size σ0 m0) st := by
  refine At2.walkE hC hp hA (cut_in hC hM hpre hS (mid_regions hA) rfl _) (cuts := []) (jt := jumpTable code) wPostR
    ⟨trivial, trivial, trivial⟩ ?_
  exact ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (post_ok hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (post_err hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)), trivial⟩

/-- **After `malloc`.** -/
theorem postM_step (hC : C.Ok) (hp : NativeRustcX64.Placed code k) (hS : 80 ≤ S) (hpre : FgPreAl C.rt S size σ0 m0)
    (hM : FgMine C S m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH postM (PostP C.rt σ0 S size m0) g st (rtRel (Rls σ0 size m0))) :
    Eventually C.tr (Done C.rt S size σ0 m0) st := by
  refine At2.walkE hC hp hA (cut_in hC hM hpre hS (mid_regions hA) rfl _) (cuts := []) (jt := jumpTable code) wPostM
    ⟨trivial, trivial, trivial⟩ ?_
  exact ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (post_ok hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (post_err hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)), trivial⟩

/-- **`lean_vm_core`'s `finish_grow` under the run `C`.** -/
theorem fg_run (hC : C.Ok) (hp : NativeRustcX64.Placed code k) (hSb : C.rt.budget ≤ Sr) (hS : Sr + 80 ≤ S) (σ0 : RtState) :
    SpecR C.tr (Kraken.label! fgSym) (fun m ↦ FgPreAl C.rt S size σ0 m ∧ FgIn C σ0 S size m)
      (fun m ↦ FgPostAl (reg m .r8).toNat C.rt S size σ0 m) := by
  intro m0 ⟨hpre, hM⟩
  rw [show Kraken.label! fgSym = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bindR (entry_step hC hp hSb hS hpre hM) fun st h ↦ ?_
  rcases h with h | ⟨g, h⟩ | ⟨g, h⟩
  · exact .done _ h
  · exact Eventually.bindR (mal_step hC hp hSb hS hpre hM.mine h) fun _ ⟨_, h'⟩ ↦
      postM_step hC hp (by omega) hpre hM.mine h'
  · exact postR_step hC hp (by omega) hpre hM.mine h

/-! ## `grow_one` -/

/-- **A copy of `RawVec<T>::grow_one` under the run `C`**, from its two walks (`hE`, `hP`) and the contract `hfg` of the
`finish_grow` it calls with 48 bytes less of stack, for elements of `size` bytes and an alignment that divides `8`. -/
theorem grow_one_run (hC : C.Ok) {code : List Directive} {sym fgL : Label} {align Sf : Nat} (hp : NativeRustcX64.Placed code k)
    (hsym : code[0]? = some (.label sym))
    (hE : run code (jumpTable code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S = some [GrowOne.callLeaf fgL align (some size) 16])
    (hP : run code (jumpTable code) [] (GrowOne.post 16).i (GrowOne.post 16).S = some (GrowOne.postLeaves 16))
    (hfg : ∀ σ, SpecR C.tr (Kraken.label! fgL) (fun m ↦ FgPreAl C.rt Sf size σ m ∧ FgIn C σ Sf size m)
      (fun m ↦ FgPostAl (reg m .r8).toNat C.rt Sf size σ m)) {Stp : MachineState → Prop} (hS : Sf + 48 ≤ S) (hsz : 2 ≤ size) (hsz64 : size < 2 ^ 64) (hdvd : align ∣ 8) (h0 : 0 < align) (σ0 : RtState) (h : VecHdr)
    (m0 : MachineData) (hpre : GrowOnePreFor size C.rt S σ0 h m0) (hstk : C.OnStk S m0)
    (hown : ∀ q, InRange (reg m0 .rdi) 16 q → (∀ d, C.Rd d q ∧ C.Wr d q) ∨ ∃ b ∈ σ0.live, b ∉ h.block size ∧ InRange b.1 b.2 q)
    (hthaw : Thaw C σ0 S m0 fun q ↦ InRange (reg m0 .rdi) 16 q ∨ InRegions (h.block size) q)
    (hstp : ∀ st : MachineState, st.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" →
      (GrowFits size h → reg st.data .rdi ≠ 0 ∧ Host.refuses) → Stp st) :
    Eventually C.tr (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ GrowOnePostFor size align C.rt S σ0 h m0 st.data) ∨
      Stp st) ⟨m0, Kraken.label! sym⟩ := by
  obtain ⟨hT, htop, -⟩ := hpre.2.1.1
  have h48 : (rspOf m0 - BitVec.ofNat 64 48).toNat = (rspOf m0).toNat - 48 := KeccakGkr.toNat_sub_of_le (by omega)
  have hfrm : ∀ i < 56, C.Mine (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i) := fun i hi ↦ hC.stk_mine (hstk _ (by
    rw [KeccakGkr.scratchRet_iff hT htop, KeccakGkr.toNat_add_of_lt (by rw [h48]; omega), h48]; omega))
  have hin : ∀ {c : Cut2} {g : Nat → BitVec 64} (d : DataMem) {σ1 : RtState}, C.rt.Inv σ1 d → LiveApart σ1 d →
      (∀ b ∈ σ0.live, b ∉ h.block size → b ∈ σ1.live) →
      SameOutside m0.dmem d (CallW σ0 S m0 fun q ↦ InRange (reg m0 .rdi) 16 q ∨ InRegions (h.block size) q) →
      c.regions g = Reserve.frameR m0 → c.In (C.Rd d) (C.Wr d) g := by
    intro c g d σ1 hinv hla hlive hso hrs r b n hb i hi
    rw [hrs] at hb
    match r, hb with
    | 0, hb => cases hb; exact ⟨(hfrm i hi d).1, fun _ ↦ (hfrm i hi d).2⟩
    | 1, hb =>
      cases hb
      rcases hown _ (inRange_lt hi) with h1 | ⟨b, hb, hbo, hq⟩
      · exact ⟨(h1 d).1, fun _ ↦ (h1 d).2⟩
      · have h2 := hC.live σ1 d hinv hla _ ⟨b, hlive b hb hbo, hq⟩
        exact ⟨h2.1, fun _ ↦ h2.2 (hthaw d hso _ (.inr (.inr (.inl (.inl (inRange_lt hi))))))⟩
    | r + 2, hb => simp [Reserve.frameR] at hb
  rw [show Kraken.label! sym = Host.addrOf k from hp.label (j := 0) hsym]
  have hA0 := GrowOne.entry_atG (k := k) (ret := 16) hpre (by omega)
  have ha8 : align ≤ 8 := Nat.le_of_dvd (by decide) hdvd
  have hfg' : SpecR C.tr (Kraken.label! fgL) (fun m ↦ (FgPreAl C.rt Sf size σ0 m ∧ FgIn C σ0 Sf size m) ∧ (reg m .r8).toNat = align)
      (FgPostAl align C.rt Sf size σ0) := by
    intro m ⟨hm, hr⟩
    refine (hfg σ0 m hm).monoR fun st h ↦ ⟨h.1, h.2.1, ?_⟩
    have h3 : FgPostAl (reg m .r8).toNat C.rt Sf size σ0 m st.data := h.2.2
    rwa [hr] at h3
  have hbr : ∀ m, GrowOne.FgCore C.rt Sf size σ0 h m → rspOf m = rspOf m0 - BitVec.ofNat 64 48 →
      reg m .rdi = rspOf m0 - BitVec.ofNat 64 48 + 8#64 → old size m = h.block size →
      SameOutside m0.dmem m.dmem (scratch m0 48) → reg m .r8 = BitVec.ofNat 64 align →
      (∀ b, some size = some b → reg m .r9 = BitVec.ofNat 64 b) →
      (FgPreAl C.rt Sf size σ0 m ∧ FgIn C σ0 Sf size m) ∧ (reg m .r8).toNat = align := by
    intro m hc hr hdi hold hso h8 h9
    have hr8 : (reg m .r8).toNat = align := by rw [h8, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hr9 : (reg m .r9).toNat = size := by rw [h9 size rfl, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsz64
    have hpre' : FgPre C.rt Sf size σ0 m := ⟨hc.1, hc.2.1, ⟨by omega, by omega⟩, hr9, hc.2.2.2⟩
    have h56 : (rspOf m0 - BitVec.ofNat 64 48 + 8#64).toNat = (rspOf m0).toNat - 40 := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, KeccakGkr.toNat_add_of_lt (by rw [h48]; omega), h48]; omega
    have hrN : (rspOf m).toNat = (rspOf m0).toNat - 48 := by rw [hr]; exact h48
    have hsS : ∀ q, scratch m0 48 q → scratch m0 S q := fun q hq ↦ by
      rw [KeccakGkr.scratch_iff (by omega)] at hq ⊢; omega
    have hsF : ∀ q, scratch m Sf q → scratch m0 S q := fun q hq ↦ by
      rw [KeccakGkr.scratch_iff (by omega)] at hq ⊢; omega
    have hoS : ∀ q, InRange (reg m .rdi) 24 q → scratch m0 S q := fun q hq ↦ by
      rw [hdi, inRange_num h56 (by omega)] at hq
      rw [KeccakGkr.scratch_iff (by omega)]; omega
    refine ⟨⟨hpre'.al, ⟨hstk.below hr (by omega) hT htop, fun q hq ↦ hC.stk_mine (hstk _ ?_)⟩, ?_⟩, hr8⟩
    · have := hoS q hq
      rw [KeccakGkr.scratch_iff (by omega)] at this
      rw [KeccakGkr.scratchRet_iff hT htop]; omega
    · refine hthaw.call (fun q hq ↦ hso q fun h ↦ hq (.inr (.inl (hsS q h)))) fun q hq ↦ ?_
      rcases hq with hq | hq | (hq | hq) | hq
      · exact .inl hq
      · exact .inr (.inl (hsF q hq))
      · exact .inr (.inl (hoS q hq))
      · exact .inr (.inr (.inl (.inr (hold ▸ hq))))
      · by_cases hs : scratch m0 48 q
        · exact .inr (.inl (hsS q hs))
        · exact .inr (.inr (.inr (by rw [← hso q hs]; exact hq)))
  refine Eventually.bindR (At2.walkE hC hp hA0 (hin _ hpre.2.1.2.1 hpre.2.1.2.2.1 (fun _ h _ ↦ h) (fun _ _ ↦ rfl) GrowOne.entry_regionsR) (cuts := [])
    (jt := jumpTable code)
    hE ⟨rfl, trivial⟩ ⟨fun st1 h1 ↦
      GrowOne.entry_call hfg' ⟨h0, ha8⟩ hbr hS hsz hpre h1, trivial⟩) fun st ⟨g, hA⟩ ↦ ?_
  have hreg : (GrowOne.post 16).regions g = Reserve.frameR m0 := Reserve.cut_regionsR (c := GrowOne.post 16) rfl hA.fixed
  obtain ⟨σ1, hinv, hla, hlive⟩ : ∃ σ1 : RtState, C.rt.Inv σ1 st.data.dmem ∧ LiveApart σ1 st.data.dmem ∧
      ∀ b ∈ σ0.live, b ∉ h.block size → b ∈ σ1.live := by
    rcases hA.p.2.2 with ⟨-, -, σ1, h1, h2, h3⟩ | ⟨-, σ1, hrt, -, -, -, -, -, -, h3⟩
    · exact ⟨σ1, h1, h2, fun b hb _ ↦ h3 ▸ hb⟩
    · refine ⟨σ1, hrt.1, hrt.2.1, fun b hb hbo ↦ ?_⟩
      rw [h3]
      refine List.mem_cons_of_mem _ ?_
      unfold VecHdr.block at hbo ⊢
      split at hbo <;> rename_i h0 <;> simp only [h0, ↓reduceIte, List.foldl_nil, List.foldl_cons]
      · exact hb
      · exact (List.mem_erase_of_ne fun he ↦ hbo (by rw [he]; exact List.mem_singleton_self _)).mpr hb
  have hso : SameOutside m0.dmem st.data.dmem
      (CallW σ0 S m0 fun q ↦ InRange (reg m0 .rdi) 16 q ∨ InRegions (h.block size) q) := fun q hq ↦ hA.frame q fun h' ↦ hq (by
    rcases h' with h' | h' | (h' | h' | h') | h'
    · have := Reserve.inLim_frame (by omega) hreg h'
      exact .inr (.inl (by rw [KeccakGkr.scratch_iff hT]; omega))
    · exact h'.elim
    · exact .inl h'
    · exact .inr (.inl (Nat.lt_of_lt_of_le h' (Nat.sub_le _ _)))
    · exact .inr (.inr (.inl (.inr h')))
    · exact .inr (.inr (.inr h')))
  refine At2.walkE hC hp hA (hin _ hinv hla hlive hso hreg) (cuts := [])
      (jt := jumpTable code) hP ⟨rfl, trivial, trivial⟩
      ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (hstp _ hpc.1 (post_rdi hA hm hc.1))), fun st' h' ↦
        .done _ (.inl (GrowOne.post_ret hpre (by omega) hsz hdvd hA h')), trivial⟩

end

#guard_axioms ProverX64V3Clmul.Runtime.GrowRun.fg_run
#guard_axioms ProverX64V3Clmul.Runtime.GrowRun.grow_one_run

end ProverX64V3Clmul.Runtime.GrowRun
