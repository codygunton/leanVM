module

public import ProverAsm.Whir.Open.Target.Inv
public import ProverAsm.Whir.Open.Calls.Swap
public import ProverAsm.Whir.Open.Ring.Pre
public import ProverAsm.Contract.Bus.TableInputs
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Runtime.LibcWitness.Steps
import NativeProver.Transcript.Bytes
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The calls between the ring switch and the powers, on `Hold`

- `Hold.copy`: `memcpy` into the frame.
- `Hold.duplex`: `duplex` on the call's `ProverState`, its challenge in the frame.
- `Hold.powers`: `powers`, its `Vec` in the frame and its buffer a new held block.
-/

namespace ProverAsm.Whir.Open.Target

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Contract.Bus.TableInputs (PowersSpec PowersPre PowersPost powersTables powersLabel bufBlock)
open Statement.TranscriptTier (duplexStack DuplexSpec DuplexPre duplexSym duplexed rcSize RcAt)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {own : List (BitVec 64 × Nat)}
  {s : Sponge} {ws ws' : List (Nat × Nat)} {s0 st : MachineState} {R : MachineState → Prop} {o n k i : Nat} {A : BitVec 64}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Hold'" => Hold rt S σ T pool wp tb cell sc a m0

/-- The bytes of the frame that a range meets are in it. -/
theorem slot_hit (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hAr : Args σ T pool wp tb cell sc taken a.ps m0 16) (hS : openFrame + 8 ≤ S) (ho : o + n ≤ openFrame) :
    ∀ j < openFrame + 8 + 16, InRange (slot m0 openFrame o) n (slot m0 openFrame j) → ∃ r ∈ [(o, o + n)], r.1 ≤ j ∧ j < r.2 := fun j hj hq ↦ by
  have hF : openFrame = 18056 := rfl
  have h1 := H.slot_nat (F := openFrame) hAr.wrap (by omega) hj
  have h2 := H.rsp
  by_cases h0 : n = 0
  · subst h0; exact absurd hq (Nat.not_lt_zero _)
  have h3 := H.slot_nat (F := openFrame) hAr.wrap (by omega) (o := o) (by omega)
  have := (inRange_iff (by rw [h3]; omega)).mp hq
  exact ⟨_, List.mem_cons_self, by simp only; omega⟩

/-- **A callee that writes a place of the frame and its stack.** -/
theorem Hold.out (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hAr : Args σ T pool wp tb cell sc taken a.ps m0 16) (hSr : Sr + (openFrame + 8) ≤ S)
    (h : Hold' (openFrame + 8) σ' own s ws st.data) (ho : o + n + 48 ≤ openFrame) {m' : MachineData} (hk : CallKept rt S σ T pool wp tb cell sc openFrame taken a.ps m0 σ' sc.lines own m')
    (hs : SameOutside st.data.dmem m'.dmem fun q ↦ InRange (slot m0 openFrame o) n q ∨ scratch st.data Sr q) (hsub : ∀ w ∈ ws', w ∈ ws) (hc : clearAll [(o, o + n)] ws' = true) :
    Hold' openFrame σ' own s ws' m' ∧ FrSame m0 openFrame (openFrame + 8 + 16) [(o, o + n)] st.data.dmem m'.dmem ∧ OwnSame own st.data.dmem m'.dmem := by
  have hF : openFrame = 18056 := rfl
  have hst := (slot_lent H h.kept (by omega) hSr ho).2
  have hfr := fr_out H h.kept hSr hs hAr (slot_hit H hAr (by omega) (by omega))
  have hos : OwnSame own st.data.dmem m'.dmem := own_out H h.kept hSr hs (fun _ h ↦ h) fun b hb q hq hw ↦ h.kept.own_stk H hb hq (hst q hw)
  exact ⟨h.step hk h.taken hfr (fun b hb ↦ hos b (h.taken b hb)) (ps_out H h.kept hSr hs fun q hq hw ↦ H.stk_blocks (hst q hw) ⟨_, List.mem_cons_self, hq⟩) hsub hc, hfr, hos⟩

/-- **`memcpy` into the frame.** -/
theorem Hold.copy (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hAr : Args σ T pool wp tb cell sc taken a.ps m0 16) (hspec : MemcpySpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S)
    (h : Hold' (openFrame + 8) σ' own s ws st.data) (ho : o + n + 48 ≤ openFrame) (h0 : 0 < n) (hpc : st.pc = Kraken.label! "memcpy") (hdi : reg st.data .rdi = slot m0 openFrame o)
    (hdx : (reg st.data .rdx).toNat = n) (hsi : reg st.data .rsi = A) (hA : Mapped st.data.dmem A n) (hwA : NoWrap A n) (hap : Apart (slot m0 openFrame o) n A n)
    (hsub : ∀ w ∈ ws', w ∈ ws) (hc : clearAll [(o, o + n)] ws' = true) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = retOf st.data → Hold' openFrame σ' own s ws' st'.data → FrSame m0 openFrame (openFrame + 8 + 16) [(o, o + n)] st.data.dmem st'.data.dmem → OwnSame own st.data.dmem st'.data.dmem →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → (∀ i < n, st'.data.dmem.get? (slot m0 openFrame o + BitVec.ofNat 64 i) = st.data.dmem.get? (A + BitVec.ofNat 64 i)) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hF : openFrame = 18056 := rfl
  have hL := (slot_lent H h.kept (by omega) hSr ho).1 _ List.mem_cons_self
  refine copy_step H h.kept (by omega) (by decide) hSr hdi hdx h0 hL.1 hL.2 hr hspec hpc hsi hA hwA hap fun st' hpc' hk hsv hcp hs hr' ↦ ?_
  obtain ⟨h1, h2, h3⟩ := h.out H hAr hSr ho hk hs hsub hc
  exact cont st' hpc' h1 h2 h3 hsv hcp hr'

omit [Host] in
theorem duplex_mem : duplexSym ∈ (((callsIn ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code 0 ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code.length).filterMap (·.2)).filter
    fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup :=
  ProverAsm.Contract.Prove.Cut.callee_of_site 1062 (by decide +kernel) (by decide +kernel)

/-- **`duplex` on the `ProverState`**, where no ground challenge waits. -/
theorem Hold.duplex (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hspec : DuplexSpec) (hSr : duplexStack + (openFrame + 8) ≤ S)
    (h : Hold' (openFrame + 8) σ' own s ws st.data) (hg : s.ground = none) (ho : o + 24 + 48 ≤ openFrame) (hpc : st.pc = Kraken.label! duplexSym) (hdi : reg st.data .rdi = slot m0 openFrame o)
    (hsi : reg st.data .rsi = a.ps) (hsub : ∀ w ∈ ws', w ∈ ws) (hc : clearAll [(o, o + 24)] ws' = true) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = retOf st.data → Hold' openFrame σ' own (ProverAsm.Statement.Transcript.sampled s).2 ws' st'.data →
      FrSame m0 openFrame (openFrame + 8 + 16) [(o, o + 24)] st.data.dmem st'.data.dmem → OwnSame own st.data.dmem st'.data.dmem →
      EsAt st'.data.dmem (slot m0 openFrame o) [(ProverAsm.Statement.Transcript.sampled s).1] → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hF : openFrame = 18056 := rfl
  have hk := h.kept
  have hrt := hk.rtPre H (by omega) hSr
  have hrcm : (TranscriptTier.rcAddr, rcSize) ∈ openReadOnly := List.mem_append_left _ (List.mem_append_left _ (Ring.rodata_sub _ (List.mem_append_right _ (List.mem_singleton_self _))))
  have Rr := ro_of hE hI
  obtain ⟨hLl, hst⟩ := slot_lent H hk (by omega) hSr ho
  have hL := hLl _ List.mem_cons_self
  have hpsw : a.ps.toNat + 288 ≤ 2 ^ 64 := (H.regs _ List.mem_cons_self).1.1
  have up : ∀ q, InRange a.ps 240 q → InRange a.ps proverStateBytes q := fun q hq ↦ Nat.lt_of_lt_of_le hq (by decide)
  have hsrt : ∀ q, scratchRet st.data duplexStack q → scratchRet m0 S q := fun q hq ↦ stk_ret H (hk.callee_ret H (by omega) hSr hq)
  have hstw : NoWrap (rspOf st.data - BitVec.ofNat 64 duplexStack) (duplexStack + 8) := by
    have h1 := hrt.1.1; have h2 := hrt.1.2.1
    unfold NoWrap
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
    omega
  have hrcw : NoWrap TranscriptTier.rcAddr rcSize := (Rr.off _ hrcm).1.1
  have rcN : ∀ q, InRange TranscriptTier.rcAddr rcSize q → ¬ scratchRet m0 S q ∧ ¬ InRange a.ps proverStateBytes q := fun q hq ↦
    ⟨(Rr.now H hk ⟨_, hrcm, hq⟩).2.2.2.2.2, fun hx ↦ (Rr.free q ⟨_, hrcm, hq⟩).2.1 ⟨_, List.mem_append_right _ List.mem_cons_self, hx⟩⟩
  have hpre : DuplexPre s st.data := by
    show st.data.df = false ∧ StackOk st.data duplexStack ∧ RcAt st.data.dmem ∧ TranscriptTier.FsAt st.data.dmem (reg st.data .rsi) s ∧ Mapped st.data.dmem (reg st.data .rdi) _ ∧
      TranscriptTier.Disjoint [_, _, (reg st.data .rsi, _), (reg st.data .rdi, _)]
    rw [hdi, hsi]
    refine ⟨hk.df, hrt.1, fun i hi ↦ ?_, h.state.1, (mine_data H hk (by omega) fun q hq ↦ (hL.2 q hq).1).1, fun r hr ↦ ?_, ?_⟩
    · have hi' : i < rcSize := hi
      exact (Rr.now H hk ⟨_, hrcm, inRange_lt' hi'⟩).1.trans ((Ring.tables_at hE).1 i hi)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact hstw
      · exact hrcw
      · show a.ps.toNat + 240 ≤ _; omega
      · exact hL.1
    · have hpw' : NoWrap a.ps 240 := by unfold NoWrap; omega
      refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      · rcases hr with rfl | rfl | rfl
        · exact Fragment.apart_of_disjoint (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hstw hrcw fun q hq hx ↦ (rcN q hx).1 (hsrt q hq)
        · exact Fragment.apart_of_disjoint (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hstw hpw' fun q hq hx ↦ H.stk_blocks (hsrt q hq) ⟨_, List.mem_cons_self, up q hx⟩
        · exact Fragment.apart_of_disjoint (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hstw hL.1 fun q hq hx ↦ (hL.2 q hx).2 hq
      · rcases hr with rfl | rfl
        · exact Fragment.apart_of_disjoint (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hrcw hpw' fun q hq hx ↦ (rcN q hq).2 (up q hx)
        · exact Fragment.apart_of_disjoint (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hrcw hL.1 fun q hq hx ↦ (rcN q hq).1 (hst q hx)
      · subst hr
        exact Fragment.apart_of_disjoint (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hpw' hL.1 fun q hq hx ↦ H.stk_blocks (hst q hx) ⟨_, List.mem_cons_self, up q hq⟩
  have hrun := hspec s st.data hpre
  rw [← hpc] at hrun
  refine (eventually_reaches hrun).bind fun st' ⟨⟨hpc', hsp, h1, h2, h3, h4, h5⟩, hr'⟩ ↦ ?_
  simp only [hdi, hsi] at h1 h2 h3
  let W : BitVec 64 → Prop := fun q ↦ InRange a.ps 240 q ∨ InRange (slot m0 openFrame o) 24 q
  have hs : SameOutside st.data.dmem st'.data.dmem fun q ↦ W q ∨ scratch st.data duplexStack q := fun q hq ↦ h3 q fun hx ↦ hq (hx.elim (fun h ↦ .inl (.inl h)) fun h ↦ h.elim (fun h ↦ .inl (.inr h)) .inr)
  have hk' := out_kept H hk hSr hs (by omega) h4.2 hsp h5 fun q hq ↦ hq.elim (fun h ↦ .inr (.inl (up q h))) fun h ↦ (hL.2 q h).1
  have hfr := fr_out (L := [(o, o + 24)]) H hk hSr hs hAr fun j hj hq ↦ hq.elim (fun hx ↦ ((slot_cases H hAr (F := openFrame) (by omega) hj).1.2.2 ⟨_, List.mem_cons_self, up _ hx⟩).elim) (slot_hit H hAr (by omega) (by omega) j hj)
  have hos : OwnSame own st.data.dmem st'.data.dmem := own_out H hk hSr hs (fun _ h ↦ h) fun b hb q hq hw ↦ hw.elim (fun hx ↦ hk.own_ps H hb hq (up q hx)) fun hx ↦ hk.own_stk H hb hq (hst q hx)
  rw [ProverAsm.Transcript.X64Tier.sampled_none hg] at cont
  refine cont st' hpc' (h.draw hk' h.taken hfr (fun b hb ↦ hos b (h.taken b hb)) h2 (fun i hi ↦ hs _ fun hx ↦ ?_) hsub hc) hfr hos ⟨hL.1, by simpa using h1⟩ (hr.trans hr')
  have e : off a.ps 240 + BitVec.ofNat 64 i = a.ps + BitVec.ofNat 64 (240 + i) := by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hq : InRange a.ps proverStateBytes (off a.ps 240 + BitVec.ofNat 64 i) := by rw [e]; exact inRange_lt' (by show 240 + i < 288; omega)
  rcases hx with (hx | hx) | hx
  · rw [e] at hx
    have := (inRange_iff (show a.ps.toNat + 240 ≤ 2 ^ 64 by omega)).mp hx
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega
  · exact H.stk_blocks (hst _ hx) ⟨_, List.mem_cons_self, hq⟩
  · exact H.stk_blocks (hsrt _ (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))) ⟨_, List.mem_cons_self, hq⟩

theorem stage_sub {F : List Directive} {lo hi : Nat} {l : Label} (hl : l ∈ (((callsIn F lo hi).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup) :
    SubSite.place l ProverX64V3Clmul.Runtime.AllocAbort ∈ (stageOf F k lo hi).subs := List.mem_map.mpr ⟨l, hl, rfl⟩

theorem open_subs {calls : List LibSite} : (openStage k calls).subs = (stageOf ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code k 0 ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code.length).subs := by
  unfold openStage
  generalize stageOf ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code k 0 ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code.length = G
  rfl

theorem open_dtors {calls : List LibSite} : (openStage k calls).dtors = dtorsOf ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code 0 ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code.length := by
  unfold openStage stageOf
  generalize dtorsOf ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code 0 ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code.length = G
  rfl

/-- **An end for want of memory inside a function that the code calls at directive `i`**, one of `dtorFns` (the recursive prover), is a named stop. -/
theorem open_memory {calls : List LibSite} {l : Label} {c : MachineState} (hl : l ∈ (((callsIn ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code 0 ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code.length).filterMap
    (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup) (i : Nat) (hi : (i, some l) ∈ callsIn ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code 0 ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code.length)
    (hd : l ∈ dtorFns) (hr : Reaches s0 c) (hc : c.pc = Kraken.label! l) (h : Reaches c st) (ha : ProverX64V3Clmul.Runtime.MemoryAbort st) : StageStop (openStage k calls) s0 st :=
  .call (by rw [open_subs]; exact stage_sub hl) (by rw [open_dtors]; exact mem_dtorsOf hi hd) hr hc h ha

omit [Host] in
theorem powers_mem : powersLabel ∈ (((callsIn ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code 0 ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code.length).filterMap (·.2)).filter
    fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup :=
  ProverAsm.Contract.Prove.Cut.callee_of_site 1649 (by decide +kernel) (by decide +kernel)

omit [Host] in
theorem powersTables_sub : ∀ t ∈ powersTables, t ∈ openTables ++ calleeTables := by heavy_decide

/-- **`powers`**: its `Vec` at `o`, its base at `o'`. -/
theorem Hold.powers (hE : OpenPre rt S σ T pool wp tb cell sc a m0) (hI : OpenImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hspec : PowersSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S)
    (h : Hold' (openFrame + 8) σ' own s ws st.data) {o' : Nat} {x : E} (ho : o + 24 + 48 ≤ openFrame) (ho' : o' + 24 + 48 ≤ openFrame) (hoo : o + 24 ≤ o' ∨ o' + 24 ≤ o) (h0 : 0 < n) (hn : n < 2 ^ 58)
    (hpc : st.pc = Kraken.label! powersLabel) (hdi : reg st.data .rdi = slot m0 openFrame o) (hsi : reg st.data .rsi = slot m0 openFrame o') (hdx : (reg st.data .rdx).toNat = n)
    (hx : EsAt st.data.dmem (slot m0 openFrame o') [x]) (hsub : ∀ w ∈ ws', w ∈ ws) (hc : clearAll [(o, o + 24)] ws' = true) (hr : Reaches s0 st) {calls : List LibSite}
    (stop : ∀ st', StageStop (openStage k calls) s0 st' → R st')
    (cont : ∀ st' σ'' p, st'.pc = retOf st.data → (p, 24 * n) ∉ own → Hold' openFrame σ'' ((p, 24 * n) :: own) s ws' st'.data →
      FrSame m0 openFrame (openFrame + 8 + 16) [(o, o + 24)] st.data.dmem st'.data.dmem → OwnSame own st.data.dmem st'.data.dmem → VecEAt st'.data.dmem (slot m0 openFrame o) p (powers x n) →
      UsizeAt st'.data.dmem (slot m0 openFrame o) n → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hF : openFrame = 18056 := rfl
  have hk := h.kept
  obtain ⟨hLl, hst⟩ := slot_lent H hk (by omega) hSr ho
  obtain ⟨hLl', hst'⟩ := slot_lent H hk (by omega) hSr ho'
  have hL := hLl _ List.mem_cons_self
  have hL' := hLl' _ List.mem_cons_self
  have Rt : RoAt S σ T pool wp tb cell sc taken a.ps m0 (tableRegions powersTables) := (ro_of hE hI).sub fun r hr ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, powersTables_sub t ht, rfl⟩))
  have h24 : ∀ {p : BitVec 64 × Nat} {P : Prop}, p.2 = 24 → p.2 = 0 → P := fun h1 h2 ↦ absurd (h1.symm.trans h2) (by decide)
  have hreg := hLl.regionsRo H hk (by omega) (by omega) hSr (fun r hr hz ↦ h24 (by rw [List.mem_singleton.mp hr]) hz) (List.pairwise_singleton _ _) Rt
    (fun r hr ↦ by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; exact (show ∀ t ∈ powersTables, 0 < t.2.length by decide) t ht) (fun r hr hz ↦ h24 (by rw [List.mem_singleton.mp hr]) hz)
  have hpre : PowersPre rt Sr σ' x n st.data := by
    unfold PowersPre
    rw [hdi, hsi]
    refine ⟨hk.rtPre H (by omega) hSr, hk.df, (hk.rule H (by decide) (by omega)).1, (mine_data H hk (by omega) fun q hq ↦ (hL.2 q hq).1).1, hdx, hn, hx,
      Rt.tablesAt H hk (by omega) hSr fun t ht ↦ (Ring.tables_at hE).2.1 t (powersTables_sub t ht), hreg.1, fun t ht ↦ ?_, fun t ht r hr ↦ ?_⟩
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨offStack_of H hk (by omega) hSr hL'.1 (fun q hq ↦ (hL'.2 q hq).2) (fun hz ↦ h24 (p := (slot m0 openFrame o', 24)) rfl hz),
          fun i hi ↦ (mine_data H hk (by omega) fun q hq ↦ (hL'.2 q hq).1).2 _ (inRange_lt' hi), fun l hl i hi hq ↦ (hk.mine H (by omega) (hL'.2 _ hq).1).2.2.1 l hl i hi rfl⟩
      · exact hreg.2.1 t ht
    · rcases List.mem_cons.mp ht with rfl | ht
      · obtain rfl := List.mem_singleton.mp hr
        refine Fragment.apart_of_disjoint (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hL'.1 hL.1 fun q hq hq' ↦ ?_
        obtain ⟨j, hj, rfl⟩ := inRange_ex H hk (by omega) hSr hq
        have hj : j < 24 := hj
        rw [slot_add H hk (by omega) hSr] at hq'
        obtain ⟨r, hr, h1, h2⟩ := slot_hit H hAr (by omega) (by omega) (o' + j) (by omega) hq'
        rw [List.mem_singleton.mp hr] at h1 h2
        simp only at h1 h2
        omega
      · exact hreg.2.2 t ht r hr
  have hrun := hspec σ' x n st.data hpre
  rw [← hpc] at hrun
  refine (eventually_reaches hrun).bind fun st' ⟨hres, hr'⟩ ↦ ?_
  rcases hres with ⟨hpc', hsp, σ'', p, hp, hng, -, hdf, hv, hu, hl, hfresh⟩ | ⟨-, hstop⟩
  swap
  · have hm : SubSite.place powersLabel ProverX64V3Clmul.Runtime.AllocAbort ∈ (openStage k calls).subs := by
      rw [open_subs]
      exact stage_sub powers_mem
    exact .done _ (stop st' (.sub hm hr hpc ⟨hr', hstop.1.elim (.of_alloc · hstop.2) fun h ↦ .of_raw h.1 h.2 hstop.2⟩))
  simp only [hdi] at hp hv hu
  have hl : σ''.live = (p, 24 * n) :: σ'.live := by rw [hl, bufBlock, ite_eq_right (by omega)]; rfl
  have hh := (hfresh.resolve_left (by omega)).1
  have hno : ∀ b ∈ ([] : List (BitVec 64 × Nat)), b ∈ own := fun _ h ↦ absurd h List.not_mem_nil
  have hmv : TranscriptTier.Moved Sr σ' σ'' st.data st'.data [] [(p, 24 * n)] := .inr fun b hb ↦ by
    rw [List.mem_singleton.mp hb]
    exact ⟨hh.1, hh.2.1, fun i hi ↦ ⟨(hh.2.2 i hi).1.imp_right (·.imp_right False.elim), (hh.2.2 i hi).2⟩⟩
  have hpos : ∀ b ∈ [(p, 24 * n)], 0 < b.2 := fun b hb ↦ by rw [List.mem_singleton.mp hb]; show 0 < 24 * n; omega
  have hp' : RtPostRel rt Sr σ' σ'' (fun q ↦ InRange (slot m0 openFrame o) 24 q ∨ InRegions [] q) (InRegions []) st.data st'.data := by
    have e1 : (fun q ↦ InRange (slot m0 openFrame o) 24 q ∨ InRegions [] q) = InRange (slot m0 openFrame o) 24 := by funext q; simp [InRegions]
    have e2 : (InRegions [] : BitVec 64 → Prop) = fun _ ↦ False := by funext q; simp [InRegions]
    rw [e1, e2]; exact hp
  have hmap := mine_data H hk (by omega) fun q hq ↦ (hL.2 q hq).1
  have hk' := swap_kept H hk (by omega) hSr hp' hno hsp hdf (fun b ↦ by rw [hl]; simp [or_comm]) hmv (Nat.le_refl 1) hpos (fun q hq ↦ (hL.2 q hq).1) fun q hq hx ↦ by
    rcases hng q hx with hx | hx
    · exact hmap.2 q hq hx
    · obtain ⟨j, hj, rfl⟩ := inRange_ex H hk (by omega) hSr hq
      exact absurd (hmap.1 j hj) (by rw [Option.isNone_iff_eq_none.mp hx]; decide)
  have e : swapped own [] [(p, 24 * n)] = (p, 24 * n) :: own := by simp [swapped]
  rw [e] at hk'
  have hfr := swap_frame H hk (by omega) hSr hp' hno hAr (slot_hit H hAr (by omega) (by omega))
  have hos : OwnSame own st.data.dmem st'.data.dmem := swap_own H hk (by omega) hSr hp' hno (fun b hb ↦ ⟨hb, List.not_mem_nil⟩) fun b hb q hq hx ↦ hk.own_stk H hb hq (hst q hx)
  exact cont st' σ'' p hpc' ((swap_new hk hno hmv hpos List.mem_cons_self).resolve_right List.not_mem_nil)
    (h.step hk' (fun b hb ↦ List.mem_cons_of_mem _ (h.taken b hb)) hfr (fun b hb ↦ hos b (h.taken b hb)) (swap_ps H hk (by omega) hSr hp' hno fun q hq hx ↦ H.stk_blocks (hst q hx) ⟨_, List.mem_cons_self, hq⟩) hsub hc)
    hfr hos hv hu (hr.trans hr')

end

end ProverAsm.Whir.Open.Target

#guard_axioms ProverAsm.Whir.Open.Target.Hold.copy
#guard_axioms ProverAsm.Whir.Open.Target.Hold.duplex
#guard_axioms ProverAsm.Whir.Open.Target.Hold.powers
