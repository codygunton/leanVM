module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Inv
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Walks
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `segments::run`'s dispatch's preparation (x86-64): `__rust_alloc` and `memcpy` from part (b)

- `lim_…`: the ranges the leaves write lie below the pushes and off the frame's kept bytes;
- `alloc_next`: a call leaf of `__rust_alloc(n, 8)`, its result a ghost `x`, to the next template
  with the invariant: null and no block, or a new block of `n` bytes;
- `copy_next`: a call leaf of `memcpy(dst, src, n)` onto bytes the call writes.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Hints (inRange_off0)
open ProverAsm.Commit.X64 (InRange.exists)

@[expose] public section

/-- Ranges of the frame below the pushes, off its kept bytes. -/
def LimOk (lim : List (Nat × Nat × Nat)) : Prop :=
  FrLim lim ∧ ∀ o, KeepO o → ∀ q ∈ lim, q.2.2 ≤ o + 8 ∨ o + 8 < q.2.1

end

public section

/-! ## The ranges the leaves write -/

theorem lim_nil : LimOk [] := ⟨fun _ hq ↦ (by cases hq), fun _ _ _ hq ↦ by cases hq⟩

theorem lim_ret : LimOk limRet := by
  refine ⟨fun q hq ↦ ?_, fun o _ q hq ↦ ?_⟩ <;>
    simp only [limRet, List.mem_cons, List.not_mem_nil, or_false] at hq <;> subst hq
  · exact ⟨rfl, by decide⟩
  · dsimp only
    omega

theorem lim_par : LimOk limPar := by
  refine ⟨fun q hq ↦ ?_, fun o ho q hq ↦ ?_⟩ <;>
    simp only [limPar, List.mem_cons, List.not_mem_nil, or_false] at hq
  · rcases hq with rfl | rfl <;> exact ⟨rfl, by decide⟩
  · unfold KeepO at ho
    rcases hq with rfl | rfl <;> dsimp only <;> omega

theorem lim_vec : LimOk limVec := by
  refine ⟨fun q hq ↦ ?_, fun o ho q hq ↦ ?_⟩ <;>
    simp only [limVec, List.mem_cons, List.not_mem_nil, or_false] at hq
  · rcases hq with rfl | rfl <;> exact ⟨rfl, by decide⟩
  · unfold KeepO at ho
    rcases hq with rfl | rfl <;> dsimp only <;> omega

theorem lim_cap : LimOk limCap := by
  refine ⟨fun q hq ↦ ?_, fun o ho q hq ↦ ?_⟩ <;>
    simp only [limCap, List.mem_cons, List.not_mem_nil, or_false] at hq
  · rcases hq with rfl | rfl <;> exact ⟨rfl, by decide⟩
  · unfold KeepO at ho
    rcases hq with rfl | rfl <;> dsimp only <;> omega

theorem lim_env : LimOk limEnv := by
  refine ⟨fun q hq ↦ ?_, fun o ho q hq ↦ ?_⟩ <;>
    simp only [limEnv, List.mem_cons, List.not_mem_nil, or_false] at hq
  · rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩
  · unfold KeepO at ho
    rcases hq with rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-- A contract whose run returns, as one whose run may stop. -/
theorem spec_orAlloc [Host] {e : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : Spec e P Q) :
    ∀ m, P m → Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ AllocAbort st)
      ⟨m, e⟩ :=
  fun m hm ↦ (h m hm).mono fun _ h ↦ .inl h

variable [Host] {c : Ctx} {r : Fx} {yp : WalkState GPow}
  {es : List ProverAsm.Model.Trace.Emit} {bl : List Region}

/-- A writable region's byte is off the callee's stack. -/
theorem wrs_notCallee (hL : Layout c) {σ : RtState} {lv : List Region}
    {tb : Option ProverX64V3Clmul.Hints.GPowHdr} {m : MachineData} (hso : Sofar c σ lv tb m.dmem)
    (hrsp : rspOf m = c.R - 8#64) {w : Region} (hw : w ∈ wrs c) {p : BitVec 64}
    (hp : InRange w.1 w.2 p) : ¬ scratch m (c.S + WalkMem.walkFrame) p :=
  fun hs ↦ hso.out_of_calleeScratch hL hrsp hs ⟨w, hw, hp⟩

/-- **A call leaf of `__rust_alloc(n, 8)`** between two templates of part (b), its result the ghost
`x`: the next template with the invariant, no new block for a null result, else the `n` bytes at
`x`. -/
theorem alloc_next (hL : Layout c) (hRA : RustAllocSpec c.rt (c.S + WalkMem.walkFrame))
    (hr : FxOk c r yp es bl) {i i' ret ret' : Nat} {regs regs' : List (Reg64 × Sym)}
    {words words' : List Write} {A B : Cut2} (hAe : A = pc i regs words (ret := ret))
    (hBe : B = pc i' regs' words' (ret := ret')) {g : Nat → BitVec 64}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel) {nb : List Region} {σ' : RtState}
    (hM : Mid c r nb σ' g st.data) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st1.data) (hrsp : S.reg .rsp = some (.ptr 0 0))
    {lim0 : List (Nat × Nat × Nat)} (hw : writesWithin S lim0 = true) (hlim : LimOk lim0)
    {l : Label} (hl : l = rustAllocLabel)
    (hpc : Stop.Ok (A.envAt c.k g st.data) c.k st1 (.call l i')) {n : Nat} (hn : 0 < n)
    (hrdi : (reg st1.data .rdi).toNat = n) (hrsi : reg st1.data .rsi = 8#64)
    {σ : List (Nat × Sym)} {x : Nat} {lim : List (Nat × Nat × Nat)}
    (hσ : ∀ q ∈ σ, q.1 ∈ freeG) (hx : x ∈ freeG)
    (hok : callOk2 σ [(.rax, x)] [] A B 14 S lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (covered σ (exOf [(.rax, x)] []) A B) = true)
    (hP' : ∀ (st2 : MachineState) (σ2 : RtState) (nb2 : List Region),
      Leaf c σ' (nb ++ r.lv) r.tb lim0 st.data.dmem st1.data.dmem →
      rspOf st1.data = c.R - 8#64 →
      Mid c r nb σ' g st1.data →
      RtPost c.rt (c.S + WalkMem.walkFrame) σ' σ2 (fun _ ↦ False) st1.data st2.data →
      Mid c r (nb2 ++ nb) σ2 (gC σ [(.rax, x)] [] (A.envAt c.k g st.data) st2.data) st2.data →
      (gC σ [(.rax, x)] [] (A.envAt c.k g st.data) st2.data x = 0 ∧ nb2 = [] ∧ Host.refuses) ∨
        (gC σ [(.rax, x)] [] (A.envAt c.k g st.data) st2.data x ≠ 0 ∧
          nb2 = [(gC σ [(.rax, x)] [] (A.envAt c.k g st.data) st2.data x, n)]) →
      P' (gC σ [(.rax, x)] [] (A.envAt c.k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦
      (∃ g', At2 c.k c.m0 Serial.frameSize (Out c) NoH B P' g' st2 c.rel) ∨ AllocAbort st2) st1 := by
  subst hl
  have h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456) := by
    rw [hAe, pc_regions hM.ghosts.base]; rfl
  have hl1 := leaf_of hA h0 hM.sofar hm hw hlim.1
  have hrsp1 := leaf_rsp h0 hm hrsp
  have hM1 : Mid c r nb σ' g st1.data := hM.leaf hl1 hm.df hlim.2 hM.ghosts
  have henv1 := hM1.env hL hr
  have hσ45 : ∀ q ∈ σ, 45 < q.1 := fun q hq ↦ by have := freeG_ge _ (hσ q hq); omega
  have hr45 : ∀ q ∈ [(Reg64.rax, x)], 45 < q.2 := fun q hq ↦ by
    rw [List.mem_singleton] at hq
    subst hq
    have := freeG_ge _ hx
    show 45 < x
    omega
  have hrF : ∀ q ∈ [(Reg64.rax, x)], q.2 ∈ freeG := fun q hq ↦ by
    rw [List.mem_singleton] at hq
    subst hq
    exact hx
  have hpre : RtPre c.rt (c.S + WalkMem.walkFrame) σ' st1.data ∧ 0 < (reg st1.data .rdi).toNat ∧
      PowTwo (reg st1.data .rsi).toNat ∧ CallRule st1.data :=
    ⟨hM1.sofar.rtPre_callee hrsp1, by rw [hrdi]; exact hn, ⟨3, by rw [hrsi]; rfl⟩, hM1.sofar.callRule hL hrsp1 hM1.df⟩
  refine (pc_call hL hAe hBe hM.ghosts.base hM.ghosts.got hA hM.sofar (hM.env hL hr) hm hrsp hw
    hlim.1 hpc (spec_orAlloc (hRA σ')) hpre hσ45 hr45 hok hcv
    (G := fun _ ↦ False) (Gx := fun _ ↦ False) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
    (fun _ _ _ _ _ _ h ↦ h) (P' := P') fun st2 hQ ↦ ?_).mono fun st2 h ↦
      h.imp (fun h ↦ ⟨_, h⟩) id
  obtain ⟨⟨σ2, hpost, hcase, hhole⟩, hdf2⟩ := hQ
  rw [hrdi] at hcase
  have hg' := hM.ghosts.ret (d := st2.data) (E := A.envAt c.k g st.data) (fun _ ↦ rfl) hσ hrF
  have hf : [(Reg64.rax, x)].find? (fun q ↦ q.2 == x) = some (Reg64.rax, x) := by simp
  have e : gC σ [(.rax, x)] [] (A.envAt c.k g st.data) st2.data x =
      st2.data.regs.get64 .rax := by
    unfold gC
    rw [hf]
  have hgift : ∀ q, σ2.own q → σ'.own q ∨ (st1.data.dmem.get? q).isNone := fun q hq ↦
    (hpost.2.2.2.2.1 q hq).elim .inl fun h' ↦ h'.elim .inr False.elim
  have key : ∀ nb2 : List Region,
      (∀ b ∈ nb2, Handed (c.S + WalkMem.walkFrame) σ' σ2 (fun _ ↦ False) st1.data st2.data
        b.1 b.2) → (∀ y, y ∈ σ2.live ↔ y ∈ nb2 ∨ y ∈ σ'.live) →
      ProverAsm.Statement.TranscriptTier.Disjoint nb2 →
      Mid c r (nb2 ++ nb) σ2 (gC σ [(.rax, x)] [] (A.envAt c.k g st.data) st2.data) st2.data :=
    fun nb2 h1 h2 h3 ↦ hM1.call henv1 hrsp1 hpost (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
      (fun _ _ h ↦ h) hgift hhole h1 h2 h3 hdf2 hg'
  refine ⟨σ2, hpost, ?_⟩
  rcases hcase with ⟨hz, hlv, hr⟩ | ⟨hnz, hH, -, hlv⟩
  · refine hP' st2 σ2 [] hl1 hrsp1 hM1 hpost (key [] (fun b hb ↦ by cases hb)
      (fun y ↦ by rw [hlv]; simp) ⟨fun b hb ↦ (by cases hb), List.Pairwise.nil⟩) (.inl ⟨?_, rfl, hr⟩)
    rw [e]
    exact hz
  · refine hP' st2 σ2 [(st2.data.regs.get64 .rax, n)] hl1 hrsp1 hM1 hpost
      (key _ (fun b hb ↦ ?_) (fun y ↦ by rw [hlv]; simp) ⟨fun b hb ↦ ?_, List.pairwise_singleton _ _⟩)
      (.inr ⟨?_, by rw [e]⟩)
    · rw [List.mem_singleton] at hb
      subst hb
      exact hH
    · rw [List.mem_singleton] at hb
      subst hb
      exact hH.2.1
    · rw [e]
      exact hnz

/-- **A call leaf of `memcpy(dst, src, n)`** between two templates of part (b), onto bytes `dst` the
call writes (`hDw`), none safe at `Ready` but the `Mem`'s table's, none of the frame's kept bytes, in
the template's ranges `clim` or in a block no region covers: the next template with the
invariant, the `n` bytes copied. -/
theorem copy_next (hL : Layout c) (hcpy : MemcpySpec c.rt (c.S + WalkMem.walkFrame))
    (hr : FxOk c r yp es bl) {i i' ret ret' : Nat} {regs regs' : List (Reg64 × Sym)}
    {words words' : List Write} {A B : Cut2} (hAe : A = pc i regs words (ret := ret))
    (hBe : B = pc i' regs' words' (ret := ret')) {g : Nat → BitVec 64}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH A P g st c.rel) {nb : List Region} {σ' : RtState}
    (hM : Mid c r nb σ' g st.data) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st1.data) (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hw : writesWithin S limRet = true)
    (hpc : Stop.Ok (A.envAt c.k g st.data) c.k st1 (.call "memcpy" i'))
    {dst src : BitVec 64} {n : Nat} (hrdi : reg st1.data .rdi = dst)
    (hrsi : reg st1.data .rsi = src) (hrdx : (reg st1.data .rdx).toNat = n)
    (hsm : Mapped st.data.dmem src n) (hnd : NoWrap dst n) (hns : NoWrap src n)
    (hap : Apart dst n src n) (hds : Apart dst n (c.R - 8#64) 8)
    (hDw : ∀ p, InRange dst n p → Wable c (nb ++ r.lv) p)
    (hDs : rspOf st1.data = c.R - 8#64 → ∀ p, InRange dst n p →
      ¬ scratch st1.data (c.S + WalkMem.walkFrame) p)
    (hGt : ∀ p, InRange dst n p → Safe c r.σ r.d p → InTab c p)
    (hGF : ∀ o, KeepO o → ¬ InRange dst n (c.R + BitVec.ofNat 64 o))
    {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B 14 S lim clim [] = true)
    (hcv : (A.dirty ++ lim ++ clim).all (covered [] (exOf [] []) A B) = true)
    {Gx : BitVec 64 → Prop}
    (hG : ∀ a, InRange dst n a → InLim (A.envAt c.k g st.data) clim a ∨ Gx a)
    (hGx : ∀ a, Gx a → Out c a)
    (hGxR : ∀ (r : Nat) (b : BitVec 64) (k : Nat),
      (baseRegions c ++ [(g 45, 8)])[r]? = some (b, k) → ∀ j < k, ¬ Gx (b + BitVec.ofNat 64 j))
    (hP' : ∀ st2 : MachineState,
      Leaf c σ' (nb ++ r.lv) r.tb limRet st.data.dmem st1.data.dmem →
      rspOf st1.data = c.R - 8#64 →
      Mid c r nb σ' g st1.data →
      RtPost c.rt (c.S + WalkMem.walkFrame) σ' σ' (InRange dst n) st1.data st2.data →
      (∀ j < n, st2.data.dmem.get? (dst + BitVec.ofNat 64 j) =
        st1.data.dmem.get? (src + BitVec.ofNat 64 j)) →
      Mid c r nb σ' (gC [] [] [] (A.envAt c.k g st.data) st2.data) st2.data →
      P' (gC [] [] [] (A.envAt c.k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦
      (∃ g', At2 c.k c.m0 Serial.frameSize (Out c) NoH B P' g' st2 c.rel) ∨ AllocAbort st2) st1 := by
  have h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456) := by
    rw [hAe, pc_regions hM.ghosts.base]; rfl
  have hl1 := leaf_of hA h0 hM.sofar hm hw lim_ret.1
  have hrsp1 := leaf_rsp h0 hm hrsp
  have hM1 : Mid c r nb σ' g st1.data := hM.leaf hl1 hm.df lim_ret.2 hM.ghosts
  have henv1 := hM1.env hL hr
  have hso1 := hM1.sofar
  have hrt1 := hso1.rtPre_callee hrsp1
  have hdm : Mapped st1.data.dmem dst n := fun j hj ↦
    (hso1.wOk _ (hDw _ (inRange_off0 hj))).2.2.2.2
  have hsm1 : Mapped st1.data.dmem src n := fun j hj ↦ hl1.kept _ (hsm j hj)
  have hown : ∀ a, InRange dst n a → ¬ σ'.own a := fun a ha ↦ (hso1.wOk a (hDw a ha)).1
  have hgot : GotApart dst n := fun l hl j hj hin ↦
    (hso1.wOk _ (hDw _ hin)).2.2.2.1 l hl j hj rfl
  have hmp : MemcpyPre st1.data := by
    show StackOk st1.data 0 ∧ Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧
      Mapped st1.data.dmem (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧
      NoWrap (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi)
        (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
    rw [hrdi, hrsi, hrdx, hrsp1]
    exact ⟨ProverX64V3Clmul.Runtime.StackOk.mono hrt1.1 (Nat.zero_le _), hdm, hsm1, hnd, hns, hap,
      hds⟩
  refine (pc_call hL hAe hBe hM.ghosts.base hM.ghosts.got hA hM.sofar (hM.env hL hr) hm hrsp hw
    lim_ret.1 hpc (spec_orAlloc hcpy) ⟨hmp, hrt1.1, .of_rt (hso1.callRule hL hrsp1 hM1.df) hrt1 fun q hq ↦ hown q (by rwa [hrdi, hrdx] at hq)⟩
    (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) hok hcv hG hGx hGxR (P' := P')
    fun st2 hQ ↦ ?_).mono fun st2 h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  obtain ⟨hup, hdf2⟩ := hQ
  have h := memcpy_ret hrt1 hup (by rw [hrsi, hrdx]; exact hsm1) (by rw [hrdi, hrdx]; exact hown)
    (by rw [hrdi, hrdx]; exact hgot)
    (by rw [hrdi, hrdx]; exact fun j hj ↦ hDs hrsp1 _ (inRange_off0 hj))
  rw [hrdi, hrsi, hrdx] at h
  obtain ⟨hpost, hcp, hsoC⟩ := h
  have hhole : HoleKept st1.data st2.data := HoleKept.of_sameOutside hsoC fun p hp ↦ by
    rcases hp with hp | hp
    · exact (hso1.wOk p (hDw p hp)).2.2.2.2
    · exact hso1.stack_mapped (scratchRet_of_scratch (scratch_callee hrsp1 hp))
  have hM2 : Mid c r ([] ++ nb) σ' (gC [] [] [] (A.envAt c.k g st.data) st2.data) st2.data :=
    hM1.call henv1 hrsp1 hpost hDw hGt hGF (fun _ h ↦ .inl h) hhole (fun b hb ↦ by cases hb)
      (fun y ↦ by simp) ⟨fun b hb ↦ (by cases hb), List.Pairwise.nil⟩ hdf2
      (hM.ghosts.ret (fun _ ↦ rfl) (fun q hq ↦ by cases hq) fun q hq ↦ by cases hq)
  exact ⟨σ', hpost, hP' st2 hl1 hrsp1 hM1 hpost hcp hM2⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
