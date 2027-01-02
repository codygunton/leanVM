module

public import ProverAsm.Whir.Rec.Rounds.State
public import ProverAsm.Whir.Rec.Rounds.Walks
import ProverAsm.Heavy

/-!
# A walk that ends at a `free` of a buffer with a capacity that is not 0

`walk_free`: the walk, the call of `free`, and the state at its return: the other held blocks, the frame outside the walk's ranges, the callee-saved registers and the words of the frame at the call.
-/

namespace ProverAsm.Whir.Rec.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit

set_option linter.unusedSectionVars false

public section

theorem aligned_of {A : Cut2} (os : List Nat) (h : A.bounds = os.map fun o ↦ alignFactAt 0 (o + 8) 16) (ho : ∀ o ∈ os, o % 16 = 0 ∧ o < recFrame) [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat}
    {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 d : MachineData} {es : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {k : Nat}
    (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hS : recFrame ≤ S) (hA : WideAt m0 recFrame es A g) : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k g d)).toNat < p.2 := fun p hp ↦ by
  rw [h] at hp
  obtain ⟨o, hm, rfl⟩ := List.mem_map.mp hp
  exact wide_aligned H hA (by decide) hS (ho o hm).1 (ho o hm).2

variable [Host] {rt : Runtime} {S Sr : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 : MachineData} {k : Nat} {s0 st : MachineState}

/-- What is off the stack: the held blocks and the `ProverState`. -/
theorem off_stack {f : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {m : MachineData}
    (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines own m) :
    ∀ x ∈ (ps, proverStateBytes) :: own, ∀ q, InRange x.1 x.2 q → ¬ scratchRet m0 S q := fun _ hx _ hq ↦ (List.mem_cons.mp hx).elim
  (fun e hs ↦ H.stk_blocks hs ⟨_, List.mem_cons_self, e ▸ hq⟩) fun hx ↦ h.own_stk H hx hq

/-- **A walk to a `free`, and the call.** `vs` are the values of the template's variables from 19 on, `z` the variable that is the capacity. -/
theorem walk_free (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8)
    {σ1 : RtState} {lines : Nat → BitVec 64 × Nat} {own own' : List (BitVec 64 × Nat)} (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ1 lines own st.data)
    {A : Cut2} (hrs : A.rs = [(17, recFrame + 16), (18, 8)]) (hlab : A.labels = [("free@GOTPCREL", 1)]) (hal : A.aliases = []) (hvr : A.vregs = []) (os : List Nat)
    (hbd : A.bounds = os.map fun o ↦ alignFactAt 0 (o + 8) 16) (hos : ∀ o ∈ os, o % 16 = 0 ∧ o < recFrame) {ws : List (Nat × NativeRustcX64.Sym)}
    (hws : A.words = ws.map (fun w ↦ fw w.1 w.2) ++ [⟨1, 0, 8, .label "free"⟩]) {rgs : List (Reg64 × NativeRustcX64.Sym)} (hrg : A.regs = (.rsp, .ptr 0 8) :: rgs) {jt : List (Nat × Nat)} {cuts : List Nat} {z i0 i1 : Nat} {S0 S1 : SState}
    (hwk : run recCode jt cuts A.i A.S = some [⟨[(.cmp .eq .W64 (.var z) (.lit 0), true)], S0, .at i0⟩, ⟨[(.cmp .eq .W64 (.var z) (.lit 0), false)], S1, .call "free" i1⟩]) (hri : A.ret = i1)
    {vs : List (BitVec 64)} (hpc : st.pc = Host.addrOf (k + A.i)) (hr : Reaches s0 st)
    (hregs : ∀ p ∈ rgs, reg st.data p.1 = p.2.eval (A.envAt k (gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (gotAddr "free" :: vs)) st.data))
    (hwords : ∀ w ∈ ws, WordAt st.data.dmem (slot m0 recFrame w.1) 8 (w.2.eval (A.envAt k (gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (gotAddr "free" :: vs)) st.data)).toNat)
    (hz : gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (gotAddr "free" :: vs) z ≠ 0) {lim : List (Nat × Nat × Nat)} (hlw : writesWithin S1 lim = true) (hlim : frameLim recFrame lim = true)
    (hsp : S1.reg .rsp = some (.ptr 0 (0 : Nat))) {d : NativeRustcX64.Sym} (hdi : S1.reg .rdi = some d) {p : BitVec 64} {n : Nat} (hb : (p, n) ∈ own)
    (hd : d.eval (A.envAt k (gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (gotAddr "free" :: vs)) st.data) = p) (how : ∀ b ∈ own', b ∈ own ∧ b ≠ (p, n)) (hnd : own'.Nodup) {R : MachineState → Prop}
    (cont : ∀ st' σ', st'.pc = Host.addrOf (k + i1) → CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines own' st'.data → FrSame m0 recFrame (recFrame + 8 + 8) (frOf lim) st.data.dmem st'.data.dmem →
      OwnSame ((ps, proverStateBytes) :: own') st.data.dmem st'.data.dmem →
      (∀ r v, calleeSaved r = true → S1.reg r = some v → reg st'.data r = v.eval (A.envAt k (gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (gotAddr "free" :: vs)) st.data)) →
      (∀ o v, hasWord A S1 0 (o + 8) v = true → o + 8 ≤ recFrame → WordAt st'.data.dmem (slot m0 recFrame o) 8 (v.eval (A.envAt k (gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (gotAddr "free" :: vs)) st.data)).toNat) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  set g := gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (gotAddr "free" :: vs) with hg
  have hA : WideAt m0 recFrame [(gotAddr "free", 8)] A g := by
    show A.rs.map _ = _
    rw [hrs]
    rfl
  obtain ⟨hEx, hgw⟩ := got_region H hk (l := "free") (by decide)
  have b1 : ∀ {d : MachineData}, (A.envAt k g d).base 1 = gotAddr "free" := fun {d} ↦ wide_base' (i := 0) (r := (gotAddr "free", 8)) hA rfl
  have hlim' : ∀ p ∈ lim, p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame := by simpa [frameLim] using hlim
  refine wide_walk H hk hS8 hp hwk hA hEx hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd (hal ▸ hp') List.not_mem_nil) (fun p hp' ↦ absurd (hvr ▸ hp') List.not_mem_nil)
    (aligned_of os hbd hos H (by omega) hA) ⟨trivial, ?_, trivial⟩ hr ⟨fun st3 hl3 _ ↦ ?_, fun st3 hl3 hr3 ↦ ?_, trivial⟩
  · rw [hrg] at hp'
    rcases List.mem_cons.mp hp' with rfl | hp'
    · refine hk.rsp.trans ((wide_ptr hA 0).trans ?_).symm
      simp [slot]
    · exact hregs p hp'
  · rw [hws] at hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      exact wide_w hA (hwords w' hw')
    · obtain rfl := List.mem_singleton.mp hw
      refine ⟨rfl, ?_⟩
      show WordAt _ ((A.envAt k g st.data).base 1 + _) 8 _
      rw [b1]
      exact hgw
  · rw [hlab] at hp'
    obtain rfl := List.mem_singleton.mp hp'
    exact b1
  · show (Host.addrOf (k + A.ret)).toBitVec = _
    rw [hri]
  · exact absurd (cond_zero hl3.2.1.1) hz
  obtain ⟨hk3, hf3, hx3⟩ := wide_leaf (f' := recFrame + 8) (o := 0) H hAr hk (by omega) hS8 hA hEx hl3 hsp (by omega) hlw fun p hp' ↦ .inl (hlim' p hp')
  have hs3 := ownSame_off (fun q hq ↦ hx3 q hq fun p hp' i r e ↦ by
    have := (hlim' p hp').1
    omega) (off_stack H hk)
  refine free_step hfree H hAr hk3 (by omega) (by decide) hSr hb ((leaf_reg hl3 hdi).trans hd) hl3.2.2.1 hr3 how hnd fun st4 σ4 hpc4 hk4 hf4 hs4 hsv4 hr4 ↦ ?_
  rw [hl3.2.2.2] at hpc4
  refine cont st4 σ4 hpc4 hk4 ((hf3.trans hf4).mono ?_) ((hs3.sub fun b hb' ↦ ?_).trans hs4) (fun r v hc hv ↦ (hsv4 r hc).trans (leaf_reg hl3 hv)) (fun o v hv ho ↦ ?_) hr4
  · refine List.all_eq_true.mpr fun r hr ↦ ?_
    rw [Bool.or_eq_true]
    refine .inr (List.any_eq_true.mpr ⟨r, by simpa using hr, by simp⟩)
  · rcases List.mem_cons.mp hb' with rfl | hb'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (how b hb').1
  · exact hf4.word rfl (by omega) (wide_fr hA hl3 hv)

/-- **The same walk past the `free`**, where the capacity is 0. -/
theorem walk_skip (hp : Placed recCode k) (hS8 : recFrame + 8 ≤ S) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8)
    {σ1 : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ1 lines own st.data)
    {A : Cut2} (hrs : A.rs = [(17, recFrame + 16), (18, 8)]) (hlab : A.labels = [("free@GOTPCREL", 1)]) (hal : A.aliases = []) (hvr : A.vregs = []) (os : List Nat)
    (hbd : A.bounds = os.map fun o ↦ alignFactAt 0 (o + 8) 16) (hos : ∀ o ∈ os, o % 16 = 0 ∧ o < recFrame) {ws : List (Nat × NativeRustcX64.Sym)}
    (hws : A.words = ws.map (fun w ↦ fw w.1 w.2) ++ [⟨1, 0, 8, .label "free"⟩]) {rgs : List (Reg64 × NativeRustcX64.Sym)} (hrg : A.regs = (.rsp, .ptr 0 8) :: rgs) {jt : List (Nat × Nat)} {cuts : List Nat} {z i0 i1 : Nat} {S0 S1 : SState}
    (hwk : run recCode jt cuts A.i A.S = some [⟨[(.cmp .eq .W64 (.var z) (.lit 0), true)], S0, .at i0⟩, ⟨[(.cmp .eq .W64 (.var z) (.lit 0), false)], S1, .call "free" i1⟩]) (hri : A.ret = i1)
    {vs : List (BitVec 64)} (hpc : st.pc = Host.addrOf (k + A.i)) (hr : Reaches s0 st)
    (hregs : ∀ p ∈ rgs, reg st.data p.1 = p.2.eval (A.envAt k (gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (gotAddr "free" :: vs)) st.data))
    (hwords : ∀ w ∈ ws, WordAt st.data.dmem (slot m0 recFrame w.1) 8 (w.2.eval (A.envAt k (gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (gotAddr "free" :: vs)) st.data)).toNat)
    (hz : gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (gotAddr "free" :: vs) z = 0) {lim : List (Nat × Nat × Nat)} (hlw : writesWithin S0 lim = true) (hlim : frameLim recFrame lim = true)
    (hsp : S0.reg .rsp = some (.ptr 0 (8 : Nat))) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i0) → CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ1 lines own st'.data → FrSame m0 recFrame (recFrame + 8 + 8) (frOf lim) st.data.dmem st'.data.dmem →
      OwnSame ((ps, proverStateBytes) :: own) st.data.dmem st'.data.dmem →
      (∀ r v, S0.reg r = some v → reg st'.data r = v.eval (A.envAt k (gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (gotAddr "free" :: vs)) st.data)) →
      (∀ o v, hasWord A S0 0 (o + 8) v = true → o + 8 ≤ recFrame → WordAt st'.data.dmem (slot m0 recFrame o) 8 (v.eval (A.envAt k (gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (gotAddr "free" :: vs)) st.data)).toNat) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  set g := gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (gotAddr "free" :: vs) with hg
  have hA : WideAt m0 recFrame [(gotAddr "free", 8)] A g := by
    show A.rs.map _ = _
    rw [hrs]
    rfl
  obtain ⟨hEx, hgw⟩ := got_region H hk (l := "free") (by decide)
  have b1 : ∀ {d : MachineData}, (A.envAt k g d).base 1 = gotAddr "free" := fun {d} ↦ wide_base' (i := 0) (r := (gotAddr "free", 8)) hA rfl
  have hlim' : ∀ p ∈ lim, p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame := by simpa [frameLim] using hlim
  refine wide_walk H hk hS8 hp hwk hA hEx hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd (hal ▸ hp') List.not_mem_nil) (fun p hp' ↦ absurd (hvr ▸ hp') List.not_mem_nil)
    (aligned_of os hbd hos H (by omega) hA) ⟨trivial, ?_, trivial⟩ hr ⟨fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 _ ↦ absurd hz (cond_ne hl3.2.1.1), trivial⟩
  · rw [hrg] at hp'
    rcases List.mem_cons.mp hp' with rfl | hp'
    · refine hk.rsp.trans ((wide_ptr hA 0).trans ?_).symm
      simp [slot]
    · exact hregs p hp'
  · rw [hws] at hw
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      exact wide_w hA (hwords w' hw')
    · obtain rfl := List.mem_singleton.mp hw
      refine ⟨rfl, ?_⟩
      show WordAt _ ((A.envAt k g st.data).base 1 + _) 8 _
      rw [b1]
      exact hgw
  · rw [hlab] at hp'
    obtain rfl := List.mem_singleton.mp hp'
    exact b1
  · show (Host.addrOf (k + A.ret)).toBitVec = _
    rw [hri]
  obtain ⟨hk3, hf3, hx3⟩ := wide_leaf (f' := recFrame) (o := 8) H hAr hk (by omega) hS8 hA hEx hl3 hsp (by omega) hlw fun p hp' ↦ .inl (hlim' p hp')
  exact cont st3 hl3.2.2 hk3 hf3 (ownSame_off (fun q hq ↦ hx3 q hq fun p hp' i r e ↦ by
    have := (hlim' p hp').1
    omega) (off_stack H hk)) (fun r v hv ↦ leaf_reg hl3 hv) (fun o v hv _ ↦ wide_fr hA hl3 hv) hr3

end

end ProverAsm.Whir.Rec.Rounds
