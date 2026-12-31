module

public import ProverAsm.Runtime.X64.Eprint.WriterWalk
public import Bridge.ProverX64V3Clmul.Code.Runtime.IsInterrupted
public import Bridge.ProverX64V3Clmul.Code.Runtime.StderrWriteAll
import ProverAsm.Heavy
import all ProverAsm.Runtime.X64.Eprint.WriteAllWalks

/-!
# `Stderr::write_all`

`write_all` writes the bytes that are left again and again: after a result `-1` with `EINTR` it makes the same call again, and it returns when
no byte is left, or with an error: the other `errno` (`FailedOs`), or a call that wrote nothing (`WroteNone`). `writeAll_through` says so for
the ends of `Keeps`.
-/

namespace ProverAsm.Runtime.Eprint

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 ProverAsm.Runtime.Eprint.Wr
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

@[expose] public section

/-- `Stderr::write_all`. -/
abbrev stderrWriteAll : Label := ProverX64V3Clmul.Runtime.StderrWriteAll.entryLabel

/-- A call of `write` among `F` that failed with the `errno` `v`, not `EINTR`. -/
def FailedOs (e : BitVec 64) (v : Nat) (F : Kept) : Prop :=
  ∃ c r, F c r ∧ reg c .rdi = 2#64 ∧ reg r .rax = -1#64 ∧ wordOf r.dmem e 4 = v ∧ v ≠ 4

/-- A call of `write` among `F` that wrote nothing, of more than no bytes. -/
def WroteNone (F : Kept) : Prop := ∃ c r, F c r ∧ reg c .rdi = 2#64 ∧ reg r .rax = 0#64 ∧ reg c .rdx ≠ 0#64

/-- **The return of `write_all`**: RAX is `0`, or an error: the `errno` of a failed call, or the constant for a call that wrote nothing. -/
def AllPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (e a : BitVec 64) (F : Kept) (m m' : MachineData) : Prop :=
  (∃ σ', RtPost rt S σ σ' (InRegions (writerRegions a)) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m') ∧
    m'.df = false ∧ OsStep m.dmem m'.dmem ∧ KeepW a m.dmem m'.dmem ∧
    (reg m' .rax = 0#64 ∨ (∃ x : BitVec 64, reg m' .rax = x <<< 32 ||| 2#64 ∧ FailedOs e (x.setWidth 32).toNat F) ∨
      reg m' .rax = addrOf writeZeroLabel ∧ WroteNone F)

end

namespace WriteAll

open ProverX64V3Clmul.Runtime.StderrWriteAll (code jumpTargets)

public section

/-- The words on the frame. -/
@[expose] def svs (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m0 .rbx), (24, reg m0 .r12), (32, reg m0 .r13), (40, reg m0 .r14), (48, reg m0 .r15), (56, reg m0 .rbp), (64, (retOf m0).toBitVec)]

/-- The regions that the walks write. -/
@[expose] def wsR [Kraken.Labels] : List (BitVec 64 × Nat) := [(addrOf hrkOsFunctions, 8)]

/-- The regions that they read. -/
@[expose] def rsR [Kraken.Labels] : List (BitVec 64 × Nat) := [(gotAddr "write", 8), (gotAddr "__errno_location", 8), (addrOf hrkOsTable + 16#64, 8)]

variable [Host] {rt : Runtime} {S S0 : Nat} {σ0 σ : RtState} {a e : BitVec 64} {m0 : MachineData} {k ki : Nat}

/-- **The loop's state**: the bytes left in R14, their address in R15. -/
@[expose] def Lp (rt : Runtime) (S : Nat) (σ0 : RtState) (a : BitVec 64) (m0 : MachineData) (σ : RtState) (m : MachineData) : Prop :=
  St 64 (svs m0) rt S σ0 a m0 σ m ∧ KeepW a m0.dmem m.dmem ∧ TextAt σ0 S a m0 (reg m .r15) (reg m .r14).toNat ∧ reg m .rsp = base 64 m0 + 8#64 ∧
    reg m .r13 = addrOf "write" ∧ reg m .rbx = addrOf hrkOsTable

omit [Host] in
private theorem ws_sub [Kraken.Labels] : (wsR).Sublist (writerRegions a) := .cons _ (.cons _ (List.Sublist.refl _))

omit [Host] in
private theorem svs_le [Kraken.Labels] : ∀ q ∈ svs m0, q.1 ≤ 64 := fun q hq ↦ by
  simp only [svs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega

omit [Host] in
private theorem svs_lo [Kraken.Labels] : ∀ q ∈ svs m0, 8 ≤ q.1 := fun q hq ↦ by
  simp only [svs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega

/-- `body`'s registers. -/
private theorem body_regs {σ : RtState} {m : MachineData} (h : Lp rt S σ0 a m0 σ m) {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64} :
    AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (envS 64 m0 wsR rs m vs ret)) body := ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, trivial⟩

omit [Host] in
private theorem gw [Kraken.Labels] : (gotAddr "write", addrOf "write") ∈ writerWords := by simp [writerWords]
omit [Host] in
private theorem ge [Kraken.Labels] : (gotAddr "__errno_location", addrOf "__errno_location") ∈ writerWords := by simp [writerWords]
omit [Host] in
private theorem gt [Kraken.Labels] : (addrOf hrkOsTable + 16#64, addrOf hrkIsInterrupted) ∈ writerWords := by simp [writerWords]

section
variable (H : WriterBase rt S σ0 a m0) (hz : WriterImage) (hS : 64 ≤ S)
include H

include hz in
private theorem reads {σ : RtState} {m : MachineData} {sv : List (Nat × BitVec 64)} (h : St 64 sv rt S σ0 a m0 σ m) : ∀ r ∈ rsR, ReadAt S a m0 m r := fun r hr ↦ by
  simp only [rsR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact WriterBase.read_text h.run (by decide) ⟨hz.words _ gw, (H.words _ gw).2⟩
  · exact WriterBase.read_text h.run (by decide) ⟨hz.words _ ge, (H.words _ ge).2⟩
  · exact WriterBase.read_text h.run (by decide) ⟨hz.words _ gt, (H.words _ gt).2⟩

/-- The image's words, known to the walks. -/
private theorem known {σ : RtState} {m : MachineData} {sv : List (Nat × BitVec 64)} (h : St 64 sv rt S σ0 a m0 σ m) {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64}
    {ret : BitVec 64} : AllOf (fun w ↦ ∀ i < w.n, m.dmem.get? ((envS 64 m0 wsR (rsR ++ rs) m vs ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (envS 64 m0 wsR (rsR ++ rs) m vs ret)) i)) slots := by
  have hw : ∀ {p v : BitVec 64}, (p, v) ∈ writerWords → ∀ i < 8, m.dmem.get? (p + BitVec.ofNat 64 (0 + i)) = some (byteOf v i) := fun {p v} hw ↦ by
    refine WordAt.bytes (x := v) ?_
    rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _]
    exact H.read_word h.run (H.words _ hw).1 (H.words _ hw).2
  have h1 := hw gw
  have h2 := hw ge
  have h3 := hw gt
  exact ⟨h1, h2, h3, trivial⟩

omit H in
/-- The return, with the registers `hs`. -/
private theorem all_post {σ : RtState} {m : MachineData} {F : Kept} (h : St 64 [] rt S σ0 a m0 σ m) (hk : KeepW a m0.dmem m.dmem)
    (hs : ∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r)
    (hx : reg m .rax = 0#64 ∨ (∃ x : BitVec 64, reg m .rax = x <<< 32 ||| 2#64 ∧ FailedOs e (x.setWidth 32).toNat F) ∨
      reg m .rax = addrOf writeZeroLabel ∧ WroteNone F) : AllPost rt S σ0 e a F m0 m :=
  ⟨⟨σ, h.run.post hs fun _ hp ↦ hp, h.run.gift, h.run.liveEq, h.run.hole⟩, h.df, h.run.osf, hk, hx⟩

omit H in
/-- The registers that the function pops. -/
private theorem pops {σ : RtState} {m m1 : MachineData} (h : St 64 (svs m0) rt S σ0 a m0 σ m) {rs : List (BitVec 64 × Nat)}
    {vs : Nat → BitVec 64} {ret : BitVec 64} {S1 : SState} (hm : Match (envS 64 m0 wsR rs m vs ret) S1 m1)
    (h1 : S1.reg .rbx = some (.load 0 16 8) ∧ S1.reg .r12 = some (.load 0 24 8) ∧ S1.reg .r13 = some (.load 0 32 8) ∧
      S1.reg .r14 = some (.load 0 40 8) ∧ S1.reg .r15 = some (.load 0 48 8) ∧ S1.reg .rbp = some (.load 0 56 8)) :
    ∀ r, calleeSaved r = true → m1.regs.get64 r = m0.regs.get64 r := fun r hr ↦ by
  cases r <;> cases hr
  · exact (hm.regs .rbx _ h1.1).trans (h.load (q := (16, reg m0 .rbx)) (by simp [svs]))
  · exact (hm.regs .rbp _ h1.2.2.2.2.2).trans (h.load (q := (56, reg m0 .rbp)) (by simp [svs]))
  · exact (hm.regs .r12 _ h1.2.1).trans (h.load (q := (24, reg m0 .r12)) (by simp [svs]))
  · exact (hm.regs .r13 _ h1.2.2.1).trans (h.load (q := (32, reg m0 .r13)) (by simp [svs]))
  · exact (hm.regs .r14 _ h1.2.2.2.1).trans (h.load (q := (40, reg m0 .r14)) (by simp [svs]))
  · exact (hm.regs .r15 _ h1.2.2.2.2.1).trans (h.load (q := (48, reg m0 .r15)) (by simp [svs]))

include hS in
/-- **The state at a leaf** that wrote the return address of a call at most. -/
private theorem leaf {σ : RtState} {m m1 : MachineData} {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64} {S1 : SState}
    {wl : List Nat} (h : Lp rt S σ0 a m0 σ m) (hm : Match (envS 64 m0 wsR rs m vs ret) S1 m1)
    (hr : Run rt σ σ (StepW 64 [(0, 8)] wsR wl m0) m m1) (hwl : ∀ i ∈ wl, i = 0) :
    St 64 (svs m0) rt S σ0 a m0 σ m1 ∧ KeepW a m0.dmem m1.dmem :=
  ⟨H.step hS (by decide) h.1 ws_sub hr (hm.df.trans h.1.df) fun q hq ↦ .inl ⟨hq, above (svs_lo q hq), svs_le q hq⟩,
    h.2.1.trans (H.step_keep hS (by decide) h.1 ws_sub hr fun i hi ↦ by rw [hwl i hi]; rfl)⟩

variable {E : Kept → MachineState → Prop} {F : Kept} (hp : NativeRustcX64.Placed code k)
  (hret : ∀ r, BackFrom m0 r → AllPost rt S σ0 e a F m0 r.data → Eventually (step1 Host.exe) (E F) r)
include hz hS hp hret

/-- **The entry**: no bytes, or the loop. -/
private theorem enter (hbuf : TextAt σ0 S a m0 (reg m0 .rsi) (reg m0 .rdx).toNat)
    (cont : ∀ st, st.pc = Host.addrOf (k + 20) → Lp rt S σ0 a m0 σ0 st.data → 0 < (reg st.data .r14).toNat →
      Eventually (step1 Host.exe) (E F) st) : Eventually (step1 Host.exe) (E F) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have h0 := H.start hS
  refine H.walk (fl := [(0, 64)]) (ws := wsR) (rs := rsR) (wl := []) hS (by decide) (sv := [(64, (retOf m0).toBitVec)]) h0 hp w0 rfl ws_sub ?_
    (fun _ ↦ 0) 0 rfl nofun (by decide +kernel) rfl ⟨by
      show rspOf m0 = rspOf m0 - 64#64 + 64#64
      rw [BitVec.sub_add_cancel], trivial⟩ ⟨rfl, rfl, rfl, trivial⟩ trivial trivial ?_ fun lf hlf st h hs hr ↦ ?_
  · exact reads H hz h0
  · have := known H h0 (rs := []) (vs := fun _ ↦ 0) (ret := (Host.addrOf (k + 0)).toBitVec)
    exact this
  have hr' := hr (H.step_os hS (by decide) hs ws_sub nofun)
  have hk := H.step_keep hS (by decide) h0 ws_sub hr' nofun
  have hd : st.data.df = false := h.1.df.trans h0.df
  have w1 : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 72 → (∀ i < 8, findWrite 0 (o + i) w0.S1.mem = some (.reg r, i)) →
      Match (envS 64 m0 wsR rsR m0 (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec) w0.S1 st.data →
        WordAt st.data.dmem (base 64 m0 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat := fun o r ho hw h ↦
    word_written h (r := 0) (o := o) (n := 8) (b := base 64 m0) (sz := 72) rfl ho hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · refine hret st (h0.back h rfl rfl (.head _)) (all_post (H.step hS (by decide) h0 ws_sub hr' hd nofun) hk (fun r hr ↦ ?_) (.inl (h.1.regs .rax _ rfl)))
    cases r <;> cases hr
    · exact h.1.regs .rbx _ rfl
    · exact h.1.regs .rbp _ rfl
    · exact h.1.regs .r12 _ rfl
    · exact h.1.regs .r13 _ rfl
    · exact h.1.regs .r14 _ rfl
    · exact h.1.regs .r15 _ rfl
  have h14 : reg st.data .r14 = reg m0 .rdx := h.1.regs .r14 _ rfl
  have h15 : reg st.data .r15 = reg m0 .rsi := h.1.regs .r15 _ rfl
  refine cont st h.2.2 ⟨H.step hS (by decide) h0 ws_sub hr' hd fun q hq ↦ ?_, hk, by rw [h14, h15]; exact hbuf, h.1.regs .rsp _ rfl,
    h.1.regs .r13 _ rfl, h.1.regs .rbx _ rfl⟩ ?_
  · simp only [svs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr (w1 16 .rbx (by decide) (by decide +kernel) h.1)
    · exact .inr (w1 24 .r12 (by decide) (by decide +kernel) h.1)
    · exact .inr (w1 32 .r13 (by decide) (by decide +kernel) h.1)
    · exact .inr (w1 40 .r14 (by decide) (by decide +kernel) h.1)
    · exact .inr (w1 48 .r15 (by decide) (by decide +kernel) h.1)
    · exact .inr (w1 56 .rbp (by decide) (by decide +kernel) h.1)
    · exact .inl ⟨.head _, above (Nat.le_refl _), Nat.le_refl _⟩
  · have h2 := h.2.1.1
    beta_reduce at h2
    rw [eq64, and64, decide_eq_false_iff_not] at h2
    rw [h14]
    exact Nat.pos_of_ne_zero fun hz ↦ h2 (BitVec.eq_of_toNat_eq hz)

/-- **The test whether bytes are left.** -/
private theorem at17 {σ : RtState} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 17)) (hL : Lp rt S σ0 a m0 σ st.data)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 20) → Lp rt S σ0 a m0 σ st'.data → 0 < (reg st'.data .r14).toNat →
      reg st'.data .r14 = reg st.data .r14 → (∀ p, σ.own p → st'.data.dmem.get? p = st.data.dmem.get? p) →
        Eventually (step1 Host.exe) (E F) st') : Eventually (step1 Host.exe) (E F) st := by
  refine H.walk (fl := [(0, 8)]) (ws := wsR) (rs := rsR) (wl := []) hS (by decide) hL.1 hp w17 hpc ws_sub (reads H hz hL.1)
    (fun _ ↦ 0) 0 rfl nofun (by decide +kernel) rfl (body_regs hL) ⟨rfl, rfl, rfl, trivial⟩ trivial trivial
    (known H hL.1 (rs := [])) fun lf hlf st1 h hs hr ↦ ?_
  have hr' := hr (H.step_os hS (by decide) hs ws_sub nofun)
  obtain ⟨h1, h2⟩ := leaf H hS hL h.1 hr' nofun
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact hret st1 (hL.1.back h rfl rfl (by simp [svs])) (all_post ⟨h1.run, h1.df, nofun⟩ h2 (pops hL.1 h.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (.inl (h.1.regs .rax _ rfl)))
  have h14 : reg st1.data .r14 = reg st.data .r14 := h.1.regs .r14 _ rfl
  have h15 : reg st1.data .r15 = reg st.data .r15 := h.1.regs .r15 _ rfl
  refine cont st1 h.2.2 ⟨h1, h2, by rw [h14, h15]; exact hL.2.2.1, h.1.regs .rsp _ rfl, h.1.regs .r13 _ rfl, h.1.regs .rbx _ rfl⟩ ?_ h14
    (H.step_own hS (by decide) hL.1 ws_sub hs)
  have h2 := h.2.1.1
  beta_reduce at h2
  rw [eq64, and64, decide_eq_false_iff_not] at h2
  rw [h14]
  exact Nat.pos_of_ne_zero fun hz ↦ h2 (BitVec.eq_of_toNat_eq hz)

variable (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)

/-- **After `is_interrupted`**: the test of the bytes left again, or the return of the error. -/
private theorem from46 {σ : RtState} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 46)) (hL : Lp rt S σ0 a m0 σ st.data)
    (hal : (reg st.data .rax).setWidth 8 = 0#8 ↔ (reg st.data .r12).setWidth 32 ≠ 4#32)
    (herr : (reg st.data .r12).setWidth 32 ≠ 4#32 → FailedOs e ((reg st.data .r12).setWidth 32).toNat F)
    (cont : (reg st.data .r12).setWidth 32 = 4#32 → ∀ st', st'.pc = Host.addrOf (k + 17) → Lp rt S σ0 a m0 σ st'.data →
      reg st'.data .r14 = reg st.data .r14 → (∀ p, σ.own p → st'.data.dmem.get? p = st.data.dmem.get? p) →
        Eventually (step1 Host.exe) (E F) st') : Eventually (step1 Host.exe) (E F) st := by
  refine H.walk (fl := [(0, 8)]) (ws := wsR) (rs := rsR) (wl := []) hS (by decide) hL.1 hp w46 hpc ws_sub (reads H hz hL.1)
    (fun _ ↦ 0) 0 rfl nofun (by decide +kernel) rfl (body_regs hL) ⟨rfl, rfl, rfl, trivial⟩ trivial trivial
    (known H hL.1 (rs := [])) fun lf hlf st1 h hs hr ↦ ?_
  have hr' := hr (H.step_os hS (by decide) hs ws_sub nofun)
  obtain ⟨h1, h2⟩ := leaf H hS hL h.1 hr' nofun
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have h3 := eval_of_not_true h.2.1.1
    rw [zero8, decide_eq_false_iff_not] at h3
    replace h3 := mt hal.mpr h3
    have h14 : reg st1.data .r14 = reg st.data .r14 := h.1.regs .r14 _ rfl
    have h15 : reg st1.data .r15 = reg st.data .r15 := h.1.regs .r15 _ rfl
    exact cont (Classical.not_not.mp h3) st1 h.2.2 ⟨h1, h2, by rw [h14, h15]; exact hL.2.2.1, h.1.regs .rsp _ rfl, h.1.regs .r13 _ rfl,
      h.1.regs .rbx _ rfl⟩ h14 (H.step_own hS (by decide) hL.1 ws_sub hs)
  · have h3 := eval_of_not_false h.2.1.1
    rw [zero8, decide_eq_true_eq] at h3
    replace h3 := hal.mp h3
    refine hret st1 (hL.1.back h rfl rfl (by simp [svs])) (all_post ⟨h1.run, h1.df, nofun⟩ h2 (pops hL.1 h.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (.inr (.inl ⟨reg st.data .r12, (h.1.regs .rax _ rfl).trans ?_, herr h3⟩)))
    rw [or64, shl32]
    rfl

include hpi in
/-- **From the test of `errno`**, with `OS_FUNCTIONS` set: `is_interrupted`. -/
private theorem from42 {σ : RtState} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 42)) (hL : Lp rt S σ0 a m0 σ st.data)
    (hos : WordAt st.data.dmem (addrOf hrkOsFunctions) 8 (addrOf hrkOsTable).toNat)
    (herr : (reg st.data .r12).setWidth 32 ≠ 4#32 → FailedOs e ((reg st.data .r12).setWidth 32).toNat F)
    (cont : (reg st.data .r12).setWidth 32 = 4#32 → ∀ st', st'.pc = Host.addrOf (k + 17) → Lp rt S σ0 a m0 σ st'.data →
      reg st'.data .r14 = reg st.data .r14 → (∀ p, σ.own p → st'.data.dmem.get? p = st.data.dmem.get? p) →
        Eventually (step1 Host.exe) (E F) st') : Eventually (step1 Host.exe) (E F) st := by
  have hT : addrOf hrkOsTable + 16#64 + BitVec.ofInt 64 (-16) = addrOf hrkOsTable := by
    rw [BitVec.add_assoc, show (16#64 + BitVec.ofInt 64 (-16) : BitVec 64) = 0#64 by decide, BitVec.add_zero]
  obtain ⟨g1, g2, g3, -⟩ := known H hL.1 (rs := []) (vs := fun _ ↦ 0) (ret := (Host.addrOf (k + 46)).toBitVec)
  have g4 : ∀ i < 8, st.data.dmem.get? (addrOf hrkOsFunctions + BitVec.ofNat 64 (0 + i)) =
      some (byteOf (addrOf hrkOsTable + 16#64 + BitVec.ofInt 64 (-16)) i) :=
    WordAt.bytes (x := addrOf hrkOsTable + 16#64 + BitVec.ofInt 64 (-16)) (by
      rw [hT, show addrOf hrkOsFunctions + BitVec.ofNat 64 0 = addrOf hrkOsFunctions from BitVec.add_zero _]
      exact hos)
  refine H.walk (fl := [(0, 8)]) (ws := wsR) (rs := rsR) (wl := []) hS (by decide) hL.1 hp w42 hpc ws_sub (reads H hz hL.1)
    (fun _ ↦ 0) 46 rfl nofun (by decide +kernel) rfl (body_regs hL) ⟨rfl, rfl, rfl, trivial⟩ trivial trivial
    ⟨g1, g2, g3, g4, trivial⟩ fun lf hlf st1 h hs hr ↦ ?_
  have hr' := hr (H.step_os hS (by decide) hs ws_sub nofun)
  obtain ⟨h1, h2⟩ := leaf H hS hL h.1 hr' nofun
  obtain rfl := List.mem_singleton.mp hlf
  have hsp : reg st1.data .rsp = base 64 m0 := (h.1.regs .rsp _ rfl).trans (BitVec.add_zero _)
  refine intr_ok hpi h.2.2.1 (H.call_pre (Sf := 0) hS (by decide) h1.run hsp h1.df).1.1 fun st2 hpc2 hsp2 hd2 hreg2 hdf2 hal2 ↦ ?_
  have h12 : reg st2.data .r12 = reg st.data .r12 := (hreg2 .r12 (by decide) (by decide)).trans (h.1.regs .r12 _ rfl)
  have h14 : reg st2.data .r14 = reg st.data .r14 := (hreg2 .r14 (by decide) (by decide)).trans (h.1.regs .r14 _ rfl)
  have h15 : reg st2.data .r15 = reg st.data .r15 := (hreg2 .r15 (by decide) (by decide)).trans (h.1.regs .r15 _ rfl)
  have hdi : (reg st1.data .rdi).setWidth 32 = (reg st.data .r12).setWidth 32 := by
    rw [show reg st1.data .rdi = ((reg st.data .r12).setWidth 32).setWidth 64 from h.1.regs .rdi _ rfl]
    exact BitVec.setWidth_setWidth_of_le _ (by decide)
  have hL2 : Lp rt S σ0 a m0 σ st2.data := ⟨⟨h1.run.congr hd2, hdf2.trans h1.df, fun q hq ↦ by rw [hd2]; exact h1.saved q hq⟩,
    by rw [hd2]; exact h2, by rw [h14, h15]; exact hL.2.2.1, by rw [show reg st2.data .rsp = _ from hsp2, show rspOf st1.data = _ from hsp],
    (hreg2 .r13 (by decide) (by decide)).trans (h.1.regs .r13 _ rfl), (hreg2 .rbx (by decide) (by decide)).trans (h.1.regs .rbx _ rfl)⟩
  rw [hdi] at hal2
  rw [← h12] at hal2 herr cont
  refine from46 H hz hS hp hret (hpc2.trans h.2.2.2) hL2 hal2 herr fun h4 st' hp' hL' hr14 how ↦ cont h4 st' hp' hL' (hr14.trans h14)
    fun p hp ↦ (how p hp).trans ((congrArg (·.get? p) hd2).trans (H.step_own hS (by decide) hL.1 ws_sub hs p hp))

include hpi in
/-- **From the return of `__errno_location`**: `OS_FUNCTIONS` is set. -/
private theorem from38 {σ : RtState} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 38)) (hL : Lp rt S σ0 a m0 σ st.data)
    (hax : reg st.data .rax = e) (hown : ErrnoOwned σ st.data.dmem e)
    (herr : wordOf st.data.dmem e 4 ≠ 4 → FailedOs e (wordOf st.data.dmem e 4) F)
    (cont : wordOf st.data.dmem e 4 = 4 → ∀ st', st'.pc = Host.addrOf (k + 17) → Lp rt S σ0 a m0 σ st'.data →
      reg st'.data .r14 = reg st.data .r14 → (∀ p, σ.own p → st'.data.dmem.get? p = st.data.dmem.get? p) →
        Eventually (step1 Host.exe) (E F) st') : Eventually (step1 Host.exe) (E F) st := by
  have hrs : ∀ r ∈ rsR ++ [(e, 4)], ReadAt S a m0 st.data r := fun r hr ↦ (List.mem_append.mp hr).elim (reads H hz hL.1 r) fun hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact H.read_errno hL.1.run hown
  have hwf := H.envS_wf hS hL.1 ws_sub hrs (vs := fun _ ↦ 0) (ret := (Host.addrOf (k + 0)).toBitVec)
  obtain ⟨c1, c2, c3, -⟩ := body_regs hL (rs := rsR ++ [(e, 4)]) (vs := fun _ ↦ 0) (ret := (Host.addrOf (k + 0)).toBitVec)
  have hz0 : ∀ {p : BitVec 64}, p + BitVec.ofNat 64 0 = p := BitVec.add_zero _
  refine H.walk (fl := [(0, 8)]) (ws := wsR) (rs := rsR ++ [(e, 4)]) (wl := [0]) hS (by decide) hL.1 hp w38 hpc ws_sub hrs
    (fun _ ↦ 0) 0 rfl (fun i hi ↦ by rw [List.mem_singleton.mp hi]; exact Nat.zero_lt_one) (by decide +kernel) rfl ⟨c1, c2, c3, hax.trans (BitVec.add_zero _).symm, trivial⟩ ⟨rfl, rfl, rfl, trivial⟩ trivial trivial
    (known H hL.1 (rs := [(e, 4)])) fun lf hlf st1 h hs hr ↦ ?_
  have hos : WordAt st1.data.dmem (addrOf hrkOsFunctions) 8 (addrOf hrkOsTable).toNat := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · have := word_written h.1 (r := 1) (o := 0) (n := 8) (b := addrOf hrkOsFunctions) (sz := 8) (v := .label hrkOsTable) rfl (by decide)
        (by decide +kernel) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
      rwa [hz0] at this
    · have h3 := eval_of_not_false h.2.1.1
      rw [eq64, decide_eq_true_eq] at h3
      have hmap : Mapped st.data.dmem (addrOf hrkOsFunctions) 8 := fun i hi ↦
        (H.not_own hL.1.run (.inr (WriterBase.os_off (inRange_at H.wraps.2.2 hi)))).2
      have hw : WordAt st.data.dmem (addrOf hrkOsFunctions) 8 (BitVec.ofNat 64 (wordOf st.data.dmem (addrOf hrkOsFunctions) 8)).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ _) (by decide))]
        exact wordAt_self hmap
      have h4 : (Sym.load 1 0 8).eval (envS 64 m0 wsR (rsR ++ [(e, 4)]) st.data (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec) = _ :=
        load_reg (a := addrOf hrkOsFunctions) hz0 hw
      rw [← h4, h3] at hw
      exact hw.of_off (h.1.sameOutside_within hwf (lim := []) (by decide +kernel)) fun i _ ⟨_, h, _⟩ ↦ nomatch h
  have hr' := hr (.inr hos)
  obtain ⟨h1, h2⟩ := leaf H hS hL h.1 hr' (fun i hi ↦ List.mem_singleton.mp hi)
  have ho := H.step_own hS (by decide) hL.1 ws_sub hs
  have hv : (Sym.load 5 0 4).eval (envS 64 m0 wsR (rsR ++ [(e, 4)]) st.data (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec) =
      BitVec.ofNat 64 (wordOf st.data.dmem e 4) := load_eval (a := e) hz0 (wordAt_self hown.1)
  have hl4 : wordOf st.data.dmem e 4 < 2 ^ 32 := Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ _) (by decide)
  have key : (∀ r x, (r, x) ∈ body → st1.data.regs.get64 r = x.eval (envS 64 m0 wsR (rsR ++ [(e, 4)]) st.data (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec)) ∧
      reg st1.data .r14 = reg st.data .r14 ∧ reg st1.data .r15 = reg st.data .r15 ∧
      reg st1.data .r12 = (Sym.un (.sext .W32) .W64 (.load 5 0 4)).eval (envS 64 m0 wsR (rsR ++ [(e, 4)]) st.data (fun _ ↦ 0) (Host.addrOf (k + 0)).toBitVec) ∧
      st1.pc = Host.addrOf (k + 42) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> refine ⟨fun r x hx ↦ ?_, h.1.regs .r14 _ rfl, h.1.regs .r15 _ rfl, h.1.regs .r12 _ rfl, h.2.2⟩ <;>
      simp only [body, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx <;>
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h.1.regs _ _ rfl
  obtain ⟨hb, h14, h15, h12, hpc1⟩ := key
  have hlow : ∀ x : BitVec 64, (((x.setWidth 32).signExtend 64).setWidth 64).setWidth 32 = x.setWidth 32 := fun x ↦ by
    rw [BitVec.setWidth_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and, show i < 64 by omega, ite_true]
  have hv4 : (reg st1.data .r12).setWidth 32 = BitVec.ofNat 32 (wordOf st.data.dmem e 4) := by
    rw [h12]
    show ((((((Sym.load 5 0 4).eval _).setWidth 32).signExtend 64).setWidth 64).setWidth 32 : BitVec 32) = _
    rw [hlow, hv]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hv5 : ((reg st1.data .r12).setWidth 32).toNat = wordOf st.data.dmem e 4 := by
    rw [hv4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl4]
  have hv6 : (reg st1.data .r12).setWidth 32 = 4#32 ↔ wordOf st.data.dmem e 4 = 4 :=
    ⟨fun h ↦ by rw [← hv5, h]; rfl, fun h ↦ by rw [hv4, h]⟩
  refine from42 H hz hS hp hret hpi hpc1 ⟨h1, h2, by rw [h14, h15]; exact hL.2.2.1, hb .rsp (.ptr 0 8) (by simp [body]),
    hb .r13 (.label "write") (by simp [body]), hb .rbx (.label hrkOsTable) (by simp [body])⟩ hos (fun hne ↦ by rw [hv5]; exact herr fun h ↦ hne (hv6.mpr h))
    fun h4 st' hp' hL' hr14 how ↦ cont (hv6.mp h4) st' hp' hL' (hr14.trans h14) fun p hp ↦ (how p hp).trans (ho p hp)

include hpi in
/-- **From the return of `write`** for the bytes left, a call among `F`: the error's return, or the test of the bytes left, all of them after
`EINTR` and fewer after a count. -/
private theorem from25 (hS0 : 64 + S0 ≤ S) (herrno : ErrnoLocationSpec rt S0 e) {σ : RtState} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 25)) (hL : Lp rt S σ0 a m0 σ st.data) (h0 : 0 < (reg st.data .r14).toNat)
    (hcount : CountOk (reg st.data .r14).toNat st.data) {c : MachineData} (hc : F c st.data) (hcd : reg c .rdi = 2#64)
    (hcn : reg c .rdx = reg st.data .r14)
    (intr : FailedIntr e st.data → ∀ st', st'.pc = Host.addrOf (k + 17) → Lp rt S σ0 a m0 σ st'.data →
      reg st'.data .r14 = reg st.data .r14 → (∀ p, σ.own p → st'.data.dmem.get? p = st.data.dmem.get? p) →
        Eventually (step1 Host.exe) (E F) st')
    (more : ∀ st', st'.pc = Host.addrOf (k + 17) → Lp rt S σ0 a m0 σ st'.data → (reg st'.data .r14).toNat < (reg st.data .r14).toNat →
      Eventually (step1 Host.exe) (E F) st') : Eventually (step1 Host.exe) (E F) st := by
  refine H.walk (fl := [(0, 8)]) (ws := wsR) (rs := rsR) (wl := []) hS (by decide) hL.1 hp w25 hpc ws_sub (reads H hz hL.1)
    (fun _ ↦ 0) 38 rfl nofun (by decide +kernel) rfl (body_regs hL) ⟨rfl, rfl, rfl, trivial⟩ trivial trivial
    (known H hL.1 (rs := [])) fun lf hlf st1 h hs hr ↦ ?_
  have hr' := hr (H.step_os hS (by decide) hs ws_sub nofun)
  obtain ⟨h1, h2⟩ := leaf H hS hL h.1 hr' nofun
  have ho := H.step_own hS (by decide) hL.1 ws_sub hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl
  · have hm1 : reg st.data .rax = -1#64 := by
      have h3 := h.2.1.1
      beta_reduce at h3
      rw [eq64, neg1, decide_eq_true_eq] at h3
      exact h3
    have hsp : reg st1.data .rsp = base 64 m0 := (h.1.regs .rsp _ rfl).trans (BitVec.add_zero _)
    refine (Spec.apply (herrno σ) h.2.2.1 (H.call_pre hS0 (by decide) h1.run hsp h1.df)).bind fun st2 ⟨hpc2, hsp2, hq, hax, hown, hd2⟩ ↦ ?_
    obtain ⟨h3, h4, h5⟩ := H.called_quiet hS0 h1 hsp hq hd2 svs_le
    have h14 : reg st2.data .r14 = reg st.data .r14 := (hq.2.1 .r14 rfl).trans (h.1.regs .r14 _ rfl)
    have h15 : reg st2.data .r15 = reg st.data .r15 := (hq.2.1 .r15 rfl).trans (h.1.regs .r15 _ rfl)
    have hv : wordOf st2.data.dmem e 4 = wordOf st.data.dmem e 4 := wordOf_congr fun i hi ↦
      (h4 _ (hown.2.2 i hi)).trans (ho _ (hown.2.2 i hi))
    refine from38 H hz hS hp hret hpi (hpc2.trans h.2.2.2) ⟨h3, h2.trans h5, by rw [h14, h15]; exact hL.2.2.1,
      by rw [show reg st2.data .rsp = _ from hsp2, show rspOf st1.data = _ from hsp], (hq.2.1 .r13 rfl).trans (h.1.regs .r13 _ rfl),
      (hq.2.1 .rbx rfl).trans (h.1.regs .rbx _ rfl)⟩ hax hown (fun hne ↦ ⟨c, st.data, hc, hcd, hm1, hv.symm, hne⟩)
      fun h6 st' hp' hL' hr14 how ↦ intr ⟨hm1, hv.symm.trans h6⟩ st' hp' hL' (hr14.trans h14) fun p hp ↦
        (how p hp).trans ((h4 p hp).trans (ho p hp))
  · have h3 := h.2.1.1
    beta_reduce at h3
    rw [eq64, and64, decide_eq_true_eq] at h3
    exact hret st1 (hL.1.back h rfl rfl (by simp [svs])) (all_post ⟨h1.run, h1.df, nofun⟩ h2 (pops hL.1 h.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (.inr (.inr ⟨h.1.regs .rax _ rfl, c, st.data, hc, hcd, h3, fun hx ↦ by rw [← hcn, hx] at h0; exact absurd h0 (by decide)⟩)))
  · have h3 := h.2.1.1
    have h4 := h.2.1.2.2.1
    beta_reduce at h3 h4
    rw [ult64, decide_eq_true_eq] at h3
    rw [eq64, neg1, decide_eq_false_iff_not] at h4
    exact absurd h3 (Nat.not_lt.mpr (hcount.resolve_left h4))
  · have h3 := h.2.1.1
    have h4 := h.2.1.2.1
    beta_reduce at h3 h4
    rw [ult64, decide_eq_false_iff_not, Nat.not_lt] at h3
    rw [eq64, and64, decide_eq_false_iff_not] at h4
    have h3 : (reg st.data .rax).toNat ≤ (reg st.data .r14).toNat := h3
    have h5 : (reg st.data .rax).toNat ≠ 0 := fun hz ↦ h4 (BitVec.eq_of_toNat_eq hz)
    have h14 : reg st1.data .r14 = reg st.data .r14 - reg st.data .rax := (h.1.regs .r14 _ rfl).trans sub64
    have h15 : reg st1.data .r15 = reg st.data .rax + reg st.data .r15 := (h.1.regs .r15 _ rfl).trans add64
    have h6 : (reg st1.data .r14).toNat = (reg st.data .r14).toNat - (reg st.data .rax).toNat := by
      rw [h14, BitVec.toNat_sub_of_le h3]
    refine more st1 h.2.2 ⟨h1, h2, ?_, h.1.regs .rsp _ rfl, h.1.regs .r13 _ rfl, h.1.regs .rbx _ rfl⟩ (by omega)
    rw [h6, h15]
    obtain ⟨g1, g2⟩ := hL.2.2.1
    by_cases hz0 : (reg st.data .r14).toNat = (reg st.data .rax).toNat
    · rw [hz0, Nat.sub_self]
      exact ⟨Nat.le_of_lt (BitVec.isLt _), nofun⟩
    have g3 : (reg st.data .rax + reg st.data .r15).toNat = (reg st.data .r15).toNat + (reg st.data .rax).toNat := by
      unfold NoWrap at g1
      rw [BitVec.toNat_add]
      omega
    refine ⟨by unfold NoWrap at g1 ⊢; omega, fun i hi ↦ ?_⟩
    have := g2 ((reg st.data .rax).toNat + i) (by omega)
    rwa [← addr_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm (reg st.data .r15)] at this

end

/-- **The loop**, from the call of `write` for the bytes left. -/
private theorem loop {Cm : Hrk.CallRel} {U : AskRel} {I : RtState → DataMem → Nat → Prop} {top : Nat} {E D : Nat → Kept → MachineState → Prop}
    (K : Keeps rt Cm U I e top E D) (W : WriteCalls rt Cm U S0 e) (H : WriterBase rt S σ0 a m0) (hz : WriterImage) (hS : 64 + S0 ≤ S)
    (hp : NativeRustcX64.Placed code k) (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (htop : (rspOf m0).toNat ≤ top) {F0 : Kept}
    (hret : ∀ n F r, F0.Le F → BackFrom m0 r → AllPost rt S σ0 e a F m0 r.data → Eventually (step1 Host.exe) (E n F) r) :
    ∀ len nb σ F st, F0.Le F → (reg st.data .r14).toNat = len → 0 < len → st.pc = Host.addrOf (k + 20) → Lp rt S σ0 a m0 σ st.data →
      I σ st.data.dmem nb → Eventually (step1 Host.exe) (E nb F) st := by
  have hS' : 64 ≤ S := by omega
  intro len
  induction len using Nat.strongRecOn with | _ len ihl =>
  intro nb
  induction nb using Nat.strongRecOn with | _ nb ihn =>
  intro σ F st hle hlen h0 hpc hL hI
  refine H.walk (fl := [(0, 8)]) (ws := wsR) (rs := rsR) (wl := []) hS' (by decide) hL.1 hp w20 hpc ws_sub (reads H hz hL.1)
    (fun _ ↦ 0) 25 rfl nofun (by decide +kernel) rfl (body_regs hL) ⟨rfl, rfl, rfl, trivial⟩ trivial trivial
    (known H hL.1 (rs := [])) fun lf hlf st1 h hs hr ↦ ?_
  have hr' := hr (H.step_os hS' (by decide) hs ws_sub nofun)
  obtain ⟨h1, h2⟩ := leaf H hS' hL h.1 hr' nofun
  have ho := H.step_own hS' (by decide) hL.1 ws_sub hs
  obtain rfl := List.mem_singleton.mp hlf
  have hsp : reg st1.data .rsp = base 64 m0 := (h.1.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hdx : reg st1.data .rdx = reg st.data .r14 := h.1.regs .rdx _ rfl
  have hsi : reg st1.data .rsi = reg st.data .r15 := h.1.regs .rsi _ rfl
  have hdi : reg st1.data .rdi = 2#64 := h.1.regs .rdi _ rfl
  have hbuf := H.callee_text hS h1.run hsp hL.2.2.1
  have hpre : WriteEntry rt S0 σ st1.data := ⟨H.call_pre hS (by decide) h1.run hsp h1.df, hdi, by rw [hdx]; omega, by
    rw [hdx, hsi]
    exact ⟨fun i hi ↦ (hbuf.2 i hi).1, hbuf.1, fun i hi ↦ ⟨(hbuf.2 i hi).2.1, (hbuf.2 i hi).2.2.1⟩⟩⟩
  have hsp1 : (rspOf st1.data).toNat = (rspOf m0).toNat - 64 := by
    rw [show rspOf st1.data = _ from hsp]
    exact toNat_sub_of_le (Nat.le_trans hS' H.call.1.1.1)
  have hR := H.call.1.1.1
  have hcm := W.write σ st1.data hpre
  rw [show (⟨st1.data, Kraken.label! "write"⟩ : MachineState) = st1 by rw [← h.2.2.1]] at hcm
  refine K.call h.2.2.1 hdi (by omega) hcm fun r hpcr ⟨hspr, ⟨⟨σ', q1, q2, q3, q4, q5⟩, hdr⟩, hcnt⟩ Y hY hYD ↦ ?_
  obtain ⟨h3, h4⟩ := H.called_false hS h1 hsp q1 q2 q3 q4 hdr svs_le
  have hreg := q1.1.1
  have h14 : reg r.data .r14 = reg st.data .r14 := (hreg .r14 rfl).trans (h.1.regs .r14 _ rfl)
  have h15 : reg r.data .r15 = reg st.data .r15 := (hreg .r15 rfl).trans (h.1.regs .r15 _ rfl)
  have hLr : Lp rt S σ0 a m0 σ' r.data := ⟨h3, h2.trans h4, by rw [h14, h15]; exact hL.2.2.1,
    by rw [show reg r.data .rsp = _ from hspr, show rspOf st1.data = _ from hsp], (hreg .r13 rfl).trans (h.1.regs .r13 _ rfl),
    (hreg .rbx rfl).trans (h.1.regs .rbx _ rfl)⟩
  have hle1 : F0.Le (F.add st1.data r.data) := hle.trans Kept.le_add
  have hc1 : (F.add st1.data r.data) st1.data r.data := .inr ⟨rfl, rfl⟩
  have hret1 := fun n r' ↦ hret n (F.add st1.data r.data) r' hle1
  -- after the return, with the bound `nb1`
  have after : ∀ nb1, (FailedIntr e r.data → nb1 < nb ∧ I σ' r.data.dmem nb1) →
      Eventually (step1 Host.exe) (E nb1 (F.add st1.data r.data)) r := fun nb1 hb ↦ by
    refine from25 (F := F.add st1.data r.data) H hz hS' hp (hret1 nb1) hpi hS W.errno (hpcr.trans h.2.2.2) hLr (by rw [h14]; omega)
      (by rw [h14, ← hdx]; exact hcnt) hc1 hdi (hdx.trans h14.symm) (fun hf st2 hp2 hL2 hr2 ho2 ↦ ?_) fun st2 hp2 hL2 hlt ↦ ?_
    · obtain ⟨hb1, hb2⟩ := hb hf
      refine at17 H hz hS' hp (hret1 nb1) hp2 hL2 fun st3 hp3 hL3 h03 hr3 ho3 ↦ ihn nb1 hb1 σ' _ st3 hle1 ?_ h0 hp3 hL3
        (K.frame (m := r.data) hb2 fun p hp ↦ (ho3 p hp).trans (ho2 p hp))
      rw [hr3, hr2, h14, hlen]
    · refine at17 H hz hS' hp (hret1 nb1) hp2 hL2 fun st3 hp3 hL3 h03 hr3 _ ↦ ?_
      obtain ⟨n2, hn2, hE⟩ := K.start hL3.1.run.inv nb1
      exact (ihl (reg st3.data .r14).toNat (by rw [hr3]; rw [h14] at hlt; omega) n2 σ' _ st3 hle1 rfl h03 hp3 hL3 hn2).mono (hE _)
  by_cases hf : FailedIntr e r.data
  · exact (K.down (q5 hf) (K.frame hI ho) fun n' hn' hI' ↦ after n' fun _ ↦ ⟨hn', hI'⟩).mono (hYD hf _)
  · exact (after nb fun h ↦ absurd h hf).mono (hY _)

end

end WriteAll

public section

open ProverX64V3Clmul.Runtime.StderrWriteAll (code) in
/-- **`Stderr::write_all` returns** as `AllPost` says: it writes the text at RSI, RDX bytes, each call of `write` kept. -/
theorem writeAll_through [Host] {rt : Runtime} {S S0 k ki : Nat} {σ : RtState} {a e : BitVec 64} {Cm : Hrk.CallRel} {U : AskRel}
    {I : RtState → DataMem → Nat → Prop} {top : Nat} {E D : Nat → Kept → MachineState → Prop} (K : Keeps rt Cm U I e top E D)
    (W : WriteCalls rt Cm U S0 e) (hz : WriterImage) (hS : 64 + S0 ≤ S) (hp : NativeRustcX64.Placed code k)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) :
    Through E stderrWriteAll (fun m ↦ WriterBase rt S σ a m ∧ (rspOf m).toNat ≤ top ∧ TextAt σ S a m (reg m .rsi) (reg m .rdx).toNat)
      (AllPost rt S σ e a) := fun m ⟨H, htop, hbuf⟩ n F hret ↦ by
  rw [show Kraken.label! stderrWriteAll = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  refine WriteAll.enter H hz (by omega) hp (fun r ↦ hret n F r .refl) hbuf fun st hpc hL h0 ↦ ?_
  obtain ⟨n2, hn2, hE⟩ := K.start hL.1.run.inv n
  exact (WriteAll.loop K W H hz hS hp hpi htop hret _ n2 σ F st .refl rfl h0 hpc hL hn2).mono (hE _)

end

#guard_axioms writeAll_through

end ProverAsm.Runtime.Eprint
