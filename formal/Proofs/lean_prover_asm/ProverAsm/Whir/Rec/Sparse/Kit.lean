module

public import ProverAsm.Whir.Rec.Weights.Glue
public import ProverAsm.Whir.Rec.Weights.ArmWalks
import ProverAsm.Runtime.Mono
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The sparse arm: its steps (x86-64)

- `Cx`: the call and its code, the premises of each step. `Ws`: numbers in words of the frame; `Ws.keep`: they stay.
- `Cx.go`: a walk over the frame and a few other regions, its premises on each register and word as one conjunction.
- `Cx.refused`: from the call of `handle_error` after a refused allocation to its entry, a named stop.
- `Cx.zeroed`, `Cx.alloc`: a call of `__rust_alloc_zeroed`, of `__rust_alloc`; `StepKept`: the frame and the held blocks stay.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The call and its code**: what each step of the body needs. -/
def Cx [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) : Prop :=
  Home rt S σ T pool wp tb cell sc blocks ps m0 ∧ Args σ T pool wp tb cell sc blocks ps m0 8 ∧ recFrame + 8 ≤ S ∧ Placed recCode k

/-- **Numbers in words of the frame**, each with its offset. -/
def Ws [Kraken.Labels] (m0 : MachineData) (W : List (Nat × Nat)) (m : MachineData) : Prop := ∀ w ∈ W, FrWord m0 w.1 w.2 m

/-- The words of the frame and the held blocks `own` stay from `m` to `m'`. -/
def StepKept [Kraken.Labels] (m0 : MachineData) (own : List (BitVec 64 × Nat)) (m m' : MachineData) : Prop := FrSame m0 recFrame frN [] m.dmem m'.dmem ∧ OwnSame own m.dmem m'.dmem

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {m0 : MachineData}
  (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0)
include C

theorem Cx.home : Home rt S σ T pool wp tb cell sc blocks ps m0 := And.left C
theorem Cx.args : Args σ T pool wp tb cell sc blocks ps m0 8 := C.2.1
theorem Cx.room : recFrame + 8 ≤ S := C.2.2.1
theorem Cx.placed : Placed recCode k := by
  obtain ⟨-, -, -, h⟩ := C
  exact h

end

section
variable [Kraken.Labels] {m0 m m' : MachineData} {W W' L : List (Nat × Nat)} {o v : Nat}

theorem Ws.get (h : Ws m0 W m) (hw : (o, v) ∈ W) : FrWord m0 o v m := h (o, v) hw

theorem Ws.nil : Ws m0 [] m := fun _ h ↦ absurd h List.not_mem_nil

theorem Ws.cons (h1 : FrWord m0 o v m) (h : Ws m0 W m) : Ws m0 ((o, v) :: W) m := fun w hw ↦ (List.mem_cons.mp hw).elim (fun e ↦ by rw [e]; exact h1) (h w)

theorem Ws.append (h1 : Ws m0 W m) (h : Ws m0 W' m) : Ws m0 (W ++ W') m := fun w hw ↦ (List.mem_append.mp hw).elim (h1 w) (h w)

theorem Ws.sub (h : Ws m0 W m) (hs : ∀ w ∈ W', w ∈ W) : Ws m0 W' m := fun w hw ↦ h w (hs w hw)

theorem Ws.keep (h : Ws m0 W m) (hf : FrSame m0 recFrame frN L m.dmem m'.dmem) (hc : (W.all fun w ↦ clear L w.1 && Nat.ble (w.1 + 8) frN) = true) : Ws m0 W m' := fun w hw ↦ by
  have := List.all_eq_true.mp hc w hw
  simp only [Bool.and_eq_true, Nat.ble_eq] at this
  exact hf.frWord (h w hw) this.1 this.2

end

theorem noExtra {S : Nat} {m0 m : MachineData} : Extra S m0 m [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩

theorem ntt_keep [Kraken.Labels] {m0 m m' : MachineData} {own : List (BitVec 64 × Nat)} {Lf : List (Nat × Nat)} {ev tb : BitVec 64} {o N : Nat} (hn : NttAt m.dmem (fr m0 o) ev tb N) (hf : FrSame m0 recFrame frN Lf m.dmem m'.dmem)
    (hs : OwnSame own m.dmem m'.dmem) (h1 : (ev, 8 * (nttEvals N).length) ∈ own) (h2 : (tb, tableBytes * N) ∈ own) (hc : clear Lf o 48 = true) (ho : o + 48 ≤ frN) : NttAt m'.dmem (fr m0 o) ev tb N :=
  Eqs.ntt (hf.fr hc ho) (.ofOwn hs (.inr ⟨_, h1, rfl, Nat.le_refl _⟩)) (.ofOwn hs (.inr ⟨_, h2, rfl, Nat.le_refl _⟩)) hn

/-- Ranges of the frame alone. -/
theorem frameOnly {lim : List (Nat × Nat × Nat)} (h : (lim.all fun p ↦ p.1 == 0 && Nat.ble (p.2.2 + 40) recFrame) = true) {es o o' : List (BitVec 64 × Nat)} (p : Nat × Nat × Nat) (hp : p ∈ lim) :
    (p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame) ∨ ∃ i r, p.1 = i + 1 ∧ es[i]? = some r ∧ p.2.2 ≤ r.2 ∧ ∃ c ∈ o, c ∉ o' ∧ ∀ q, InRange r.1 r.2 q → InRange c.1 c.2 q := by
  have := List.all_eq_true.mp h _ hp
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at this
  exact .inl this

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {k : Nat} {st s0 st' : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop}
  {A : Cut2} {g : Nat → BitVec 64} {es : List (BitVec 64 × Nat)}

/-- **A walk** from a cut of the arm. `regs` and `words` give each register and each word of the template. -/
theorem Cx.go (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st.data) (hpc : st.pc = Host.addrOf (k + A.i)) (hr : Reaches s0 st)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run recCode jt cuts A.i A.S = some lv) (hA : WideAt m0 recFrame es A g) (hE : Extra S m0 st.data es)
    (regs : AllOf (fun p ↦ p = (.rsp, .ptr 0 8) ∨ (∃ o : Nat, p.2 = .ptr 0 ((o + 8 : Nat) : Int) ∧ reg st.data p.1 = fr m0 o) ∨ reg st.data p.1 = p.2.eval (A.envAt k g st.data)) A.regs)
    (words : AllOf (fun w ↦ w.n = 8 ∧ ((w.r = 0 ∧ 8 ≤ w.off ∧ FrWord m0 (w.off - 8) (w.v.eval (A.envAt k g st.data)).toNat st.data) ∨
      ∃ i r, w.r = i + 1 ∧ es[i]? = some r ∧ WordAt st.data.dmem (r.1 + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k g st.data)).toNat)) A.words)
    (ret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv)
    (labels : AllOf (fun p ↦ ∃ i r, p.2 = i + 1 ∧ es[i]? = some r ∧ r.1 = (Kraken.Labels.label! p.1).toBitVec) A.labels := by trivial)
    (aliases : AllOf (fun p ↦ ∃ i r, p.2.1 = i + 1 ∧ es[i]? = some r ∧ p.1.eval (A.envAt k g st.data) = r.1 + BitVec.ofInt 64 p.2.2) A.aliases := by trivial)
    (vregs : AllOf (fun p ↦ VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) A.vregs := by trivial) (bounds : AllOf (fun p ↦ (p.1.eval (A.envAt k g st.data)).toNat < p.2) A.bounds := by trivial) :
    Eventually (step1 Host.exe) R st :=
  seg_walk C.home C.room C.placed hM.kept hw hA hE hpc (fun _ h ↦ mem_of_allOf regs h) (fun _ h ↦ mem_of_allOf words h) (fun _ h ↦ mem_of_allOf labels h) (fun _ h ↦ mem_of_allOf aliases h)
    (fun _ h ↦ mem_of_allOf vregs h) (fun _ h ↦ mem_of_allOf bounds h) ret hr cont

/-- **A leaf of a walk over the frame.** `f'`: how far RSP is below the entry's. -/
theorem Cx.end0 (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st.data) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st')
    (hE : Extra S m0 st.data es) (hA : WideAt m0 recFrame es A g) (f' o : Nat) (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = recFrame + 8) (lim : List (Nat × Nat × Nat)) (hw : writesWithin lf.S lim = true)
    (hlim : (lim.all fun p ↦ p.1 == 0 && Nat.ble (p.2.2 + 40) recFrame) = true) :
    Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f' σ' lines own (L ++ frOf lim) st'.data ∧ FrSame m0 recFrame frN (frOf lim) st.data.dmem st'.data.dmem ∧ OwnSame own st.data.dmem st'.data.dmem ∧
      (∀ {o : Nat} {v : Sym}, hasWord A lf.S 0 (o + 8) v = true → FrWord m0 o (v.eval (A.envAt k g st.data)).toNat st'.data) ∧
      (∀ r {v : Sym}, lf.S.reg r = some v → reg st'.data r = v.eval (A.envAt k g st.data)) ∧ ∀ r {o : Nat}, lf.S.reg r = some (.ptr 0 ((o + 8 : Nat) : Int)) → reg st'.data r = fr m0 o := by
  obtain ⟨h1, h2, h3, h4⟩ := seg_leaf (own1 := own) C.home C.args C.room hM.kept hA hE (fun _ h ↦ h) hl (f' := f') (o := o) hsp ho hw (frameOnly hlim)
  exact ⟨hM.trans_keep (h1.less hM.sub), h1.frame, h1.same, h2, h3, h4⟩

/-- **After a refused allocation**: from the block that calls `handle_error` to its entry. `al`: the alignment, in R14. -/
theorem Cx.refused (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st.data) (hpc : st.pc = Host.addrOf (k + A.i)) (hr : Reaches s0 st)
    {jt : List (Nat × Nat)} {cuts : List Nat} {S0 : SState} {i1 al : Nat} (hal : 0 < al ∧ al < 2 ^ 64) (hw : run recCode jt cuts A.i A.S = some [⟨[], S0, .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" i1⟩])
    (hA : WideAt m0 recFrame [] A g) (regs : AllOf (fun p ↦ p = (.rsp, .ptr 0 8) ∨ (∃ o : Nat, p.2 = .ptr 0 ((o + 8 : Nat) : Int) ∧ reg st.data p.1 = fr m0 o) ∨ reg st.data p.1 = p.2.eval (A.envAt k g st.data)) A.regs)
    (hrs : A.words = [] ∧ A.labels = [] ∧ A.aliases = [] ∧ A.vregs = [] ∧ A.bounds = []) (hret : A.ret = i1) (hdi : S0.reg .rdi = some (.lit al)) (stop : ∀ st', Reaches s0 st' → RefusedExit st' → R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨h2, h3, h4, h5, h6⟩ := hrs
  refine C.go hM hpc hr hw hA noExtra regs (by rw [h2]; trivial) ⟨by show (Host.addrOf (k + A.ret)).toBitVec = _; rw [hret], trivial⟩ ⟨fun st3 hl3 hr3 ↦ .done _ (stop st3 hr3 (.inl ⟨hl3.2.2.1, ?_⟩)), trivial⟩
    (by rw [h3]; trivial) (by rw [h4]; trivial) (by rw [h5]; trivial) (by rw [h6]; trivial)
  rw [show reg st3.data .rdi = _ from hl3.1.regs .rdi _ hdi]
  show BitVec.ofNat 64 al ≠ 0
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hal.2] at this
  exact absurd this (Nat.pos_iff_ne_zero.mp hal.1)

/-- **A call of `__rust_alloc_zeroed`** at directive `i`, for `n` bytes at any address. -/
theorem Cx.zeroed (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) (hz : RustAllocZeroedSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) {i : Nat} (hi : (i, some rustAllocZeroedLabel) ∈ callsIn recCode 0 recCode.length)
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines own L st.data) (hpc : st.pc = Kraken.label! rustAllocZeroedLabel) (hret : retOf st.data = Host.addrOf (k + (i + 1)))
    (hr : Reaches s0 st) {n : Nat} (hn : 0 < n) (hdi : (reg st.data .rdi).toNat = n) (hsi : reg st.data .rsi = BitVec.ofNat 64 1)
    (refused : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines own L st'.data → st'.pc = Host.addrOf (k + (i + 1)) → reg st'.data .rax = 0 →
      StepKept m0 own st.data st'.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → (∀ st'', Reaches st' st'' → RefusedExit st'' → StageStop (recStage k) s0 st'') → Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines ((reg st'.data .rax, n) :: own) L st'.data → StepKept m0 own st.data st'.data → st'.pc = Host.addrOf (k + (i + 1)) → reg st'.data .rax ≠ 0 →
      BytesAt st'.data.dmem (reg st'.data .rax) (List.replicate n 0) → (reg st'.data .rax, n) ∉ own → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hk := hM.kept
  have H := C.home
  have hsi' : (reg st.data .rsi).toNat = 1 := by rw [hsi]; rfl
  refine lib_step (hz σ') hpc ⟨hk.rtPre H (by omega) hSr, by rw [hdi]; exact hn, by rw [hsi']; exact ⟨0, rfl⟩, fun _ ↦ by rw [hsi']; decide, hk.rule H (by decide) (by omega)⟩ hr fun st2 hpc2 hsp2 hq2 hr12 hr2 ↦ ?_
  obtain ⟨⟨σ2, hal, hzs⟩, hdf2⟩ := hq2
  rw [hdi, hsi'] at hal
  rw [hdi] at hzs
  obtain ⟨hf2, hs2, hsv2, hcase⟩ := alloc_back H C.args hk (by decide) hSr hal hdf2 (ProverAsm.Whir.Rec.OpenLater.rsp_ret hk.rsp hsp2)
  have sk : StepKept m0 own st.data st2.data := ⟨hf2, hs2.sub fun b hb ↦ List.mem_cons_of_mem _ hb⟩
  have hf := hM.frame.trans hf2
  rw [List.append_nil] at hf
  have hs := hM.same.trans (hs2.sub fun b hb ↦ List.mem_cons_of_mem _ (hM.sub b hb))
  have hps : ∀ q, InRange ps proverStateBytes q → st2.data.dmem.get? q = d1.get? q := fun q hq ↦ (hs2 _ List.mem_cons_self q hq).trans (hM.state q hq)
  rcases hcase with ⟨h0, hk2⟩ | ⟨h0, -, hno, hk2⟩
  · exact refused st2 σ2 ⟨⟨hk2, hf, hs, hM.sub⟩, hps⟩ (hpc2.trans hret) h0 sk hsv2 hr2 fun st'' h1 h2 ↦ rec_lib (fails := (· = 0)) hi rfl hr hpc hret hr12 hpc2 hsp2 h0 h1 h2
  · exact cont st2 σ2 ⟨⟨hk2, hf, hs, fun b hb ↦ List.mem_cons_of_mem _ (hM.sub b hb)⟩, hps⟩ sk (hpc2.trans hret) h0 (hzs h0) hno hsv2 hr2

/-- **A call of `__rust_alloc`** at directive `i`, for `n` bytes at a multiple of 8. -/
theorem Cx.alloc (C : Cx k rt S σ T pool wp tb cell sc blocks ps m0) (hz : RustAllocSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) {i : Nat} (hi : (i, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length)
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines own L st.data) (hpc : st.pc = Kraken.label! rustAllocLabel) (hret : retOf st.data = Host.addrOf (k + (i + 1)))
    (hr : Reaches s0 st) {n : Nat} (hn : 0 < n) (hdi : (reg st.data .rdi).toNat = n) (hsi : reg st.data .rsi = BitVec.ofNat 64 8)
    (refused : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines own L st'.data → st'.pc = Host.addrOf (k + (i + 1)) → reg st'.data .rax = 0 →
      StepKept m0 own st.data st'.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → (∀ st'', Reaches st' st'' → RefusedExit st'' → StageStop (recStage k) s0 st'') → Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ'', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ'' lines ((reg st'.data .rax, n) :: own) L st'.data → StepKept m0 own st.data st'.data → st'.pc = Host.addrOf (k + (i + 1)) → reg st'.data .rax ≠ 0 →
      (reg st'.data .rax).toNat % 8 = 0 → (reg st'.data .rax, n) ∉ own → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hk := hM.kept
  have H := C.home
  have hsi' : (reg st.data .rsi).toNat = 8 := by rw [hsi]; rfl
  refine lib_step (hz σ') hpc ⟨hk.rtPre H (by omega) hSr, by rw [hdi]; exact hn, by rw [hsi']; exact ⟨3, rfl⟩, hk.rule H (by decide) (by omega)⟩ hr fun st2 hpc2 hsp2 hq2 hr12 hr2 ↦ ?_
  obtain ⟨⟨σ2, hal⟩, hdf2⟩ := hq2
  rw [hdi, hsi'] at hal
  obtain ⟨hf2, hs2, hsv2, hcase⟩ := alloc_back H C.args hk (by decide) hSr hal hdf2 (ProverAsm.Whir.Rec.OpenLater.rsp_ret hk.rsp hsp2)
  have sk : StepKept m0 own st.data st2.data := ⟨hf2, hs2.sub fun b hb ↦ List.mem_cons_of_mem _ hb⟩
  have hf := hM.frame.trans hf2
  rw [List.append_nil] at hf
  have hs := hM.same.trans (hs2.sub fun b hb ↦ List.mem_cons_of_mem _ (hM.sub b hb))
  have hps : ∀ q, InRange ps proverStateBytes q → st2.data.dmem.get? q = d1.get? q := fun q hq ↦ (hs2 _ List.mem_cons_self q hq).trans (hM.state q hq)
  rcases hcase with ⟨h0, hk2⟩ | ⟨h0, hal8, hno, hk2⟩
  · exact refused st2 σ2 ⟨⟨hk2, hf, hs, hM.sub⟩, hps⟩ (hpc2.trans hret) h0 sk hsv2 hr2 fun st'' h1 h2 ↦ rec_lib (fails := (· = 0)) hi rfl hr hpc hret hr12 hpc2 hsp2 h0 h1 h2
  · exact cont st2 σ2 ⟨⟨hk2, hf, hs, fun b hb ↦ List.mem_cons_of_mem _ (hM.sub b hb)⟩, hps⟩ sk (hpc2.trans hret) h0 hal8 hno hsv2 hr2

end

#guard_axioms Cx.go
#guard_axioms Cx.end0
#guard_axioms Cx.refused
#guard_axioms Cx.zeroed
#guard_axioms Cx.alloc

end

end ProverAsm.Whir.Rec.Sparse
