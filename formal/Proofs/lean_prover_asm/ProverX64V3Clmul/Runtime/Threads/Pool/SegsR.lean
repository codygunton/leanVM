module

public import ProverX64V3Clmul.Runtime.Threads.Pool.Park
import all ProverX64V3Clmul.Runtime.Threads.Pool.Walks

/-!
# The loop's segments with its fixed registers and frame words (threads, step 2)

Between the spin's head (55) and the join's failure branch (210) a worker's loop writes no RBX, no RBP and no frame
word at `16(%rsp)` or `56(%rsp)`, and sets no DF; it writes `64(%rsp)` only at the spin's head
(`movq %r13, 64(%rsp)`), and R13 only on the way back to the spin's head (`movq %r12, %r13`). So those values are the
loop's entry values at every place of it, and in the spin (from 55 to 69) the word at `64(%rsp)` is R13. PoolOff's
parking (`ParkAt`, `Pool/Off.lean`) asks exactly these at 69.

- `WRegs`: RBX and RBP the addresses of `syscall` and `__errno_location`, DF clear, the words at `sp + 16` and
  `sp + 56` the loop's `cura` and `q56`; `W64`: the word at `sp + 64` is R13;
- `regsOk`, `keep64`, `set64`: what a walk's leaf must show of its symbolic state (RBX and RBP kept, no write at the
  frame offsets 24-32 and 64-72; R13 kept and no write at 72-80; R13 written at 72-80), checked by the kernel;
- `leaf_wregs`, `leaf_w64k`, `leaf_w64s`: those checks give `WRegs` and `W64` at the leaf;
- the runs of `Pool/Segs.lean` with them: `spin55R`, `spin64R`, `spin66R`, `seen192R`, `seen208R`, `try196R`,
  `after202R`, `back206R`.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool

@[expose] public section

/-- **The loop's fixed registers and frame words** at `st` on the view `d`, the loop's RSP `sp`: RBX and RBP the
addresses of `syscall` and `__errno_location`, DF clear, the words at `sp + 16` and `sp + 56` `cura` and `q56`. -/
def WRegs [Kraken.Labels] (sp cura q56 : BitVec 64) (st : MachineState) (d : DataMem) : Prop :=
  reg st.data .rbx = (Kraken.label! "syscall").toBitVec ∧
    reg st.data .rbp = (Kraken.label! "__errno_location").toBitVec ∧ st.data.df = false ∧
    WordAt d (sp + 16#64) 8 cura.toNat ∧ WordAt d (sp + 56#64) 8 q56.toNat

/-- **In the spin, the word at `sp + 64` is R13** (the generation remembered at the spin's head). -/
def W64 (sp : BitVec 64) (st : MachineState) (d : DataMem) : Prop :=
  WordAt d (sp + 64#64) 8 (reg st.data .r13).toNat

/-- A leaf keeps RBX and RBP and writes no frame word of `WRegs` (the frame's offsets 24-32 and 64-72). -/
def regsOk (S : SState) : Bool :=
  decide (S.reg .rbx = some (.reg .rbx)) && decide (S.reg .rbp = some (.reg .rbp)) && freeOn S 24 32 &&
    freeOn S 64 72

/-- A leaf keeps R13 and writes nothing at the frame's offsets 72-80 (`sp + 64`). -/
def keep64 (S : SState) : Bool :=
  decide (S.reg .r13 = some (.reg .r13)) && freeOn S 72 80

/-- A leaf keeps R13 and wrote it at the frame's offsets 72-80 (`sp + 64`). -/
def set64 (S : SState) : Bool :=
  decide (S.reg .r13 = some (.reg .r13)) &&
    (List.range 8).all fun i ↦ decide (findWrite 0 (72 + i) S.mem = some (.reg .r13, i))

end

public section

section
variable [Host] {sp cura q56 : BitVec 64}

omit [Host] in
theorem sp16 (i : Nat) : sp + 16#64 + BitVec.ofNat 64 i = wframe sp + BitVec.ofNat 64 (24 + i) := by
  simp only [wframe]; bv_omega

omit [Host] in
theorem sp56 (i : Nat) : sp + 56#64 + BitVec.ofNat 64 i = wframe sp + BitVec.ofNat 64 (64 + i) := by
  simp only [wframe]; bv_omega

omit [Host] in
theorem sp64 (i : Nat) : sp + 64#64 + BitVec.ofNat 64 i = wframe sp + BitVec.ofNat 64 (72 + i) := by
  simp only [wframe]; bv_omega

/-- **A leaf that passes `regsOk` keeps `WRegs`.** -/
theorem leaf_wregs (hnw : (wframe sp).toNat + 80 ≤ 2 ^ 64) {u : MachineState}
    (hf : Mapped u.data.dmem (wframe sp) 80) (hw : WRegs sp cura q56 u u.data.dmem) {ret : BitVec 64} {S : SState}
    {st : MachineState} (hs : Match (envW sp u.data ret) S st.data) (hk : regsOk S = true) :
    WRegs sp cura q56 st st.data.dmem := by
  simp only [regsOk, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨hbx, hbp⟩, hf1⟩, hf2⟩ := hk
  refine ⟨(hs.regs .rbx _ hbx).trans hw.1, (hs.regs .rbp _ hbp).trans hw.2.1, hs.df.trans hw.2.2.1,
    wordAt_congr (fun i hi ↦ ?_) hw.2.2.2.1, wordAt_congr (fun i hi ↦ ?_) hw.2.2.2.2⟩
  · rw [sp16]
    exact frame_free (f := ⟨sp, 0, 0, 0, 0⟩) hnw hf hs (by decide) hf1 (by omega) (by omega)
  · rw [sp56]
    exact frame_free (f := ⟨sp, 0, 0, 0, 0⟩) hnw hf hs (by decide) hf2 (by omega) (by omega)

/-- **A leaf that passes `keep64` keeps `W64`.** -/
theorem leaf_w64k (hnw : (wframe sp).toNat + 80 ≤ 2 ^ 64) {u : MachineState}
    (hf : Mapped u.data.dmem (wframe sp) 80) (hw : W64 sp u u.data.dmem) {ret : BitVec 64} {S : SState}
    {st : MachineState} (hs : Match (envW sp u.data ret) S st.data) (hk : keep64 S = true) :
    W64 sp st st.data.dmem := by
  simp only [keep64, Bool.and_eq_true, decide_eq_true_eq] at hk
  show WordAt _ _ 8 (st.data.regs.get64 .r13).toNat
  rw [hs.regs .r13 _ hk.1]
  refine wordAt_congr (fun i hi ↦ ?_) hw
  rw [sp64]
  exact frame_free (f := ⟨sp, 0, 0, 0, 0⟩) hnw hf hs (by decide) hk.2 (by omega) (by omega)

/-- **A leaf that passes `set64` has `W64`.** -/
theorem leaf_w64s {u : MachineState} {ret : BitVec 64} {S : SState} {st : MachineState}
    (hs : Match (envW sp u.data ret) S st.data) (hk : set64 S = true) : W64 sp st st.data.dmem := by
  simp only [set64, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hk
  show WordAt _ _ 8 (st.data.regs.get64 .r13).toNat
  rw [hs.regs .r13 _ hk.1]
  refine wordAt_of_digits (by have := ((Sym.reg .r13).eval (envW sp u.data ret)).isLt; simpa using this)
    fun t ht ↦ ?_
  have hb : memByte (envW sp u.data ret) S.mem 0 (wframe sp) (72 + t) =
      some (byteOf ((Sym.reg .r13).eval (envW sp u.data ret)) t) := by
    unfold memByte; rw [hk.2 t ht]
  rw [sp64, hs.mem 0 (wframe sp) 80 rfl (72 + t) (by omega), hb, Sym.byteOf, Nat.pow_mul]

variable {k : Nat} {p : BitVec 64} (hp : Placed Closure0Closure1Closure12.code k)
  (hnw : (wframe sp).toNat + 80 ≤ 2 ^ 64)
include hp hnw

/-- **A walk on the worker's frame alone whose leaves keep `WRegs`**, from its place `i`. -/
theorem wwalkR {cuts : List Nat} {i : Nat} {lv : List Leaf}
    (hw : run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets cuts i tW = some lv)
    {u : MachineState} (hu : WAt k sp p i u) (hr : WRegs sp cura q56 u u.data.dmem) {ret : BitVec 64}
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (envW sp u.data ret) k) lv)
    (hk : AllOf (fun lf ↦ regsOk lf.S = true) lv) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st, lf.Holds (envW sp u.data ret) k st → WRegs sp cura q56 st st.data.dmem →
      Eventually (WAcc sp) Q st) lv) :
    Eventually (WAcc sp) Q u :=
  wwalk hp hw hnw hu hret (allOf_imp2 (fun _ hk hc st hh ↦ hc st hh (leaf_wregs hnw hu.mapped hr hh.1 hk)) hk cont)

/-- **From the spin's head to the generation's load** (63), `W64` set. -/
theorem spin55R {u : MachineState} (hu : WAt k sp p 55 u) (hr : WRegs sp cura q56 u u.data.dmem) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 63 st ∧ WRegs sp cura q56 st st.data.dmem ∧
      W64 sp st st.data.dmem) u :=
  wwalkR (ret := 0) hp hnw spin55 hu hr ⟨trivial, trivial⟩ ⟨by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ ⟨leaf_wat hnw hu hs rfl rfl hq, hr', leaf_w64s hs (by decide +kernel)⟩, trivial⟩

/-- **After the generation's load** (64), `W64` kept: to 195, 63 or 69. -/
theorem spin64R {u : MachineState} (hu : WAt k sp p 64 u) (hr : WRegs sp cura q56 u u.data.dmem)
    (h64 : W64 sp u u.data.dmem) :
    Eventually (WAcc sp) (fun st ↦ WRegs sp cura q56 st st.data.dmem ∧ (WAt k sp p 195 st ∨
      (WAt k sp p 63 st ∧ W64 sp st st.data.dmem) ∨ (WAt k sp p 69 st ∧ W64 sp st st.data.dmem))) u :=
  wwalkR (ret := 0) hp hnw spin64 hu hr ⟨trivial, trivial, trivial, trivial⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ ⟨hr', .inl (leaf_wat hnw hu hs rfl rfl hq)⟩,
      fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ ⟨hr', .inr (.inl ⟨leaf_wat hnw hu hs rfl rfl hq,
        leaf_w64k hnw hu.mapped h64 hs (by decide +kernel)⟩)⟩,
      fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ ⟨hr', .inr (.inr ⟨leaf_wat hnw hu hs rfl rfl hq,
        leaf_w64k hnw hu.mapped h64 hs (by decide +kernel)⟩)⟩, trivial⟩

/-- **From the spin's count check** (66), `W64` kept: to 63 or 69. -/
theorem spin66R {u : MachineState} (hu : WAt k sp p 66 u) (hr : WRegs sp cura q56 u u.data.dmem)
    (h64 : W64 sp u u.data.dmem) :
    Eventually (WAcc sp) (fun st ↦ WRegs sp cura q56 st st.data.dmem ∧
      ((WAt k sp p 63 st ∧ W64 sp st st.data.dmem) ∨ (WAt k sp p 69 st ∧ W64 sp st st.data.dmem))) u :=
  wwalkR (ret := 0) hp hnw spin66 hu hr ⟨trivial, trivial, trivial⟩
    ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ ⟨hr', .inl ⟨leaf_wat hnw hu hs rfl rfl hq,
        leaf_w64k hnw hu.mapped h64 hs (by decide +kernel)⟩⟩,
      fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ ⟨hr', .inr ⟨leaf_wat hnw hu hs rfl rfl hq,
        leaf_w64k hnw hu.mapped h64 hs (by decide +kernel)⟩⟩, trivial⟩

/-- **After the generation's load at 191**: to the spin's head or the entry word's load. -/
theorem seen192R {u : MachineState} (hu : WAt k sp p 192 u) (hr : WRegs sp cura q56 u u.data.dmem) :
    Eventually (WAcc sp) (fun st ↦ WRegs sp cura q56 st st.data.dmem ∧ (WAt k sp p 55 st ∨ WAt k sp p 195 st)) u :=
  wwalkR (ret := 0) hp hnw seen192 hu hr ⟨trivial, trivial, trivial⟩
    ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ ⟨hr', .inl (leaf_wat hnw hu hs rfl rfl hq)⟩,
      fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ ⟨hr', .inr (leaf_wat hnw hu hs rfl rfl hq)⟩, trivial⟩

/-- **After the generation's load at 207**: to the spin's head or the entry word's load. -/
theorem seen208R {u : MachineState} (hu : WAt k sp p 208 u) (hr : WRegs sp cura q56 u u.data.dmem) :
    Eventually (WAcc sp) (fun st ↦ WRegs sp cura q56 st st.data.dmem ∧ (WAt k sp p 55 st ∨ WAt k sp p 195 st)) u :=
  wwalkR (ret := 0) hp hnw seen208 hu hr ⟨trivial, trivial, trivial⟩
    ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ ⟨hr', .inl (leaf_wat hnw hu hs rfl rfl hq)⟩,
      fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ ⟨hr', .inr (leaf_wat hnw hu hs rfl rfl hq)⟩, trivial⟩

/-- **After the entry word's load**: to the load at 191, or to the join. -/
theorem try196R {u : MachineState} (hu : WAt k sp p 196 u) (hr : WRegs sp cura q56 u u.data.dmem) :
    Eventually (WAcc sp) (fun st ↦ WRegs sp cura q56 st st.data.dmem ∧ (WAt k sp p 191 st ∨ AtJoin k sp p st)) u :=
  wwalkR (ret := 0) hp hnw try196 hu hr ⟨trivial, trivial, trivial⟩
    ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ ⟨hr', .inl (leaf_wat hnw hu hs rfl rfl hq)⟩,
      fun _ ⟨hs, hc, hq⟩ hr' ↦ .done _ ⟨hr', .inr (leaf_join hnw hu hs rfl rfl rfl rfl hc.1 hq)⟩, trivial⟩

/-- **After the join, by its outcome**: with ZF clear to the load at 191 or to the join again; with ZF set into
`drain`. -/
theorem after202R {u : MachineState} (hu : WAt k sp p 202 u) (hr : WRegs sp cura q56 u u.data.dmem) :
    Eventually (WAcc sp) (fun st ↦ WRegs sp cura q56 st st.data.dmem ∧
      ((u.data.status.zf = false ∧ (WAt k sp p 191 st ∨ AtJoin k sp p st)) ∨
        (u.data.status.zf = true ∧ AtDrain k sp p st))) u :=
  wwalkR (ret := (Host.addrOf (k + 205)).toBitVec) hp hnw after202 hu hr ⟨trivial, trivial, rfl, trivial⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ hr' ↦ .done _ ⟨hr', .inl ⟨by simpa [SBool.eval, envW, Env.ofMachine] using hc.2.1,
        .inl (leaf_wat hnw hu hs rfl rfl hq)⟩⟩,
      fun _ ⟨hs, hc, hq⟩ hr' ↦ .done _ ⟨hr', .inl ⟨by simpa [SBool.eval, envW, Env.ofMachine] using hc.2.1,
        .inr (leaf_join hnw hu hs rfl rfl rfl rfl hc.1 hq)⟩⟩,
      fun st ⟨hs, hc, hq1, hq2⟩ hr' ↦ .done _ ⟨hr', .inr ⟨by simpa [SBool.eval, envW, Env.ofMachine] using hc.1,
        hq1, hq2, by
        refine (hs.regs .rsp _ rfl).trans ?_
        show sp - 8#64 + BitVec.ofInt 64 0 = sp - 8#64
        rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], (hs.regs .rdi _ rfl).trans hu.r14,
        (hs.regs .r14 _ rfl).trans hu.r14,
        fun n hn ↦ hs.kept_ro (envW_wf hu.mapped hnw _).toWFRo _ (hu.mapped n hn)⟩⟩, trivial⟩

/-- **After the exit**: to the generation's load at 207. -/
theorem back206R {u : MachineState} (hu : WAt k sp p 206 u) (hr : WRegs sp cura q56 u u.data.dmem) :
    Eventually (WAcc sp) (fun st ↦ WAt k sp p 207 st ∧ WRegs sp cura q56 st st.data.dmem) u :=
  wwalkR (ret := 0) hp hnw back206 hu hr ⟨trivial, trivial⟩ ⟨by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hr' ↦ .done _ ⟨leaf_wat hnw hu hs rfl rfl hq, hr'⟩, trivial⟩

end

end

end ProverAsm.Threads.Pool
