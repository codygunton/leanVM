module

public import ProverX64V3Clmul.Trace.Append.Body.XOpen
public import ProverAsm.Runtime.OpenSite

/-!
# The opening of the `XOR` table's dispatch, as the window's check takes it (x86-64)

The pool's contract asks `QuietOpen` from the opening `o` (`AtXOpen`). Its producer is the window's check (`ProverAsm.Runtime.Open`:
`Open.check` on a certificate `Open.Cert`, `quietOpen_of` / `quietOpen_view`), as `segments::run`'s `Window` uses it. The check
starts from `Open.openSt`, whose meaning at `o` is `Open.Sat K 0 1 (openSt pR [] K.C)` for the site's context `K` (`Open.Ctx`): RSP
`F`, the pool's register the pool, the generation `K.g0` at `p`, and `Open.Mem K`: the workers' array's address and length in the
`Pool`, `syscall`'s GOT slot, each zone mapped (the `Pool`, the array, the workers' records, the own slots, `drain`'s stack, the GOT
slot) and each started worker's handle its record.

`xopenCtx` is the `XOR` table's site at `o` (the pool in R13, `F` the frame, `N` `drain`'s stack). `AtXOpen.cert` proves of our
state at `o` all of it but the workers' records (`Mem.map` at the zone `.recd`): the address and the length of the workers' array,
`syscall`'s GOT slot, the generation's bytes, RSP, R13, the direction flag, the `Pool`, the array, the stack and the GOT slot
mapped, and each started worker's handle its record `C.σ.thr i` (`PoolLive` at the entry, the array the entry's).

FIRST MISSING SUPPLIER: the workers' records (`(σ.thr i, threadBytes)`, `0 < i < T`) mapped at `o`. `PoolLive` at the entry puts
them in the entry's live blocks; carrying them to `o` needs them in the runtime's live blocks there (`EntrySince.live` asks that
they are not the old chunks' buffer), which `PoolLive` at `o` (`PoolThere.live`, from `PoolWayNew` past the lock) would give.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-- **The `XOR` table's site at the opening `o`**, for the check: the pool `C.p`, the array `C.wp`, `F` the frame, `T` workers,
`drain`'s stack `Sd + drainFrame`, the registers and the generation at `o`, the workers' records `thr`, the certificate `cert`. The
window reads one word of the frame, `F + 8` (`movq 8(%rsp), %rbx`), which holds `IN_TASK`'s address `C.it`: own slot 8's value is
`C.it` (`xopenCtx_sl8`). -/
def xopenCtx [Kraken.Labels] (C : CallG) (Sd : Nat) (cert : Open.Cert) (thr : Nat → BitVec 64) (o : MachineData) : Open.Ctx where
  p := C.p
  wp := C.wp
  F := C.F
  T := C.T
  N := Sd + drainFrame
  ini := fun r ↦ o.regs.get64 r
  sl := fun _ ↦ C.it
  g0 := BitVec.ofNat 64 (wordOf o.dmem C.p 8)
  thr := thr
  C := cert
  m := o

section
variable [Kraken.Labels] {C : CallG} {Sd : Nat} {cert : Open.Cert} {thr : Nat → BitVec 64} {o : MachineData}

/-! The site's fields, for importers (`xopenCtx`'s body is not exposed). -/
theorem xopenCtx_p : (xopenCtx C Sd cert thr o).p = C.p := by
  unfold xopenCtx; rfl
theorem xopenCtx_wp : (xopenCtx C Sd cert thr o).wp = C.wp := by
  unfold xopenCtx; rfl
theorem xopenCtx_F : (xopenCtx C Sd cert thr o).F = C.F := by
  unfold xopenCtx; rfl
theorem xopenCtx_T : (xopenCtx C Sd cert thr o).T = C.T := by
  unfold xopenCtx; rfl
theorem xopenCtx_N : (xopenCtx C Sd cert thr o).N = Sd + drainFrame := by
  unfold xopenCtx; rfl
theorem xopenCtx_ini : (xopenCtx C Sd cert thr o).ini = fun r ↦ o.regs.get64 r := by
  unfold xopenCtx; rfl
/-- Slot 8, the frame's word at `F + 8` that the window reads, is `IN_TASK`'s address. -/
theorem xopenCtx_sl8 : (xopenCtx C Sd cert thr o).sl 8 = C.it := by
  unfold xopenCtx; rfl
theorem xopenCtx_g0 : (xopenCtx C Sd cert thr o).g0 = BitVec.ofNat 64 (wordOf o.dmem C.p 8) := by
  unfold xopenCtx; rfl
theorem xopenCtx_thr : (xopenCtx C Sd cert thr o).thr = thr := by
  unfold xopenCtx; rfl
theorem xopenCtx_C : (xopenCtx C Sd cert thr o).C = cert := by
  unfold xopenCtx; rfl
theorem xopenCtx_m : (xopenCtx C Sd cert thr o).m = o := by
  unfold xopenCtx; rfl

end

/-! ## Arithmetic -/

private theorem hiWord {p : BitVec 64} {o i : Nat} (h1 : 540 ≤ o) (h2 : o + 8 ≤ 640) (hi : i < 8) :
    InRange p 640 (p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬ InRange (p + BitVec.ofNat 64 poolDispatchLock) 4 (p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬ WinP p (p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold WinP InRange poolDispatchLock poolCounter poolExited poolJob
  refine ⟨?_, ?_, ?_⟩ <;> bv_omega

private theorem stkLow {S N : Nat} {F q : BitVec 64} (_hlo : S + 8 ≤ F.toNat) (_hhi : F.toNat + 176 ≤ 2 ^ 64) (hN : N ≤ S)
    (hq : InRange (F - 8#64 - BitVec.ofNat 64 N) (N + 8) q) : low F S q := by
  unfold low InRange at *
  bv_omega

private theorem arrIn {wp : BitVec 64} {T i j : Nat} (hT : 24 * T ≤ 2 ^ 64) (hi : i < T) (hj : j < 8) :
    InRange wp (workerBytes * T) (wp + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) := by
  unfold InRange workerBytes
  bv_omega

private theorem lockPool {p q : BitVec 64} (h : InRange (p + BitVec.ofNat 64 poolDispatchLock) 4 q) :
    InRange p ProverAsm.Runtime.poolBytes q := by
  unfold InRange poolDispatchLock ProverAsm.Runtime.poolBytes at *
  bv_omega

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The opening's state for the check**, but the workers' records: what `Open.Sat K 0 1 (openSt .r13 [] cert)` and `Open.Mem K`
ask of `o`, for the site `K = xopenCtx C Sd cert C.σ.thr o.data`, but `Mem.map` at `.recd`. -/
theorem AtXOpen.cert {K0 : Nat} (h : AppendCallSite rt S Sw Sd C m) (cert : Open.Cert) {o : MachineState}
    (ho : AtXOpen K0 rt S C m o) :
    Open.Bytes o.data.dmem (C.p + BitVec.ofNat 64 576) 8 C.wp ∧
      Open.Bytes o.data.dmem (C.p + BitVec.ofNat 64 584) 8 (BitVec.ofNat 64 C.T) ∧
      Open.Bytes o.data.dmem (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec ∧
      Open.Bytes o.data.dmem C.p 8 (xopenCtx C Sd cert C.σ.thr o.data).g0 ∧
      o.data.regs.get64 .rsp = C.F ∧ o.data.regs.get64 .r13 = C.p ∧ o.data.df = false ∧
      (∀ z q, z ≠ .recd → z ≠ .own → (xopenCtx C Sd cert C.σ.thr o.data).In z q → (o.data.dmem.get? q).isSome) ∧
      (∀ i, 0 < i → i < C.T → WordAt o.data.dmem (onceAddr C.wp i) 4 0 →
        Open.Bytes o.data.dmem (C.wp + BitVec.ofNat 64 (24 * i)) 8 (C.σ.thr i)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, mL, -, -, hT, r, x⟩ := ho
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have PP := h.pool hT
  have hpa := PP.pool
  have hsys : "syscall" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hmapP, -, -, -⟩ := r.lockFree h hT
  have poolLow : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl hq))).1 (hP.low_scr hl)
  -- A byte of the pool's memory off the lock's word and `WinP` is the entry's.
  have eqM : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q →
      ¬ WinP C.p q → o.data.dmem.get? q = m.dmem.get? q := fun q hq hl hw ↦
    (x.same q fun h' ↦ h'.elim hl fun h' ↦ h'.elim (fun hs ↦ poolLow q hq (slot_range_low hF (by omega) hs)) hw).trans
      (r.poolMem h hT q hq)
  have hiW : ∀ {o' v : Nat}, 540 ≤ o' → o' + 8 ≤ 640 → WordAt m.dmem (C.p + BitVec.ofNat 64 o') 8 v →
      WordAt o.data.dmem (C.p + BitVec.ofNat 64 o') 8 v := fun h1 h2 hw ↦ hw.of_agree fun i hi ↦
    eqM _ ⟨hT, .inl (hiWord h1 h2 hi).1⟩ (hiWord h1 h2 hi).2.1 (hiWord h1 h2 hi).2.2
  -- The workers' array: off the `Pool`, so the entry's.
  have arrOff : ∀ q, InRange C.wp (workerBytes * C.T) q → ¬ InRange C.p ProverAsm.Runtime.poolBytes q := fun q h1 h2 ↦ by
    have hA := PP.workers
    have n1 := (PoolAt.bytes hpa).2
    have n2 := (PoolAt.array hpa).2
    unfold NoWrap at n1 n2
    rw [Sym.inRange_iff n2] at h1
    rw [Sym.inRange_iff n1] at h2
    unfold Apart at hA
    omega
  have hArr : ∀ q, InRange C.wp (workerBytes * C.T) q → o.data.dmem.get? q = m.dmem.get? q := fun q hq ↦
    eqM q ⟨hT, .inr (.inl hq)⟩ (fun hl ↦ arrOff q hq (lockPool hl)) fun hw ↦ arrOff q hq hw.win.pool.1
  -- `syscall`'s GOT slot: the runtime's at the lock, off the pool's memory and the frame.
  have hgs := r.rs.rt.2.2.1 "syscall" hsys
  have hgot : WordAt o.data.dmem (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat :=
    hgs.1.of_agree fun i hi ↦ x.same _ fun hw ↦ by
      have hpool : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → q ≠ gotAddr "syscall" + BitVec.ofNat 64 i :=
        fun q hq e ↦ PP.got _ hsys i hi (e ▸ ⟨hT, .inl hq⟩)
      rcases hw with hl | hs | hw
      · exact hpool _ (lockPool hl) rfl
      · refine hP.got _ hsys i hi ?_
        have hl := slot_range_low hF (by omega) hs
        unfold low InRange at hl
        unfold InRange
        omega
      · exact hpool _ hw.win.pool.1 rfl
  have hwp := hiW (by decide) (by decide) (PoolAt.workers hpa).1
  have hlen := hiW (by decide) (by decide) (PoolAt.workers hpa).2
  have hT64 : C.T < 2 ^ 64 := by
    have := (PoolAt.array hpa).2; unfold NoWrap workerBytes at this; omega
  have hpm : ∀ i < 640, (o.data.dmem.get? (C.p + BitVec.ofNat 64 i)).isSome := fun i hi ↦ x.kept _ (hmapP i hi)
  have hgen : WordAt o.data.dmem C.p 8 (wordOf o.data.dmem C.p 8) := ⟨fun i hi ↦ hpm i (by omega), rfl⟩
  have hlive := E.ready.1.2.2.2.2.2.2.1 hT
  refine ⟨?_, Open.Bytes.of_wordAt hlen hT64, ?_, Open.Bytes.of_wordAt hgen (Quiet.WordAt.lt64 hgen),
    x.rsp.trans r.frame.rsp, x.r13, x.df.trans r.frame.df, fun z q h1 h2 hq ↦ ?_, fun i h0 hi ho' ↦ ?_⟩
  · have := Open.Bytes.of_wordAt hwp C.wp.isLt
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · have := Open.Bytes.of_wordAt hgot (Kraken.label! "syscall").toBitVec.isLt
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · cases z with
    | pool =>
      have hq : InRange C.p ProverAsm.Runtime.poolBytes q := hq
      have := hpm (q - C.p).toNat hq
      rwa [Open.at_off] at this
    | arr =>
      have hq : InRange C.wp (workerBytes * C.T) q := hq
      have := (PoolAt.array hpa).1 (q - C.wp).toNat hq
      rw [Open.at_off] at this
      rw [hArr q hq]
      exact this
    | recd => exact absurd rfl h1
    | own => exact absurd rfl h2
    | stk =>
      have hq : InRange (C.F - 8#64 - BitVec.ofNat 64 (Sd + drainFrame)) (Sd + drainFrame + 8) q := hq
      have hsd : Sd + drainFrame ≤ S := hP.sd
      exact x.kept _ (r.rs.lowOk _ (stkLow hF.lo hF.hi (by unfold drainFrame at hsd ⊢; omega) hq)).1
    | got =>
      have hq : InRange (gotAddr "syscall") 8 q := hq
      have := hgot.1 (q - gotAddr "syscall").toNat hq
      rwa [Open.at_off] at this
  · -- A started worker's handle: `PoolLive` at the entry, the array the entry's.
    have ho0 := once_congr hi (fun q hq ↦ (hArr q hq).symm) ho'
    have hthr := (hlive.2.2.2 i h0 hi).2.2.1 ho0
    have h24 : 24 * C.T ≤ 2 ^ 64 := by
      have := (PoolAt.array hpa).2; unfold NoWrap workerBytes at this; omega
    have harrB : ∀ j < 8, InRange C.wp (workerBytes * C.T) (C.wp + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) :=
      fun j hj ↦ arrIn h24 hi hj
    have heq : threadOf o.data.dmem C.wp i = C.σ.thr i := by
      rw [← hthr]
      show BitVec.ofNat 64 (wordOf o.data.dmem (C.wp + BitVec.ofNat 64 (24 * i)) 8) =
        BitVec.ofNat 64 (wordOf m.dmem (C.wp + BitVec.ofNat 64 (24 * i)) 8)
      rw [wordOf_congr fun j hj ↦ hArr _ (harrB j hj)]
    refine Open.thr_bytes (K := xopenCtx C Sd cert C.σ.thr o.data) (fun j hj ↦ ?_) heq
    show (o.data.dmem.get? (C.wp + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j)).isSome
    rw [hArr _ (harrB j hj), add_ofNat_add_ofNat]
    exact (PoolAt.array hpa).1 (24 * i + j) (by unfold workerBytes; omega)
end

end

#guard_axioms AtXOpen.cert
#guard_axioms xopenCtx_sl8

end ProverX64V3Clmul.Trace.Append.Body
