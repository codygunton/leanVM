module

public import ProverAsm.Contract.Prove.HoldAfter
public import ProverAsm.Contract.Prove.HoldEntry
public import ProverAsm.Contract.Prove.ImageAll
public import ProverAsm.Contract.Prove.ImageReturn
public import ProverX64V3Clmul.Shim.StartK.Contract
import ProverAsm.Heavy

/-!
# Held bytes over `start`'s call in `leanvm_prover_prove`

`start_held`: a set `H` that is held at Prove's entry (`HoldEntry`), without the statics that `start` writes (`startWrites`), is held at `start`'s return, with the same
blocks and threads. What the call leaves of these statics is `StartLeaves`. The only stop is an allocation failure. The set that the prover's calls share is such an `H`
(`sharedHold_entry`).

- `live_off_writes`: no live block has a byte of `startWrites`, since these are statics and thread-locals of the image. So no held block has one.
- `entry_off`: a held byte is off the call's stack, the slot and the output's words, since these are objects of the entry.

**Open.** `StartSpecK`, `start`'s contract, and `StartPreK` at the call, with `StaticsPre`, are premises. No theorem here gives the state at `cpu::prove`'s call.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Model.End ProverAsm.Statement
open ProverX64V3Clmul.Shim ProverX64V3Clmul.Shim.StartK
open ProverAsm.Statement.TranscriptTier (InRegions)

public section

/-- **`start` writes only statics and thread-locals of the image.** -/
theorem startWrites_image [Kraken.Labels] {tb : BitVec 64} : ∀ r ∈ startWrites tb, r ∈ proveImageAll.writable ++ proveImageAll.cells tb := by
  have l : (ProverAsm.Statement.Build.X64.gPowTablesLabel, 56) ∈ proveImageAll.statics ∧ (keysDtpoffLabel, 24) ∈ proveImageAll.locals ∧
      (hrkDevice, 8) ∈ proveImageAll.statics ∧ (hrkAvail, 1) ∈ proveImageAll.statics ∧ (hrkInsecure, 1) ∈ proveImageAll.statics ∧
      (hrkOsFunctions, 8) ∈ proveImageAll.statics := by decide +kernel
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := l
  have st : ∀ {l : Label × Nat}, l ∈ proveImageAll.statics → (addrOf l.1, l.2) ∈ proveImageAll.writable ++ proveImageAll.cells tb := fun hl ↦
    List.mem_append_left _ (List.mem_map.mpr ⟨_, hl, rfl⟩)
  intro r hr
  simp only [startWrites, keysRegions, hrkWrites, getrandomStatics, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | (rfl | rfl | rfl) | rfl
  · exact st l1
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, l2, rfl⟩)
  · exact st l3
  · exact st l4
  · exact st l5
  · exact st l6

/-- **No live block has a byte that `start` writes.** -/
theorem live_off_writes [Kraken.Labels] {σ : RtState} {tb : BitVec 64} {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {m : MachineData}
    (h : CallImage proveImageAll σ tb off n unit R buf cap m) :
    ∀ b ∈ σ.live, ∀ i < b.2, ¬ InRegions (startWrites tb) (b.1 + BitVec.ofNat 64 i) := fun b hl i hi ⟨r, hr, hx⟩ ↦ by
  rcases List.mem_append.mp (startWrites_image r hr) with hr | hr
  · exact ((h.held.held r (List.mem_append_right _ hr)).2 _ hx).2.1 b hl (inRange_offset hi)
  · exact ((h.held.cells r hr).2 _ hx).2.1 b hl (inRange_offset hi)

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {H : HoldSet} {m : MachineData}

/-- **A held byte is off what `start`'s call may write but its statics**, at the state `m` of the call: RSP the frame's base, RDI the slot, RDX the output. -/
theorem entry_off (K : HoldEntry b H R) (he : EntryBase b x R) (hsp : rspOf m = b.base) (hdi : reg m .rdi = b.res)
    (hdx : reg m .rdx = b.outp) :
    ∀ q, H.F q → ¬ scratch m b.S q ∧ ¬ InRange (reg m .rdi) 296 q ∧ ¬ InRange (at' (reg m .rdx) 16) 16 q := by
  have hfs : frameSize = 912 := rfl
  have h3 := he.rsp
  have h4 := stack_toNat he
  have h5 := ProverX64V3Clmul.Shim.Ctx.base_toNat he
  intro q hq
  have hst := K.objs.range (b := (b.base - BitVec.ofNat 64 b.S, b.S + frameSize + 8)) (by simp [ProverX64V3Clmul.Shim.Ctx.callObjs]) q hq
  have hou := K.objs.range (b := (b.outp, 32)) (by simp [ProverX64V3Clmul.Shim.Ctx.callObjs]) q hq
  have hno := he.noWrap (b.outp, 32) (by simp [ProverX64V3Clmul.Shim.Ctx.objs])
  unfold NoWrap at hno
  dsimp only at hst hou hno
  rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hst
  rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hou
  refine ⟨fun hx ↦ hst ?_, fun hx ↦ hst ?_, fun hx ↦ hou ?_⟩
  · unfold scratch at hx
    rw [hsp, NativeRustcX64.Sym.inRange_iff (by omega)] at hx
    omega
  · rw [hdi] at hx
    unfold ProverX64V3Clmul.Shim.Ctx.res at hx
    rw [NativeRustcX64.Sym.inRange_iff (by rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]; omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at hx
    omega
  · rw [hdx, at', NativeRustcX64.Sym.inRange_iff (by rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]; omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at hx
    omega

/-- **The set is held at `start`'s call**, where only the entry's own stack has changed. -/
theorem held_at_start (K : HoldEntry b H R) (hs : ∀ q, ¬ InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) q → m.dmem.get? q = b.m0.dmem.get? q) :
    ProverAsm.Runtime.Held H b.σ₀ m.dmem :=
  { K.held with same := fun q hq ↦ (hs q (K.objs.range (b := (b.base - BitVec.ofNat 64 b.S, b.S + frameSize + 8)) (by simp [ProverX64V3Clmul.Shim.Ctx.callObjs]) q hq)).trans (K.held.same q hq) }

variable {PR : ProgramRepr} {tb : BitVec 64} {off n unit : Nat}

/-- **`start`'s call in `leanvm_prover_prove` with `H` held.** `himg`, `K`, `he`: the image, the held set and the facts at Prove's entry. `hsp` to `hs`: the state `m`
at `start`'s entry. `hspec`, `hp`: `start`'s contract and its entry facts, with `SM` the statics that it writes. -/
theorem start_held (himg : CallImage proveImageAll b.σ₀ tb off n unit R b.buf b.cap b.m0) (K : HoldEntry b H R)
    (he : EntryBase b x R)
    (hsp : rspOf m = b.base) (hdi : reg m .rdi = b.res) (hdx : reg m .rdx = b.outp)
    (hs : ∀ q, ¬ InRange (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8) q → m.dmem.get? q = b.m0.dmem.get? q)
    (hspec : StartSpecK PR b.rt b.S (InRegions (startWrites tb)) tb)
    (hp : StartPreK b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x R b.buf b.cap m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ st.data.df = false ∧ OutputWritten st.data.dmem b.outp 0 0 ∧
        ∃ σ', ProverAsm.Runtime.Held (H.less (InRegions (startWrites tb))) σ' st.data.dmem ∧
          RtPostW b.rt b.S b.σ₀ σ' (fun p ↦ InRange b.res 296 p ∨ InRange (at' b.outp 16) 16 p ∨ InRegions (startWrites tb) p) m st.data ∧
          StartPost PR x b.outp b.res b.σ₀ m σ' st.data.dmem ∧ StartLeaves b.S tb b.σ₀ σ' b.res m st.data) ∨ AtAllocFailure st)
      ⟨m, Kraken.label! startLabel⟩ := by
  have hoff := entry_off K he hsp hdi hdx
  refine (hspec b.σ₀ x R b.buf b.cap m hp).mono fun st hx ↦ hx.imp_left fun ⟨hpc, hrsp, σ', hr, hdf, ho, hpost, hl⟩ ↦ ?_
  have hH := (held_at_start K hs).after (fun b hb ↦ live_off_writes himg b (K.held.hid b hb).1)
    (fun q hq hq' ↦ ⟨(hoff q hq).1, fun hx ↦ hx.elim (hoff q hq).2.1 fun hx ↦ hx.elim (hoff q hq).2.2 hq'⟩) hr hl.1 (fun b hb ↦ (hl.2.1 b hb).imp_right And.left) hl.2.2.2.2.2.2
  rw [hdi, hdx] at hr hpost
  rw [hdx] at ho
  rw [hdi] at hl
  exact ⟨hpc, hrsp, hdf, ho, σ', hH, hr, hpost, hl⟩

end

end

#guard_axioms startWrites_image
#guard_axioms live_off_writes
#guard_axioms entry_off
#guard_axioms start_held

end ProverAsm.Contract.Prove.EntryImage
