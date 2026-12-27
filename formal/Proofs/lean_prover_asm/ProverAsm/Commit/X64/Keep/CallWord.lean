module

public import ProverAsm.Commit.X64.Keep.FirstCall
import ProverAsm.Heavy

/-!
# The stack argument's place at `transform`'s first call

`commit_keeping` passes the sink's vtable pointer to `transform` on the stack, in the word `8` above RSP at the entry.
`transform` writes the source's record at R8 and its result at RDI. `TransformPre` maps the word and gives its value,
but it does not say that these writes miss it. `CallWordApart` says so.

- `first_callWord`: it holds at `transform`'s first call (`FirstCall`). The loop's walk `wL` gives the registers: the
  word is the caller's frame slot `0`, the source's record the slot `240`, and the result the slot `480`.
- `first_transform_pre`: `TransformPre` holds at the same state, for the topmost window, if Keep's `J` with no window
  done gives the sink's clauses (`SinkReady`).
- `first_call_word`: from `commit_keeping`'s start, a stop or a state with both.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- **The stack argument's word at `transform`'s entry** `d`, the 8 bytes from `8` above RSP, is apart from the
source's record at R8 and from the result at RDI, and does not wrap around. -/
def CallWordApart (d : MachineData) : Prop :=
  Apart (off (rspOf d) 8) 8 (reg d .r8) 32 ∧ Apart (off (rspOf d) 8) 8 (reg d .rdi) 48 ∧ NoWrap (off (rspOf d) 8) 8

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-- **At `transform`'s first call the stack argument's word is apart from the source's record and the result**: the
three are slots of the caller's frame. -/
theorem first_callWord (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {s : MachineState}
    (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s) : CallWordApart s.data := by
  obtain ⟨-, -, hrsp, -, g, st, hA, -, hm⟩ := hs
  have hrs : cL.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨rdi, -, -, -, r8, -, -⟩ := wL_regs
  have hrdi : reg s.data .rdi = frameAt m0 480 := reg_frame hA hrs hm rdi rfl
  have hr8 : reg s.data .r8 = frameAt m0 240 := reg_frame hA hrs hm r8 rfl
  have hw : off (rspOf s.data) 8 = frameAt m0 0 :=
    (congrArg (fun a => off a 8) hrsp).trans (fragBase_frame m0 (o := 0) (j := 8) rfl)
  unfold CallWordApart
  rw [hw, hr8, hrdi]
  exact ⟨apart_slots h (by decide) (by decide) (by decide) (by decide) (.inl (by decide)),
    apart_slots h (by decide) (by decide) (by decide) (by decide) (.inl (by decide)),
    noWrap_slot h (by decide) (by decide)⟩

/-- `J` before the first window reads no protected byte but the builder's slot. -/
theorem firstJ_frame {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) :
    JFrame σ0 T sc m0 (firstJ cx σ0 T sc lanes m0 msg pin) := by
  intro _ _ _ _ _ _ ⟨h0, hJ⟩ hk hs
  exact ⟨h0, jFrame (keepModel_frame hps) _ _ _ _ _ _ hJ hk hs⟩

/-- **`TransformPre` at `transform`'s first call**, the window the topmost of `2^pin.b`, for a job `j` whose clauses
`J` with no window done gives (`SinkReady`), at the runtime's state and the scratches' lines that Keep's loop carries;
and the window's buffer is none of the job's `Fresh` bytes, as `TransformSpec` asks. -/
theorem first_transform_pre (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {j : SinkJob} {Jb : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    (hJR : SinkReady rt Sr Ss σ0 T pool wp cell sc m0 msg j Jb H (firstJ cx σ0 T sc lanes m0 msg pin))
    {s : MachineState} (hs : FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s) :
    ∃ σ lines, DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 s.data ∧
      TransformPre Host.exe rt Sr Ss σ T pool wp cell { sc with lines := lines }
        (keepArgs m0 msg pin.b (2 ^ pin.b) pin.buf) j Jb H s.data ∧
      ∀ p, InRange pin.buf (8 * winWords m0 pin.b) p → ¬ j.Fresh p := by
  obtain ⟨⟨σp, dp, hps⟩, -, -, -, g, st, hA, h48, hm⟩ := hs
  obtain ⟨-, -, -, hfl, -⟩ := hA.p
  obtain ⟨b, hb1, v38⟩ : ∃ b, b ≤ 1 ∧ g 38 = BitVec.ofNat 64 b :=
    hfl.elim (fun e => ⟨0, by omega, e⟩) fun e => ⟨1, Nat.le_refl _, e.1⟩
  have hb38 : (g 38).toNat = b := by rw [v38, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨σ, lines, ev, tb, hrt, -, -, -, ⟨-, hJ⟩, hfr, hpre⟩ := transform_pre h hSr (firstJ_frame hps) hJR hA hm
  -- the ghosts are the pins'
  have e : (g 42, 8 * winWords m0 (g 38).toNat) = (pin.buf, 8 * winWords m0 pin.b) := (List.cons.inj hJ.1).1
  obtain ⟨e42, ew⟩ := Prod.mk.inj e
  have e38 : (g 38).toNat = pin.b := winWords_inj (hb38 ▸ hb1) (b_of_pin h hps).1 (log_rw_pos h).1 (log_rw_pos h).2
    (Nat.eq_of_mul_eq_mul_left (by decide) ew)
  rw [h48, e38, e42] at hpre
  rw [e38, e42] at hfr
  exact ⟨σ, lines, hrt, hpre, hfr⟩

/-- **From `commit_keeping`'s start to `transform`'s first call with its precondition and its stack argument's place**:
under `first_call`'s premises and, at each pin, a job whose clauses `J` with no window done gives, a stop, or
`transform`'s entry for the first window with `TransformPre` and `CallWordApart`. -/
theorem first_call_word (hp : NativeRustcX64.Placed code k)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hcx : KeepCtx cx T lanes m0 msg)
    {Sn Sd Sa : Nat} (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes) (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSr : Sr + 8 ≤ S)
    {j : JPins → SinkJob} {Jb : JPins → BitVec 64 → Prop} {H : JPins → DataMem → List (BitVec 64 × Nat)}
    (hJR : ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) →
      SinkReady rt Sr Ss σ0 T pool wp cell sc m0 msg (j pin) (Jb pin) (H pin)
        (firstJ cx σ0 T sc lanes m0 msg pin)) :
    Eventually (step1 Host.exe) (fun s => (∃ pin, FirstCall k rt S σ0 T pool wp cell sc msg m0 lanes cx pin s ∧
        CallWordApart s.data ∧
        ∃ σ lines, DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 s.data ∧
          TransformPre Host.exe rt Sr Ss σ T pool wp cell { sc with lines := lines }
            (keepArgs m0 msg pin.b (2 ^ pin.b) pin.buf) (j pin) (Jb pin) (H pin) s.data ∧
          ∀ p, InRange pin.buf (8 * winWords m0 pin.b) p → ¬ (j pin).Fresh p) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ :=
  (first_call hp h hcx hSn hnew hSd hstd hSa hmal).mono fun _ =>
    Or.imp_left fun ⟨pin, hs⟩ => ⟨pin, hs, first_callWord h hs, first_transform_pre h hSr (hJR pin hs.1) hs⟩

end

end

#guard_axioms first_callWord
#guard_axioms firstJ_frame
#guard_axioms first_transform_pre
#guard_axioms first_call_word

end ProverAsm.Commit.X64.Keep
