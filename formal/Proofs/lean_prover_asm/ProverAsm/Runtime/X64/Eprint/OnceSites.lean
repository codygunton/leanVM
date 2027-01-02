module

public import ProverAsm.Runtime.X64.Eprint.SiteText
public import ProverAsm.Runtime.X64.Eprint.OnceSitesWalks
import all ProverAsm.Runtime.X64.Eprint.OnceSitesWalks
import ProverAsm.Heavy

/-!
# The two calls of `__eprint` in `execute_once` that need only the frame

`execute_once` prints two lines on `stderr` when the profile is on, each from a few instructions after a `write` of the profile to a file. Both messages are
one `String` argument, whose `Display` is `String`'s (`string_argOk`).

| Directive | Message | The `String` |
|---|---|---|
| `1726` | `== DBG_PROF: per-pc counts written to {path}` | at RBX, off the frame or in it |
| `2019` | `== DBG_PROF: cycles by function ({total} total) ==` | in the frame, `80` from RSP |

- **`once_prof_call`**, **`once_cycles_call`**: from `Site` for the frame, the template's bytes and the `String`'s words and text, the walk reaches `__eprint` in
  `EprintPre`, with the return into `execute_once` at `1727` and at `2020`.
- **`once_prof_message`**, **`once_cycles_message`**: then `__eprint` returns to the caller as `EprintPost` says, or it stops after a failed `write`;
  `once_prof_ends`, `once_cycles_ends` name every end in one given execution.

What the caller must show of its state at `1721` or `2012`: `Site` (the frame of `128` or `224` bytes from RSP is its own data memory, RSP is a multiple of
`16`, the runtime's state, `stderr` free, the image's words), the template as a constant of the image, and the `String`'s value and text.
-/

namespace ProverAsm.Runtime.Eprint.OnceSites

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.DispKit (Trace CallThen)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- `== DBG_PROF: per-pc counts written to {}` and the line's end. -/
def profPieces : List FmtPiece :=
  [.lit [61, 61, 32, 68, 66, 71, 95, 80, 82, 79, 70, 58, 32, 112, 101, 114, 45, 112, 99, 32, 99, 111, 117, 110, 116, 115, 32, 119, 114, 105, 116, 116, 101, 110, 32,
    116, 111, 32], .arg, .lit [10]]

/-- `== DBG_PROF: cycles by function ({} total) ==` and the line's end. -/
def cyclesPieces : List FmtPiece :=
  [.lit [61, 61, 32, 68, 66, 71, 95, 80, 82, 79, 70, 58, 32, 99, 121, 99, 108, 101, 115, 32, 98, 121, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32, 40], .arg,
    .lit [32, 116, 111, 116, 97, 108, 41, 32, 61, 61, 10]]

/-- The templates in the image. -/
def profLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.463"
def cyclesLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.465"

/-- The message's argument: the `String` at `p` with the text at `q` of `n` bytes. -/
def stringArg (p q n : BitVec 64) : Arg := textArg stringFmtLabel 8 p q n

end

public section

variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {tb q n : BitVec 64} {st : MachineState} {k : Nat}

/-- **The message of the profile's path** at `1721`: `Site` for a frame of `128` bytes, the template, and the `String` that RBX points to. The walk reaches
`__eprint` in `EprintPre`, the message at `112` from RSP. -/
theorem once_prof_call (hp : NativeRustcX64.Placed code k) (hpc : st.pc = Host.addrOf (k + 1721)) (h : Site rt S σ tb 128 st.data)
    (hT : ConstAt σ S 128 tb st.data (addrOf profLabel) (fmtTemplate profPieces)) (hX : TextObj σ S 128 tb st.data 112 1 8 (reg st.data .rbx) q n) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel ∧ retOf st1.data = Host.addrOf (k + 1727) ∧
      rspOf st1.data = rspOf st.data - 8#64 ∧
      EprintPre rt S σ tb (message (addrOf profLabel) (rspOf st.data + BitVec.ofNat 64 112) profPieces [stringArg (reg st.data .rbx) q n]) st1.data) st :=
  site_call (ws := [(.reg .rbx, stringFmtLabel)]) hp wProf hpc h (by decide) rfl (by decide +kernel)
    (fun jj v f x hw hx ↦ by
      rcases jj with _ | jj
      · obtain ⟨rfl, rfl⟩ := Option.some.inj hw
        obtain rfl := Option.some.inj hx
        exact ⟨rfl, rfl⟩
      · simp at hw)
    hT fun x hx ↦ by
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨hX.is, hX.foot⟩

/-- **The message of the cycles' total** at `2012`: `Site` for a frame of `224` bytes, the template, the `String` at `80` from RSP and its text. The message
is at `208`. -/
theorem once_cycles_call (hp : NativeRustcX64.Placed code k) (hpc : st.pc = Host.addrOf (k + 2012)) (h : Site rt S σ tb 224 st.data)
    (hT : ConstAt σ S 224 tb st.data (addrOf cyclesLabel) (fmtTemplate cyclesPieces))
    (ha : WordAt st.data.dmem (rspOf st.data + BitVec.ofNat 64 88) 8 q.toNat) (hn : WordAt st.data.dmem (rspOf st.data + BitVec.ofNat 64 96) 8 n.toNat)
    (hb : TextBuf σ S 224 tb st.data 208 1 q n) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel ∧ retOf st1.data = Host.addrOf (k + 2020) ∧
      rspOf st1.data = rspOf st.data - 8#64 ∧
      EprintPre rt S σ tb (message (addrOf cyclesLabel) (rspOf st.data + BitVec.ofNat 64 208) cyclesPieces
        [stringArg (rspOf st.data + BitVec.ofNat 64 80) q n]) st1.data) st :=
  site_call (ws := [(.ptr 0 88, stringFmtLabel)]) hp wCycles hpc h (by decide) rfl (by decide +kernel)
    (fun jj v f x hw hx ↦ by
      rcases jj with _ | jj
      · obtain ⟨rfl, rfl⟩ := Option.some.inj hw
        obtain rfl := Option.some.inj hx
        exact ⟨(eval_ptr st.data 224 _ 80).symm, rfl⟩
      · simp at hw)
    hT fun x hx ↦ by
      obtain rfl := List.mem_singleton.mp hx
      have hX := TextObj.ofFrame (o := 8) (off := 80) h (by decide) (by decide) (by decide) ha hn hb
      exact ⟨hX.is, hX.foot⟩

section
variable {R : Retries rt} {S0 S1 Sa ke kf ks ka ki kg kd : Nat} {e : BitVec 64}

/-- **`__eprint` returns to `1727`, or stops after a failed `write`**: the message of the profile's path. -/
theorem once_prof_message (K : EprintEnv rt Comes R.Lowers S S0 S1 Sa tb e ke kf ks ka ki) (hg : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtPad.code kg)
    (hd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtString.code kd) (hp : NativeRustcX64.Placed code k) (hpc : st.pc = Host.addrOf (k + 1721))
    (h : Site rt S σ tb 128 st.data) (hT : ConstAt σ S 128 tb st.data (addrOf profLabel) (fmtTemplate profPieces))
    (hX : TextObj σ S 128 tb st.data 112 1 8 (reg st.data .rbx) q n) :
    Eventually (step1 Host.exe) (CallBack rt S σ tb e (Host.addrOf (k + 1727)) (rspOf st.data - 8#64)) st :=
  site_message K (h.shape (by decide) (by decide) (by decide) (by simp [fmtArgCount, profPieces])) (fun x hx ↦ by
    obtain rfl := List.mem_singleton.mp hx
    exact string_argOk K.calls K.writer hg K.stack1 _ _ _ hd) (once_prof_call hp hpc h hT hX)

/-- **The same for the cycles' total**, returning to `2020`. -/
theorem once_cycles_message (K : EprintEnv rt Comes R.Lowers S S0 S1 Sa tb e ke kf ks ka ki) (hg : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtPad.code kg)
    (hd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtString.code kd) (hp : NativeRustcX64.Placed code k) (hpc : st.pc = Host.addrOf (k + 2012))
    (h : Site rt S σ tb 224 st.data) (hT : ConstAt σ S 224 tb st.data (addrOf cyclesLabel) (fmtTemplate cyclesPieces))
    (ha : WordAt st.data.dmem (rspOf st.data + BitVec.ofNat 64 88) 8 q.toNat) (hn : WordAt st.data.dmem (rspOf st.data + BitVec.ofNat 64 96) 8 n.toNat)
    (hb : TextBuf σ S 224 tb st.data 208 1 q n) :
    Eventually (step1 Host.exe) (CallBack rt S σ tb e (Host.addrOf (k + 2020)) (rspOf st.data - 8#64)) st :=
  site_message K (h.shape (by decide) (by decide) (by decide) (by simp [fmtArgCount, cyclesPieces])) (fun x hx ↦ by
    obtain rfl := List.mem_singleton.mp hx
    exact string_argOk K.calls K.writer hg K.stack1 _ _ _ hd) (once_cycles_call hp hpc h hT ha hn hb)

variable {t : Nat → MachineState} {p : Nat}

/-- **The same in one given execution**, from its place `p` at `1721`. -/
theorem once_prof_ends (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (K : EprintEnv rt (CallThen t) (fun _ _ _ _ ↦ True) S S0 S1 Sa tb e ke kf ks ka ki)
    (hg : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtPad.code kg) (hd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtString.code kd)
    (hp : NativeRustcX64.Placed code k) (hpc : (t p).pc = Host.addrOf (k + 1721)) (h : Site rt S σ tb 128 (t p).data)
    (hT : ConstAt σ S 128 tb (t p).data (addrOf profLabel) (fmtTemplate profPieces)) (hX : TextObj σ S 128 tb (t p).data 112 1 8 (reg (t p).data .rbx) q n) :
    CallEnds rt S σ tb e t p (Host.addrOf (k + 1727)) (rspOf (t p).data - 8#64) :=
  site_ends ht hbase K (h.shape (by decide) (by decide) (by decide) (by simp [fmtArgCount, profPieces])) (fun x hx ↦ by
    obtain rfl := List.mem_singleton.mp hx
    exact string_argOk K.calls K.writer hg K.stack1 _ _ _ hd) (once_prof_call hp hpc h hT hX)

/-- **The same for the cycles' total**, from its place `p` at `2012`. -/
theorem once_cycles_ends (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (K : EprintEnv rt (CallThen t) (fun _ _ _ _ ↦ True) S S0 S1 Sa tb e ke kf ks ka ki)
    (hg : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtPad.code kg) (hd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtString.code kd)
    (hp : NativeRustcX64.Placed code k) (hpc : (t p).pc = Host.addrOf (k + 2012)) (h : Site rt S σ tb 224 (t p).data)
    (hT : ConstAt σ S 224 tb (t p).data (addrOf cyclesLabel) (fmtTemplate cyclesPieces))
    (ha : WordAt (t p).data.dmem (rspOf (t p).data + BitVec.ofNat 64 88) 8 q.toNat)
    (hn : WordAt (t p).data.dmem (rspOf (t p).data + BitVec.ofNat 64 96) 8 n.toNat) (hb : TextBuf σ S 224 tb (t p).data 208 1 q n) :
    CallEnds rt S σ tb e t p (Host.addrOf (k + 2020)) (rspOf (t p).data - 8#64) :=
  site_ends ht hbase K (h.shape (by decide) (by decide) (by decide) (by simp [fmtArgCount, cyclesPieces])) (fun x hx ↦ by
    obtain rfl := List.mem_singleton.mp hx
    exact string_argOk K.calls K.writer hg K.stack1 _ _ _ hd) (once_cycles_call hp hpc h hT ha hn hb)

end

end

#guard_axioms once_prof_call
#guard_axioms once_cycles_call
#guard_axioms once_prof_message
#guard_axioms once_cycles_message
#guard_axioms once_prof_ends
#guard_axioms once_cycles_ends

end ProverAsm.Runtime.Eprint.OnceSites
