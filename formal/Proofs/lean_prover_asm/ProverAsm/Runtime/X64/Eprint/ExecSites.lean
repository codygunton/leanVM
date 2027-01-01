module

public import ProverAsm.Runtime.X64.Eprint.SiteText
public import ProverAsm.Runtime.X64.Eprint.RefStr
public import ProverAsm.Runtime.X64.Eprint.ExecSitesWalks
import all ProverAsm.Runtime.X64.Eprint.ExecSitesWalks
import ProverAsm.Heavy

/-!
# The calls of `__eprint` in `walk::<Mem>` and `walk::<Segment>` that print a `&String` and `String`s

The executor's walk prints a line of the form `[print] {x} = {y}` on `stderr` when a hint prints a value. Eight of its calls of `__eprint` have a message of
`&String` and `String` arguments without options; the other three (`walk::<Mem>` line 185813, `walk::<Segment>` line 215055: `u64` in hexadecimal;
`execute_once` line 181961: a width) are not here.

| Line | Function | Directive of the call | Template | Arguments |
|---|---|---|---|---|
| 186475 | `walk::<Mem>` | 1211 | `.116` | `&String` |
| 188271 | `walk::<Mem>` | 2932 | `.118` | `&String`, `String`, `String` |
| 188303 | `walk::<Mem>` | 2960 | `.117` | `&String`, `String` |
| 188333 | `walk::<Mem>` | 2986 | `.120` | `&String`, `String` |
| 212807 | `walk::<Segment>` | 1727 | `.116` | `&String` |
| 215099 | `walk::<Segment>` | 3903 | `.118` | `&String`, `String`, `String` |
| 215131 | `walk::<Segment>` | 3931 | `.117` | `&String`, `String` |
| 215648 | `walk::<Segment>` | 4419 | `.120` | `&String`, `String` |

- `RefObj`: a `&String` as an argument, with the cell that holds the `String`'s address, the `String` and its text, each byte off the message's words
  (`FrameRead`). `TextObj` (`SiteText.lean`) is a `String`.
- **`<site>_call`**: from `Site` for the frame of the message, the template's bytes (`ConstAt`) and the arguments' objects at the state at the start of the
  walk (just after the last call before the message), the walk reaches `__eprint` in `EprintPre`, with the return into the caller after the call.
- **`<site>_message`**: then `__eprint` returns, or it stops after a failed `write` (`site_message`).

What a caller must still show at the start of the walk, besides the walk's own checks: `Site` (the runtime's state, `stderr` free, the frame of the message, the
image's words), the template's bytes as the image's rodata, and the objects: the cell, the `String`s and their texts, which the code before the walk builds
(`pretty_integer` writes the `String`s in the frame; the first argument's cell and the texts are elsewhere in the frame or on the heap).
-/

namespace ProverAsm.Runtime.Eprint.ExecSites

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Execute

@[expose] public section

/-- A `String` as an argument: the value at `p` with the text at `q`, `n` bytes. -/
def stringArg (p q n : BitVec 64) : Arg := textArg stringFmtLabel 8 p q n

/-- **A `&String` as an argument** of a message whose `n` words are at `a` from RSP: the cell at `p` holds the address `r` of a `String`, which holds the text's
address `q` and its length `len`; every byte is of `FrameRead`. -/
structure RefObj [Kraken.Labels] (σ : RtState) (S L : Nat) (tb : BitVec 64) (m : MachineData) (a n : Nat) (p r q len : BitVec 64) : Prop where
  cell : WordAt m.dmem p 8 r.toNat
  cellMapped : Mapped m.dmem p 8
  cellRoom : NoWrap p 8
  cellRead : ∀ x, InRange p 8 x → FrameRead σ S L tb m a n x
  addr : WordAt m.dmem (r + BitVec.ofNat 64 8) 8 q.toNat
  size : WordAt m.dmem (r + BitVec.ofNat 64 (8 + 8)) 8 len.toNat
  mapped : Mapped m.dmem r (8 + 16)
  room : NoWrap r (8 + 16)
  read : ∀ x, InRange r (8 + 16) x → FrameRead σ S L tb m a n x
  buf : TextBuf σ S L tb m a n q len

section
variable [Kraken.Labels] {σ : RtState} {S L a n : Nat} {tb p r q len : BitVec 64} {m : MachineData}

theorem RefObj.is (h : RefObj σ S L tb m a n p r q len) : (refStringArg p r q len).Is m.dmem :=
  ⟨⟨h.cellMapped, h.cellRoom, h.cell⟩, ⟨h.mapped, h.room, h.addr, h.size⟩, h.buf.mapped, h.buf.room⟩

theorem RefObj.foot (h : RefObj σ S L tb m a n p r q len) : ∀ x, (refStringArg p r q len).foot x → FrameRead σ S L tb m a n x := fun x hx ↦
  hx.elim (h.cellRead x) fun hx ↦ hx.elim (h.read x) (h.buf.read x)

end

/-- The pieces of the template `.Lanon.fa7bb112913a791c48da4d7d7df50f96.116`. -/
def pieces116 : List FmtPiece :=
  [.lit [91, 112, 114, 105, 110, 116, 93, 32], .arg, .lit [32, 61, 32, 60, 117, 110, 119, 114, 105, 116, 116, 101, 110, 62, 10]]

/-- The template `.Lanon.fa7bb112913a791c48da4d7d7df50f96.116`. -/
def tpl116Label : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.116"

/-- The pieces of the template `.Lanon.fa7bb112913a791c48da4d7d7df50f96.117`. -/
def pieces117 : List FmtPiece :=
  [.lit [91, 112, 114, 105, 110, 116, 93, 32], .arg, .lit [32, 61, 32], .arg, .lit [10]]

/-- The template `.Lanon.fa7bb112913a791c48da4d7d7df50f96.117`. -/
def tpl117Label : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.117"

/-- The pieces of the template `.Lanon.fa7bb112913a791c48da4d7d7df50f96.118`. -/
def pieces118 : List FmtPiece :=
  [.lit [91, 112, 114, 105, 110, 116, 93, 32], .arg, .lit [32, 61, 32], .arg, .lit [32, 40, 103, 94], .arg, .lit [41, 10]]

/-- The template `.Lanon.fa7bb112913a791c48da4d7d7df50f96.118`. -/
def tpl118Label : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.118"

/-- The pieces of the template `.Lanon.fa7bb112913a791c48da4d7d7df50f96.120`. -/
def pieces120 : List FmtPiece :=
  [.lit [91, 112, 114, 105, 110, 116, 93, 32], .arg, .lit [32, 61, 32, 103, 94], .arg, .lit [10]]

/-- The template `.Lanon.fa7bb112913a791c48da4d7d7df50f96.120`. -/
def tpl120Label : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.120"

end

public section

variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {st : MachineState} {k : Nat}

/-- **The call of `__eprint` at line 186475 of `walk::<Mem>`**: from directive `1204`, `Site` for a frame of `160` bytes, the template and the arguments, the walk
reaches `__eprint` in `EprintPre`; the message is at `144` from RSP and the return is directive `1212`. -/
theorem mem186475_call {r0 q0 l0 : BitVec 64} (hp : NativeRustcX64.Placed ExecuteMem.code k) (hpc : st.pc = Host.addrOf (k + 1204)) (h : Site rt S σ tb 160 st.data)
    (hT : ConstAt σ S 160 tb st.data (addrOf tpl116Label) (fmtTemplate pieces116))
    (h0 : RefObj σ S 160 tb st.data 144 1 (rspOf st.data + BitVec.ofNat 64 1680) r0 q0 l0) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel ∧ retOf st1.data = Host.addrOf (k + 1212) ∧
      rspOf st1.data = rspOf st.data - 8#64 ∧
      EprintPre rt S σ tb (message (addrOf tpl116Label) (rspOf st.data + BitVec.ofNat 64 144) pieces116
        [refStringArg (rspOf st.data + BitVec.ofNat 64 1680) r0 q0 l0]) st1.data) st :=
  site_call' (ws := [(.ptr 0 (8 + 1680), refStringFmtLabel)]) hp w_mem186475 hpc h (by decide) (by decide +kernel)
    ((.cons ⟨(eval_ptr _ _ _ _).symm, rfl⟩ .nil))
    hT fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      exact ⟨h0.is, h0.foot⟩

/-- **The call of `__eprint` at line 188271 of `walk::<Mem>`**: from directive `2920`, `Site` for a frame of `192` bytes, the template and the arguments, the walk
reaches `__eprint` in `EprintPre`; the message is at `144` from RSP and the return is directive `2933`. -/
theorem mem188271_call {r0 q0 l0 q1 l1 q2 l2 : BitVec 64} (hp : NativeRustcX64.Placed ExecuteMem.code k) (hpc : st.pc = Host.addrOf (k + 2920)) (h : Site rt S σ tb 192 st.data)
    (hT : ConstAt σ S 192 tb st.data (addrOf tpl118Label) (fmtTemplate pieces118))
    (h0 : RefObj σ S 192 tb st.data 144 3 (rspOf st.data + BitVec.ofNat 64 1680) r0 q0 l0) (h1 : TextObj σ S 192 tb st.data 144 3 8 (rspOf st.data + BitVec.ofNat 64 752) q1 l1) (h2 : TextObj σ S 192 tb st.data 144 3 8 (reg st.data .rbx) q2 l2) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel ∧ retOf st1.data = Host.addrOf (k + 2933) ∧
      rspOf st1.data = rspOf st.data - 8#64 ∧
      EprintPre rt S σ tb (message (addrOf tpl118Label) (rspOf st.data + BitVec.ofNat 64 144) pieces118
        [refStringArg (rspOf st.data + BitVec.ofNat 64 1680) r0 q0 l0, stringArg (rspOf st.data + BitVec.ofNat 64 752) q1 l1, stringArg (reg st.data .rbx) q2 l2]) st1.data) st :=
  site_call' (ws := [(.ptr 0 (8 + 1680), refStringFmtLabel), (.ptr 0 (8 + 752), stringFmtLabel), (.reg .rbx, stringFmtLabel)]) hp w_mem188271 hpc h (by decide) (by decide +kernel)
    ((.cons ⟨(eval_ptr _ _ _ _).symm, rfl⟩ (.cons ⟨(eval_ptr _ _ _ _).symm, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil))))
    hT fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨h0.is, h0.foot⟩
      · exact ⟨h1.is, h1.foot⟩
      · exact ⟨h2.is, h2.foot⟩

/-- **The call of `__eprint` at line 188303 of `walk::<Mem>`**: from directive `2950`, `Site` for a frame of `176` bytes, the template and the arguments, the walk
reaches `__eprint` in `EprintPre`; the message is at `144` from RSP and the return is directive `2961`. -/
theorem mem188303_call {r0 q0 l0 q1 l1 : BitVec 64} (hp : NativeRustcX64.Placed ExecuteMem.code k) (hpc : st.pc = Host.addrOf (k + 2950)) (h : Site rt S σ tb 176 st.data)
    (hT : ConstAt σ S 176 tb st.data (addrOf tpl117Label) (fmtTemplate pieces117))
    (h0 : RefObj σ S 176 tb st.data 144 2 (rspOf st.data + BitVec.ofNat 64 1680) r0 q0 l0) (h1 : TextObj σ S 176 tb st.data 144 2 8 (rspOf st.data + BitVec.ofNat 64 464) q1 l1) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel ∧ retOf st1.data = Host.addrOf (k + 2961) ∧
      rspOf st1.data = rspOf st.data - 8#64 ∧
      EprintPre rt S σ tb (message (addrOf tpl117Label) (rspOf st.data + BitVec.ofNat 64 144) pieces117
        [refStringArg (rspOf st.data + BitVec.ofNat 64 1680) r0 q0 l0, stringArg (rspOf st.data + BitVec.ofNat 64 464) q1 l1]) st1.data) st :=
  site_call' (ws := [(.ptr 0 (8 + 1680), refStringFmtLabel), (.ptr 0 (8 + 464), stringFmtLabel)]) hp w_mem188303 hpc h (by decide) (by decide +kernel)
    ((.cons ⟨(eval_ptr _ _ _ _).symm, rfl⟩ (.cons ⟨(eval_ptr _ _ _ _).symm, rfl⟩ .nil)))
    hT fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨h0.is, h0.foot⟩
      · exact ⟨h1.is, h1.foot⟩

/-- **The call of `__eprint` at line 188333 of `walk::<Mem>`**: from directive `2976`, `Site` for a frame of `176` bytes, the template and the arguments, the walk
reaches `__eprint` in `EprintPre`; the message is at `144` from RSP and the return is directive `2987`. -/
theorem mem188333_call {r0 q0 l0 q1 l1 : BitVec 64} (hp : NativeRustcX64.Placed ExecuteMem.code k) (hpc : st.pc = Host.addrOf (k + 2976)) (h : Site rt S σ tb 176 st.data)
    (hT : ConstAt σ S 176 tb st.data (addrOf tpl120Label) (fmtTemplate pieces120))
    (h0 : RefObj σ S 176 tb st.data 144 2 (rspOf st.data + BitVec.ofNat 64 1680) r0 q0 l0) (h1 : TextObj σ S 176 tb st.data 144 2 8 (rspOf st.data + BitVec.ofNat 64 464) q1 l1) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel ∧ retOf st1.data = Host.addrOf (k + 2987) ∧
      rspOf st1.data = rspOf st.data - 8#64 ∧
      EprintPre rt S σ tb (message (addrOf tpl120Label) (rspOf st.data + BitVec.ofNat 64 144) pieces120
        [refStringArg (rspOf st.data + BitVec.ofNat 64 1680) r0 q0 l0, stringArg (rspOf st.data + BitVec.ofNat 64 464) q1 l1]) st1.data) st :=
  site_call' (ws := [(.ptr 0 (8 + 1680), refStringFmtLabel), (.ptr 0 (8 + 464), stringFmtLabel)]) hp w_mem188333 hpc h (by decide) (by decide +kernel)
    ((.cons ⟨(eval_ptr _ _ _ _).symm, rfl⟩ (.cons ⟨(eval_ptr _ _ _ _).symm, rfl⟩ .nil)))
    hT fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨h0.is, h0.foot⟩
      · exact ⟨h1.is, h1.foot⟩

/-- **The call of `__eprint` at line 212807 of `walk::<Segment>`**: from directive `1720`, `Site` for a frame of `208` bytes, the template and the arguments, the walk
reaches `__eprint` in `EprintPre`; the message is at `192` from RSP and the return is directive `1728`. -/
theorem seg212807_call {r0 q0 l0 : BitVec 64} (hp : NativeRustcX64.Placed SegmentsSegment.code k) (hpc : st.pc = Host.addrOf (k + 1720)) (h : Site rt S σ tb 208 st.data)
    (hT : ConstAt σ S 208 tb st.data (addrOf tpl116Label) (fmtTemplate pieces116))
    (h0 : RefObj σ S 208 tb st.data 192 1 (rspOf st.data + BitVec.ofNat 64 1936) r0 q0 l0) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel ∧ retOf st1.data = Host.addrOf (k + 1728) ∧
      rspOf st1.data = rspOf st.data - 8#64 ∧
      EprintPre rt S σ tb (message (addrOf tpl116Label) (rspOf st.data + BitVec.ofNat 64 192) pieces116
        [refStringArg (rspOf st.data + BitVec.ofNat 64 1936) r0 q0 l0]) st1.data) st :=
  site_call' (ws := [(.ptr 0 (8 + 1936), refStringFmtLabel)]) hp w_seg212807 hpc h (by decide) (by decide +kernel)
    ((.cons ⟨(eval_ptr _ _ _ _).symm, rfl⟩ .nil))
    hT fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      exact ⟨h0.is, h0.foot⟩

/-- **The call of `__eprint` at line 215099 of `walk::<Segment>`**: from directive `3891`, `Site` for a frame of `240` bytes, the template and the arguments, the walk
reaches `__eprint` in `EprintPre`; the message is at `192` from RSP and the return is directive `3904`. -/
theorem seg215099_call {r0 q0 l0 q1 l1 q2 l2 : BitVec 64} (hp : NativeRustcX64.Placed SegmentsSegment.code k) (hpc : st.pc = Host.addrOf (k + 3891)) (h : Site rt S σ tb 240 st.data)
    (hT : ConstAt σ S 240 tb st.data (addrOf tpl118Label) (fmtTemplate pieces118))
    (h0 : RefObj σ S 240 tb st.data 192 3 (rspOf st.data + BitVec.ofNat 64 1936) r0 q0 l0) (h1 : TextObj σ S 240 tb st.data 192 3 8 (rspOf st.data + BitVec.ofNat 64 848) q1 l1) (h2 : TextObj σ S 240 tb st.data 192 3 8 (reg st.data .rbx) q2 l2) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel ∧ retOf st1.data = Host.addrOf (k + 3904) ∧
      rspOf st1.data = rspOf st.data - 8#64 ∧
      EprintPre rt S σ tb (message (addrOf tpl118Label) (rspOf st.data + BitVec.ofNat 64 192) pieces118
        [refStringArg (rspOf st.data + BitVec.ofNat 64 1936) r0 q0 l0, stringArg (rspOf st.data + BitVec.ofNat 64 848) q1 l1, stringArg (reg st.data .rbx) q2 l2]) st1.data) st :=
  site_call' (ws := [(.ptr 0 (8 + 1936), refStringFmtLabel), (.ptr 0 (8 + 848), stringFmtLabel), (.reg .rbx, stringFmtLabel)]) hp w_seg215099 hpc h (by decide) (by decide +kernel)
    ((.cons ⟨(eval_ptr _ _ _ _).symm, rfl⟩ (.cons ⟨(eval_ptr _ _ _ _).symm, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil))))
    hT fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨h0.is, h0.foot⟩
      · exact ⟨h1.is, h1.foot⟩
      · exact ⟨h2.is, h2.foot⟩

/-- **The call of `__eprint` at line 215131 of `walk::<Segment>`**: from directive `3921`, `Site` for a frame of `224` bytes, the template and the arguments, the walk
reaches `__eprint` in `EprintPre`; the message is at `192` from RSP and the return is directive `3932`. -/
theorem seg215131_call {r0 q0 l0 q1 l1 : BitVec 64} (hp : NativeRustcX64.Placed SegmentsSegment.code k) (hpc : st.pc = Host.addrOf (k + 3921)) (h : Site rt S σ tb 224 st.data)
    (hT : ConstAt σ S 224 tb st.data (addrOf tpl117Label) (fmtTemplate pieces117))
    (h0 : RefObj σ S 224 tb st.data 192 2 (rspOf st.data + BitVec.ofNat 64 1936) r0 q0 l0) (h1 : TextObj σ S 224 tb st.data 192 2 8 (rspOf st.data + BitVec.ofNat 64 528) q1 l1) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel ∧ retOf st1.data = Host.addrOf (k + 3932) ∧
      rspOf st1.data = rspOf st.data - 8#64 ∧
      EprintPre rt S σ tb (message (addrOf tpl117Label) (rspOf st.data + BitVec.ofNat 64 192) pieces117
        [refStringArg (rspOf st.data + BitVec.ofNat 64 1936) r0 q0 l0, stringArg (rspOf st.data + BitVec.ofNat 64 528) q1 l1]) st1.data) st :=
  site_call' (ws := [(.ptr 0 (8 + 1936), refStringFmtLabel), (.ptr 0 (8 + 528), stringFmtLabel)]) hp w_seg215131 hpc h (by decide) (by decide +kernel)
    ((.cons ⟨(eval_ptr _ _ _ _).symm, rfl⟩ (.cons ⟨(eval_ptr _ _ _ _).symm, rfl⟩ .nil)))
    hT fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨h0.is, h0.foot⟩
      · exact ⟨h1.is, h1.foot⟩

/-- **The call of `__eprint` at line 215648 of `walk::<Segment>`**: from directive `4409`, `Site` for a frame of `224` bytes, the template and the arguments, the walk
reaches `__eprint` in `EprintPre`; the message is at `192` from RSP and the return is directive `4420`. -/
theorem seg215648_call {r0 q0 l0 q1 l1 : BitVec 64} (hp : NativeRustcX64.Placed SegmentsSegment.code k) (hpc : st.pc = Host.addrOf (k + 4409)) (h : Site rt S σ tb 224 st.data)
    (hT : ConstAt σ S 224 tb st.data (addrOf tpl120Label) (fmtTemplate pieces120))
    (h0 : RefObj σ S 224 tb st.data 192 2 (rspOf st.data + BitVec.ofNat 64 1936) r0 q0 l0) (h1 : TextObj σ S 224 tb st.data 192 2 8 (rspOf st.data + BitVec.ofNat 64 528) q1 l1) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel ∧ retOf st1.data = Host.addrOf (k + 4420) ∧
      rspOf st1.data = rspOf st.data - 8#64 ∧
      EprintPre rt S σ tb (message (addrOf tpl120Label) (rspOf st.data + BitVec.ofNat 64 192) pieces120
        [refStringArg (rspOf st.data + BitVec.ofNat 64 1936) r0 q0 l0, stringArg (rspOf st.data + BitVec.ofNat 64 528) q1 l1]) st1.data) st :=
  site_call' (ws := [(.ptr 0 (8 + 1936), refStringFmtLabel), (.ptr 0 (8 + 528), stringFmtLabel)]) hp w_seg215648 hpc h (by decide) (by decide +kernel)
    ((.cons ⟨(eval_ptr _ _ _ _).symm, rfl⟩ (.cons ⟨(eval_ptr _ _ _ _).symm, rfl⟩ .nil)))
    hT fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨h0.is, h0.foot⟩
      · exact ⟨h1.is, h1.foot⟩

section
variable {R : Retries rt} {S0 S1 Sa ke kf ks ka ki kg kd kr : Nat} {e : BitVec 64}

/-- The library's code and contracts that the messages need besides `EprintEnv`: `Formatter::pad`, `<String as Display>::fmt` and `<&String as Display>::fmt`. -/
structure DisplayCode (kg kd kr : Nat) : Prop where
  pad : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtPad.code kg
  string : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtString.code kd
  ref : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FmtRefString.code kr


/-- **The message at line 186475 of `walk::<Mem>`**: `__eprint` returns to directive `1212`, or it stops after a failed `write`. -/
theorem mem186475_message {r0 q0 l0 : BitVec 64} (K : EprintEnv rt Comes R.Lowers S S0 S1 Sa tb e ke kf ks ka ki) (D : DisplayCode kg kd kr)
    (hp : NativeRustcX64.Placed ExecuteMem.code k) (hpc : st.pc = Host.addrOf (k + 1204)) (h : Site rt S σ tb 160 st.data)
    (hT : ConstAt σ S 160 tb st.data (addrOf tpl116Label) (fmtTemplate pieces116))
    (h0 : RefObj σ S 160 tb st.data 144 1 (rspOf st.data + BitVec.ofNat 64 1680) r0 q0 l0) :
    Eventually (step1 Host.exe) (CallBack rt S σ tb e (Host.addrOf (k + 1212)) (rspOf st.data - 8#64)) st :=
  site_message K (h.shape (by decide) (by decide) (by decide) (by simp [fmtArgCount, pieces116])) (fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exacts [refString_argOk K.calls K.writer D.pad K.stack1 _ _ _ _ D.ref]) (mem186475_call hp hpc h hT h0)

/-- **The message at line 188271 of `walk::<Mem>`**: `__eprint` returns to directive `2933`, or it stops after a failed `write`. -/
theorem mem188271_message {r0 q0 l0 q1 l1 q2 l2 : BitVec 64} (K : EprintEnv rt Comes R.Lowers S S0 S1 Sa tb e ke kf ks ka ki) (D : DisplayCode kg kd kr)
    (hp : NativeRustcX64.Placed ExecuteMem.code k) (hpc : st.pc = Host.addrOf (k + 2920)) (h : Site rt S σ tb 192 st.data)
    (hT : ConstAt σ S 192 tb st.data (addrOf tpl118Label) (fmtTemplate pieces118))
    (h0 : RefObj σ S 192 tb st.data 144 3 (rspOf st.data + BitVec.ofNat 64 1680) r0 q0 l0) (h1 : TextObj σ S 192 tb st.data 144 3 8 (rspOf st.data + BitVec.ofNat 64 752) q1 l1) (h2 : TextObj σ S 192 tb st.data 144 3 8 (reg st.data .rbx) q2 l2) :
    Eventually (step1 Host.exe) (CallBack rt S σ tb e (Host.addrOf (k + 2933)) (rspOf st.data - 8#64)) st :=
  site_message K (h.shape (by decide) (by decide) (by decide) (by simp [fmtArgCount, pieces118])) (fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [refString_argOk K.calls K.writer D.pad K.stack1 _ _ _ _ D.ref, string_argOk K.calls K.writer D.pad K.stack1 _ _ _ D.string, string_argOk K.calls K.writer D.pad K.stack1 _ _ _ D.string]) (mem188271_call hp hpc h hT h0 h1 h2)

/-- **The message at line 188303 of `walk::<Mem>`**: `__eprint` returns to directive `2961`, or it stops after a failed `write`. -/
theorem mem188303_message {r0 q0 l0 q1 l1 : BitVec 64} (K : EprintEnv rt Comes R.Lowers S S0 S1 Sa tb e ke kf ks ka ki) (D : DisplayCode kg kd kr)
    (hp : NativeRustcX64.Placed ExecuteMem.code k) (hpc : st.pc = Host.addrOf (k + 2950)) (h : Site rt S σ tb 176 st.data)
    (hT : ConstAt σ S 176 tb st.data (addrOf tpl117Label) (fmtTemplate pieces117))
    (h0 : RefObj σ S 176 tb st.data 144 2 (rspOf st.data + BitVec.ofNat 64 1680) r0 q0 l0) (h1 : TextObj σ S 176 tb st.data 144 2 8 (rspOf st.data + BitVec.ofNat 64 464) q1 l1) :
    Eventually (step1 Host.exe) (CallBack rt S σ tb e (Host.addrOf (k + 2961)) (rspOf st.data - 8#64)) st :=
  site_message K (h.shape (by decide) (by decide) (by decide) (by simp [fmtArgCount, pieces117])) (fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [refString_argOk K.calls K.writer D.pad K.stack1 _ _ _ _ D.ref, string_argOk K.calls K.writer D.pad K.stack1 _ _ _ D.string]) (mem188303_call hp hpc h hT h0 h1)

/-- **The message at line 188333 of `walk::<Mem>`**: `__eprint` returns to directive `2987`, or it stops after a failed `write`. -/
theorem mem188333_message {r0 q0 l0 q1 l1 : BitVec 64} (K : EprintEnv rt Comes R.Lowers S S0 S1 Sa tb e ke kf ks ka ki) (D : DisplayCode kg kd kr)
    (hp : NativeRustcX64.Placed ExecuteMem.code k) (hpc : st.pc = Host.addrOf (k + 2976)) (h : Site rt S σ tb 176 st.data)
    (hT : ConstAt σ S 176 tb st.data (addrOf tpl120Label) (fmtTemplate pieces120))
    (h0 : RefObj σ S 176 tb st.data 144 2 (rspOf st.data + BitVec.ofNat 64 1680) r0 q0 l0) (h1 : TextObj σ S 176 tb st.data 144 2 8 (rspOf st.data + BitVec.ofNat 64 464) q1 l1) :
    Eventually (step1 Host.exe) (CallBack rt S σ tb e (Host.addrOf (k + 2987)) (rspOf st.data - 8#64)) st :=
  site_message K (h.shape (by decide) (by decide) (by decide) (by simp [fmtArgCount, pieces120])) (fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [refString_argOk K.calls K.writer D.pad K.stack1 _ _ _ _ D.ref, string_argOk K.calls K.writer D.pad K.stack1 _ _ _ D.string]) (mem188333_call hp hpc h hT h0 h1)

/-- **The message at line 212807 of `walk::<Segment>`**: `__eprint` returns to directive `1728`, or it stops after a failed `write`. -/
theorem seg212807_message {r0 q0 l0 : BitVec 64} (K : EprintEnv rt Comes R.Lowers S S0 S1 Sa tb e ke kf ks ka ki) (D : DisplayCode kg kd kr)
    (hp : NativeRustcX64.Placed SegmentsSegment.code k) (hpc : st.pc = Host.addrOf (k + 1720)) (h : Site rt S σ tb 208 st.data)
    (hT : ConstAt σ S 208 tb st.data (addrOf tpl116Label) (fmtTemplate pieces116))
    (h0 : RefObj σ S 208 tb st.data 192 1 (rspOf st.data + BitVec.ofNat 64 1936) r0 q0 l0) :
    Eventually (step1 Host.exe) (CallBack rt S σ tb e (Host.addrOf (k + 1728)) (rspOf st.data - 8#64)) st :=
  site_message K (h.shape (by decide) (by decide) (by decide) (by simp [fmtArgCount, pieces116])) (fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exacts [refString_argOk K.calls K.writer D.pad K.stack1 _ _ _ _ D.ref]) (seg212807_call hp hpc h hT h0)

/-- **The message at line 215099 of `walk::<Segment>`**: `__eprint` returns to directive `3904`, or it stops after a failed `write`. -/
theorem seg215099_message {r0 q0 l0 q1 l1 q2 l2 : BitVec 64} (K : EprintEnv rt Comes R.Lowers S S0 S1 Sa tb e ke kf ks ka ki) (D : DisplayCode kg kd kr)
    (hp : NativeRustcX64.Placed SegmentsSegment.code k) (hpc : st.pc = Host.addrOf (k + 3891)) (h : Site rt S σ tb 240 st.data)
    (hT : ConstAt σ S 240 tb st.data (addrOf tpl118Label) (fmtTemplate pieces118))
    (h0 : RefObj σ S 240 tb st.data 192 3 (rspOf st.data + BitVec.ofNat 64 1936) r0 q0 l0) (h1 : TextObj σ S 240 tb st.data 192 3 8 (rspOf st.data + BitVec.ofNat 64 848) q1 l1) (h2 : TextObj σ S 240 tb st.data 192 3 8 (reg st.data .rbx) q2 l2) :
    Eventually (step1 Host.exe) (CallBack rt S σ tb e (Host.addrOf (k + 3904)) (rspOf st.data - 8#64)) st :=
  site_message K (h.shape (by decide) (by decide) (by decide) (by simp [fmtArgCount, pieces118])) (fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [refString_argOk K.calls K.writer D.pad K.stack1 _ _ _ _ D.ref, string_argOk K.calls K.writer D.pad K.stack1 _ _ _ D.string, string_argOk K.calls K.writer D.pad K.stack1 _ _ _ D.string]) (seg215099_call hp hpc h hT h0 h1 h2)

/-- **The message at line 215131 of `walk::<Segment>`**: `__eprint` returns to directive `3932`, or it stops after a failed `write`. -/
theorem seg215131_message {r0 q0 l0 q1 l1 : BitVec 64} (K : EprintEnv rt Comes R.Lowers S S0 S1 Sa tb e ke kf ks ka ki) (D : DisplayCode kg kd kr)
    (hp : NativeRustcX64.Placed SegmentsSegment.code k) (hpc : st.pc = Host.addrOf (k + 3921)) (h : Site rt S σ tb 224 st.data)
    (hT : ConstAt σ S 224 tb st.data (addrOf tpl117Label) (fmtTemplate pieces117))
    (h0 : RefObj σ S 224 tb st.data 192 2 (rspOf st.data + BitVec.ofNat 64 1936) r0 q0 l0) (h1 : TextObj σ S 224 tb st.data 192 2 8 (rspOf st.data + BitVec.ofNat 64 528) q1 l1) :
    Eventually (step1 Host.exe) (CallBack rt S σ tb e (Host.addrOf (k + 3932)) (rspOf st.data - 8#64)) st :=
  site_message K (h.shape (by decide) (by decide) (by decide) (by simp [fmtArgCount, pieces117])) (fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [refString_argOk K.calls K.writer D.pad K.stack1 _ _ _ _ D.ref, string_argOk K.calls K.writer D.pad K.stack1 _ _ _ D.string]) (seg215131_call hp hpc h hT h0 h1)

/-- **The message at line 215648 of `walk::<Segment>`**: `__eprint` returns to directive `4420`, or it stops after a failed `write`. -/
theorem seg215648_message {r0 q0 l0 q1 l1 : BitVec 64} (K : EprintEnv rt Comes R.Lowers S S0 S1 Sa tb e ke kf ks ka ki) (D : DisplayCode kg kd kr)
    (hp : NativeRustcX64.Placed SegmentsSegment.code k) (hpc : st.pc = Host.addrOf (k + 4409)) (h : Site rt S σ tb 224 st.data)
    (hT : ConstAt σ S 224 tb st.data (addrOf tpl120Label) (fmtTemplate pieces120))
    (h0 : RefObj σ S 224 tb st.data 192 2 (rspOf st.data + BitVec.ofNat 64 1936) r0 q0 l0) (h1 : TextObj σ S 224 tb st.data 192 2 8 (rspOf st.data + BitVec.ofNat 64 528) q1 l1) :
    Eventually (step1 Host.exe) (CallBack rt S σ tb e (Host.addrOf (k + 4420)) (rspOf st.data - 8#64)) st :=
  site_message K (h.shape (by decide) (by decide) (by decide) (by simp [fmtArgCount, pieces120])) (fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [refString_argOk K.calls K.writer D.pad K.stack1 _ _ _ _ D.ref, string_argOk K.calls K.writer D.pad K.stack1 _ _ _ D.string]) (seg215648_call hp hpc h hT h0 h1)

end

end

#guard_axioms mem186475_call
#guard_axioms mem186475_message
#guard_axioms mem188271_call
#guard_axioms mem188271_message
#guard_axioms mem188303_call
#guard_axioms mem188303_message
#guard_axioms mem188333_call
#guard_axioms mem188333_message
#guard_axioms seg212807_call
#guard_axioms seg212807_message
#guard_axioms seg215099_call
#guard_axioms seg215099_message
#guard_axioms seg215131_call
#guard_axioms seg215131_message
#guard_axioms seg215648_call
#guard_axioms seg215648_message

end ProverAsm.Runtime.Eprint.ExecSites
