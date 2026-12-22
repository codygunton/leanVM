module

public import ProverX64V3Clmul.Pool.FinishCall.ExecTail
public import ProverX64V3Clmul.Pool.FinishCall.CntHead
public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverAsm.Statement.Runtime.Libc

/-!
# `finish`'s Keccak steps appended in `segments::run` (x86-64)

`steps.extend_from_slice(&o.2)` for each output (`L735` to `L739`): the `Vec<Lanes>` (200-byte
elements) at `sv` (the frame's word at `272`) grows, by `do_reserve_and_handle` when short of room,
and each output's lanes are copied in by `memcpy`.

`SCtx` is the loop's ghosts at its start (memory `d0`, the runtime at `σ0`, `steps` with header
`h0`, length `len0` and bytes `B0`; output `j`'s lanes at `ln j`, `nl j` of them). The bytes the
runtime may hand out during the loop are `Born` (the runtime's at the start, unmapped, or in
`steps`' block): every block `steps` gets is of them. Memory changes only in `Born`, `steps`'
header and the stack below the frame (`Chg`).

`steps_loop`: from output `j` at `L735` (`StepsAt`), to `L739` (`4613`) with every output's lanes
appended, or a stop.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Pool.Fixups (reg_of_keepsAll load_eval wordAt_of_write)

@[expose] public section

/-- Output `j`'s address. -/
abbrev outA (base : BitVec 64) (j : Nat) : BitVec 64 := base + BitVec.ofNat 64 (584 * j)

/-- The lanes of outputs `0` to `j - 1`. -/
def lanesLen (nl : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => lanesLen nl j + nl j

/-- Their bytes in `d0`. -/
def lanesBytes (d0 : DataMem) (ln : Nat → BitVec 64) (nl : Nat → Nat) : Nat → List UInt8
  | 0 => []
  | j + 1 => lanesBytes d0 ln nl j ++ NativeRustcX64.bytesOf d0 (ln j) (200 * nl j)

/-- The steps loop's ghosts, at its start. -/
structure SCtx where
  R : BitVec 64
  sv : BitVec 64
  base : BitVec 64
  L : Nat
  ln : Nat → BitVec 64
  nl : Nat → Nat
  σ0 : RtState
  h0 : VecHdr
  d0 : DataMem
  len0 : Nat
  B0 : List UInt8
  S : Nat
  Sr : Nat
  Sm : Nat

/-- The bytes the runtime may hand out: its at the start, unmapped, or `steps`' block. -/
def SCtx.Born (C : SCtx) (q : BitVec 64) : Prop :=
  C.σ0.own q ∨ (C.d0.get? q).isNone ∨ InRegions (C.h0.block 200) q

/-- The bytes the loop may change: `Born`, `steps`' header, the stack below the frame. -/
def SCtx.Chg (C : SCtx) (q : BitVec 64) : Prop :=
  C.Born q ∨ InRange C.sv 24 q ∨ wakeSt C.R C.S q

section
variable [Kraken.Labels]

/-- **What the loop takes** at its start. -/
structure SFix (rt : Runtime) (C : SCtx) : Prop where
  frame : FrameFit C.S C.R
  sr : C.Sr ≤ C.S
  sm : C.Sm ≤ C.S
  lowOk : ∀ q, stk C.R C.S q → ¬ C.Born q
  got : GotApart (C.R - BitVec.ofNat 64 (C.S + 8)) (C.S + 2456)
  wSv : WordAt C.d0 (C.R + 272#64) 8 C.sv.toNat
  wEnd : WordAt C.d0 (C.R + 104#64) 8 (outA C.base C.L).toNat
  o64 : 584 * C.L < 2 ^ 64
  outNw : C.base.toNat + 584 * C.L ≤ 2 ^ 64
  outOff : ∀ q, InRange C.base (584 * C.L) q → ¬ C.Chg q ∧ ¬ stk C.R C.S q
  outLn : ∀ j < C.L, WordAt C.d0 (outA C.base j + 568#64) 8 (C.ln j).toNat
  outNl : ∀ j < C.L, WordAt C.d0 (outA C.base j + 576#64) 8 (C.nl j)
  src : ∀ j < C.L, NoWrap (C.ln j) (200 * C.nl j) ∧
    ∀ q, InRange (C.ln j) (200 * C.nl j) q → ¬ C.Chg q ∧ ¬ stk C.R C.S q
  svNw : NoWrap C.sv 24
  svOff : ∀ q, InRange C.sv 24 q → ¬ C.Born q ∧ ¬ stk C.R C.S q
  svGot : GotApart C.sv 24
  B0len : C.B0.length = 200 * C.len0
  rt0 : RtAt rt C.σ0 C.d0
  stkM : ∀ q, stk C.R C.S q → (C.d0.get? q).isSome
  outM : Mapped C.d0 C.base (584 * C.L)
  srcM : ∀ j < C.L, Mapped C.d0 (C.ln j) (200 * C.nl j)

/-- **The loop's memory** with `steps` of length `len` holding `B`, the runtime at `σ`, `steps`'
header `h`: the runtime's state; the runtime owning only `Born` bytes; the live blocks of the start
but `steps`' still live; `steps`' header, its block live and `Born`, its bytes; memory kept, changed
only in `Chg`. -/
structure SMem (rt : Runtime) (C : SCtx) (len : Nat) (B : List UInt8) (σ : RtState) (h : VecHdr)
    (d : DataMem) : Prop where
  rt : RtAt rt σ d
  own : ∀ q, σ.own q → C.Born q
  live : ∀ b ∈ C.σ0.live, b ∉ C.h0.block 200 → b ∈ σ.live
  hdr : VecHdrAt d C.sv h len
  blk : BlocksLive σ d (h.block 200)
  cap63 : 200 * h.cap.toNat < 2 ^ 63
  born : ∀ q, InRegions (h.block 200) q → C.Born q
  bytes : BytesAt d h.ptr B
  blen : B.length ≤ 200 * h.cap.toNat
  kept : Kept C.d0 d
  same : SameOutside C.d0 d C.Chg

end

section
variable [Host]

/-- **At `L735` for output `j`**: RSP the frame, R15 the output, R13 `steps`' capacity, RBX its
length; the direction flag clear; the loop's memory. -/
def StepsAt (k : Nat) (rt : Runtime) (C : SCtx) (j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 4591) ∧ reg st.data .rsp = C.R ∧ reg st.data .r15 = outA C.base j ∧
    st.data.df = false ∧ ∃ σ h, reg st.data .r13 = h.cap ∧
      reg st.data .rbx = BitVec.ofNat 64 (C.len0 + lanesLen C.nl j) ∧
      SMem rt C (C.len0 + lanesLen C.nl j) (C.B0 ++ lanesBytes C.d0 C.ln C.nl j) σ h st.data.dmem

/-- **At `L739`** (`4613`), every output's lanes appended. -/
def StepsDone (k : Nat) (rt : Runtime) (C : SCtx) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 4613) ∧ reg st.data .rsp = C.R ∧ st.data.df = false ∧ ∃ σ h,
    SMem rt C (C.len0 + lanesLen C.nl C.L) (C.B0 ++ lanesBytes C.d0 C.ln C.nl C.L) σ h st.data.dmem

/-- **Inside output `j`'s step**, at `pc` (`4576` before the copy, `4584` after it), `steps`' bytes
`B`: R14 the lanes' count, R12 their address, RBX `steps`' length, R13 its capacity, at least the
length and the lanes. -/
def StepsMid (k pc : Nat) (rt : Runtime) (C : SCtx) (j : Nat) (B : List UInt8) (st : MachineState) :
    Prop :=
  st.pc = Host.addrOf (k + pc) ∧ reg st.data .rsp = C.R ∧ reg st.data .r15 = outA C.base j ∧
    st.data.df = false ∧ reg st.data .r14 = BitVec.ofNat 64 (C.nl j) ∧ reg st.data .r12 = C.ln j ∧
    reg st.data .rbx = BitVec.ofNat 64 (C.len0 + lanesLen C.nl j) ∧ ∃ σ h, reg st.data .r13 = h.cap ∧
      C.len0 + lanesLen C.nl (j + 1) ≤ h.cap.toNat ∧ SMem rt C (C.len0 + lanesLen C.nl j) B σ h st.data.dmem

end

end

public section

/-! ## Lengths and bytes -/

theorem lanesBytes_length (d0 : DataMem) (ln : Nat → BitVec 64) (nl : Nat → Nat) :
    ∀ j, (lanesBytes d0 ln nl j).length = 200 * lanesLen nl j
  | 0 => rfl
  | j + 1 => by
    simp only [lanesBytes, lanesLen, List.length_append, lanesBytes_length d0 ln nl j,
      NativeRustcX64.bytesOf, List.length_map, List.length_range]
    ring

theorem bytesAt_append {d : DataMem} {a : BitVec 64} {B B' : List UInt8} (h1 : BytesAt d a B)
    (h2 : BytesAt d (a + BitVec.ofNat 64 B.length) B') : BytesAt d a (B ++ B') := by
  intro i hi
  by_cases hb : i < B.length
  · rw [List.getElem_append_left hb]; exact h1 i hb
  · rw [List.getElem_append_right (by omega)]
    have := h2 (i - B.length) (by simp only [List.length_append] at hi; omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show B.length + (i - B.length) = i by omega] at this

theorem bytesAt_prefix {d : DataMem} {a : BitVec 64} {B B' : List UInt8} (h : BytesAt d a (B ++ B')) :
    BytesAt d a B := fun i hi ↦ by
  have := h i (by simp only [List.length_append]; omega)
  rwa [List.getElem_append_left hi] at this

/-- Output `a`'s address is output `b`'s only for `a = b`, below `L`. -/
theorem outA_inj {base : BitVec 64} {L a b : Nat} (hL : 584 * L < 2 ^ 64) (ha : a ≤ L) (hb : b ≤ L)
    (h : outA base a = outA base b) : a = b := by
  have h1 : BitVec.ofNat 64 (584 * a) = BitVec.ofNat 64 (584 * b) := by
    have := congrArg (· - base) h
    simp only [outA] at this
    rwa [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.add_comm base, BitVec.add_sub_cancel] at this
  have ha' : 584 * a < 2 ^ 64 := by omega
  have hb' : 584 * b < 2 ^ 64 := by omega
  have h2 := congrArg BitVec.toNat h1
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h2
  omega

theorem outA_succ (base : BitVec 64) (j : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 584) (outA base j) = outA base (j + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [outA, outA, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2


/-! ## The loop's memory -/

theorem memcpy_sym : ("memcpy" : Label) ∈ runtimeSyms := by simp [runtimeSyms]

section
variable [Kraken.Labels] {rt : Runtime} {C : SCtx}

/-- A frame word off the stack below it survives the loop. -/
theorem SMem.frame (h : SFix rt C) {len : Nat} {B : List UInt8} {σ : RtState} {hh : VecHdr}
    {d : DataMem} (hs : SMem rt C len B σ hh d) {o n v : Nat} (ho : o + n ≤ 2448) (hn : 0 < n)
    (hw : WordAt C.d0 (C.R + BitVec.ofNat 64 o) n v) : WordAt d (C.R + BitVec.ofNat 64 o) n v := by
  have hF := h.frame
  refine hw.of_agree fun i hi ↦ hs.same _ fun hc ↦ ?_
  have hq := inRange_add (a := C.R + BitVec.ofNat 64 o) (show n < 2 ^ 64 by omega) hi
  have hstk : stk C.R C.S (C.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := hF.win_stk ho hn hq
  rcases hc with hc | hc | hc
  · exact h.lowOk _ hstk hc
  · exact (h.svOff _ hc).2 hstk
  · rw [add_ofNat_add_ofNat] at hc
    exact not_wakeSt_off hF le_rfl (by omega) hc

omit [Kraken.Labels] in
/-- The header's bytes below `16` are not its length word's. -/
theorem hdr_lo {sv : BitVec 64} (hnw : NoWrap sv 24) {i : Nat} (hi : i < 16) :
    ¬ InRange (sv + 16#64) 8 (sv + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw
  have e16 : (sv + 16#64).toNat = sv.toNat + 16 := toNat_add_ofNat _ _ (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e16]; omega), e16, toNat_add_ofNat _ _ (by omega)]
  omega

omit [Kraken.Labels] in
theorem hdr_sub {sv q : BitVec 64} (h : InRange (sv + 16#64) 8 q) : InRange sv 24 q :=
  inRange_sub (m := 16) h (by decide) (by decide)

/-- A byte of `steps`' bytes is in its block. -/
theorem SMem.inBlock {len : Nat} {B : List UInt8} {σ : RtState} {hh : VecHdr} {d : DataMem}
    (hs : SMem rt C len B σ hh d) {i : Nat} (hi : i < B.length) :
    InRegions (hh.block 200) (hh.ptr + BitVec.ofNat 64 i) := by
  have hb := hs.blen
  have h63 := hs.cap63
  have hc : hh.cap ≠ 0 := fun h0 ↦ by
    have : hh.cap.toNat = 0 := by rw [h0]; rfl
    omega
  refine ⟨(hh.ptr, 200 * hh.cap.toNat), by unfold VecHdr.block; rw [ite_eq_right hc]; simp, ?_⟩
  exact inRange_add (by omega) (by omega)

/-- The walks' environment at `steps`' header (region 1) and `memcpy`'s GOT slot (region 2). -/
abbrev hsEnv (C : SCtx) (m : MachineData) (ret : BitVec 64) : Env :=
  renv C.R m [(C.sv, 24), (gotAddr "memcpy", 8)] [2] (fun _ ↦ 0) ret

theorem hs_wf (h : SFix rt C) {len : Nat} {B : List UInt8} {σ : RtState} {hh : VecHdr}
    {m : MachineData} (hs : SMem rt C len B σ hh m.dmem) (ret : BitVec 64) : (hsEnv C m ret).WF := by
  have hF := h.frame
  have hg := hs.rt.2.2.1 "memcpy" memcpy_sym
  refine Env.wf_of ⟨⟨fun i hi ↦ hs.kept _ (h.stkM _ (hF.frame_stk hi)), hF.noWrap⟩,
    ⟨ProverX64V3Clmul.Trace.mapped_append (n' := 8) (ProverX64V3Clmul.Trace.mapped16 hs.hdr.1.1 hs.hdr.2.1.1) hs.hdr.2.2.1.1, h.svNw⟩,
    ⟨hg.1.1, hg.2.1⟩, trivial⟩ ?_
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hF.apart (show 0 < 24 by decide) fun i hi ↦ (h.svOff _ (inRange_add (by decide) hi)).2
    · exact hF.apart (show 0 < 8 by decide) fun i hi ↦ h.got "memcpy" memcpy_sym i hi
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ProverX64V3Clmul.Trace.apart_of_not_inRange (show 0 < 24 by decide) (show 0 < 8 by decide)
      fun i hi hin ↦ h.svGot "memcpy" memcpy_sym i hi hin

theorem hs_match (h : SFix rt C) {len : Nat} {B : List UInt8} {σ : RtState} {hh : VecHdr}
    {m : MachineData} (hs : SMem rt C len B σ hh m.dmem) (hrsp : reg m .rsp = C.R) (ret : BitVec 64) :
    Match (hsEnv C m ret) tailHS m := by
  have hw : WordAt m.dmem (C.R + BitVec.ofNat 64 272) 8 C.sv.toNat :=
    hs.frame h (by decide) (by decide) h.wSv
  have hal : (Sym.load 0 280 8).eval (hsEnv C m ret) = (hsEnv C m ret).base 1 + BitVec.ofInt 64 0 := by
    show (Sym.load 0 (272 + 8) 8).eval _ = _
    rw [renv_word hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact (BitVec.add_zero _).symm
  have hb := match_ofMachine_ro (m := m) (regions := [(C.R - 8#64, 2456), (C.sv, 24), (gotAddr "memcpy", 8)])
    (vars := fun _ ↦ 0) (ret := ret) (ro := [2]) (sregions := [2456, 24, 8])
    (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
    (aliases := [(.load 0 280 8, 1, 0), (.label "memcpy@GOTPCREL", 2, 0)])
    ⟨rfl, rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, trivial⟩ trivial trivial ⟨hal, (BitVec.add_zero _).symm, trivial⟩
  refine hb.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "memcpy") fun i hi ↦ ?_
  show m.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 (0 + i)) =
    some (Sym.byteOf (Kraken.Labels.label! "memcpy").toBitVec i)
  rw [Nat.zero_add, ((hs.rt.2.2.1 "memcpy" memcpy_sym).1.byte hi), Sym.byteOf, Nat.pow_mul]

end

/-! ## The loop's end of a step -/

section
variable [Host] {k : Nat} {rt : Runtime} {C : SCtx}

omit [Host] in
theorem lanesLen_succ (nl : Nat → Nat) (j : Nat) : lanesLen nl (j + 1) = lanesLen nl j + nl j := rfl

/-- **The end of output `j`'s step** (`L734`, `4584`): `steps`' length becomes `len + n`; on to the
next output (`L735`) or past the last (`L739`). -/
theorem mid_next (hp : Placed code k) (h : SFix rt C) {j : Nat} (hj : j < C.L) {st : MachineState}
    (hm : StepsMid k 4584 rt C j (C.B0 ++ lanesBytes C.d0 C.ln C.nl (j + 1)) st) :
    Eventually (step1 Host.exe) (fun st' ↦ (j + 1 = C.L ∧ StepsDone k rt C st') ∨
      (j + 1 < C.L ∧ StepsAt k rt C (j + 1) st')) st := by
  obtain ⟨hpc, hrsp, hr15, hdf, hr14, hr12, hrbx, σ, hh, hr13, hcap, hs⟩ := hm
  have hF := h.frame
  have hsvnw := h.svNw
  unfold NoWrap at hsvnw
  have hwf := (hs_wf h hs 0).toWFRo
  have hmt := hs_match h hs hrsp 0
  obtain ⟨hsp, hbx, hr15', hmem, hk⟩ := tM_S
  have hEnd : WordAt st.data.dmem (C.R + BitVec.ofNat 64 104) 8 (outA C.base C.L).toNat :=
    hs.frame h (by decide) (by decide) h.wEnd
  have c_last : cLastO.eval (hsEnv C st.data 0) = decide (j + 1 = C.L) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 584) (reg st.data .r15))
      ((Sym.load 0 (104 + 8) 8).eval _) = _
    rw [hr15, outA_succ, renv_word hEnd, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact ⟨outA_inj h.o64 (by omega) le_rfl, fun e ↦ e ▸ rfl⟩
  have hcap64 := hh.cap.isLt
  have hlen' : C.len0 + lanesLen C.nl (j + 1) < 2 ^ 64 := by omega
  -- After the walk: the length word written, memory else as it was.
  have post : ∀ {m : MachineData}, Match (hsEnv C st.data 0) tM.S0 m →
      reg m .rbx = BitVec.ofNat 64 (C.len0 + lanesLen C.nl (j + 1)) ∧ reg m .r13 = hh.cap ∧
      reg m .r15 = outA C.base (j + 1) ∧ reg m .rsp = C.R ∧ m.df = false ∧
      SMem rt C (C.len0 + lanesLen C.nl (j + 1)) (C.B0 ++ lanesBytes C.d0 C.ln C.nl (j + 1)) σ hh m.dmem := by
    intro m hm2
    have hv : (Sym.bin .add .W64 (.reg .r14) (.reg .rbx)).eval (hsEnv C st.data 0) =
        BitVec.ofNat 64 (C.len0 + lanesLen C.nl (j + 1)) := by
      show BinOp.apply .add .W64 (reg st.data .r14) (reg st.data .rbx) = _
      rw [hr14, hrbx, ProverX64V3Clmul.Trace.add_ofNat_apply, lanesLen_succ]
      congr 1
      omega
    have hd : SameOutside st.data.dmem m.dmem (InRange (C.sv + 16#64) 8) := fun q hq ↦
      hm2.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ by
        rw [hmem, List.mem_singleton] at hw
        subst hw
        simp only [Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        have e16 : (C.sv + 16#64).toNat = C.sv.toNat + 16 := toNat_add_ofNat _ _ (by omega)
        exact hq ((ProverX64V3Clmul.Runtime.inRange_iff (by rw [e16]; omega)).mpr ⟨by rw [e16]; exact h1, by rw [e16]; exact h2⟩)
    have hlw : WordAt m.dmem (C.sv + 16#64) 8 (C.len0 + lanesLen C.nl (j + 1)) :=
      wordAt_of_write hm2 (r := 1) (off := 16) (n := 8) rfl (by decide)
        (fun i hi ↦ by rw [hmem]; interval_cases i <;> decide) hv (by omega) (by decide)
    have hk2 : Kept st.data.dmem m.dmem := hm2.kept_ro hwf
    have hnot : ∀ q, InRange (C.sv + 16#64) 8 q → ¬ C.Born q := fun q hq ↦ (h.svOff q (hdr_sub hq)).1
    refine ⟨(hm2.regs .rbx _ hbx).trans hv, ?_, ?_, ?_, hm2.df.trans hdf, ?_⟩
    · exact (reg_of_keepsAll (fun r v h ↦ hm2.regs r v h) hk (by simp)).trans hr13
    · refine (hm2.regs .r15 _ hr15').trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 584) (reg st.data .r15) = _
      rw [hr15, outA_succ]
    · exact (hm2.regs .rsp _ hsp).trans ((renv_rsp hrsp).symm.trans hrsp)
    refine ⟨RtAt.of_same hs.rt hk2 hd (fun q hq ho ↦ hnot q hq (hs.own q ho))
        (fun l hl i hi hq ↦ h.svGot l hl i hi (hdr_sub hq)), hs.own, hs.live,
      ⟨hs.hdr.1.of_agree fun i hi ↦ hd _ (hdr_lo h.svNw (by omega)),
        hs.hdr.2.1.of_agree fun i hi ↦ by
          have e : C.sv + 8#64 + BitVec.ofNat 64 i = C.sv + BitVec.ofNat 64 (8 + i) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [e]
          exact hd _ (hdr_lo h.svNw (show 8 + i < 16 by omega)),
        hlw, hcap⟩,
      fun b hb ↦ ⟨(hs.blk b hb).1, fun i hi ↦ hk2 _ ((hs.blk b hb).2.1 i hi), (hs.blk b hb).2.2⟩,
      hs.cap63, hs.born, fun i hi ↦ ?_, hs.blen, fun q hq ↦ hk2 q (hs.kept q hq), fun q hq ↦ ?_⟩
    · rw [hd _ fun hin ↦ hnot _ hin (hs.born _ (hs.inBlock hi))]
      exact hs.bytes i hi
    · rw [hd q fun hin ↦ hq (.inr (.inl (hdr_sub hin)))]
      exact hs.same q hq
  refine walk_then hp tM_eq hwf ⟨trivial, trivial, trivial⟩ hpc hmt ⟨?_, ?_, trivial⟩
  · rintro st2 ⟨hm2, ⟨hc, -⟩, hpc2⟩
    rw [c_last] at hc
    obtain ⟨-, -, -, h4, h5, h6⟩ := post hm2
    exact .done _ (.inl ⟨of_decide_eq_true hc, hpc2, h4, h5, σ, hh,
      by rw [← of_decide_eq_true hc]; exact h6⟩)
  · rintro st2 ⟨hm2, ⟨hc, -⟩, hpc2⟩
    rw [c_last] at hc
    have hne := of_decide_eq_false hc
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := post hm2
    exact .done _ (.inr ⟨by omega, hpc2, h4, h3, h5, σ, hh, h2, h1, h6⟩)

end

/-! ## The copy -/

theorem wakeSt_mono {S S' : Nat} {R q : BitVec 64} (hF : FrameFit S R) (h : S' ≤ S) (hq : wakeSt R S' q) :
    wakeSt R S q := by
  have e1 := hF.wakeSt_toNat h
  have e2 := hF.wakeSt_toNat le_rfl
  have := hF.lo
  have := hF.hi
  unfold wakeSt at *
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega)] at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega)]
  omega

/-- Bytes `[a, a + n)` of a block `[b, b + N)` with `a = b + o`, `o + n ≤ N`. -/
theorem inRange_of_sub {b q : BitVec 64} {N o n : Nat} (hN : N < 2 ^ 64) (hon : o + n ≤ N)
    (h : InRange (b + BitVec.ofNat 64 o) n q) : InRange b N q :=
  inRange_sub h hon hN

/-- A byte below offset `o` of a block is not in `[b + o, b + o + n)`. -/
theorem not_inRange_below {b : BitVec 64} {N o n i : Nat} (hnw : b.toNat + N ≤ 2 ^ 64) (hon : o + n ≤ N)
    (hn : 0 < n) (hi : i < o) : ¬ InRange (b + BitVec.ofNat 64 o) n (b + BitVec.ofNat 64 i) := by
  have e1 : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1, toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {C : SCtx}

/-- **Output `j`'s lanes copied** (`L733`, `4576`, to `L734`, `4584`): `memcpy` appends them to
`steps`' bytes. -/
theorem mid_copy (hp : Placed code k) (h : SFix rt C) (hcpy : MemcpySpec C.Sm) {j : Nat} (hj : j < C.L)
    (hn0 : 0 < C.nl j) {st : MachineState} (hm : StepsMid k 4576 rt C j (C.B0 ++ lanesBytes C.d0 C.ln C.nl j) st) :
    Eventually (step1 Host.exe) (StepsMid k 4584 rt C j (C.B0 ++ lanesBytes C.d0 C.ln C.nl (j + 1))) st := by
  obtain ⟨hpc, hrsp, hr15, hdf, hr14, hr12, hrbx, σ, hh, hr13, hcap, hs⟩ := hm
  have hF := h.frame
  have hfb := hF.fb
  have hlo := hF.lo
  have hhi := hF.hi
  set len := C.len0 + lanesLen C.nl j with hlen
  set n := C.nl j
  set B := C.B0 ++ lanesBytes C.d0 C.ln C.nl j
  have hBl : B.length = 200 * len := by
    simp only [B, List.length_append, lanesBytes_length, h.B0len, hlen]; ring
  have hcap' : len + n ≤ hh.cap.toNat := by rw [lanesLen_succ] at hcap; omega
  have h63 := hs.cap63
  -- The block: live, mapped, not the runtime's.
  have hc0 : 0 < n → hh.cap ≠ 0 := fun hn h0 ↦ by
    have : hh.cap.toNat = 0 := by rw [h0]; rfl
    omega
  have hblk : 0 < n → (hh.ptr, 200 * hh.cap.toNat) ∈ hh.block 200 := fun hn ↦ by
    unfold VecHdr.block; rw [ite_eq_right (hc0 hn)]; simp
  set ret : BitVec 64 := (Host.addrOf (k + 4584)).toBitVec
  have hwf := (hs_wf h hs ret).toWFRo
  have hmt := hs_match h hs hrsp ret
  obtain ⟨hsp0, hdi0, hsi0, hdx0, hmem0, hk0⟩ := tY_S
  refine walk_then hp tY_eq hwf (by walk_ret) hpc hmt ⟨?_, trivial⟩
  rintro st1 ⟨hm1, -, hpc1⟩
  have hk01 : Kept st.data.dmem st1.data.dmem := hm1.kept_ro hwf
  have hrsp1 : rspOf st1.data = C.R - 8#64 := (hm1.regs .rsp _ hsp0).trans (BitVec.add_zero _)
  -- The walk wrote the return slot only.
  have hso1 : SameOutside st.data.dmem st1.data.dmem (InRange (C.R - 8#64) 8) := fun q hq ↦
    hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ by
      rw [hmem0, List.mem_singleton] at hw
      subst hw
      simp only [Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact hq ((ProverX64V3Clmul.Runtime.inRange_iff (by rw [hfb]; omega)).mpr ⟨by omega, by omega⟩)
  have hptrv : (Sym.load 1 8 8).eval (hsEnv C st.data ret) = hh.ptr := by
    have hw : WordAt (hsEnv C st.data ret).mem0 ((hsEnv C st.data ret).base 1 + BitVec.ofNat 64 8) 8
        hh.ptr.toNat := hs.hdr.2.1
    rw [load_eval hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hdst : reg st1.data .rdi = hh.ptr + BitVec.ofNat 64 (200 * len) := by
    refine (hm1.regs .rdi _ hdi0).trans ?_
    show BinOp.apply .add .W64 ((Sym.load 1 8 8).eval _) (BinOp.apply .mul .W64 (reg st.data .rbx)
      (BitVec.ofNat 64 200)) = _
    rw [hptrv, hrbx, ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hsrc : reg st1.data .rsi = C.ln j := (hm1.regs .rsi _ hsi0).trans hr12
  have hn : reg st1.data .rdx = BitVec.ofNat 64 (200 * n) := by
    refine (hm1.regs .rdx _ hdx0).trans ?_
    show BinOp.apply .mul .W64 (reg st.data .r14) (BitVec.ofNat 64 200) = _
    rw [hr14, ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm]
  have hn64 : 200 * n < 2 ^ 64 := by omega
  have hnT : (reg st1.data .rdx).toNat = 200 * n := by
    rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  set dst := hh.ptr + BitVec.ofNat 64 (200 * len)
  -- The destination is in the block, the block's bytes `Born` and the runtime's not.
  have hdIn : ∀ q, InRange dst (200 * n) q → InRegions (hh.block 200) q ∧ q.toNat < 2 ^ 64 := by
    intro q hq
    have hn0 : 0 < n := by unfold InRange at hq; omega
    exact ⟨⟨_, hblk hn0, inRange_of_sub (by omega) (by omega) hq⟩, q.isLt⟩
  have hblkLive : ∀ b ∈ hh.block 200, b ∈ σ.live ∧ Mapped st.data.dmem b.1 b.2 ∧ NoWrap b.1 b.2 := hs.blk
  have hdBorn : ∀ q, InRange dst (200 * n) q → C.Born q := fun q hq ↦ hs.born q (hdIn q hq).1
  have hdOwn : ∀ q, InRange dst (200 * n) q → ¬ σ.own q := by
    intro q hq
    obtain ⟨b, hb, hin⟩ := (hdIn q hq).1
    have := hs.rt.2.1.1 b (hblkLive b hb).1 _ hin
    rwa [ProverX64V3Clmul.Runtime.addr_of_sub'] at this
  have hdGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange dst (200 * n) (gotAddr l + BitVec.ofNat 64 i) := by
    intro l hl i hi hq
    obtain ⟨b, hb, hin⟩ := (hdIn _ hq).1
    exact hs.rt.2.2.2.1 b (hblkLive b hb).1 l hl i hi hin
  have hsrcOff : ∀ q, InRange (C.ln j) (200 * n) q → ¬ C.Chg q ∧ ¬ stk C.R C.S q := (h.src j hj).2
  have hstkB : ∀ q, stk C.R C.S q → ¬ C.Born q := h.lowOk
  have hretStk : ∀ q, InRange (C.R - 8#64) 8 q → stk C.R C.S q := fun q hq ↦
    wakeSt_stk hF le_rfl (wakeSt_of_ret hF le_rfl hq)
  -- `memcpy`'s precondition.
  have hblkNw : 0 < n → hh.ptr.toNat + 200 * hh.cap.toNat ≤ 2 ^ 64 := fun hn0 ↦ (hblkLive _ (hblk hn0)).2.2
  have hblkM : 0 < n → Mapped st.data.dmem hh.ptr (200 * hh.cap.toNat) := fun hn0 ↦ (hblkLive _ (hblk hn0)).2.1
  have hstOk : ∀ {Sx : Nat}, Sx ≤ C.S → StackOk st1.data Sx := by
    intro Sx hsx
    refine ⟨by rw [hrsp1, hfb]; omega, by rw [hrsp1, hfb]; omega, fun i hi ↦ ?_⟩
    rw [hrsp1]
    have hq : stk C.R C.S (C.R - 8#64 - BitVec.ofNat 64 Sx + BitVec.ofNat 64 i) :=
      wakeSt_stk hF hsx (inRange_add (by omega) hi)
    exact hk01 _ (hs.kept _ (h.stkM _ hq))
  have hbn := hblkNw hn0
  have hpre : MemcpyPre st1.data ∧ StackOk st1.data C.Sm ∧ st1.data.df = false := by
    refine ⟨⟨hstOk (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩, hstOk h.sm, hm1.df.trans hdf⟩
    · rw [hdst, hnT]
      intro i hi
      have := hk01 _ (hblkM hn0 (200 * len + i) (by omega))
      rwa [← add_ofNat_add_ofNat] at this
    · rw [hsrc, hnT]
      exact fun i hi ↦ hk01 _ (hs.kept _ (h.srcM j hj i hi))
    · rw [hdst, hnT]
      unfold NoWrap
      rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hsrc, hnT]; exact (h.src j hj).1
    · rw [hdst, hsrc, hnT]
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange (by omega) (by omega) fun i hi hin ↦
        (hsrcOff _ (inRange_add (by omega) hi)).1 (.inl (hdBorn _ hin))
    · rw [hdst, hnT, hrsp1]
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange (by omega) (by decide) fun i hi hin ↦
        hstkB _ (hretStk _ (inRange_add (by decide) hi)) (hdBorn _ hin)
  refine call_leaf (env := hsEnv C st.data ret) hpc1 hcpy hpre fun st2 hpc2 hrsp2 ⟨⟨⟨d, hpost, hsc⟩, hk12⟩, hdf2⟩ ↦ ?_
  obtain ⟨-, hbytes, hsoD, hsv⟩ := hpost
  rw [hdst, hsrc, hnT] at hbytes
  rw [hdst, hnT] at hsoD
  -- Memory after the call.
  have hrsp2' : reg st2.data .rsp = C.R := by
    show rspOf st2.data = C.R
    rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
  let W : BitVec 64 → Prop := fun q ↦ InRange (C.R - 8#64) 8 q ∨ InRange dst (200 * n) q ∨
    scratch st1.data C.Sm q
  have hWstk : ∀ q, InRange (C.R - 8#64) 8 q ∨ scratch st1.data C.Sm q → wakeSt C.R C.S q := by
    rintro q (hq | hq)
    · exact wakeSt_of_ret hF le_rfl hq
    · unfold scratch at hq; rw [hrsp1] at hq
      exact wakeSt_mono hF h.sm (wakeSt_of_scratch hq)
  have hso : SameOutside st.data.dmem st2.data.dmem W := fun q hq ↦ by
    simp only [W, not_or] at hq
    rw [hsc q hq.2.2, hsoD q hq.2.1, hso1 q hq.1]
  have hk2 : Kept st.data.dmem st2.data.dmem := fun q hq ↦ hk12 q (hk01 q hq)
  have hWchg : ∀ q, W q → C.Chg q := by
    rintro q (hq | hq | hq)
    · exact .inr (.inr (hWstk q (.inl hq)))
    · exact .inl (hdBorn q hq)
    · exact .inr (.inr (hWstk q (.inr hq)))
  have hWown : ∀ q, W q → ¬ σ.own q := by
    rintro q (hq | hq | hq) ho
    · exact hstkB q (hretStk q hq) (hs.own q ho)
    · exact hdOwn q hq ho
    · exact hstkB q (wakeSt_stk hF le_rfl (hWstk q (.inr hq))) (hs.own q ho)
  have hWgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i) := by
    rintro l hl i hi (hq | hq | hq)
    · exact h.got l hl i hi (hretStk _ hq)
    · exact hdGot l hl i hi hq
    · exact h.got l hl i hi (wakeSt_stk hF le_rfl (hWstk _ (.inr hq)))
  -- The lanes' bytes, as at the loop's start.
  have hsrcEq : NativeRustcX64.bytesOf st1.data.dmem (C.ln j) (200 * n) =
      NativeRustcX64.bytesOf C.d0 (C.ln j) (200 * n) := by
    simp only [NativeRustcX64.bytesOf]
    refine List.map_congr_left fun i hi ↦ ?_
    rw [List.mem_range] at hi
    have hq := inRange_add (a := C.ln j) (show 200 * n < 2 ^ 64 by omega) hi
    rw [hso1 _ fun h' ↦ (hsrcOff _ hq).2 (hretStk _ h'), hs.same _ (hsrcOff _ hq).1]
  have hregs : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st2.data r = reg st.data r := by
    intro r hr
    have hcs : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact (hsv.1 r hcs).trans (reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hk0 hr)
  refine .done _ ⟨hpc2, hrsp2', (hregs .r15 (by simp)).trans hr15, hdf2, (hregs .r14 (by simp)).trans hr14,
    (hregs .r12 (by simp)).trans hr12, (hregs .rbx (by simp)).trans hrbx, σ, hh,
    (hregs .r13 (by simp)).trans hr13, hcap, ?_⟩
  have hsvW : ∀ q, InRange C.sv 24 q → ¬ W q := by
    rintro q hq (hw | hw | hw)
    · exact (h.svOff q hq).2 (hretStk q hw)
    · exact (h.svOff q hq).1 (hdBorn q hw)
    · exact (h.svOff q hq).2 (wakeSt_stk hF le_rfl (hWstk q (.inr hw)))
  have hbW : ∀ q, InRegions (hh.block 200) q → ¬ InRange (C.R - 8#64) 8 q ∧ ¬ scratch st1.data C.Sm q :=
    fun q hq ↦ ⟨fun hw ↦ hstkB q (hretStk q hw) (hs.born q hq),
      fun hw ↦ hstkB q (wakeSt_stk hF le_rfl (hWstk q (.inr hw))) (hs.born q hq)⟩
  have hB' : C.B0 ++ lanesBytes C.d0 C.ln C.nl (j + 1) =
      B ++ NativeRustcX64.bytesOf C.d0 (C.ln j) (200 * n) := by
    rw [lanesBytes, ← List.append_assoc]
  refine ⟨RtAt.of_same hs.rt hk2 hso hWown hWgot, hs.own, hs.live,
    ⟨hs.hdr.1.of_agree fun i hi ↦ hso _ (hsvW _ (inRange_add (by decide) (by omega))),
      hs.hdr.2.1.of_agree fun i hi ↦ hso _ (hsvW _ (inRange_sub (m := 8)
        (inRange_add (a := C.sv + 8#64) (by decide) hi) (by decide) (by decide))),
      hs.hdr.2.2.1.of_agree fun i hi ↦ hso _ (hsvW _ (inRange_sub (m := 16)
        (inRange_add (a := C.sv + 16#64) (by decide) hi) (by decide) (by decide))), hs.hdr.2.2.2⟩,
    fun b hb ↦ ⟨(hs.blk b hb).1, fun i hi ↦ hk2 _ ((hs.blk b hb).2.1 i hi), (hs.blk b hb).2.2⟩,
    hs.cap63, hs.born, ?_, ?_, fun q hq ↦ hk2 q (hs.kept q hq), fun q hq ↦ ?_⟩
  · rw [hB']
    refine bytesAt_append (fun i hi ↦ ?_) ?_
    · have hin := hs.inBlock hi
      rw [hso _ ?_]
      · exact hs.bytes i hi
      rintro (hw | hw | hw)
      · exact (hbW _ hin).1 hw
      · exact not_inRange_below hbn (show 200 * len + 200 * n ≤ 200 * hh.cap.toNat by omega)
          (by omega) (show i < 200 * len by omega) hw
      · exact (hbW _ hin).2 hw
    · rw [hBl, ← hsrcEq]
      intro i hi
      have hd := hbytes i hi
      have hlen' : (NativeRustcX64.bytesOf st1.data.dmem (C.ln j) (200 * n)).length = 200 * n := by
        simp [NativeRustcX64.bytesOf]
      have hin : InRange dst (200 * n) (dst + BitVec.ofNat 64 i) := inRange_add hn64 (by omega)
      rw [hsc _ (hbW _ (hdIn _ hin).1).2]
      exact hd
  · rw [hB', List.length_append, hBl]
    simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]
    omega
  · rw [hso q fun hw ↦ hq (hWchg q hw)]
    exact hs.same q hq

end

end

end ProverX64V3Clmul.Pool.FinishCall
