module

public import ProverX64V3Clmul.Ntt.Transform.TpStep
public import ProverX64V3Clmul.Ntt.Transpose.Contract
public import ProverAsm.Contract.Commit.Layout
import ProverAsm.Heavy

/-!
# `transform`: the transpose's job at its dispatch's edges

The job that the setup leaves in the frame, as the closure's contract (`Transpose.TlmPre`) speaks of it, at the inline
call (`c424`) and on the pool's path (`c305`). No code is run.

- `Call.tcap`: what the closure reaches (`TCapture`): its words in the frame, the message, the output's window.
- `Call.tcap_geometry`, `Call.tcap_tiles`: the geometry that the closure asks, and its tiles, the dispatch's tasks.
- `Call.capture`: the closure's words are in memory (`TCaptureAt`), at any cut that knows them (`tlmWords`).
- `Call.tcap_mapped`: the output and the message are data memory, do not wrap around, and the output is aligned.
- `Call.InlT.job`, `Call.PoolT.job`: these facts at the two edges.

`TlmPre` asks two more facts: `TlsAt`, whose first clause is the 16 bytes of `SCRATCH`'s `tls_index` as data memory
(`Call.ScratchTls` gives it), and room for the closure's stack in `transform`'s (`WholeParts.tlmStack`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.Transpose (TCapture TCaptureAt)

set_option Elab.async false

@[expose] public section

/-! ## The job -/

/-- **What the transpose's closure reaches**: the job's words in the frame, the message of `2^(N - start)` rows, and
the output, the window's words. -/
def Call.tcap (c : Call) : TCapture where
  cl := c.fr 88
  fp := c.fr 296
  cap := c.fr 328
  view := c.fr 216
  out := c.a.w
  chunk := ProverAsm.Model.Ntt.tileRows c.a.numNtts (2 ^ (c.a.N - c.a.start)) * c.a.numNtts
  outLen := c.a.numNtts * 2 ^ (c.a.N - c.a.start)
  pTileRows := c.fr 152
  pRowWords := c.fr 200
  pPad := c.fr 128
  pRows := c.fr 208
  pStream := c.fr 192
  msg := c.a.msgPtr
  msgLen := c.a.msg.length
  tileRows := ProverAsm.Model.Ntt.tileRows c.a.numNtts (2 ^ (c.a.N - c.a.start))
  rowWords := c.a.numNtts
  pad := c.a.numNtts - c.a.nLanes
  rows := 2 ^ (c.a.N - c.a.start)
  stream := decide (8388608 ≤ c.a.numNtts * 2 ^ (c.a.N - c.a.start))

/-- The closure's tiles are the dispatch's tasks. -/
theorem Call.tcap_tiles (c : Call) : c.tcap.tiles = c.tpTasks := rfl

section
variable [Kraken.Labels]

/-- A range of the frame does not wrap around. -/
theorem Pre.fr_noWrap {c : Call} (h : Pre c) {o n : Nat} (hn : o + n ≤ 624) : NoWrap (c.fr o) n := by
  have hS0 := h.stackOk.1
  have hst := h.stack
  have hf : fsz = 624 := rfl
  have hlt := (rspOf c.m0).isLt
  have e1 : (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf c.m0).toNat - fsz :=
    ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  unfold NoWrap Call.fr
  rw [BitVec.toNat_add, e1, BitVec.toNat_ofNat]
  omega

end

/-- A word from its number. -/
theorem of_num {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Host] {k : Nat} {c : Call} {Sc : Nat} {it : BitVec 64}

/-- **The geometry of the transpose.** -/
theorem Call.tcap_geometry (h : Pre c) : c.tcap.Geometry := by
  obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, -, hlen, hnl0, -⟩ := h.args
  have hle := h.lanes_le
  obtain ⟨h0, hd⟩ := ProverAsm.Model.Ntt.tileRows_dvd c.a.numNtts (c.a.N - c.a.start)
  refine ⟨?_, h0, Nat.mod_eq_zero_of_dvd hd, rfl, rfl, ?_⟩
  · show c.a.numNtts - c.a.nLanes < c.a.numNtts
    omega
  · show c.a.msg.length = (c.a.numNtts - (c.a.numNtts - c.a.nLanes)) * 2 ^ (c.a.N - c.a.start)
    rw [Nat.sub_sub_self hle]
    exact hlen

/-! ## The job's words -/

/-- **The bytes of the frame that a cut knows.** -/
theorem frame_bytes {B : Cut2} (hBr : B.rs = gaRs) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) B P g s (rtRel c.σ.own)) {o n : Nat} {v : Sym}
    (hw : (⟨0, o, n, v⟩ : Write) ∈ B.words) {x : BitVec 64} (hx : v.eval (B.envAt k g s.data) = x) :
    ∀ i < n, s.data.dmem.get? (c.fr (o + i)) = some (byteOf x i) := by
  intro i hi
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have b0 : (B.envAt k g s.data).base 0 = g 17 := Env.base_eq (regions_at (j := 17) (n := fsz + 8) (by rw [hBr]; rfl))
  have h : s.data.dmem.get? ((B.envAt k g s.data).base 0 + BitVec.ofNat 64 (o + i)) =
      some (byteOf (v.eval (B.envAt k g s.data)) i) := hA.m.known ⟨0, o, n, v⟩ hw i hi
  rw [b0, h17, hx] at h
  exact h

/-- **The closure's words are in memory**, the job's environment at `176` of the frame, at a cut that knows them. -/
theorem Call.capture (hp : Pre c) {B : Cut2} (hBr : B.rs = gaRs) (hBw : ∀ w ∈ tlmWords, w ∈ B.words)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) B P g s (rtRel c.σ.own))
    (hT : Tlm g c.a.numNtts c.a.nLanes (c.a.N - c.a.start) c.a.msg.length c.a.w c.a.msgPtr) :
    TCaptureAt s.data.dmem (c.fr 176) c.tcap := by
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have b0 : (B.envAt k g s.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz :=
    (Env.base_eq (regions_at (j := 17) (n := fsz + 8) (by rw [hBr]; rfl))).trans h17
  have pt : ∀ o : Nat, (Sym.ptr 0 (Int.ofNat o)).eval (B.envAt k g s.data) = c.fr o := fun o => by
    show (B.envAt k g s.data).base 0 + BitVec.ofInt 64 (Int.ofNat o) = _
    have e : BitVec.ofInt 64 (Int.ofNat o) = BitVec.ofNat 64 o := by simp
    rw [b0]
    exact congrArg (fun y => rspOf c.m0 - BitVec.ofNat 64 fsz + y) e
  have W : ∀ {o : Nat} {v : Sym} {x : BitVec 64}, (⟨0, o, 8, v⟩ : Write) ∈ tlmWords →
      v.eval (B.envAt k g s.data) = x → NativeRustcX64.KeccakF.WordAt s.data.dmem (c.fr o) x := by
    intro o v x hw hx i hi
    have hi' : i < 8 := by simpa using hi
    have h := frame_bytes hBr hA (hBw _ hw) hx i hi'
    rw [← c.fr_off o i] at h
    rw [List.getElem_map, List.getElem_range]
    exact h
  have W2 : ∀ {a b : Nat} {v : Sym} {x : BitVec 64}, (⟨0, a + b, 8, v⟩ : Write) ∈ tlmWords →
      v.eval (B.envAt k g s.data) = x → NativeRustcX64.KeccakF.WordAt s.data.dmem (c.fr a + BitVec.ofNat 64 b) x :=
    fun {a b _ _} hw hx => by
      have h := W hw hx
      rw [← c.fr_off a b] at h
      exact h
  have hst : s.data.dmem.get? (c.fr 192) = some (if c.tcap.stream then 1 else 0) := by
    have h : s.data.dmem.get? (c.fr 192) = some (byteOf (g 64) 0) :=
      frame_bytes hBr hA (hBw ⟨0, 192, 1, .var 64⟩ (by decide +kernel)) rfl 0 (by decide)
    rw [h]
    refine congrArg some (byte_flag ?_)
    show (g 64).toNat % 256 =
      if decide (8388608 ≤ c.a.numNtts * 2 ^ (c.a.N - c.a.start)) = true then 1 else 0
    have h64 := hT.stream
    by_cases hlt : c.a.numNtts * 2 ^ (c.a.N - c.a.start) < 8388608
    · have e : g 64 = 0#64 := h64.trans (ite_eq_left hlt)
      have e' : (g 64).toNat % 256 = 0 := by simp [e]
      exact e'.trans (ite_eq_right (mt of_decide_eq_true (Nat.not_le_of_lt hlt))).symm
    · have e : g 64 = 1#64 := h64.trans (ite_eq_right hlt)
      have e' : (g 64).toNat % 256 = 1 := by simp [e]
      exact e'.trans (ite_eq_left (decide_eq_true (Nat.le_of_not_lt hlt))).symm
  refine ⟨W (o := 176) (by decide +kernel) (pt 88), W (o := 88) (by decide +kernel) (pt 296),
    W2 (a := 88) (b := 8) (by decide +kernel) (pt 216), W (o := 296) (by decide +kernel) (pt 328),
    W (o := 216) (by decide +kernel) (v := .var 66) hT.out,
    W2 (a := 216) (b := 8) (by decide +kernel) (v := .var 67) (of_num hT.chunk),
    W2 (a := 216) (b := 16) (by decide +kernel) (v := .var 68) (of_num hT.words),
    W (o := 328) (by decide +kernel) (pt 152), W2 (a := 328) (b := 8) (by decide +kernel) (pt 200),
    W2 (a := 328) (b := 16) (by decide +kernel) (pt 128),
    W2 (a := 328) (b := 24) (by decide +kernel) (v := .var 69) hT.msg,
    W2 (a := 328) (b := 32) (by decide +kernel) (v := .var 78) (of_num hT.msgLen),
    W2 (a := 328) (b := 40) (by decide +kernel) (pt 208), W2 (a := 328) (b := 48) (by decide +kernel) (pt 192),
    W (o := 152) (by decide +kernel) (v := .var 63) (of_num hT.tile),
    W (o := 200) (by decide +kernel) (v := .var 79) (of_num hT.row),
    W (o := 128) (by decide +kernel) (v := .var 62) (of_num hT.pad),
    W (o := 208) (by decide +kernel) (v := .var 65) (of_num hT.rows),
    hst, Nat.lt_of_le_of_lt (Nat.le_of_eq hT.chunk.symm) (g 67).isLt,
    Nat.lt_of_le_of_lt (Nat.le_of_eq hT.words.symm) (g 68).isLt,
    Nat.lt_of_le_of_lt (Nat.le_of_eq hT.msgLen.symm) (g 78).isLt,
    Nat.lt_of_le_of_lt (Nat.le_of_eq hT.tile.symm) (g 63).isLt,
    Nat.lt_of_le_of_lt (Nat.le_of_eq hT.row.symm) (g 79).isLt,
    Nat.lt_of_le_of_lt (Nat.le_of_eq hT.pad.symm) (g 62).isLt,
    Nat.lt_of_le_of_lt (Nat.le_of_eq hT.rows.symm) (g 65).isLt, fun r hr => ?_⟩
  simp only [TCapture.reads, Call.tcap, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact hp.fr_noWrap (Nat.le_of_ble_eq_true rfl)

/-! ## The output and the message -/

/-- **The output and the message** in this memory: data memory, not wrapping around, the output word-aligned. The plan
does not read the lanes, so the window holds the domain's rows. -/
theorem Call.tcap_mapped {d : MachineData} (hp : Pre c) (hrl : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start)
    (hk : KeptOff c.σ.own c.m0.dmem d.dmem) :
    Mapped d.dmem c.tcap.out (8 * c.tcap.outLen) ∧ Mapped d.dmem c.tcap.msg (8 * c.tcap.msgLen) ∧
      NoWrap c.tcap.out (8 * c.tcap.outLen) ∧ NoWrap c.tcap.msg (8 * c.tcap.msgLen) ∧ c.tcap.out.toNat % 8 = 0 := by
  have hrows := hp.rows_full hrl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hks, -⟩ := hp.pre
  obtain ⟨ev, tb, -, -, ⟨-, -, -, -, -, hnw, hal, hmw⟩, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hall, -⟩, -⟩ := hp.args
  have mw : (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ∈
      c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables :=
    List.mem_append_left _ (by simp [TransformArgs.regions])
  have mm : (c.a.msgPtr, 8 * c.a.msg.length) ∈
      c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++ tableRegions transformTables :=
    List.mem_append_left _ (by simp [TransformArgs.regions])
  have hle : 8 * c.tcap.outLen ≤ 8 * (c.a.windowRows * c.a.numNtts) := by
    refine Nat.mul_le_mul_left 8 ?_
    show c.a.numNtts * 2 ^ (c.a.N - c.a.start) ≤ c.a.windowRows * c.a.numNtts
    rw [hrows, Nat.mul_comm c.a.numNtts]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  refine ⟨fun i hi => ?_, fun i hi => ?_, Nat.le_trans (Nat.add_le_add_left hle _) hnw, hks.1, hal⟩
  · have hi' := Nat.lt_of_lt_of_le hi hle
    exact hk _ ((hall _ mw).2.1 i hi') (hmw i hi')
  · refine hk _ ((hall _ mm).2.1 i hi) ?_
    have hl : i < (c.a.msg.flatMap LeanVM.Parameters.K.toBytes).length := by
      rw [ProverAsm.Contract.Commit.length_flatMap_toBytes]
      exact hi
    show (c.m0.dmem.get? (c.a.msgPtr + BitVec.ofNat 64 i)).isSome
    rw [hks.2 i hl]
    rfl

/-! ## At the edges -/

/-- **The transpose's job in memory `d`**: the closure's words, the geometry, the output and the message. -/
structure Call.TpJob (c : Call) (d : DataMem) : Prop where
  capture : TCaptureAt d (c.fr 176) c.tcap
  geometry : c.tcap.Geometry
  tiles : c.tcap.tiles = c.tpTasks
  out : Mapped d c.tcap.out (8 * c.tcap.outLen)
  msg : Mapped d c.tcap.msg (8 * c.tcap.msgLen)
  outWrap : NoWrap c.tcap.out (8 * c.tcap.outLen)
  msgWrap : NoWrap c.tcap.msg (8 * c.tcap.msgLen)
  align : c.tcap.out.toNat % 8 = 0

omit [Host] in
/-- A cut from 291 on knows the closure's words. -/
theorem tlm_mem {words : List Write} :
    ∀ w ∈ tlmWords, w ∈ entryW ++ savedW ++ argW ++ tpWords ++ words := fun _ hw =>
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hw))

/-- The job at a cut from 291 on. -/
theorem Call.TpAt.job (hp : Pre c) {B : Cut2} (hBr : B.rs = gaRs) (hBw : ∀ w ∈ tlmWords, w ∈ B.words)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) B P g s (rtRel c.σ.own)) (hT : c.TpAt Sc it g s.data) :
    c.TpJob s.data.dmem := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Call.tcap_mapped (d := s.data) hp hT.plan.noLanes
    fun _ h1 h2 => hA.kept.getRt h1 h2
  exact ⟨Call.capture hp hBr hBw hA hT.tlm, Call.tcap_geometry hp, c.tcap_tiles, h1, h2, h3, h4, h5⟩

/-- **The job at the inline call** (424). -/
theorem Call.InlT.job (hp : Pre c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c424 (c.InlT Sc it) g s (rtRel c.σ.own)) : c.TpJob s.data.dmem :=
  hA.p.1.job hp (B := c424) rfl tlm_mem hA

/-- **The job on the pool's path** (305). -/
theorem Call.PoolT.job (hp : Pre c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c305 (c.PoolT Sc it) g s (rtRel c.σ.own)) : c.TpJob s.data.dmem :=
  hA.p.1.job hp (B := c305) rfl tlm_mem hA

end

end

#guard_axioms Call.tcap_geometry
#guard_axioms Call.capture
#guard_axioms Call.tcap_mapped
#guard_axioms Call.InlT.job
#guard_axioms Call.PoolT.job

end ProverX64V3Clmul.Ntt.Transform
