module

public import ProverX64V3Clmul.Trace.Append.Between
public import ProverX64V3Clmul.Trace.Append.Tbl
public meta import ProverX64V3Clmul.Trace.Append.Tbl

/-!
# `RowSet::append`'s prologue (x86-64)

`RowSet::append(&mut self, parts: &[(&RowSet, &[u32])])` (RDI `self`, RSI the parts, RDX their
count) saves RBP, R15, R14, R13, R12 and RBX, takes a frame of 168 bytes (RSP `F`, the return
address at `F + 216`, the saved registers at `F + 168` to `F + 216`), and starts the `XOR` table's
dispatch, whose entry is the prologue: the tasks' `Vec` empty (`F + 56` to `F + 72`: `0`, `8`, `0`),
`self` at `F + 80`, the parts at `F + 88`, their count at `F + 152` and their end at `F + 128`,
`end` the `XOR` table's length (`F + 16`). With parts, it goes to the parts' loop (`Tbl.iOut`,
`.LBB507_3`), else to the tasks' end (`Tbl.iEnd`, `.LBB507_9`).

**`prologue_spec`**: from the function's entry with what the prologue reads (`ProHyp`), the machine
reaches the `XOR` table's parts' loop at part `0` (`TOut`) or, with no parts, its tasks' end
(`TEnd`), with the entry's registers saved (`PSaved`) and the frame's words for later tables
(`PWords`). `IN_TASK`'s TLS address is not in the frame yet (the `XOR` table's publication stores it):
`TFrame`'s word at `F + 8` is whatever the stack held (`ProHyp.tls0`).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The prologue's start: region 0 the frame from `F - 8` through the return address (232 bytes, RSP
at its end), region 1 the `XOR` table's length (RDI the `RowSet`). -/
def appProS : SState := init [232, 8] [(.rsp, .ptr 0 224)] [] [] [(.reg .rdi, 1, -24)]

end

set_option Elab.async false

sym_walk appWPro := run Tbl.xor.tseg (jumpTable Tbl.xor.tseg) Tbl.xor.cutsT 0 appProS

@[expose] public section

/-- The `XOR` table's length in the `RowSet` `sf`. -/
def xorLen (sf : BitVec 64) : BitVec 64 := sf + BitVec.ofNat 64 (Tbl.xor.H + 24)

/-- The word the stack held at `F + 8` at the entry `m`. -/
def ProHyp.tls0 (F : BitVec 64) (m : MachineData) : BitVec 64 := BitVec.ofNat 64 (wordOf m.dmem (slot F 8) 8)

public section
variable [Kraken.Labels]

/-- **What the prologue reads at the entry** `m`, the frame `F` (RSP `F + 216`), the runtime at `σ`:
`self` `sf` in RDI, the parts in RSI and RDX, the direction flag clear; the `XOR` table's length
`start`; the frame through the return address and the length data memory that does not wrap, apart;
the runtime's precondition for a call with `S` bytes below `F - 8`; the stack in no live block; the
kept bytes `K` off the stack, not the runtime's; the bytes `Z` in no live block; the blocks `B` live. -/
structure ProHyp (rt : Runtime) (S : Nat) (σ : RtState) (F sf : BitVec 64) (Q : Parts) (start : Nat)
    (K Z : BitVec 64 → Prop) (B : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  rsp : reg m .rsp = slot F 216
  rdi : reg m .rdi = sf
  rsi : reg m .rsi = Q.pp
  rdx : reg m .rdx = BitVec.ofNat 64 Q.P
  df : m.df = false
  len : WordAt m.dmem (xorLen sf) 8 start
  P64 : Q.P < 2 ^ 64
  frameNw : (F - 8#64).toNat + 232 ≤ 2 ^ 64
  frameLo : S + 8 ≤ F.toNat
  lenNw : (xorLen sf).toNat + 8 ≤ 2 ^ 64
  apart : Apart (F - 8#64) 232 (xorLen sf) 8
  pre : RtPre rt (S + 224) σ m
  stackLive : ∀ q, scratchRet m (S + 224) q → ¬ InLive σ q
  keep : ∀ q, K q → ¬ InRange (F - 8#64) 232 q ∧ ¬ σ.own q
  zLive : ∀ q, Z q → ¬ InLive σ q
  bLive : ∀ b ∈ B, b ∈ σ.live

/-- The entry's callee-saved registers and return address, in the frame of memory `d`. -/
structure PSaved (F : BitVec 64) (m : MachineData) (d : DataMem) : Prop where
  rbx : WordAt d (slot F 168) 8 (reg m .rbx).toNat
  r12 : WordAt d (slot F 176) 8 (reg m .r12).toNat
  r13 : WordAt d (slot F 184) 8 (reg m .r13).toNat
  r14 : WordAt d (slot F 192) 8 (reg m .r14).toNat
  r15 : WordAt d (slot F 200) 8 (reg m .r15).toNat
  rbp : WordAt d (slot F 208) 8 (reg m .rbp).toNat
  ret : ∀ i < 8, d.get? (slot F 216 + BitVec.ofNat 64 i) = m.dmem.get? (slot F 216 + BitVec.ofNat 64 i)

/-- The frame's words the later tables read: the parts at `F + 88`, their count at `F + 152`. -/
structure PWords (F : BitVec 64) (Q : Parts) (d : DataMem) : Prop where
  pp : WordAt d (slot F 88) 8 Q.pp.toNat
  P : WordAt d (slot F 152) 8 Q.P

end

/-! ## The walk's facts -/

theorem slot_region (F : BitVec 64) (o : Nat) : F - 8#64 + BitVec.ofNat 64 (o + 8) = slot F o := slot_eq F o

public section
variable [Kraken.Labels]

/-- A word a walk wrote at offset `o` of region `r`. -/
theorem wordAt_written_at {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) {r : Nat}
    {b : BitVec 64} {sz o : Nat} (hb : env.regions[r]? = some (b, sz)) (h8 : o + 8 ≤ sz) {v : Sym}
    (hw : wroteAt r o 8 v S.mem = true) {x : Nat} (hv : v.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) :
    WordAt d.dmem (b + BitVec.ofNat 64 o) 8 x := by
  have := wordAt_of_bytesAt (hm.bytesAt_write hb (o := o) h8 (wroteAt_get hw))
  rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  exact this

/-- A byte of region `r` past the writes, all in region `r` from offset `lo`, keeps its value. -/
theorem get?_below {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) (hwf : env.WFRo)
    {b : BitVec 64} {sz lo : Nat} (hb : env.regions[0]? = some (b, sz))
    (hw : S.mem.all (fun w ↦ w.r == 0 && decide (lo ≤ w.off)) = true) {a : BitVec 64}
    (_ : b.toNat ≤ a.toNat) (ha' : a.toNat < b.toNat + lo) : d.dmem.get? a = env.mem0.get? a :=
  hm.get?_mem0_ro hwf fun ⟨w, hwm, b', sz', hb', h1, h2⟩ ↦ by
    have := List.all_eq_true.mp hw w hwm
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    obtain ⟨hr, hlo⟩ := this
    rw [hr, hb] at hb'
    cases hb'
    omega

/-- A byte of region `0` past the writes, all in region `0` below offset `hi`, keeps its value. -/
theorem get?_above {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) (hwf : env.WFRo)
    {b : BitVec 64} {sz hi : Nat} (hb : env.regions[0]? = some (b, sz))
    (hw : S.mem.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ hi)) = true) {a : BitVec 64}
    (ha : b.toNat + hi ≤ a.toNat) : d.dmem.get? a = env.mem0.get? a :=
  hm.get?_mem0_ro hwf fun ⟨w, hwm, b', sz', hb', h1, h2⟩ ↦ by
    have := List.all_eq_true.mp hw w hwm
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    obtain ⟨hr, hhi⟩ := this
    rw [hr, hb] at hb'
    cases hb'
    omega

end

public section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {F sf : BitVec 64} {Q : Parts} {start : Nat}
  {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)}

/-- **The prologue**: from the function's entry with what it reads (`ProHyp`), the machine reaches the
`XOR` table's parts' loop at part `0` (with parts) or its tasks' end (without), the tasks' `Vec`
empty, the runtime at the entry's `σ`, the bytes `K` as at the entry; the entry's callee-saved
registers and return address in the frame (`PSaved`), the parts' words (`PWords`). -/
theorem prologue_spec {K0 : Nat} (hcode : Placed code K0) {m : MachineData}
    (h : ProHyp rt S σ F sf Q start K Z B m) {st : MachineState} (hst : st.data = m)
    (hpc : st.pc = Host.addrOf (K0 + Tbl.xor.tOff + 0)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (TOut .xor (K0 + Tbl.xor.tOff) rt S m σ st'.data.dmem F K Z B Q start (ProHyp.tls0 F m) sf 0 st' ∨
        TEnd .xor (K0 + Tbl.xor.tOff) rt S m σ st'.data.dmem F K Z B Q start (ProHyp.tls0 F m) sf st') ∧
      PSaved F m st'.data.dmem ∧ PWords F Q st'.data.dmem ∧ Kept m.dmem st'.data.dmem ∧
      SameOutside m.dmem st'.data.dmem (InRange (F - 8#64) 232)) st := by
  obtain ⟨d0, pc0⟩ := st
  simp only at hst hpc
  subst hst
  have hp := Tbl.xor.tseg_placed hcode
  have hfn := h.frameNw
  have hlo := h.frameLo
  have hH : Tbl.xor.H = 0 := rfl
  have eF : (F - 8#64).toNat = F.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hpre := h.pre
  obtain ⟨⟨hS, htop, hmap⟩, hinv, hla, hsc, hgs, hgo⟩ := hpre
  have hrsp : (rspOf d0).toNat = F.toNat + 216 := by
    show (reg d0 .rsp).toNat = _
    rw [h.rsp, slot, toNat_add_ofNat _ _ (by omega)]
  -- The frame through the return address is the entry's stack.
  have hstk : ∀ q, InRange (F - 8#64) 232 q → scratchRet d0 (S + 224) q := fun q hq ↦ by
    have := toNat_of_inRange (by omega) hq
    rw [KeccakGkr.scratchRet_iff (by omega) (by omega)]
    omega
  have hmap0 : ∀ q, scratchRet d0 (S + 224) q → (d0.dmem.get? q).isSome = true := fun q hq ↦ by
    unfold scratchRet InRange at hq
    have := hmap _ hq
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  let env : Env := Env.ofMachine d0 [(F - 8#64, 232), (xorLen sf, 8)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi ↦ hmap0 _ (hstk _ (inRange_off0 hi (by decide))), hfn⟩,
    ⟨h.len.1, h.lenNw⟩, trivial⟩ (List.Pairwise.cons (by simpa using h.apart) (List.pairwise_singleton _ _))
  have hm0 : Match env appProS d0 := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg d0 .rsp = F - 8#64 + BitVec.ofInt 64 224
      rw [h.rsp, slot, show BitVec.ofInt 64 224 = 8#64 + BitVec.ofNat 64 216 by decide, ← BitVec.add_assoc,
        BitVec.sub_add_cancel]
    · show reg d0 .rdi = xorLen sf + BitVec.ofInt 64 (-24)
      rw [h.rdi, xorLen, hH, BitVec.add_assoc, show BitVec.ofNat 64 (0 + 24) + BitVec.ofInt 64 (-24) = 0#64 by decide,
        BitVec.add_zero]
  have hb0 : env.regions[0]? = some (F - 8#64, 232) := rfl
  have Lstart : env.load 1 0 8 = BitVec.ofNat 64 start :=
    eval_load (by rw [show env.base 1 = xorLen sf from rfl, add_ofNat_zero]; exact h.len)
  have hst64 : start < 2 ^ 64 := lt_of_wordAt h.len
  have hP := h.P64
  -- After the walk: the frame's words, the saved registers, the rest kept.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [0] S' = true →
      S'.mem.all (fun w ↦ w.r == 0 && decide (24 ≤ w.off)) = true →
      S'.mem.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 224)) = true →
      wroteAt 0 64 8 (.lit 0) S'.mem = true → wroteAt 0 72 8 (.lit 8) S'.mem = true →
      wroteAt 0 80 8 (.lit 0) S'.mem = true → wroteAt 0 24 8 (.load 1 0 8) S'.mem = true →
      wroteAt 0 136 8 (.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.bin .add .W64 (.reg .rdx)
        (.bin .mul .W64 (.reg .rdx) (.lit 2))) (.lit 8))) S'.mem = true →
      wroteAt 0 88 8 (.reg .rdi) S'.mem = true → wroteAt 0 96 8 (.reg .rsi) S'.mem = true →
      wroteAt 0 160 8 (.reg .rdx) S'.mem = true →
      wroteAt 0 176 8 (.reg .rbx) S'.mem = true → wroteAt 0 184 8 (.reg .r12) S'.mem = true →
      wroteAt 0 192 8 (.reg .r13) S'.mem = true → wroteAt 0 200 8 (.reg .r14) S'.mem = true →
      wroteAt 0 208 8 (.reg .r15) S'.mem = true → wroteAt 0 216 8 (.reg .rbp) S'.mem = true →
      S'.reg .rsp = some (.ptr 0 8) →
      (∃ σ', LoopRt rt S d0 σ d.dmem F K Z B σ' ⟨0#64, 8#64⟩ d.dmem) ∧
        (∀ n e : Nat, n = 0 → e = start → TFrame .xor Q F (ProHyp.tls0 F d0) sf ⟨0#64, 8#64⟩ n e d) ∧
        PSaved F d0 d.dmem ∧ PWords F Q d.dmem ∧ Kept d0.dmem d.dmem ∧
          SameOutside d0.dmem d.dmem (InRange (F - 8#64) 232) := by
    intro S' d hm' hwi hlo24 hhi224 h64 h72 h80 h24 h136 h88 h96 h160 h176 h184 h192 h200 h208 h216 hsp
    have hW : ∀ {o x : Nat} {v : Sym}, o + 8 ≤ 168 → wroteAt 0 (o + 8) 8 v S'.mem = true →
        v.eval env = BitVec.ofNat 64 x → x < 2 ^ 64 → WordAt d.dmem (slot F o) 8 x := fun ho hw hv hx ↦ by
      have := wordAt_written_at hm' hb0 (by omega) hw hv hx
      rwa [slot_region] at this
    have hW' : ∀ {o x : Nat} {v : Sym}, o + 8 ≤ 224 → wroteAt 0 (o + 8) 8 v S'.mem = true →
        v.eval env = BitVec.ofNat 64 x → x < 2 ^ 64 → WordAt d.dmem (slot F o) 8 x := fun ho hw hv hx ↦ by
      have := wordAt_written_at hm' hb0 (by omega) hw hv hx
      rwa [slot_region] at this
    have hregv : ∀ r : Reg64, (Sym.reg r).eval env = BitVec.ofNat 64 (reg d0 r).toNat := fun r ↦
      (ofNat_toNat' _).symm
    -- Memory: changed only in the frame through the return address.
    have hso : SameOutside d0.dmem d.dmem (InRange (F - 8#64) 232) := fun q hq ↦
      get?_of_unwritten hm' hwf.toWFRo hwi fun r hr b sz hb ↦ by
        rw [List.mem_singleton] at hr
        subst hr
        rw [hb0] at hb
        cases hb
        exact hq
    have hk : Kept d0.dmem d.dmem := hm'.kept hwf
    have hown : ∀ q, InRange (F - 8#64) 232 q → ¬ σ.own q := fun q hq ↦ hsc q (hstk q hq)
    have hrt : RtAt rt σ d.dmem := ⟨rt.inv_frame σ _ _ hinv fun q hq ↦ hso q fun h' ↦ hown q h' hq,
      LiveApart.of_kept hla hk, GotSlots.of_sameOutside hgs hso fun l hl i hi h' ↦ hgo l hl i hi (hstk _ h')⟩
    have hlowS : ∀ q, low F S q → scratchRet d0 (S + 224) q := fun q hq ↦ by
      unfold low at hq
      have e : (F - BitVec.ofNat 64 (S + 8)).toNat = F.toNat - (S + 8) :=
        KeccakGkr.toNat_sub_of_le (by omega)
      have := toNat_of_inRange (by omega) hq
      rw [KeccakGkr.scratchRet_iff (by omega) (by omega)]
      omega
    have h0 : (0#64 : BitVec 64) = 0 := rfl
    refine ⟨⟨σ, hrt, fun b hb ↦ by simp [VecHdr.block] at hb, by decide,
      fun q hq ↦ ⟨hk q (hmap0 q (hlowS q hq)), hsc q (hlowS q hq), fun ⟨b, hb, _⟩ ↦ by simp [VecHdr.block] at hb⟩,
      fun q hq ↦ ⟨hso q (h.keep q hq).1, (h.keep q hq).2, fun ⟨b, hb, _⟩ ↦ by simp [VecHdr.block] at hb⟩,
      hk, fun q hq ↦ h.stackLive q (hlowS q hq), h.zLive, h.bLive, hla, fun _ h ↦ h, fun _ h ↦ .inl h,
      fun _ h hn ↦ absurd h hn, ⟨rfl, rfl⟩, fun q ⟨b, hb, _⟩ ↦ by simp [VecHdr.block] at hb, fun _ _ ↦ rfl⟩,
      fun n e hn he ↦ ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, hk, hso⟩
    · subst hn he
      refine ⟨(hm'.regs .rsp _ hsp).trans (fb_add8 _), hm'.df.trans h.df, hW (by omega) h64 rfl (by decide),
        hW (by omega) h72 rfl (by decide), hW (by omega) h80 rfl (by decide), hW (by omega) h24 Lstart hst64, ?_,
        ?_, ?_, Nat.le_refl _, fun _ ↦ hW (by omega) h96 ((hregv .rsi).trans (by rw [h.rsi])) Q.pp.isLt,
        hW (by omega) h160 ((hregv .rdx).trans (by rw [h.rdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP])) hP⟩
      · refine hW (by omega) h136 ?_ (Q.ent Q.P).isLt
        show BinOp.apply .add .W64 (reg d0 .rsi) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg d0 .rdx)
          (BinOp.apply .mul .W64 (reg d0 .rdx) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
        rw [h.rsi, h.rdx, mul_apply, add_ofNat_apply, mul_apply, add_apply, ofNat_toNat', Parts.ent]
        congr 2
        omega
      · have hw0 : WordAt d0.dmem (slot F 8) 8 (ProHyp.tls0 F d0).toNat := by
          refine ⟨fun i hi ↦ hmap0 _ (hstk _ ?_), ?_⟩
          · rw [← slot_region]
            exact inRange_off (by omega) (by decide)
          · rw [ProHyp.tls0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
              have := wordOf_lt' d0.dmem (slot F 8) 8; simpa using this)]
        refine hw0.of_agree fun i hi ↦ ?_
        rw [← slot_region, add_ofNat_add_ofNat]
        exact get?_below hm' hwf.toWFRo hb0 hlo24 (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
          (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      · exact hW (by omega) h88 ((hregv .rdi).trans (by rw [h.rdi])) sf.isLt
    · exact hW' (by omega) h176 (hregv .rbx) (reg d0 .rbx).isLt
    · exact hW' (by omega) h184 (hregv .r12) (reg d0 .r12).isLt
    · exact hW' (by omega) h192 (hregv .r13) (reg d0 .r13).isLt
    · exact hW' (by omega) h200 (hregv .r14) (reg d0 .r14).isLt
    · exact hW' (by omega) h208 (hregv .r15) (reg d0 .r15).isLt
    · exact hW' (by omega) h216 (hregv .rbp) (reg d0 .rbp).isLt
    · intro i hi
      rw [← slot_region, add_ofNat_add_ofNat]
      exact get?_above hm' hwf.toWFRo hb0 hhi224 (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    · exact hW (by omega) h96 ((hregv .rsi).trans (by rw [h.rsi])) Q.pp.isLt
    · exact hW (by omega) h160 ((hregv .rdx).trans (by rw [h.rdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP])) hP
  have hidx0 : Q.idx 0 0 = 0 := by simp [Parts.idx, Parts.chunksBefore]
  have hrb0 : Q.rowsBefore 0 0 = 0 := by simp [Parts.rowsBefore]
  have EP : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)).eval env = decide (Q.P = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg d0 .rdx) (reg d0 .rdx)) (BitVec.ofNat 64 0) = _
    rw [h.rdx, and_self_apply, eq_apply hP (by decide)]
  refine walk_then hp appWPro hwf.toWFRo ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · -- No parts: the tasks' end.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ .done _ ?_
    have e : Q.P = 0 := by
      have := hc'.1
      dsimp only at this
      rw [EP] at this
      simpa using this
    obtain ⟨⟨σ', hl⟩, hfr, hsv, hwd, hkd, hsod⟩ := post hm' (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) rfl
    refine ⟨.inr ⟨hpc', σ', _, hl, hfr _ _ (by rw [e, hidx0]) (by rw [e, hrb0]; rfl),
      fun p c hc hpc ↦ ?_⟩, hsv, hwd, hkd, hsod⟩
    rw [e] at hpc
    omega
  · -- The parts' loop at part `0`.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ .done _ ?_
    have e : Q.P ≠ 0 := by
      have := hc'.1
      dsimp only at this
      rw [EP] at this
      simpa using this
    obtain ⟨⟨σ', hl⟩, hfr, hsv, hwd, hkd, hsod⟩ := post hm' (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) rfl
    refine ⟨.inl ⟨hpc', by omega, σ', _, hl, hfr _ _ hidx0 (by rw [hrb0]; rfl), hm'.regs .rax _ rfl, ?_, ?_,
      fun p c hc hpc ↦ ?_⟩, hsv, hwd, hkd, hsod⟩
    · rw [hidx0]
      exact hm'.regs .rbp _ rfl
    · refine (hm'.regs .rsi _ rfl).trans ?_
      show reg d0 .rsi = _
      rw [h.rsi, Parts.ent, Nat.mul_zero, add_ofNat_zero]
    · omega

end

end

end ProverX64V3Clmul.Trace.Append
