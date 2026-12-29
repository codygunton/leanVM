module

public import ProverAsm.Layout.FillJob.Keccak.RowFacts
public import ProverAsm.Layout.FillJob.Keccak.StepKit
public import ProverAsm.Layout.FillJob.Block.Op
public import ProverAsm.Layout.FillJob.Block.Row24

/-!
# `KECCAK`'s rows: the addresses of a row

`RowA J j ra ch rw`: the trace's `KECCAK` rows at `ra`, row `j`'s chunk header at `ch`, the row at `rw`: bytes the
claims read, not wrapping, with the row's words. `row_addr`: a row of the block has them. `op_addr`: its instruction,
once its `pc` is below the program's length, which the contract does not say and the code checks. The trace's six
`Rows` need not lie in one range that does not wrap, so `ra`'s 32 bytes are their own; a row's last 4 bytes are padding,
which the contract does not say are data memory.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables (Op Krow runRows keccakOp)

@[expose] public section

/-- A byte the claims read, data memory at the start. -/
abbrev RdB [Kraken.Labels] (J : Job) (p : BitVec 64) : Prop := Fr J p ∧ (J.m0.dmem.get? p).isSome

/-- **Row `j`'s addresses.** -/
structure RowA [Kraken.Labels] (J : Job) (j : Nat) (ra ch rw : BitVec 64) : Prop where
  ra_eq : ra = startG J.y J.m0 42 + BitVec.ofNat 64 160
  nw : NoWrap ra 32 ∧ NoWrap ch 24 ∧ NoWrap rw 172
  rd : (∀ i < 32, RdB J (ra + BitVec.ofNat 64 i)) ∧ (∀ i < 24, RdB J (ch + BitVec.ofNat 64 i)) ∧
    ∀ i < 172, RdB J (rw + BitVec.ofNat 64 i)
  ch_eq : ∃ cp : BitVec 64, UsizeAt J.m0.dmem (ra + BitVec.ofNat 64 8) cp.toNat ∧
    ch = cp + BitVec.ofNat 64 (24 * ((J.st + j) / 2 ^ 14))
  rw_eq : ∃ p : BitVec 64, UsizeAt J.m0.dmem (ch + BitVec.ofNat 64 8) p.toNat ∧
    rw = p + BitVec.ofNat 64 (176 * ((J.st + j) % 2 ^ 14))
  nc : ∃ n : Nat, UsizeAt J.m0.dmem (ra + BitVec.ofNat 64 16) n ∧ (J.st + j) / 2 ^ 14 < n
  len : ∃ n : Nat, UsizeAt J.m0.dmem (ch + BitVec.ofNat 64 16) n ∧ (J.st + j) % 2 ^ 14 < n
  row : KrowAt J.m0.dmem rw (J.kr j)

end

public section

/-- The bytes a mapped range of the restricted memory has are bytes the claims read. -/
theorem fr_of [Kraken.Labels] {J : Job} {p : BitVec 64}
    (h : ((restrictTo J.m0.dmem J.a.reads).get? p).isSome) : RdB J p :=
  ⟨fillReads_of_reads (mem_of_restrictTo h), by rwa [restrictTo_get? (mem_of_restrictTo h)] at h⟩

theorem word_isSome {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) {i : Nat} (hi : i < n) :
    (d.get? (a + BitVec.ofNat 64 i)).isSome := h.1 i hi

theorem usize_isSome {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) {i : Nat} (hi : i < 8) :
    (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  have := h.2 i (by rw [length_wordBytes8]; exact hi)
  rw [this]
  rfl

theorem vec_isSome {d : DataMem} {a p : BitVec 64} {n : Nat} (h : VecAt d a p n) {i : Nat} (hi : i < 24) :
    (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  obtain ⟨cap, hc, hp, hl, -⟩ := h
  by_cases c1 : i < 8
  · exact usize_isSome hc c1
  by_cases c2 : i < 16
  · have := usize_isSome hp (i := i - 8) (by omega)
    rwa [off_add_ofNat, show 8 + (i - 8) = i by omega] at this
  · have := usize_isSome hl (i := i - 16) (by omega)
    rwa [off_add_ofNat, show 16 + (i - 16) = i by omega] at this

theorem krow_isSome {d : DataMem} {a : BitVec 64} {r : Krow} (h : KrowAt d a r) {i : Nat} (hi : i < 172) :
    (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  obtain ⟨-, hp, -, hr, hf, h1, h2, h3⟩ := h
  have e : ∀ o u, off a o + BitVec.ofNat 64 u = a + BitVec.ofNat 64 (o + u) := off_add_ofNat a
  by_cases c1 : i < 32
  · have := word_isSome (hp (i / 8) (by omega)) (i := i % 8) (Nat.mod_lt _ (by decide))
    rwa [e, Nat.div_add_mod] at this
  by_cases c2 : i < 152
  · have := word_isSome (hr ((i - 32) / 4) (by omega)) (i := (i - 32) % 4) (Nat.mod_lt _ (by decide))
    rwa [e, show 32 + 4 * ((i - 32) / 4) + (i - 32) % 4 = i by omega] at this
  by_cases c3 : i < 160
  · have := word_isSome hf (i := i - 152) (by omega)
    rwa [e, show 152 + (i - 152) = i by omega] at this
  by_cases c4 : i < 164
  · have := word_isSome h1 (i := i - 160) (by omega)
    rwa [e, show 160 + (i - 160) = i by omega] at this
  by_cases c5 : i < 168
  · have := word_isSome h2 (i := i - 164) (by omega)
    rwa [e, show 164 + (i - 164) = i by omega] at this
  · have := word_isSome h3 (i := i - 168) (by omega)
    rwa [e, show 168 + (i - 168) = i by omega] at this

theorem krowAt_of_restrictTo {d : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64} {r : Krow}
    (h : KrowAt (restrictTo d R) a r) : KrowAt d a r :=
  ⟨h.1, fun j hj => (WordAt.of_restrictTo (h.2.1 j hj)).1, h.2.2.1, fun j hj => (WordAt.of_restrictTo
      (h.2.2.2.1 j hj)).1,
    (WordAt.of_restrictTo h.2.2.2.2.1).1, (WordAt.of_restrictTo h.2.2.2.2.2.1).1,
    (WordAt.of_restrictTo h.2.2.2.2.2.2.1).1, (WordAt.of_restrictTo h.2.2.2.2.2.2.2).1⟩

/-- **An instruction in the restricted memory** is one in the memory. -/
theorem opAt_of_restrictTo {d : DataMem} {R : BitVec 64 → Prop} {a : BitVec 64} {op : Op}
    (h : OpAt (restrictTo d R) a op) : OpAt d a op := by
  obtain ⟨hm, hn, h⟩ := h
  have hb : ∀ {b bs}, BytesAt (restrictTo d R) b bs → BytesAt d b bs := fun h => (BytesAt.of_restrictTo h).1
  have hw : ∀ {b v}, U32At (restrictTo d R) b v → U32At d b v := fun h => (WordAt.of_restrictTo h).1
  refine ⟨fun i hi => ?_, hn, ?_⟩
  · have hi' := hm i hi
    rwa [restrictTo_get? (mem_of_restrictTo hi')] at hi'
  cases op with
  | xor x y z => exact ⟨hb h.1, hw h.2.1, hw h.2.2.1, hw h.2.2.2⟩
  | mul x y z => exact ⟨hb h.1, hw h.2.1, hw h.2.2.1, hw h.2.2.2⟩
  | set o k => exact ⟨hb h.1, hw h.2.1, hb h.2.2⟩
  | deref o1 o2 o3 mode => exact ⟨hb h.1, hw h.2.1, hw h.2.2.1, hw h.2.2.2⟩
  | jump oc od of => exact ⟨hb h.1, hw h.2.1, hw h.2.2.1, hw h.2.2.2⟩
  | keccak mm tail b8 cap out x flags =>
    obtain ⟨h0, ⟨hf, hp⟩, h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨hb h0, ⟨hb hf, ?_⟩, fun j => hw (h1 j), hw h2, hw h3, hw h4, hw h5, fun j => hw (h6 j)⟩
    split at hp <;> exact hb hp

theorem nw_le {a : BitVec 64} {n m : Nat} (h : NoWrap a n) (hm : m ≤ n) : NoWrap a m := by
  unfold NoWrap at h ⊢
  omega

section
variable [Host] {J : Job}

/-- **A row of the block has its addresses.** -/
theorem row_addr (hJ : Start J) {j : Nat} (hj : j < J.n) : ∃ ra ch rw, RowA J j ra ch rw := by
  obtain ⟨-, ⟨ta, hta, htr⟩, -⟩ := FillInv32.ctxAt_reads hJ.pre.2.1
  obtain ⟨hnw, hsz, cp, nc, hv, hall⟩ := htr.2.2.2.2.2.1
  have hsz' : J.st + j < J.a.trace.keccak.size := by
    have hlt : j < J.nR - J.st := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
    have : J.nR = J.a.trace.keccak.size := rfl
    omega
  obtain ⟨hncl, hnc, p, len, hvc, hlen, hnr, hrow⟩ := hall (J.st + j) hsz'
  have h42 : startG J.y J.m0 42 = ta := by
    show BitVec.ofNat 64 (wordOf J.m0.dmem (off J.y.ctx 24) 8) = ta
    rw [wordOf_usizeAt (UsizeAt.of_restrictTo hta).1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hkr : J.a.trace.keccak[J.st + j] = J.kr j := by
    unfold Job.kr
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz']
    rfl
  rw [hkr] at hrow
  refine ⟨_, _, _, ⟨by rw [h42], ⟨hnw, hnc, nw_le hnr (by decide)⟩, ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩,
    ⟨cp, (UsizeAt.of_restrictTo hv.choose_spec.2.1).1, rfl⟩, ⟨p, (UsizeAt.of_restrictTo hvc.choose_spec.2.1).1, rfl⟩,
    ⟨nc, (UsizeAt.of_restrictTo hv.choose_spec.2.2.1).1, hncl⟩,
    ⟨len, (UsizeAt.of_restrictTo hvc.choose_spec.2.2.1).1, hlen⟩, krowAt_of_restrictTo hrow⟩⟩
  · by_cases h : i < 24
    · exact fr_of (vec_isSome hv h)
    · have := usize_isSome hsz (i := i - 24) (by omega)
      rw [off_add_ofNat, show 24 + (i - 24) = i by omega] at this
      exact fr_of this
  · exact fr_of (vec_isSome hvc hi)
  · exact fr_of (krow_isSome hrow hi)

/-- **The row's instruction**, its `pc` below the program's length (`ctx`'s word, ghost 46). -/
theorem op_addr (hJ : Start J) :
    startG J.y J.m0 46 = BitVec.ofNat 64 J.a.prog.size ∧ J.a.prog.size < 2 ^ 64 ∧ ∀ pc, pc < J.a.prog.size →
      let op := startG J.y J.m0 45 + BitVec.ofNat 64 (48 * pc)
      NoWrap op 48 ∧ (∀ i < 48, RdB J (op + BitVec.ofNat 64 i)) ∧ OpAt J.m0.dmem op (J.a.prog.getD pc default) := by
  obtain ⟨-, -, -, -, ⟨pb, hpb, hsz, hop⟩, -⟩ := FillInv32.ctxAt_reads hJ.pre.2.1
  have h45 : startG J.y J.m0 45 = pb := by
    show BitVec.ofNat 64 (wordOf J.m0.dmem (off J.y.ctx 56) 8) = pb
    rw [wordOf_usizeAt (UsizeAt.of_restrictTo hpb).1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨?_, hsz.1, fun pc hpc => ?_⟩
  · show BitVec.ofNat 64 (wordOf J.m0.dmem (off J.y.ctx 64) 8) = _
    rw [wordOf_usizeAt (UsizeAt.of_restrictTo hsz).1]
  · have h := hop pc hpc
    have e : J.a.prog.getD pc default = J.a.prog[pc] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpc]
      rfl
    rw [h45, e]
    exact ⟨h.2.1, fun i hi => fr_of (h.1 i hi), opAt_of_restrictTo h⟩

end

end

end ProverAsm.Layout.FillJob.Keccak
