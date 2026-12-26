module

public import ProverX64V3Clmul.Execute.WalkMem.ReadLeaf
public import ProverX64V3Clmul.Execute.WalkMem.E5.Read
public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
public import ProverX64V3Clmul.Execute.WalkMem.Run

/-!
# `walk::<Mem>`'s inlined `Machine::read` (x86-64): the unwritten read pushed, from any leaf

After the read's first store (`ReadLeaf.lean`), a cell not written is pushed on the `Mem`'s
unwritten reads (`execute.rs:674`, `self.unwritten_reads.push(a)`): `RawVec<u32>::grow_one` on a
full `Vec` (`ReadsGrowOneSpec`), then, at a cut where a register `r` holds the `Vec`'s length, the
`Vec`'s pointer (the `Mem`'s `32`) plus `4 r` gets `a`'s low 32 bits and the length (the `Mem`'s
`40`) one more. Every handler that reads a cell (`Deref`, `Xor`/`Mul`, `Jump`) inlines it with its
own registers.

- `pushSlot`, `pushA r`, `pushSG r rpm`: the slot, its address with the length in `r`, the cut's
  state (the registers `rpm` the `Mem`'s pointer; `pushS r` with none).
- `On.push_env`: the cut's environment (the slot region `5`) well formed and matched.
- `On.push_leaf`: a leaf of a walk from it that wrote the length `n + 1` and the slot `a`, RSP back
  at `R`: the loop at the `Mem` with `a` pushed; a step; the frame kept.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.WalkMem.E3 (sub_mapped sub_noWrap sub_apart)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The unwritten reads' slot `n`: the `Vec`'s pointer plus `4 n`. -/
def pushSlot (h : VecHdr) (n : Nat) : BitVec 64 := h.ptr + BitVec.ofNat 64 (4 * n)

/-- The slot's address, the length in `r`: the `Mem`'s `32` plus `4 r`. -/
def pushA (r : Reg64) : Sym := .bin .add .W64 (.load 2 32 8) (.bin .mul .W64 (.reg r) (.lit 4))

/-- At a push, the length in `r`, the registers `rpm` the `Mem`'s pointer: region `5` the slot
(4 bytes). -/
def pushSG (r : Reg64) (rpm : List Reg64) : SState :=
  handlerS [4] [] (rpm.map fun x ↦ (x, .ptr 2 0)) [] [(pushA r, 5, 0)]

/-- At a push, the length in `r`: region `5` the slot (4 bytes). -/
def pushS (r : Reg64) : SState := pushSG r []

variable [Host] {c : Ctx} {s : LS} {L : Nat}

/-- **The push's environment**: the slot `pushSlot rd n` (region `5`), `n` below the capacity, is
mapped, apart from the fixed regions; with the length `n` in `r` and the `Mem`'s pointer in `rpm`,
the machine matches `pushSG r rpm`. -/
theorem On.push_env {m : MachineData} (h : On c s L m)
    (hlt : s.mem.unwrittenReads.size < s.hm.rd.cap.toNat) (ret : BitVec 64) {r : Reg64}
    (hr : reg m r = BitVec.ofNat 64 s.mem.unwrittenReads.size) {rpm : List Reg64}
    (hrpm : ∀ x ∈ rpm, reg m x = c.ma) :
    (c.env m [(pushSlot s.hm.rd s.mem.unwrittenReads.size, 4)] [] ret).WFRo ∧
      Match (c.env m [(pushSlot s.hm.rd s.mem.unwrittenReads.size, 4)] [] ret) (pushSG r rpm) m := by
  set n := s.mem.unwrittenReads.size with hn
  have H := h.held
  have hrd := H.mem.reads
  have hcap0 : s.hm.rd.cap ≠ 0 := fun h0 ↦ by rw [h0] at hlt; simp at hlt
  have hblk : (s.hm.rd.ptr, 4 * s.hm.rd.cap.toNat) ∈ s.hm.rd.block 4 := by
    simp only [VecHdr.block, List.mem_ite_nil_left, List.mem_singleton]; exact ⟨hcap0, trivial⟩
  have hB : (s.hm.rd.ptr, 4 * s.hm.rd.cap.toNat) ∈ s.blocks := LS.mem_blocks.1 (mem_blocks_rd hblk)
  have hlive := H.live _ hB
  have hle : 4 * n + 4 ≤ 4 * s.hm.rd.cap.toNat := by omega
  have hfixB : ∀ r ∈ c.fixedRegs, Apart s.hm.rd.ptr (4 * s.hm.rd.cap.toNat) r.1 r.2 := by
    intro r hr
    have hp := H.disj.2
    unfold LS.regions at hp
    exact ((List.pairwise_append.mp hp).2.2 r hr _ hB).symm
  set env := c.env m [(pushSlot s.hm.rd n, 4)] [] ret with henv
  have hwf : env.WFRo := h.env_wf
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact ⟨sub_mapped hlive.2.1 hle, sub_noWrap hlive.2.2 hle (Nat.zero_lt_succ 3)⟩)
    (fun e he r hr ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact sub_apart hlive.2.2 hle (Nat.zero_lt_succ 3) (hfixB r hr))
    (fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at he he' hj)
  have hb5 : env.regions[5]? = some (pushSlot s.hm.rd n, 4) := rfl
  have hptrW : WordAt m.dmem (c.ma + BitVec.ofNat 64 32) 8 s.hm.rd.ptr.toNat := by
    have := hrd.1.2.1; rwa [BitVec.add_assoc] at this
  have hptr : env.load 2 32 8 = s.hm.rd.ptr :=
    (E3.mem_load hptrW).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hb2 : env.regions[2]? = some (c.ma, memBytes) := rfl
  refine ⟨hwf, h.handler_match (by simp) (by simp) (fun q hq ↦ ?_) (by simp) (fun p hp ↦ ?_)⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    show reg m x = _
    rw [hrpm x hx]
    have := eval_ptr hb2 0
    simpa using this.symm
  simp only [List.mem_singleton] at hp; subst hp
  show BinOp.apply .add .W64 (env.load 2 32 8)
    (BinOp.apply .mul .W64 (env.regs r) (BitVec.ofNat 64 4)) = env.base 5 + BitVec.ofInt 64 0
  rw [Env.base_eq hb5, hptr, show env.regs r = _ from hr]
  simp only [BinOp.apply, low_W64, ext_W64, pushSlot]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  omega

/-- **The push, from a leaf**: from the loop at `s` at `m`, `n` (the unwritten reads' length)
below the capacity, a leaf of a walk from the push's environment whose writes lie in the length
(the `Mem`'s `[40, 48)`, `tl`, evaluating to `n + 1`) and the slot (region `5`, `ta`, evaluating to
`a < 2^32`), RSP back at `R`: the loop with `a` pushed, a step, every frame byte kept. -/
theorem On.push_leaf {m m' : MachineData} (h : On c s L m)
    (hlt : s.mem.unwrittenReads.size < s.hm.rd.cap.toNat) {a : Nat} (ha : a < 2 ^ 32)
    {ret : BitVec 64} {S : SState}
    (hm : Match (c.env m [(pushSlot s.hm.rd s.mem.unwrittenReads.size, 4)] [] ret) S m')
    (hwf : (c.env m [(pushSlot s.hm.rd s.mem.unwrittenReads.size, 4)] [] ret).WFRo)
    (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hw : writesWithin S [(2, 40, 48), (5, 0, 4)] = true) {tl ta : Sym}
    (hwl : ∀ i < 8, findWrite 2 (40 + i) S.mem = some (tl, i))
    (htl : tl.eval (c.env m [(pushSlot s.hm.rd s.mem.unwrittenReads.size, 4)] [] ret) =
      BitVec.ofNat 64 (s.mem.unwrittenReads.size + 1))
    (hws : ∀ i < 4, findWrite 5 i S.mem = some (ta, i))
    (hta : ta.eval (c.env m [(pushSlot s.hm.rd s.mem.unwrittenReads.size, 4)] [] ret) =
      BitVec.ofNat 64 a) :
    On c { s with mem := { s.mem with unwrittenReads := s.mem.unwrittenReads.push a } } L m' ∧
      Step c s { s with mem := { s.mem with unwrittenReads := s.mem.unwrittenReads.push a } } []
        m m' ∧
      ∀ p, InRange (c.R - 8#64) frameBytes p → m'.dmem.get? p = m.dmem.get? p := by
  set x := s.mem with hx
  set n := x.unwrittenReads.size with hn
  have H := h.held
  have hD := H.memHeld.disj
  have hrd := H.mem.reads
  have hnwF := h.frame_noWrap
  have hnwM : NoWrap c.ma memBytes := h.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])
  have hcap0 : s.hm.rd.cap ≠ 0 := fun h0 ↦ by rw [h0] at hlt; simp at hlt
  have hblk : (s.hm.rd.ptr, 4 * s.hm.rd.cap.toNat) ∈ s.hm.rd.block 4 := by
    simp only [VecHdr.block, List.mem_ite_nil_left, List.mem_singleton]; exact ⟨hcap0, trivial⟩
  have hBm : (s.hm.rd.ptr, 4 * s.hm.rd.cap.toNat) ∈ s.hm.blocks x := mem_blocks_rd hblk
  have hB : (s.hm.rd.ptr, 4 * s.hm.rd.cap.toNat) ∈ s.blocks := LS.mem_blocks.1 hBm
  have hlive := H.live _ hB
  have hle : 4 * n + 4 ≤ 4 * s.hm.rd.cap.toNat := by omega
  have hapBM : Apart s.hm.rd.ptr (4 * s.hm.rd.cap.toNat) c.ma memBytes := by
    have hp := H.disj.2
    unfold LS.regions at hp
    exact ((List.pairwise_append.mp hp).2.2 (c.ma, memBytes) (by simp [Ctx.fixedRegs]) _ hB).symm
  set env := c.env m [(pushSlot s.hm.rd n, 4)] [] ret with henv
  have hb5 : env.regions[5]? = some (pushSlot s.hm.rd n, 4) := rfl
  have hb2 : env.regions[2]? = some (c.ma, memBytes) := rfl
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hk : Kept m.dmem m'.dmem := hm.kept_ro hwf
  have hs := hm.sameOutside_within hwf hw
  have hnwS : NoWrap (pushSlot s.hm.rd n) 4 := sub_noWrap hlive.2.2 hle (by decide)
  have hslotB : ∀ {p}, InRange (pushSlot s.hm.rd n) 4 p →
      InRange s.hm.rd.ptr (4 * s.hm.rd.cap.toNat) p := fun hp ↦
    Hints.inRange_sub (o := 4 * n) hle hp
  have m40 : ∀ {p}, InRange (c.ma + 40#64) 8 p → InRange c.ma memBytes p := fun hp ↦
    SegWalk.inRange_of_off (o := 40) (k := 8) hnwM (by decide) hp
  -- A written byte: the length's or the slot's.
  have cls : ∀ p, limW env [(2, 40, 48), (5, 0, 4)] p →
      InRange (c.ma + 40#64) 8 p ∨ InRange (pushSlot s.hm.rd n) 4 p := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [hb2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      refine .inl ?_
      have ht : (c.ma + 40#64).toNat = c.ma.toNat + 40 :=
        E3.sub_toNat hnwM (n := 8) (by decide) (by decide)
      have hMb : memBytes = 768 := rfl
      unfold NoWrap at hnwM
      rw [Runtime.inRange_iff (by rw [ht]; omega), ht]; omega
    · rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      refine .inr ?_
      have hnwS' := hnwS
      unfold NoWrap at hnwS'
      rw [Runtime.inRange_iff hnwS']; omega
  have notM : ∀ {p}, InRange (pushSlot s.hm.rd n) 4 p → ¬ InRange c.ma memBytes p := fun hp hm' ↦
    not_inRange_of_apart' hlive.2.2 hnwM hapBM (hslotB hp) hm'
  have notF : ∀ {p}, InRange (c.R - 8#64) frameBytes p → limW env [(2, 40, 48), (5, 0, 4)] p →
      False := fun hf hw' ↦ by
    rcases cls _ hw' with h7 | hc
    · exact not_inRange_of_apart' hnwF hnwM
        (h.fixed_apart (i := 0) (j := 2) (a := c.frameReg) (b := (c.ma, memBytes)) (by decide)
          rfl rfl) hf (m40 h7)
    · exact H.frame_not_block hf ⟨_, hB, hslotB hc⟩
  have hframe : ∀ p, InRange (c.R - 8#64) frameBytes p → m'.dmem.get? p = m.dmem.get? p :=
    fun p hp ↦ hs p (notF hp)
  -- The new length and the pushed element.
  have hlenW : WordAt m'.dmem (c.ma + BitVec.ofNat 64 40) 8 (n + 1) :=
    Pool.Fixups.wordAt_of_write hm hb2 (off := 40) (by decide) hwl htl
      (by have := (hrd.1.2.2.2 : n ≤ _); have := s.hm.rd.cap.isLt; omega) (by decide)
  have helt : WordAt m'.dmem (pushSlot s.hm.rd n + BitVec.ofNat 64 0) 4 a :=
    Pool.Fixups.wordAt_of_write hm hb5 (off := 0) (by decide)
      (fun i hi ↦ by simpa using hws i hi) hta (by omega) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at helt
  -- The `Mem`'s bytes off the length kept.
  have keepMa : ∀ {o len : Nat}, o + len ≤ memBytes → (48 ≤ o ∨ o + len ≤ 40) →
      ∀ p, InRange (c.ma + BitVec.ofNat 64 o) len p → m'.dmem.get? p = m.dmem.get? p :=
    fun hle hsep p hp ↦ hs p fun hw ↦ by
      rcases cls p hw with h7 | hc
      · exact SegWalk.not_both_off hnwM (o := 40) (k := 8) (by decide) hle hsep h7 hp
      · exact notM hc (SegWalk.inRange_of_off hnwM hle hp)
  have e32 : c.ma + 24#64 + 8#64 = c.ma + BitVec.ofNat 64 32 := by rw [BitVec.add_assoc]; rfl
  have e40 : c.ma + 24#64 + 16#64 = c.ma + BitVec.ofNat 64 40 := by rw [BitVec.add_assoc]; rfl
  have hv : VecHdrAt m'.dmem (c.ma + 24#64) s.hm.rd (n + 1) := by
    refine ⟨wordAt_keep hrd.1.1 fun p hp ↦ keepMa (o := 24) (len := 8) (by decide) (.inr (by decide))
      p hp, ?_, by rw [e40]; exact hlenW, by omega⟩
    rw [e32]
    have := hrd.1.2.1
    rw [e32] at this
    exact wordAt_keep this fun p hp ↦ keepMa (o := 32) (len := 8) (by decide) (.inr (by decide)) p hp
  have hold : ∀ i (hi : i < x.unwrittenReads.size),
      WordAt m'.dmem (s.hm.rd.ptr + BitVec.ofNat 64 (4 * i)) 4 x.unwrittenReads[i] :=
    fun i hi ↦ wordAt_keep (hrd.2 i hi) fun p hp ↦ hs p fun hw ↦ by
      have hle' : 4 * i + 4 ≤ 4 * s.hm.rd.cap.toNat := by omega
      rcases cls p hw with h7 | hc
      · exact not_inRange_of_apart' hlive.2.2 hnwM hapBM (Hints.inRange_sub hle' hp) (m40 h7)
      · exact SegWalk.not_both_off hlive.2.2 (o := 4 * i) (k := 4) (o' := 4 * n) (k' := 4) hle' hle
          (by omega) hp hc
  have hrd' : MemReadsAt m'.dmem (c.ma + 24#64) s.hm.rd (x.unwrittenReads.push a) :=
    MemReadsAt.push hv hold helt
  -- The `Mem` with `a` pushed.
  have e696 : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hE : s.hm.t.mask = 0 → NoWrap s.hm.ctrl 16 ∧ BytesAt m.dmem s.hm.ctrl (List.replicate 16 0xFF) :=
    fun hm0 ↦ by
      have hmask := H.mem.mem.links.hdr.mask
      rw [e696, hm0] at hmask
      obtain ⟨hnw, hbt, -⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask
      exact ⟨hnw, hbt⟩
  have hEall : s.hm.t.mask = 0 → ∀ r ∈ s.regions c, Apart s.hm.ctrl 16 r.1 r.2 := fun hm0 ↦ by
    have hmask := H.mem.mem.links.hdr.mask
    rw [e696, hm0] at hmask
    exact (H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask).2.2.2.2
  have inRegs : ∀ {q}, q ∈ (c.ma, memBytes) :: s.hm.blocks x → q ∈ s.regions c := fun hq ↦ by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact List.mem_append_left _ (by simp [Ctx.fixedRegs])
    · exact List.mem_append_right _ (LS.mem_blocks.1 hq)
  have hnw24 : NoWrap (c.ma + 24#64) 24 := sub_noWrap hnwM (o := 24) (by decide) (by decide)
  have hfull : MemFullAt m'.dmem c.ma s.hm { x with unwrittenReads := x.unwrittenReads.push a } :=
    MemFullAt.agree_reads H.mem hD hE (fun hm0 q hq ↦ hEall hm0 q (inRegs hq))
      (fun p _ h24 hrdB ↦ hs p fun hw ↦ by
        rcases cls p hw with h7 | hc
        · rw [← e40] at h7
          exact h24 (SegWalk.inRange_of_off (o := 16) (k := 8) hnw24 (by decide) h7)
        · exact hrdB ⟨_, hblk, hslotB hc⟩) hrd'
  have hrsp' : rspOf m' = c.R := by
    show m'.regs.get64 .rsp = c.R
    rw [hm.regs .rsp _ hrsp]
    exact (eval_ptr hb0 8).trans (BitVec.sub_add_cancel _ _)
  have inMem : ∀ p, limW env [(2, 40, 48), (5, 0, 4)] p →
      InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p := fun p hw ↦ by
    rcases cls p hw with h7 | hc
    · exact ⟨_, List.mem_cons_self, m40 h7⟩
    · exact ⟨_, List.mem_cons_of_mem _ hBm, hslotB hc⟩
  refine ⟨On.of_mem h hrsp' (hm.df.trans h.df) hk hs (fun p hw ↦ .inr (inMem p hw)) hfull rfl
      fun p hp ↦ hp.elim (keepMa (o := 728) (len := 8) (by decide) (.inl (by decide)) p)
        fun hp ↦ keepMa (o := 764) (len := 4) (by decide) (.inl (by decide)) p hp.2,
    Step.of_mem h hk hs (fun p hw ↦ by
      obtain ⟨q, hq, hpq⟩ := inMem p hw
      exact ⟨q, inRegs hq, hpq⟩) rfl, hframe⟩

end

end ProverX64V3Clmul.Execute.WalkMem
