module

public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Push
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.ChunkCall
public import ProverAsm.Runtime.X64.GrowOneCopies

/-!
# `walk::<Mem>`'s `Set` handler (x86-64): the row pushed into a new chunk

From `3955` (the `Srow` table's `n` rows a multiple of `CHUNK`): `malloc(CHUNK · 16)` (`wMalloc`);
a null result calls `handle_error`, a stop; else, the chunks' `Vec` full, `grow_one` (`wMallocRet`);
then the new chunk's header (`wHdr`, 3968), and the push shared with the last chunk's (`wLast`,
`wRow`) to the back edge `5720`. `newChunkPushOk` (`WalkMem/RowChunkProof.lean`) gives the loop's
state after it.

- `set_hdrTail`: from 3968 to 5720, the header, the chunks' count, the row count and the row
  written (`HdrOut`).
- `set_newChunk`: from 3955, `PushPost` or a stop.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Set

open ProverX64V3Clmul.Runtime (GrowOneAbortFor GrowFits)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Statement.RawVec (RawVecAt)
open ProverAsm.Runtime.X64.GrowOneCopies (drowVecGrowOneSym)
open ProverAsm.Model.Execute (Op emitOf)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open LeanVM.Parameters (E)

/-! ## The new chunk's header's address -/

public section
variable [Host] {env : Env}

/-- The new chunk's header (`newHdrA`): the chunks' pointer `P` plus `24` times their count. -/
theorem newHdrA_eval {P : BitVec 64} {len : Nat} (h0 : env.load 0 1568 8 = P)
    (hbx : env.regs .rbx = BitVec.ofNat 64 len) :
    newHdrA.eval env = P + BitVec.ofNat 64 (24 * len) + BitVec.ofInt 64 0 := by
  simp only [newHdrA, Sym.eval, BinOp.apply, low_W64, ext_W64, h0, hbx]
  rw [ofNat_24, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero,
    show BitVec.ofNat 64 2 = 2 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
  ring

/-- A 32-bit truncation's value. -/
theorem trunc_toNat (x : Sym) : ((Sym.un .trunc .W32 x).eval env).toNat = (x.eval env).toNat % 2 ^ 32 := by
  simp only [Sym.eval, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  omega

/-- **`malloc`'s null test**: RAX `0`. -/
theorem null_eval (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env =
    false) : env.regs .rax ≠ 0 := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    beq_eq_false_iff_ne] at h
  exact h

/-- **`malloc`'s null test, taken**: RAX is `0`. -/
theorem null_eval_true (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env =
    true) : env.regs .rax = 0 := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    beq_iff_eq] at h
  exact h

/-- **The chunks' `Vec`'s test** (`cmp 1552(%rsp), %rbx`): its length `l` against its capacity
`cp`, both words. -/
theorem full_eval {l cp : Nat} (hl : env.load 0 1576 8 = BitVec.ofNat 64 l)
    (hc : env.load 0 1560 8 = BitVec.ofNat 64 cp) (hl64 : l < 2 ^ 64) (hc64 : cp < 2 ^ 64) :
    (SBool.not (.cmp .eq .W64 (.load 0 1576 8) (.load 0 1560 8))).eval env = !decide (l = cp) := by
  show (!CmpOp.apply .eq .W64 (env.load 0 1576 8) (env.load 0 1560 8)) = _
  rw [hl, hc]
  simp only [CmpOp.apply, low_W64]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    rwa [E1.toNat_ofNat_lt hl64, E1.toNat_ofNat_lt hc64] at this
  · rintro rfl; rfl

end

public section

variable [Host] {k : Nat} {c : Ctx} {s t : LS} {L : Nat} {m0 m : MachineData}

/-! ## From the new chunk's header to the back edge -/

/-- **The push into a new chunk, after the calls** (`set_hdrTail`'s end, at `m'` from `m5`): RSP
`R`; mapped memory kept, changed only in the chunks' count and the row count (`1568(%rsp)`, 16
bytes), the new header `hdr` and the row (16 bytes at `cp`); the count `len + 1`, the row count
`n + 1`, the header `(CHUNK, cp, 1)`, the row's `pc`, `fp`, R14 and the bytecode count `bc`, in 32
bits; EDI the pc. -/
@[expose] public def HdrOut (c : Ctx) (m5 : MachineData) (hdr cp : BitVec 64) (len n pcv fpv bc : Nat)
    (m' : MachineData) : Prop :=
  rspOf m' = c.R ∧ m'.df = false ∧ Kept m5.dmem m'.dmem ∧
    (∀ p, m'.dmem.get? p ≠ m5.dmem.get? p →
      InRange (c.slot 1568) 16 p ∨ InRange hdr 24 p ∨ InRange cp 16 p) ∧
    WordAt m'.dmem (c.slot 1568) 8 (len + 1) ∧ WordAt m'.dmem (c.slot 1576) 8 (n + 1) ∧
    VecHdrAt m'.dmem hdr ⟨BitVec.ofNat 64 chunkRows, cp⟩ 1 ∧
    WordAt m'.dmem cp 4 pcv ∧ WordAt m'.dmem (cp + 4#64) 4 fpv ∧
    WordAt m'.dmem (cp + 8#64) 4 ((reg m5 .r14).toNat % 2 ^ 32) ∧
    WordAt m'.dmem (cp + 12#64) 4 (bc % 2 ^ 32) ∧
    reg m' .rdi = BitVec.ofNat 64 pcv

omit [Host] in
/-- A frame slot `o` is region `0`'s `o + 8`. -/
theorem slot_eq8 (c : Ctx) (o : Nat) : c.slot o = c.R - 8#64 + BitVec.ofNat 64 (o + 8) := by
  simpa using c.slot_add o 0

/-- **From the new chunk's header (3968) to the back edge (5720)**: from the loop at `m` (for its
frame), at `m5` with the frame's locals kept, RSP `R`: the chunks' pointer `P` (`1560(%rsp)`) and
count `len` (RBX), the row count `n` (`1576(%rsp)`), the pc and `fp`, R15 the new
chunk `cp`; the header `hdr = P + 24 len` (24 bytes) and the row (16 bytes at `cp`) mapped, not
wrapping, apart from the fixed regions and from each other: `HdrOut`. -/
theorem set_hdrTail (hpl : Placed ExecuteMem.code k) (h : On c t L m) {m5 : MachineData}
    (hk5 : ∀ r ∈ c.fixedRegs, Mapped m5.dmem r.1 r.2) (hsl5 : KeepsSlots c m m5) (hrsp5 : rspOf m5 = c.R)
    (hdf5 : m5.df = false) {P cp : BitVec 64} {len n pcv fpv : Nat}
    (hP : WordAt m5.dmem (c.slot 1560) 8 P.toNat)
    (hn : WordAt m5.dmem (c.slot 1576) 8 n) (hpcW : WordAt m5.dmem (c.slot 20) 4 pcv)
    (hfpW : WordAt m5.dmem (c.slot 92) 4 fpv) {bc : Nat} (hbcW : WordAt m5.dmem (c.slot 1264) 8 bc)
    (hbx : reg m5 .rbx = BitVec.ofNat 64 len) (h15 : reg m5 .r15 = cp)
    (hlen64 : len + 1 < 2 ^ 64) (hn64 : n + 1 < 2 ^ 64)
    (hH : Mapped m5.dmem (P + BitVec.ofNat 64 (24 * len)) 24 ∧
      NoWrap (P + BitVec.ofNat 64 (24 * len)) 24 ∧
      ∀ r ∈ c.fixedRegs, Apart (P + BitVec.ofNat 64 (24 * len)) 24 r.1 r.2)
    (hC : Mapped m5.dmem cp 16 ∧ NoWrap cp 16 ∧ ∀ r ∈ c.fixedRegs, Apart cp 16 r.1 r.2)
    (hHC : Apart (P + BitVec.ofNat 64 (24 * len)) 24 cp 16) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 5720) ∧
      HdrOut c m5 (P + BitVec.ofNat 64 (24 * len)) cp len n pcv fpv bc st.data)
      ⟨m5, Host.addrOf (k + 3968)⟩ := by
  set hdr := P + BitVec.ofNat 64 (24 * len) with hhdr
  have hnwF : NoWrap (c.R - 8#64) frameBytes := h.frame_noWrap
  have hF : c.frameReg ∈ c.fixedRegs := List.mem_cons_self
  have hfb : frameBytes = 2696 := rfl
  -- Frame bytes: off the header and the row.
  have offH : ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ InRange hdr 24 p := fun p hp hq ↦
    not_inRange_of_apart' hH.2.1 hnwF (hH.2.2 _ hF) hq hp
  have offC : ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ InRange cp 16 p := fun p hp hq ↦
    not_inRange_of_apart' hC.2.1 hnwF (hC.2.2 _ hF) hq hp
  have slotF : ∀ p, slotBytes c p → InRange (c.R - 8#64) frameBytes p := fun p hp ↦
    (h.above_R (local_above (hl := false) hnwF (.inl hp))).1
  have frOff : ∀ {o N : Nat} (p : BitVec 64), o + N ≤ frameBytes → 0 < N →
      (InRange (c.R - 8#64 + BitVec.ofNat 64 o) N p ↔
        (c.R - 8#64).toNat + o ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + o + N) :=
    fun p hle hN ↦ inRange_off_iff hnwF hle hN
  have frIn : ∀ {o N : Nat} (p : BitVec 64), o + N ≤ frameBytes → 0 < N →
      InRange (c.R - 8#64 + BitVec.ofNat 64 o) N p → InRange (c.R - 8#64) frameBytes p :=
    fun p hle hN hp ↦ by
      have hnw' := hnwF
      unfold NoWrap at hnw'
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
      have := (frOff p hle hN).1 hp
      omega
  -- The `RowSet`'s bytes are no fixed local.
  have notSlotRows : ∀ p, InRange (c.R - 8#64 + BitVec.ofNat 64 1576) 16 p → ¬ slotBytes c p :=
    fun p hp ↦ (h.held.rowW_off (.inl (by
      have hr : c.rows = c.R - 8#64 + BitVec.ofNat 64 1496 := slot_eq8 c 1488
      rw [hr, inRange_off_iff hnwF (by decide)]
      have := (frOff p (by decide) (by decide)).1 hp
      omega))).2.2.2.2.2.2.2.1
  rw [slot_eq8] at hP hn hpcW hfpW hbcW
  -- 3968: the header.
  set env5 := c.env m5 [(hdr, 24)] [] 0 with henv5
  have hwf5 : env5.WFRo := h.env_wf_mapped hk5
    (fun e he ↦ by simp only [List.mem_singleton] at he; subst he; exact ⟨hH.1, hH.2.1⟩)
    (fun e he r hr ↦ by simp only [List.mem_singleton] at he; subst he; exact hH.2.2 r hr)
    (fun j j' e e' hj _ he he' ↦ by rcases j with _ | j <;> rcases j' with _ | j' <;> simp at he he' hj)
  have hb5 : env5.base 5 = hdr := E1.env_base5
  have h05 : env5.load 0 1568 8 = P := by
    rw [E1.load_of_wordAt (v := P.toNat) (by rw [E1.env_base0]; exact hP)]
    simp
  have hm5 : Match env5 s3968 m5 := h.handler_match_at hrsp5 hsl5 (by simp) (by simp) (by simp)
    (by simp) (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show newHdrA.eval env5 = env5.base 5 + BitVec.ofInt 64 0
      rw [hb5]; exact newHdrA_eval h05 hbx)
  obtain ⟨hw6, hc6, hcap6, hptr6, hlen6, hrsp6, hbx6, h126, h146⟩ := hdr_leaf
  refine walk_then hpl wHdr hwf5 ⟨trivial, trivial⟩ rfl hm5 ⟨fun st6 ⟨hm6, _, hpc6⟩ ↦ ?_, trivial⟩
  have hb0r5 : env5.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5r5 : env5.regions[5]? = some (hdr, 24) := rfl
  have hk6 : Kept m5.dmem st6.data.dmem := hm6.kept_ro hwf5
  have hs6 := hm6.sameOutside_within hwf5 hw6
  have hin6 : ∀ p, LeafW c m5 [(hdr, 24)] [] 0 [(0, 1576, 1584), (5, 0, 24)] p →
      InRange (c.R - 8#64 + BitVec.ofNat 64 1576) 8 p ∨ InRange hdr 24 p := by
    rintro p ⟨q, hq, b, sz, hbq, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp only at h1 h2
    · rw [hb0r5, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact .inl ((frOff p (by decide) (by decide)).2 ⟨h1, by omega⟩)
    · rw [hb5r5, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact .inr ((inRange_nw_iff hH.2.1).2 ⟨by omega, by omega⟩)
  have keep6 : ∀ p, ¬ InRange (c.R - 8#64 + BitVec.ofNat 64 1576) 8 p → ¬ InRange hdr 24 p →
      st6.data.dmem.get? p = m5.dmem.get? p := fun p h1 h2 ↦ hs6 p fun hw ↦ (hin6 p hw).elim h1 h2
  have hrbx5 : env5.regs .rbx = BitVec.ofNat 64 len := hbx
  have hcv : (Sym.bin .add .W64 (.reg .rbx) (.lit 1)).eval env5 = BitVec.ofNat 64 (len + 1) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hrbx5]
    rw [BitVec.ofNat_add]
  have hlenW6 : WordAt st6.data.dmem (c.R - 8#64 + BitVec.ofNat 64 1576) 8 (len + 1) := by
    have := wordAt_of_write hm6 hb0r5 (o := 1576) (n := 8) (by decide) hc6
      (by rw [hcv, E1.toNat_ofNat_lt hlen64]; exact hlen64)
    rwa [hcv, E1.toNat_ofNat_lt hlen64] at this
  have hcapW6 : WordAt st6.data.dmem (hdr + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 chunkRows).toNat :=
    wordAt_of_write hm6 hb5r5 (o := 0) (n := 8) (by decide) hcap6 (lt_of_lt_of_eq (BitVec.isLt _) (by norm_num))
  have hptrW6 : WordAt st6.data.dmem (hdr + BitVec.ofNat 64 8) 8 cp.toNat := by
    have := wordAt_of_write hm6 hb5r5 (o := 8) (n := 8) (by decide) hptr6
      (by show (reg m5 .r15).toNat < _; rw [h15]; exact lt_of_lt_of_eq cp.isLt (by norm_num))
    rwa [show (Sym.reg .r15).eval env5 = cp from h15] at this
  have hlenW0 : WordAt st6.data.dmem (hdr + BitVec.ofNat 64 16) 8 (BitVec.ofNat 64 0).toNat :=
    wordAt_of_write hm6 hb5r5 (o := 16) (n := 8) (by decide) hlen6 (lt_of_lt_of_eq (BitVec.isLt _) (by norm_num))
  have hrsp6' : rspOf st6.data = c.R := rsp_R hm6 hrsp6
  have hdf6 : st6.data.df = false := hm6.df.trans hdf5
  have hrbx6 : reg st6.data .rbx = BitVec.ofNat 64 (len + 1) := (hm6.regs .rbx _ hbx6).trans hcv
  have hr126 : reg st6.data .r12 = P := (hm6.regs .r12 _ h126).trans h05
  have hk6m : ∀ r ∈ c.fixedRegs, Mapped st6.data.dmem r.1 r.2 := fun r hr i hi ↦
    hk6 _ (hk5 r hr i hi)
  have hsl6 : KeepsSlots c m st6.data := fun p hp ↦
    (keep6 p (fun hq ↦ notSlotRows p (by
        have := (frOff p (by decide) (by decide)).1 hq
        exact (frOff p (by decide) (by decide)).2 (by omega)) hp) (offH p (slotF p hp))).trans (hsl5 p hp)
  -- 3976: the last chunk's header, the new one.
  have hwf6 : (c.env st6.data [] [] 0).WFRo := h.env_wf_mapped hk6m (by simp) (by simp) (by simp)
  have hm6' : Match (c.env st6.data [] [] 0) sNone st6.data :=
    h.handler_match_at hrsp6' hsl6 (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨hmem7, hrsp7, hbx7, h137, h127, h147⟩ := last_leaf
  refine walk_then hpl wLast hwf6 ⟨trivial, trivial⟩ hpc6 hm6'
    ⟨fun st7 ⟨hm7, _, hpc7⟩ ↦ ?_, trivial⟩
  have hd7 : st7.data.dmem = st6.data.dmem := hm7.dmem_eq_ro hwf6 hmem7
  have hl7 := lastHdr_eval (env := c.env st6.data [] [] 0) (kk := len) (P := P) hlen64 hr126 hrbx6
  have hrbx7 : reg st7.data .rbx = hdr := (hm7.regs .rbx _ hbx7).trans hl7
  have hr137 : reg st7.data .r13 =
      BitVec.ofNat 64 (len + 1) + BitVec.ofNat 64 (len + 1) * BitVec.ofNat 64 2 := by
    refine (hm7.regs .r13 _ h137).trans ?_
    show (c.env st6.data [] [] 0).regs .rbx + _ = _
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (c.env st6.data [] [] 0).regs .rbx = reg st6.data .rbx from rfl, hrbx6]
  have hr127 : reg st7.data .r12 = P := (hm7.regs .r12 _ h127).trans hr126
  have hrsp7' : rspOf st7.data = c.R := rsp_R hm7 hrsp7
  have hdf7 : st7.data.df = false := hm7.df.trans hdf6
  have hk7 : Kept m5.dmem st7.data.dmem := fun p hp ↦ by rw [hd7]; exact hk6 p hp
  have hk7m : ∀ r ∈ c.fixedRegs, Mapped st7.data.dmem r.1 r.2 := fun r hr i hi ↦
    hk7 _ (hk5 r hr i hi)
  have hsl7 : KeepsSlots c m st7.data := fun p hp ↦
    (congrArg (·.get? p) hd7).trans (hsl6 p hp)
  -- 3981: the row.
  set env7 := c.env st7.data [(hdr, 24), (cp, 16)] [] 0 with henv7
  have hwf7 : env7.WFRo := h.env_wf_mapped hk7m
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨fun i hi ↦ hk7 _ (hH.1 i hi), hH.2.1⟩
      · exact ⟨fun i hi ↦ hk7 _ (hC.1 i hi), hC.2.1⟩)
    (fun e he r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hH.2.2 r hr
      · exact hC.2.2 r hr)
    (fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | _ | j <;> rcases j' with _ | _ | j' <;> simp at he he' hj
      · subst he; subst he'; exact hHC
      · subst he; subst he'; exact hHC.symm)
  have hb5' : env7.base 5 = hdr := E1.env_base5
  have hb6' : env7.base 6 = cp :=
    Env.base_eq (show (c.fixedRegs ++ [(hdr, 24), (cp, 16)])[6]? = some (cp, 16) from rfl)
  have hlen5 : env7.load 5 16 8 = BitVec.ofNat 64 0 := by
    apply E1.load_of_wordAt
    rw [hb5']; show WordAt st7.data.dmem _ _ _; rw [hd7]; exact hlenW0
  have hcap5 : env7.load 5 0 8 = BitVec.ofNat 64 16384 := by
    apply E1.load_of_wordAt
    rw [hb5']; show WordAt st7.data.dmem _ _ _; rw [hd7]; exact hcapW6
  have hptr5 : env7.load 5 8 8 = cp := by
    rw [E1.load_of_wordAt (v := cp.toNat) (by
      rw [hb5']; show WordAt st7.data.dmem _ _ _; rw [hd7]; exact hptrW6)]
    simp
  have hne5 : (SBool.not (.cmp .eq .W64 (.load 5 16 8) (.load 5 0 8))).eval env7 = true := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hlen5, hcap5]
    decide
  have hm7' : Match env7 s3981 st7.data := h.handler_match_at hrsp7' hsl7 (by simp) (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show reg st7.data .rbx = env7.base 5 + BitVec.ofInt 64 0
      rw [hb5', hrbx7]; simp)
    (by simp)
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show endA.eval env7 = env7.base 5 + BitVec.ofInt 64 24
        rw [hb5']; exact endA_eval hr127 hr137
      · show rowA.eval env7 = env7.base 6 + BitVec.ofInt 64 0
        rw [hb6', rowA_eval hptr5 hlen5]; simp)
  obtain ⟨hw8, hcw, hlw, hw0, hw4, hw8', hw12, hrsp8, hrdi8⟩ := row_leaf
  refine walk_then hpl wRow hwf7 ⟨trivial, trivial, trivial⟩ hpc7 hm7'
    ⟨fun st8 ⟨hm8, _, hpc8⟩ ↦ ?_, fun st8 ⟨_, hc, _⟩ ↦ Bool.noConfusion (hne5.symm.trans hc.1),
      trivial⟩
  have hb0r7 : env7.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5r7 : env7.regions[5]? = some (hdr, 24) := rfl
  have hb6r7 : env7.regions[6]? = some (cp, 16) := rfl
  have hk8 : Kept st7.data.dmem st8.data.dmem := hm8.kept_ro hwf7
  have hs8 := hm8.sameOutside_within hwf7 hw8
  have hin8 : ∀ p, LeafW c st7.data [(hdr, 24), (cp, 16)] [] 0
      [(0, 1584, 1592), (5, 16, 24), (6, 0, 16)] p →
      InRange (c.R - 8#64 + BitVec.ofNat 64 1584) 8 p ∨ InRange (hdr + BitVec.ofNat 64 16) 8 p ∨
        InRange cp 16 p := by
    rintro p ⟨q, hq, b, sz, hbq, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only at h1 h2
    · rw [hb0r7, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact .inl ((frOff p (by decide) (by decide)).2 ⟨h1, by omega⟩)
    · rw [hb5r7, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact .inr (.inl ((inRange_off_iff hH.2.1 (by decide)).2 ⟨h1, by omega⟩))
    · rw [hb6r7, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact .inr (.inr ((inRange_nw_iff hC.2.1).2 ⟨by omega, by omega⟩))
  have keep8 : ∀ p, ¬ InRange (c.R - 8#64 + BitVec.ofNat 64 1584) 8 p →
      ¬ InRange (hdr + BitVec.ofNat 64 16) 8 p → ¬ InRange cp 16 p →
      st8.data.dmem.get? p = st7.data.dmem.get? p := fun p h1 h2 h3 ↦
    hs8 p fun hw ↦ (hin8 p hw).elim h1 fun h ↦ h.elim h2 h3
  -- Frame bytes the row's leaf did not write: off the header and the row.
  have keepF8 : ∀ p, InRange (c.R - 8#64) frameBytes p →
      ¬ InRange (c.R - 8#64 + BitVec.ofNat 64 1584) 8 p →
      st8.data.dmem.get? p = st7.data.dmem.get? p := fun p hf h1 ↦
    keep8 p h1 (fun hq ↦ offH p hf ((inRange_nw_iff hH.2.1).2
      (by have := (inRange_off_iff hH.2.1 (by decide)).1 hq; omega))) (offC p hf)
  have keepF6 : ∀ p, InRange (c.R - 8#64) frameBytes p →
      ¬ InRange (c.R - 8#64 + BitVec.ofNat 64 1576) 8 p →
      st6.data.dmem.get? p = m5.dmem.get? p := fun p hf h1 ↦ keep6 p h1 (offH p hf)
  have hn7 : WordAt st7.data.dmem (c.R - 8#64 + BitVec.ofNat 64 1584) 8 n := by
    rw [hd7]
    exact wordAt_keep hn fun p hp ↦ keepF6 p (frIn p (by decide) (by decide) hp) (fun hq ↦ by
      have := (frOff p (by decide) (by decide)).1 hq; have := (frOff p (by decide) (by decide)).1 hp; omega)
  have hpc7 : WordAt st7.data.dmem (c.R - 8#64 + BitVec.ofNat 64 28) 4 pcv := by
    rw [hd7]
    exact wordAt_keep hpcW fun p hp ↦ keepF6 p (frIn p (by decide) (by decide) hp) (fun hq ↦ by
      have := (frOff p (by decide) (by decide)).1 hq; have := (frOff p (by decide) (by decide)).1 hp; omega)
  have hfp7 : WordAt st7.data.dmem (c.R - 8#64 + BitVec.ofNat 64 100) 4 fpv := by
    rw [hd7]
    exact wordAt_keep hfpW fun p hp ↦ keepF6 p (frIn p (by decide) (by decide) hp) (fun hq ↦ by
      have := (frOff p (by decide) (by decide)).1 hq; have := (frOff p (by decide) (by decide)).1 hp; omega)
  have hbc7 : WordAt st7.data.dmem (c.R - 8#64 + BitVec.ofNat 64 1272) 8 bc := by
    rw [hd7]
    exact wordAt_keep hbcW fun p hp ↦ keepF6 p (frIn p (by decide) (by decide) hp) (fun hq ↦ by
      have := (frOff p (by decide) (by decide)).1 hq; have := (frOff p (by decide) (by decide)).1 hp; omega)
  have hbc64 : bc < 2 ^ 64 := by have := E1.wordAt_lt hbc7; simpa using this
  have hr147 : reg st7.data .r14 = reg m5 .r14 :=
    ((hm7.regs .r14 _ h147).trans (hm6.regs .r14 _ h146))
  -- The row count and the header's length.
  have hcntv : (Sym.bin .add .W64 (.load 0 1584 8) (.lit 1)).eval env7 = BitVec.ofNat 64 (n + 1) := by
    have hl : env7.load 0 1584 8 = BitVec.ofNat 64 n :=
      E1.load_of_wordAt (by rw [E1.env_base0]; exact hn7)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hl]
    rw [BitVec.ofNat_add]
  have hcntW : WordAt st8.data.dmem (c.R - 8#64 + BitVec.ofNat 64 1584) 8 (n + 1) := by
    have := wordAt_of_write hm8 hb0r7 (o := 1584) (n := 8) (by decide) hcw
      (by rw [hcntv, E1.toNat_ofNat_lt hn64]; exact hn64)
    rwa [hcntv, E1.toNat_ofNat_lt hn64] at this
  have hlv : (Sym.bin .add .W64 (.load 5 16 8) (.lit 1)).eval env7 = BitVec.ofNat 64 1 := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hlen5]
    rfl
  have hclenW : WordAt st8.data.dmem (hdr + BitVec.ofNat 64 16) 8 1 := by
    have := wordAt_of_write hm8 hb5r7 (o := 16) (n := 8) (by decide) hlw (by rw [hlv]; decide)
    rwa [hlv] at this
  -- The row's words.
  have hpc32 : pcv < 2 ^ 32 := E1.wordAt_lt hpc7
  have hfp32 : fpv < 2 ^ 32 := E1.wordAt_lt hfp7
  have hv0 : (Sym.load 0 28 4).eval env7 = BitVec.ofNat 64 pcv :=
    E1.load_of_wordAt (by rw [E1.env_base0]; exact hpc7)
  have hv4 : (Sym.load 0 100 4).eval env7 = BitVec.ofNat 64 fpv :=
    E1.load_of_wordAt (by rw [E1.env_base0]; exact hfp7)
  have hrow0 : WordAt st8.data.dmem (cp + BitVec.ofNat 64 0) 4 pcv := by
    have := wordAt_of_write hm8 hb6r7 (o := 0) (n := 4) (by decide) hw0
      (by rw [hv0, E1.toNat_ofNat_lt (by omega)]; exact hpc32)
    rwa [hv0, E1.toNat_ofNat_lt (by omega)] at this
  have hrow4 : WordAt st8.data.dmem (cp + BitVec.ofNat 64 4) 4 fpv := by
    have := wordAt_of_write hm8 hb6r7 (o := 4) (n := 4) (by decide) hw4
      (by rw [hv4, E1.toNat_ofNat_lt (by omega)]; exact hfp32)
    rwa [hv4, E1.toNat_ofNat_lt (by omega)] at this
  -- The header's capacity and pointer, from `wHdr`.
  have hdrKeep : ∀ {o v : Nat}, o + 8 ≤ 16 →
      WordAt st6.data.dmem (hdr + BitVec.ofNat 64 o) 8 v →
      WordAt st8.data.dmem (hdr + BitVec.ofNat 64 o) 8 v := fun hle hw ↦
    wordAt_keep hw fun p hp ↦ by
      have hp' := (inRange_off_iff (N := 8) hH.2.1 (by omega) (by decide)).1 hp
      have hph : InRange hdr 24 p := (inRange_nw_iff hH.2.1).2 ⟨by omega, by omega⟩
      rw [keep8 p (fun hq ↦ offH p (frIn p (by decide) (by decide) hq) hph)
          (fun hq ↦ by have := (inRange_off_iff hH.2.1 (by decide)).1 hq; omega)
          (fun hq ↦ not_inRange_of_apart' hH.2.1 hC.2.1 hHC hph hq),
        congrArg (·.get? p) hd7]
  have hle1 : 1 ≤ (BitVec.ofNat 64 chunkRows).toNat := by decide
  have hr14e : (Sym.reg .r14).eval env7 = reg m5 .r14 := hr147
  have hbce : (Sym.load 0 1272 8).eval env7 = BitVec.ofNat 64 bc :=
    E1.load_of_wordAt (by rw [E1.env_base0]; exact hbc7)
  have hrow8 : WordAt st8.data.dmem (cp + 8#64) 4 ((reg m5 .r14).toNat % 2 ^ 32) := by
    have := wordAt_of_write hm8 hb6r7 (o := 8) (n := 4) (by decide) hw8' (trunc_lt _)
    rw [trunc_toNat, hr14e] at this
    exact this
  have hrow12 : WordAt st8.data.dmem (cp + 12#64) 4 (bc % 2 ^ 32) := by
    have := wordAt_of_write hm8 hb6r7 (o := 12) (n := 4) (by decide) hw12 (trunc_lt _)
    rw [trunc_toNat, hbce, E1.toNat_ofNat_lt hbc64] at this
    exact this
  refine .done _ ⟨hpc8, rsp_R hm8 hrsp8, hm8.df.trans hdf7, fun p hp ↦ hk8 p (hk7 p hp), ?_, ?_,
    by rw [slot_eq8]; exact hcntW, ⟨?_, ?_, ?_, hle1⟩, by simpa using hrow0,
    by simpa using hrow4, hrow8, hrow12,
    (hm8.regs .rdi _ hrdi8).trans hv0⟩
  · -- The bytes changed.
    intro p hne
    by_contra hno
    simp only [not_or] at hno
    obtain ⟨h1, h2, h3⟩ := hno
    have h1' : ∀ {o : Nat}, 1576 ≤ o → o + 8 ≤ 1592 →
        ¬ InRange (c.R - 8#64 + BitVec.ofNat 64 o) 8 p := fun ho1 ho2 hq ↦ h1 (by
      rw [slot_eq8]
      have := (frOff p (by omega) (by decide)).1 hq
      exact (frOff p (by decide) (by decide)).2 (by omega))
    refine hne ?_
    rw [keep8 p (h1' (by decide) (by decide))
        (fun hq ↦ h2 ((inRange_nw_iff hH.2.1).2
          (by have := (inRange_off_iff hH.2.1 (by decide)).1 hq; omega))) h3,
      congrArg (·.get? p) hd7, keep6 p (h1' (by decide) (by decide)) h2]
  · -- The chunks' count.
    rw [slot_eq8]
    exact wordAt_keep hlenW6 fun p hp ↦ by
      have := (frOff p (by decide) (by decide)).1 hp
      rw [keepF8 p (frIn p (by decide) (by decide) hp) (fun hq ↦ by
        have := (frOff p (by decide) (by decide)).1 hq; omega), congrArg (·.get? p) hd7]
  · have := hdrKeep (o := 0) (by decide) hcapW6
    simpa using this
  · exact hdrKeep (o := 8) (by decide) hptrW6
  · exact hclenW

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Set
