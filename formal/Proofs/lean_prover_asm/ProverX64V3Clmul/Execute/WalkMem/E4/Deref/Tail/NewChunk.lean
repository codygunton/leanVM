module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Ok
public import ProverX64V3Clmul.Execute.WalkMem.RowChunkProof

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the row pushed into a new chunk

From `5309` (the `Drow` table's `n` rows a multiple of `CHUNK`): `malloc(CHUNK · 24)` (null:
`handle_error`, a stop), `grow_one` of the chunks' `Vec` when it is full, the new chunk's header
(`5322`), then the row's walks (`5330`, `5335`, `5340`) into the new chunk, to the back edge `5720`
(`newChunkOk`). The loop's state after it is `newChunkPushOk`'s (`RowChunkProof.lean`).

- `at5322`: from the new chunk's header to the back edge, at a machine past the calls (`FrameAt`
  from the loop's state at `5309`, the frame above `R` kept off the `Drow` table).
- `newChunkOk`: `NewChunkOk`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3
open ProverAsm.Model.Execute (emitOf)
open ProverAsm.Statement.RawVec (GrowOneSpecFor GrowOnePostFor RawVecAt)
open LeanVM.Semantics (DerefMode)

@[expose] public section

/-- `RawVec<Vec<Drow>>::grow_one`, the chunks' `Vec`'s. -/
def growChunksSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5trace4DrowEE8grow_oneB18_"

variable [Host] {k : Nat} {c : Ctx} {s0 s : LS} {L : Nat} {m0 m : MachineData}

/-! ## Addresses -/

omit [Host] in
/-- The `Drow` table, table `3`. -/
theorem tableAddr_three : tableAddr c 3 = tbl3 c := by
  simp only [tableAddr, tbl3, Ctx.rows, Ctx.slot, BitVec.add_assoc]; rfl

omit [Host] in
/-- A word of the `Drow` table as region `0`'s. -/
theorem tbl3_off (o : Nat) : tbl3 c + BitVec.ofNat 64 o = c.R - 8#64 + BitVec.ofNat 64 (1592 + o) :=
  c.slot_add 1584 o

omit [Host] in
/-- **A byte of the `Drow` table's `[o, o + n)`**, as region `0`'s bytes `[1592 + o, 1592 + o + n)`. -/
theorem tbl3_range (hnw : NoWrap (c.R - 8#64) frameBytes) {o n : Nat} (h : 1592 + o + n ≤ frameBytes)
    (hn : 0 < n) {p : BitVec 64} :
    InRange (tbl3 c + BitVec.ofNat 64 o) n p ↔
      (c.R - 8#64).toNat + (1592 + o) ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + (1592 + o) + n := by
  rw [tbl3_off]; exact inRange_off_iff hnw h hn

section
variable [Kraken.Labels] {env : Env}

omit [Host] in
/-- **The new chunk's header** (`newHdrA`): `24 n` past the chunks' pointer `P`, RBX `n`. -/
theorem newHdrA_eval {P : BitVec 64} {n : Nat} (hp : env.load 0 1600 8 = P)
    (hbx : env.regs .rbx = BitVec.ofNat 64 n) :
    newHdrA.eval env = P + BitVec.ofNat 64 (24 * n) + BitVec.ofInt 64 0 := by
  simp only [newHdrA, Sym.eval, BinOp.apply, low_W64, ext_W64, hp, hbx]
  rw [ofNat_24, show BitVec.ofInt 64 0 = 0 by decide,
    show BitVec.ofNat 64 2 = 2 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
  ring

end

/-! ## A call's return slot -/

/-- **The return slot below `R` is a spill byte**. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.ret_scratch {L : Nat} (h : On c s L m)
    {p : BitVec 64} (hp : (c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + 8) :
    OpScratch c s p := by
  have hnw := h.frame_noWrap
  obtain ⟨hf, hn, hs⟩ := h.range_free (lo := 0) (hi := 8) (by decide) (p := p) ⟨by omega, hp.2⟩
  refine ⟨hf, hn, fun hl ↦ ?_⟩
  have hR : InRange c.R walkFrame p := local_above (hl := false) hnw (by
    rcases hl with hl | hl
    · exact .inl hl
    · exact .inr (.inl hl))
  exact not_leafW_ret (m := m) (ex := []) (ro := []) (ret := 0) hnw hR
    ⟨_, List.mem_singleton_self _, _, _, rfl, by simpa using hp.1, by simpa using hp.2⟩

/-- **A call leaf that wrote only its return slot** (region `0`'s `[0, 8)`), from a machine `x` of
the frame: a spill leaf from `x`, the frame above `R` kept. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.retSpill {L : Nat} (h : On c s L m)
    {x : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hwf : (c.env x ex ro ret).WFRo) {S : SState} {st : MachineData}
    (hm : Match (c.env x ex ro ret) S st) (hw : writesWithin S [(0, 0, 8)] = true) :
    SpillLeaf c s x st ∧ FrameKept c x st := by
  have hnw := h.frame_noWrap
  have hs := hm.sameOutside_within hwf hw
  refine ⟨⟨hm.kept_ro hwf, LeafW c x ex ro ret [(0, 0, 8)], hs, fun p hp ↦ ?_⟩,
    fun p hp _ ↦ hs p (not_leafW_ret hnw hp)⟩
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
  simp only [List.mem_singleton] at hq
  subst hq
  have hb0 : (c.env x ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact h.ret_scratch ⟨by simpa using h1, by simpa using h2⟩

/-! ## From the new chunk's header to the back edge -/

omit [Host] in
/-- A slot's bytes, off the `Drow` table. -/
theorem slot_not_tbl3 (hnw : NoWrap (c.R - 8#64) frameBytes) {o n : Nat} (hle : o + 8 + n ≤ frameBytes)
    (hn : 0 < n) (hout : o + n ≤ 1584 ∨ 1616 ≤ o) {p : BitVec 64} (hp : InRange (c.slot o) n p) :
    ¬ InRange (tbl3 c) 32 p := fun ht ↦ by
  have h1 := slot_range hnw hle hn hp
  have h2 := slot_range hnw (o := 1584) (n := 32) (by decide) (by decide) ht
  omega

/-- **A region apart from the frame** has no byte at `R` or above. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.not_above {L : Nat} (h : On c s L m)
    {a : BitVec 64} {n : Nat} (hnw : NoWrap a n) (hap : Apart a n (c.R - 8#64) frameBytes)
    {p : BitVec 64} (hp : InRange a n p) : ¬ InRange c.R walkFrame p := fun hR ↦
  not_inRange_of_apart hap hnw h.frame_noWrap hp (h.above_R hR).1

/-- **From the new chunk's header** (`5322`) **to the back edge**, at a machine `x` past the calls:
the frame (from the loop's state at `m`, kept above `R` off the `Drow` table), the chunks' `Vec`
`o'` with room for one more header, the chunk `cp`, RBX the chunks' count, R15 the chunk. The
loop's state after the push is `fin`'s (`newChunkPushOk`). -/
theorem at5322 (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0) {sb : LS}
    (hrun : OpRun c s0 L m0 sb m)
    (hsame : sb.r = s0.r ∧ sb.ks = s0.ks ∧ sb.es = s0.es ∧ sb.rh = s0.rh ∧ sb.hk = s0.hk)
    {a2 a3 : Nat} (hmem : sb.mem = derefBumps s.mem a2 a3) {o1 o2 o3 : Nat} {mode : DerefMode}
    (hins : OpIns (.deref o1 o2 o3 mode) (ProverAsm.Model.Trace.insAt c.prog s0.r.pc))
    {n : Nat} (hn : RowsAt m.dmem (tbl3 c) (tableHdr sb.rh 3) n)
    {x : MachineData} (hrsp : rspOf x = c.R) (hdf : x.df = false) (hk : Kept m.dmem x.dmem)
    (hfk : FrameKept c m x) {o' : VecHdr} (hraw : RawVecAt x.dmem (tbl3 c) o')
    (hcnt : WordAt x.dmem (tbl3 c + 24#64) 8 n)
    (hlt : (tableHdr sb.rh 3).chunks.length < o'.cap.toNat)
    (hmapO : Mapped x.dmem o'.ptr (24 * o'.cap.toNat)) (hnwO : NoWrap o'.ptr (24 * o'.cap.toNat))
    (hfixO : ∀ r ∈ c.fixedRegs, Apart o'.ptr (24 * o'.cap.toNat) r.1 r.2)
    {cp : BitVec 64} (hmapC : Mapped x.dmem cp (24 * chunkRows)) (hnwC : NoWrap cp (24 * chunkRows))
    (hfixC : ∀ r ∈ c.fixedRegs, Apart cp (24 * chunkRows) r.1 r.2)
    (hOC : Apart o'.ptr (24 * o'.cap.toNat) cp (24 * chunkRows))
    (hbx : reg x .rbx = BitVec.ofNat 64 (tableHdr sb.rh 3).chunks.length) (h15 : reg x .r15 = cp)
    (hpcW : WordAt x.dmem (c.slot 20) 4 s0.r.pc) (hfpW : WordAt x.dmem (c.slot 92) 4 s0.r.fp)
    (fin : ∀ (cs : List Nat) (br : Nat) (m' : MachineData), cs.length = 3 →
      rspOf m' = c.R → m'.df = false → Kept x.dmem m'.dmem →
      VecHdrAt m'.dmem (tableAddr c 3) o' ((tableHdr sb.rh 3).chunks.length + 1) →
      (∀ i < 16, m'.dmem.get? (tableAddr c 3 + BitVec.ofNat 64 i) =
        x.dmem.get? (tableAddr c 3 + BitVec.ofNat 64 i)) →
      VecHdrAt m'.dmem (o'.ptr + BitVec.ofNat 64 (24 * (tableHdr sb.rh 3).chunks.length))
        ⟨BitVec.ofNat 64 chunkRows, cp⟩ 1 →
      WordAt m'.dmem (tableAddr c 3 + 24#64) 8 (n + 1) →
      (∀ f ∈ rowFields (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)) cs br,
        WordAt m'.dmem (cp + BitVec.ofNat 64 f.1) f.2.1 f.2.2) →
      (∀ p, m'.dmem.get? p ≠ x.dmem.get? p → OpScratch c sb p ∨ InRange (tableAddr c 3) 32 p ∨
        InRange (o'.ptr + BitVec.ofNat 64 (24 * (tableHdr sb.rh 3).chunks.length)) 24 p ∨
        InRange cp (rowBytes.getD 3 0 * chunkRows) p) →
      ∃ σ' : RtState,
        On c (sb.withChunk σ' (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)) 3 o' cp) L m' ∧
        Step c sb (sb.withChunk σ' (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)) 3 o' cp)
          [] m m' ∧ KeepsLocals c false m m') :
    Eventually (step1 Host.exe) (fun st ↦
      TailPost c k s0 L m0 (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)) a2 a3 s st ∨
        AtStop st) ⟨x, Host.addrOf (k + 5322)⟩ := by
  set e := emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode) with he
  have hon := hrun.on
  have H := hon.held
  have hnw := hon.frame_noWrap
  have hF : c.frameReg ∈ c.fixedRegs := List.mem_cons_self
  have hfb : frameBytes = 2696 := rfl
  generalize hlen : (tableHdr sb.rh 3).chunks.length = len at hlt hbx fin
  have hbound : 24 * n ≤ 2 ^ 64 := H.rows_le (j := 3) (by decide) hn
  have hn1 : n + 1 < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos n with h0' | hpos
    · rw [h0']; exact Nat.one_lt_two_pow (by decide)
    · exact Nat.lt_of_lt_of_le (by omega : n + 1 < 24 * n) hbound
  have hk64 : len + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hlt o'.cap.isLt
  -- The new header `hdr` in the chunks' `Vec`'s block, the row's 24 bytes at the chunk's start.
  set hdr := o'.ptr + BitVec.ofNat 64 (24 * len) with hhdr
  have hleO : 24 * len + 24 ≤ 24 * o'.cap.toNat := by omega
  have hnwH : NoWrap hdr 24 := sub_noWrap hnwO hleO (by decide)
  have hmapH : Mapped x.dmem hdr 24 := sub_mapped hmapO hleO
  have hfixH : ∀ r ∈ c.fixedRegs, Apart hdr 24 r.1 r.2 := fun r hr ↦
    sub_apart hnwO hleO (by decide) (hfixO r hr)
  have hCC : 24 ≤ 24 * chunkRows := by decide
  have hnwR : NoWrap cp 24 := Nat.le_trans (Nat.add_le_add_left hCC _) hnwC
  have hmapR : Mapped x.dmem cp 24 := fun i hi ↦ hmapC i (by omega)
  have hfixR : ∀ r ∈ c.fixedRegs, Apart cp 24 r.1 r.2 := fun r hr ↦ by
    have := hfixC r hr; unfold Apart at this ⊢; omega
  have hHR : Apart hdr 24 cp 24 := by
    have := sub_apart hnwO hleO (by decide) hOC; rw [← hhdr] at this; unfold Apart at this ⊢; omega
  have hHin : ∀ {o n' : Nat} {p : BitVec 64}, o + n' ≤ 24 → InRange (hdr + BitVec.ofNat 64 o) n' p →
      InRange hdr 24 p := fun h hp ↦ Hints.inRange_sub h hp
  -- Bytes of the frame, of `hdr` and of the row are three apart sets.
  have tH : ∀ {p : BitVec 64}, InRange hdr 24 p → ¬ InRange (c.R - 8#64) frameBytes p :=
    fun hp hf ↦ not_inRange_of_apart (hfixH _ hF) hnwH hnw hp hf
  have tR : ∀ {p : BitVec 64}, InRange cp 24 p → ¬ InRange (c.R - 8#64) frameBytes p :=
    fun hp hf ↦ not_inRange_of_apart (hfixR _ hF) hnwR hnw hp hf
  have tHR : ∀ {p : BitVec 64}, InRange hdr 24 p → ¬ InRange cp 24 p :=
    fun hp hr ↦ not_inRange_of_apart hHR hnwH hnwR hp hr
  have tT : ∀ {o n' : Nat} {p : BitVec 64}, 1592 + o + n' ≤ frameBytes → 0 < n' →
      InRange (tbl3 c + BitVec.ofNat 64 o) n' p → InRange (c.R - 8#64) frameBytes p :=
    fun h hn' hp ↦ by
      rw [tbl3_off] at hp
      exact Hints.inRange_sub (by omega) hp
  have hTab : tableAddr c 3 = tbl3 c := tableAddr_three
  -- `5322`: the new chunk's header.
  have hFx : FrameAt c sb L x := FrameAt.of_kept hon hrsp hk hfk
  set env6 := c.env x [(hdr, 24)] [] 0 with henv6
  have hwf6 : env6.WFRo := hon.env_wf_at hFx.mapped
    (fun e he ↦ by simp only [List.mem_singleton] at he; subst he; exact ⟨hmapH, hnwH⟩)
    (fun e he r hr ↦ by simp only [List.mem_singleton] at he; subst he; exact hfixH r hr)
    (fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at he he' hj)
  have hb5 : env6.base 5 = hdr := E1.env_base5
  have hptr : env6.load 0 1600 8 = o'.ptr := by
    have hw : WordAt env6.mem0 (env6.base 0 + BitVec.ofNat 64 1600) 8 o'.ptr.toNat := by
      rw [E1.env_base0]; show WordAt x.dmem _ _ _
      rw [show c.R - 8#64 + BitVec.ofNat 64 1600 = tbl3 c + 8#64 from (tbl3_off 8).symm]
      exact hraw.2
    rw [E1.load_of_wordAt hw]; simp
  have hm6 : Match env6 s5322 x := hFx.handler_match (by simp) (by simp) (by simp) (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show newHdrA.eval env6 = env6.base 5 + BitVec.ofInt 64 0
      rw [hb5]; exact newHdrA_eval hptr hbx)
  obtain ⟨hw6, hrsp6, hwc6, hwh0, hwh8, hwh16, hbx6, h13_6⟩ := l5322
  refine walk_then hpl w5322 hwf6 ⟨trivial, trivial⟩ rfl hm6
    ⟨fun st6 ⟨hm6', _, hpc6'⟩ ↦ ?_, trivial⟩
  have hb0r6 : env6.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5r6 : env6.regions[5]? = some (hdr, 24) := rfl
  have hk6 : Kept x.dmem st6.data.dmem := hm6'.kept_ro hwf6
  have hs6 := hm6'.sameOutside_within hwf6 hw6
  have hin6 : ∀ p, ¬ InRange (tbl3 c + 16#64) 8 p → ¬ InRange hdr 24 p →
      st6.data.dmem.get? p = x.dmem.get? p := fun p h1 h2 ↦ hs6 p fun hw ↦ by
    obtain ⟨q, hq, b, sz, hbq, hq1, hq2⟩ := hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp only at hq1 hq2
    · rw [hb0r6, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact h1 ((tbl3_range hnw (o := 16) (by decide) (by decide)).2 ⟨by omega, by omega⟩)
    · rw [hb5r6, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact h2 ((inRange_nw_iff hnwH).2 ⟨by omega, by omega⟩)
  have hrbx6v : (Sym.bin .add .W64 (.reg .rbx) (.lit 1)).eval env6 = BitVec.ofNat 64 (len + 1) := by
    have hx : env6.regs .rbx = BitVec.ofNat 64 len := hbx
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx]
    rw [BitVec.ofNat_add]
  have hlen6 : WordAt st6.data.dmem (tbl3 c + 16#64) 8 (len + 1) := by
    have := wordAt_of_write hm6' hb0r6 (o := 1608) (n := 8) (by decide) hwc6
      (by rw [hrbx6v, E1.toNat_ofNat_lt hk64]; exact hk64)
    rwa [hrbx6v, E1.toNat_ofNat_lt hk64, ← show tbl3 c + 16#64 = c.R - 8#64 + BitVec.ofNat 64 1608
      from tbl3_off 16] at this
  have hcap6 : WordAt st6.data.dmem hdr 8 chunkRows := by
    have e : ((Sym.lit 16384).eval env6).toNat = chunkRows := rfl
    have := wordAt_of_write hm6' hb5r6 (o := 0) (n := 8) (by decide) hwh0 (by rw [e]; decide)
    rwa [e, BitVec.add_zero] at this
  have hcp6 : WordAt st6.data.dmem (hdr + 8#64) 8 cp.toNat := by
    have hv : (Sym.reg .r15).eval env6 = cp := h15
    have := wordAt_of_write hm6' hb5r6 (o := 8) (n := 8) (by decide) hwh8 (by rw [hv]; exact cp.isLt)
    rwa [hv] at this
  have hz6 : WordAt st6.data.dmem (hdr + 16#64) 8 0 := by
    have e : ((Sym.lit 0).eval env6).toNat = 0 := rfl
    have := wordAt_of_write hm6' hb5r6 (o := 16) (n := 8) (by decide) hwh16 (by rw [e]; decide)
    rwa [e] at this
  have hrsp6' : rspOf st6.data = c.R := rsp_R hm6' hrsp6
  have hdf6 : st6.data.df = false := hm6'.df.trans hdf
  have hfk6 : FrameKept c m st6.data := hfk.trans fun p hp ht ↦ hin6 p
    (fun h ↦ ht (Hints.inRange_sub (o := 16) (N := 8) (M := 32) (by decide) h))
    (fun h ↦ hon.not_above hnwH (hfixH _ hF) h hp)
  have hkm6 : Kept m.dmem st6.data.dmem := fun p hp ↦ hk6 p (hk p hp)
  have hrbx6 : reg st6.data .rbx = BitVec.ofNat 64 (len + 1) := (hm6'.regs .rbx _ hbx6).trans hrbx6v
  have hr13_6 : reg st6.data .r13 = o'.ptr := (hm6'.regs .r13 _ h13_6).trans hptr
  -- The row's walks, into the new chunk.
  have hF6 : FrameAt c sb L st6.data := FrameAt.of_kept hon hrsp6' hkm6 hfk6
  have hoff6 : ∀ {o n' : Nat}, 1592 + o + n' ≤ frameBytes → 0 < n' → (o + n' ≤ 16 ∨ 24 ≤ o) →
      ∀ p, InRange (tbl3 c + BitVec.ofNat 64 o) n' p → st6.data.dmem.get? p = x.dmem.get? p :=
    fun hle hn' hout p hp ↦ hin6 p
      (fun h ↦ by
        have h1 := (tbl3_range hnw hle hn').1 hp
        have h2 := (tbl3_range hnw (o := 16) (n := 8) (by decide) (by decide)).1 h
        omega)
      (fun h ↦ tH h (tT hle hn' hp))
  have hcnt6 : WordAt st6.data.dmem (c.slot 1608) 8 n := by
    have e : c.slot 1608 = tbl3 c + BitVec.ofNat 64 24 := c.slot_shift 1584 24
    rw [e]
    exact wordAt_keep hcnt (hoff6 (by decide) (by decide) (by decide))
  have hslot6 : ∀ {o n' v : Nat}, o + 8 + n' ≤ frameBytes → 0 < n' → o + n' ≤ 1584 →
      WordAt x.dmem (c.slot o) n' v → WordAt st6.data.dmem (c.slot o) n' v := by
    intro o n' v hle hn' hout hw
    refine wordAt_keep hw fun p hp ↦ hin6 p (fun h ↦ ?_) (fun h ↦ ?_)
    · have h1 := slot_range hnw hle hn' hp
      have h2 := (tbl3_range hnw (o := 16) (n := 8) (by decide) (by decide)).1 h
      omega
    · have h1 := slot_range hnw hle hn' hp
      have hf : InRange (c.R - 8#64) frameBytes p := by
        rw [inRange_nw_iff hnw]; omega
      exact tH h hf
  have hpc6 := hslot6 (o := 20) (by decide) (by decide) (by decide) hpcW
  have hfp6 := hslot6 (o := 92) (by decide) (by decide) (by decide) hfpW
  obtain ⟨hEins, hepc, hefp⟩ := emit_deref (c := c) (s0 := s0) (o1 := o1) (o2 := o2) (o3 := o3)
    (mode := mode) hins (E1.wordAt_lt hpcW) (E1.wordAt_lt hfpW)
  have h24 : cp + BitVec.ofNat 64 (24 * 0) = cp := by simp
  rw [state_eta hpc6']
  refine rowWalk hpl hon hF6 hdf6 (P := o'.ptr) (Q := cp) (kk := len) (r := 0) (n := n) hk64 hn1 (by decide) hnwH
    (fun i hi ↦ hk6 _ (hmapH i hi)) hfixH (by rw [h24]; exact hnwR)
    (by rw [h24]; exact fun i hi ↦ hk6 _ (hmapR i hi)) (by rw [h24]; exact hfixR)
    (by rw [h24]; exact hHR) hcap6 hcp6 hz6 hcnt6 hpc6 hfp6 hr13_6 hrbx6
    hEins hepc hefp fun st3 hpc3 hrsp3 hdf3 hk3 hW5 hcntW hclenW hrow hrdi ↦ ?_
  obtain ⟨cs, br, hcs, hfs⟩ := hrow
  rw [h24] at hW5 hfs
  have hkx3 : Kept x.dmem st3.data.dmem := fun p hp ↦ hk3 p (hk6 p hp)
  -- Where the push wrote: the `Drow` table, the new header, the new chunk.
  have hchunk : ∀ {p : BitVec 64}, InRange cp 24 p → InRange cp (rowBytes.getD 3 0 * chunkRows) p :=
    fun hp ↦ inRange_mono (by decide) hp
  have hTsub : ∀ {o n' : Nat} {p : BitVec 64}, o + n' ≤ 32 → InRange (tbl3 c + BitVec.ofNat 64 o) n' p →
      InRange (tableAddr c 3) 32 p := by
    intro o n' p h hp; rw [hTab]; exact Hints.inRange_sub h hp
  have e1608 : c.slot 1608 = tbl3 c + BitVec.ofNat 64 24 := c.slot_shift 1584 24
  have hkeep3 : ∀ p, ¬ InRange (tbl3 c + BitVec.ofNat 64 24) 8 p →
      ¬ InRange (tbl3 c + 16#64) 8 p → ¬ InRange hdr 24 p → ¬ InRange cp 24 p →
      st3.data.dmem.get? p = x.dmem.get? p := fun p h1 h2 h3 h4 ↦
    (hW5 p (by rw [e1608]; exact h1) (fun h ↦ h3 (hHin (o := 16) (n' := 8) (by decide) h)) h4).trans
      (hin6 p h2 h3)
  have hsame3 : ∀ p, ¬ InRange (tableAddr c 3) 32 p → ¬ InRange hdr 24 p →
      ¬ InRange cp (rowBytes.getD 3 0 * chunkRows) p → st3.data.dmem.get? p = x.dmem.get? p :=
    fun p h1 h2 h3 ↦ hkeep3 p (fun h ↦ h1 (hTsub (by decide) h))
      (fun h ↦ h1 (hTsub (o := 16) (n' := 8) (by decide) h)) h2 (fun h ↦ h3 (hchunk h))
  have hkeepT : ∀ {o n' : Nat} {v : Nat}, o + n' ≤ 16 → 0 < n' →
      WordAt x.dmem (tbl3 c + BitVec.ofNat 64 o) n' v →
      WordAt st3.data.dmem (tbl3 c + BitVec.ofNat 64 o) n' v := by
    intro o n' v hle hn' hw
    refine wordAt_keep hw fun p hp ↦ ?_
    · have h0 := (tbl3_range hnw (o := o) (n := n') (by omega) hn').1 hp
      refine hkeep3 p (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ tH h (tT (by omega) hn' hp))
        (fun h ↦ tR h (tT (by omega) hn' hp))
      · have := (tbl3_range hnw (o := 24) (n := 8) (by decide) (by decide)).1 h; omega
      · have := (tbl3_range hnw (o := 16) (n := 8) (by decide) (by decide)).1 h; omega
  have hcap3 := hkeepT (o := 0) (n' := 8) (by decide) (by decide) (by simpa using hraw.1)
  have hptr3 := hkeepT (o := 8) (n' := 8) (by decide) (by decide) hraw.2
  -- The `Drow` table's chunks' `Vec`: `o'`, one more chunk.
  have hlen3 : WordAt st3.data.dmem (tbl3 c + 16#64) 8 (len + 1) := wordAt_keep hlen6 fun p hp ↦
    (hW5 p (fun h ↦ by
        have h1 := (tbl3_range hnw (o := 16) (n := 8) (by decide) (by decide)).1 hp
        rw [e1608] at h
        have h2 := (tbl3_range hnw (o := 24) (n := 8) (by decide) (by decide)).1 h
        omega)
      (fun h ↦ tH (hHin (o := 16) (n' := 8) (by decide) h) (tT (o := 16) (by decide) (by decide) hp))
      (fun h ↦ tR h (tT (o := 16) (by decide) (by decide) hp)))
  have hvec : VecHdrAt st3.data.dmem (tableAddr c 3) o' (len + 1) := by
    rw [hTab]
    exact ⟨by simpa using hcap3, hptr3, hlen3, by omega⟩
  have hagT : ∀ i < 16, st3.data.dmem.get? (tableAddr c 3 + BitVec.ofNat 64 i) =
      x.dmem.get? (tableAddr c 3 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hTab]
    have hp : InRange (tbl3 c + BitVec.ofNat 64 0) 16 (tbl3 c + BitVec.ofNat 64 i) := by
      simpa using Hints.inRange_off0 (b := tbl3 c) hi
    have h0 := (tbl3_range hnw (o := 0) (n := 16) (by decide) (by decide)).1 hp
    refine hkeep3 _ (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ tH h (tT (by decide) (by decide) hp))
      (fun h ↦ tR h (tT (by decide) (by decide) hp))
    · have := (tbl3_range hnw (o := 24) (n := 8) (by decide) (by decide)).1 h; omega
    · have := (tbl3_range hnw (o := 16) (n := 8) (by decide) (by decide)).1 h; omega
  -- The new chunk's header: `(CHUNK, cp, 1)`.
  have hhdrK : ∀ {o n' v : Nat}, o + n' ≤ 16 → WordAt st6.data.dmem (hdr + BitVec.ofNat 64 o) n' v →
      WordAt st3.data.dmem (hdr + BitVec.ofNat 64 o) n' v := by
    intro o n' v hle hw
    exact wordAt_keep hw fun p hp ↦ hW5 p
      (fun h ↦ tH (hHin (by omega) hp) (by rw [e1608] at h; exact tT (by decide) (by decide) h))
      (fun h ↦ by
        have h1 := (inRange_off_iff hnwH (o := o) (N := n') (by omega) (by
          rcases Nat.eq_zero_or_pos n' with h0 | h0
          · subst h0; exact absurd hp (by simp [InRange])
          · exact h0)).1 hp
        have h2 := (inRange_off_iff hnwH (o := 16) (N := 8) (by decide)).1 h
        omega)
      (fun h ↦ tHR (hHin (by omega) hp) h)
  have hnewH : VecHdrAt st3.data.dmem hdr ⟨BitVec.ofNat 64 chunkRows, cp⟩ 1 :=
    ⟨by
      rw [show (BitVec.ofNat 64 chunkRows).toNat = chunkRows from rfl]
      simpa using hhdrK (o := 0) (n' := 8) (by decide) (by simpa using hcap6),
      hhdrK (o := 8) (n' := 8) (by decide) hcp6, hclenW, show 1 ≤ (BitVec.ofNat 64 chunkRows).toNat by decide⟩
  have hcnt3 : WordAt st3.data.dmem (tableAddr c 3 + 24#64) 8 (n + 1) := by
    rw [hTab, show tbl3 c + 24#64 = c.slot 1608 from e1608.symm]; exact hcntW
  have hchg : ∀ p, st3.data.dmem.get? p ≠ x.dmem.get? p → OpScratch c sb p ∨
      InRange (tableAddr c 3) 32 p ∨ InRange hdr 24 p ∨
      InRange cp (rowBytes.getD 3 0 * chunkRows) p := fun p hne ↦ by
    by_contra hc
    simp only [not_or] at hc
    exact hne (hsame3 p hc.2.1 hc.2.2.1 hc.2.2.2)
  obtain ⟨σ', hon', hst', hloc⟩ := fin cs br st3.data hcs hrsp3 hdf3 hkx3 hvec hagT hnewH hcnt3
    (by simpa using hfs) hchg
  have hit := hrun.iter
  refine .done _ (.inl ⟨hpc3, fun p hp ↦ (hloc p (.inl hp)).trans (hrun.keeps p hp),
    { sb.withChunk σ' e 3 o' cp with r := { sb.r with pc := s0.r.pc + 1 } },
    hon'.withPc (s0.r.pc + 1),
    (Step.trans h0 hon hrun.step hst').withR { sb.r with pc := s0.r.pc + 1 },
    hmem, by rw [hsame.1], hsame.2.1, by simp only [LS.withChunk]; rw [hsame.2.2.1], hrdi,
    wordAt_keep hit.2.2.2.1 fun p hp ↦ hloc p (.inr (.inl (.inr (.inr (.inr (.inl hp))))))⟩)


end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
