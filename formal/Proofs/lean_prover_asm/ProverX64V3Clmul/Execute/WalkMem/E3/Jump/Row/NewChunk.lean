module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.Row.InChunk
public import ProverX64V3Clmul.Execute.WalkMem.RowChunkProof
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.ChunkCall
public import ProverAsm.Runtime.X64.GrowOneDrowVec
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): the row pushed into a new chunk

From `4002` (the `Jrow` table's `n` rows a multiple of `CHUNK`), as `Deref`'s
(`E4.Deref.Tail.NewChunk`, `NewChunkCall`): `malloc(CHUNK · 24)` (null: `handle_error`, a stop),
`grow_one` of the chunks' `Vec` when it is full, the new chunk's header (`4015`), then the row's
walks into the new chunk, to the branch `4051` (`newChunk`). The loop's state after it is
`newChunkPushOk`'s (`RowChunkProof.lean`).

- `at4015`: from the new chunk's header to the branch, at a machine past the calls.
- `hdrFinish`: `at4015` with `newChunkPushOk`'s end.
- `newChunk`: from `4002`, through the calls, to `hdrFinish`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (s5309)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (FrameAt reg_kept rsp_R)
open ProverAsm.Model.Execute (emitOf)
open ProverAsm.Statement.RawVec (GrowOneSpecFor GrowOnePostFor RawVecAt)
open ProverAsm.Runtime.X64.GrowOneDrowVec (drowVecGrowOneSym)

@[expose] public section

section
variable [Kraken.Labels] {env : Env}

/-- **The new chunk's header** (`newHdrJ`): `24 n` past the chunks' pointer `P`, RBX `n`. -/
theorem newHdrJ_eval {P : BitVec 64} {n : Nat} (hp : env.load 0 1632 8 = P)
    (hbx : env.regs .rbx = BitVec.ofNat 64 n) :
    newHdrJ.eval env = P + BitVec.ofNat 64 (24 * n) + BitVec.ofInt 64 0 := by
  simp only [newHdrJ, Sym.eval, BinOp.apply, low_W64, ext_W64, hp, hbx]
  rw [Set.ofNat_24, show BitVec.ofInt 64 0 = 0 by decide,
    show BitVec.ofNat 64 2 = 2 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
  ring

end

variable [Host] {k : Nat} {c : Ctx} {s0 s' sb : LS} {L : Nat} {m0 m : MachineData}

/-- **From the new chunk's header** (`4015`) **to the branch** (`4051`), at a machine `x` past the calls:
the frame (from the loop's state at `m`, kept above `R` off the `Drow` table), the chunks' `Vec`
`o'` with room for one more header, the chunk `cp`, RBX the chunks' count, R15 the chunk. The
loop's state after the push is `fin`'s (`newChunkPushOk`). -/
theorem at4015 (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0) {sb : LS}
    (hrun : JRun c s0 L m0 sb m) {oc od of : Nat}
    (hins : OpIns (.jump oc od of) (ProverAsm.Model.Trace.insAt c.prog s0.r.pc))
    {n : Nat} (hn : RowsAt m.dmem (tbl4 c) (tableHdr sb.rh 4) n)
    {x : MachineData} (hrsp : rspOf x = c.R) (hdf : x.df = false) (hk : Kept m.dmem x.dmem)
    (hfk : FrameKeptJ c m x) {o' : VecHdr} (hraw : RawVecAt x.dmem (tbl4 c) o')
    (hcnt : WordAt x.dmem (tbl4 c + 24#64) 8 n)
    (hlt : (tableHdr sb.rh 4).chunks.length < o'.cap.toNat)
    (hmapO : Mapped x.dmem o'.ptr (24 * o'.cap.toNat)) (hnwO : NoWrap o'.ptr (24 * o'.cap.toNat))
    (hfixO : ∀ r ∈ c.fixedRegs, Apart o'.ptr (24 * o'.cap.toNat) r.1 r.2)
    {cp : BitVec 64} (hmapC : Mapped x.dmem cp (24 * chunkRows)) (hnwC : NoWrap cp (24 * chunkRows))
    (hfixC : ∀ r ∈ c.fixedRegs, Apart cp (24 * chunkRows) r.1 r.2)
    (hOC : Apart o'.ptr (24 * o'.cap.toNat) cp (24 * chunkRows))
    (hbx : reg x .rbx = BitVec.ofNat 64 (tableHdr sb.rh 4).chunks.length) (h15 : reg x .r15 = cp)
    (hrbpx : reg x .rbp = reg m .rbp)
    (hpcW : WordAt x.dmem (c.slot 20) 4 s0.r.pc) (hfpW : WordAt x.dmem (c.slot 92) 4 s0.r.fp)
    (fin : ∀ (cs : List Nat) (br : Nat) (m' : MachineData), cs.length = 3 →
      rspOf m' = c.R → m'.df = false → Kept x.dmem m'.dmem →
      VecHdrAt m'.dmem (tableAddr c 4) o' ((tableHdr sb.rh 4).chunks.length + 1) →
      (∀ i < 16, m'.dmem.get? (tableAddr c 4 + BitVec.ofNat 64 i) =
        x.dmem.get? (tableAddr c 4 + BitVec.ofNat 64 i)) →
      VecHdrAt m'.dmem (o'.ptr + BitVec.ofNat 64 (24 * (tableHdr sb.rh 4).chunks.length))
        ⟨BitVec.ofNat 64 chunkRows, cp⟩ 1 →
      WordAt m'.dmem (tableAddr c 4 + 24#64) 8 (n + 1) →
      (∀ f ∈ rowFields (emitOf c.prog s0.mem s0.r (.jump oc od of)) cs br,
        WordAt m'.dmem (cp + BitVec.ofNat 64 f.1) f.2.1 f.2.2) →
      (∀ p, m'.dmem.get? p ≠ x.dmem.get? p → OpScratch c sb p ∨ InRange (tableAddr c 4) 32 p ∨
        InRange (o'.ptr + BitVec.ofNat 64 (24 * (tableHdr sb.rh 4).chunks.length)) 24 p ∨
        InRange cp (rowBytes.getD 4 0 * chunkRows) p) →
      ∃ σ' : RtState,
        On c (sb.withChunk σ' (emitOf c.prog s0.mem s0.r (.jump oc od of)) 4 o' cp) L m' ∧
        Step c sb (sb.withChunk σ' (emitOf c.prog s0.mem s0.r (.jump oc od of)) 4 o' cp)
          [] m m' ∧ KeepsLocals c false m m') :
    Eventually (step1 Host.exe) (fun st ↦
      RowPost c k s0 L m0 m (emitOf c.prog s0.mem s0.r (.jump oc od of)) sb.mem st ∨
        AtStop st) ⟨x, Host.addrOf (k + 4015)⟩ := by
  set e := emitOf c.prog s0.mem s0.r (.jump oc od of) with he
  have hon := hrun.on
  have H := hon.held
  have hnw := hon.frame_noWrap
  have hF : c.frameReg ∈ c.fixedRegs := List.mem_cons_self
  have hfb : frameBytes = 2696 := rfl
  generalize hlen : (tableHdr sb.rh 4).chunks.length = len at hlt hbx fin
  have hbound : 24 * n ≤ 2 ^ 64 := H.rows_le (j := 4) (by decide) hn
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
  have tT : ∀ {o n' : Nat} {p : BitVec 64}, 1624 + o + n' ≤ frameBytes → 0 < n' →
      InRange (tbl4 c + BitVec.ofNat 64 o) n' p → InRange (c.R - 8#64) frameBytes p :=
    fun h hn' hp ↦ by
      rw [tbl4_off] at hp
      exact Hints.inRange_sub (by omega) hp
  have hTab : tableAddr c 4 = tbl4 c := tableAddr_four
  -- `4015`: the new chunk's header.
  have hFx : FrameAt c sb L x := FrameAt.of_keptJ hon hrsp hk hfk
  set env6 := c.env x [(hdr, 24)] [] 0 with henv6
  have hwf6 : env6.WFRo := hon.env_wf_mapped hFx.mapped
    (fun e he ↦ by simp only [List.mem_singleton] at he; subst he; exact ⟨hmapH, hnwH⟩)
    (fun e he r hr ↦ by simp only [List.mem_singleton] at he; subst he; exact hfixH r hr)
    (fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at he he' hj)
  have hb5 : env6.base 5 = hdr := E1.env_base5
  have hptr : env6.load 0 1632 8 = o'.ptr := by
    have hw : WordAt env6.mem0 (env6.base 0 + BitVec.ofNat 64 1632) 8 o'.ptr.toNat := by
      rw [E1.env_base0]; show WordAt x.dmem _ _ _
      rw [show c.R - 8#64 + BitVec.ofNat 64 1632 = tbl4 c + 8#64 from (tbl4_off 8).symm]
      exact hraw.2
    rw [E1.load_of_wordAt hw]; simp
  have hm6 : Match env6 s4015 x := hFx.handler_match (by simp) (by simp) (by simp) (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show newHdrJ.eval env6 = env6.base 5 + BitVec.ofInt 64 0
      rw [hb5]; exact newHdrJ_eval hptr hbx)
  obtain ⟨hw6, hrsp6, hwc6, hwh0, hwh8, hwh16, hbx6, h13_6, hrbp6⟩ := l4015
  refine walk_then hpl w4015 hwf6 ⟨trivial, trivial⟩ rfl hm6
    ⟨fun st6 ⟨hm6', _, hpc6'⟩ ↦ ?_, trivial⟩
  have hb0r6 : env6.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5r6 : env6.regions[5]? = some (hdr, 24) := rfl
  have hk6 : Kept x.dmem st6.data.dmem := hm6'.kept_ro hwf6
  have hs6 := hm6'.sameOutside_within hwf6 hw6
  have hin6 : ∀ p, ¬ InRange (tbl4 c + 16#64) 8 p → ¬ InRange hdr 24 p →
      st6.data.dmem.get? p = x.dmem.get? p := fun p h1 h2 ↦ hs6 p fun hw ↦ by
    obtain ⟨q, hq, b, sz, hbq, hq1, hq2⟩ := hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp only at hq1 hq2
    · rw [hb0r6, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact h1 ((tbl4_range hnw (o := 16) (by decide) (by decide)).2 ⟨by omega, by omega⟩)
    · rw [hb5r6, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact h2 ((inRange_nw_iff hnwH).2 ⟨by omega, by omega⟩)
  have hrbx6v : (Sym.bin .add .W64 (.reg .rbx) (.lit 1)).eval env6 = BitVec.ofNat 64 (len + 1) := by
    have hx : env6.regs .rbx = BitVec.ofNat 64 len := hbx
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx]
    rw [BitVec.ofNat_add]
  have hlen6 : WordAt st6.data.dmem (tbl4 c + 16#64) 8 (len + 1) := by
    have := wordAt_of_write hm6' hb0r6 (o := 1640) (n := 8) (by decide) hwc6
      (by rw [hrbx6v, E1.toNat_ofNat_lt hk64]; exact hk64)
    rwa [hrbx6v, E1.toNat_ofNat_lt hk64, ← show tbl4 c + 16#64 = c.R - 8#64 + BitVec.ofNat 64 1640
      from tbl4_off 16] at this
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
  have hfk6 : FrameKeptJ c m st6.data := hfk.trans fun p hp ht ↦ hin6 p
    (fun h ↦ ht (Hints.inRange_sub (o := 16) (N := 8) (M := 32) (by decide) h))
    (fun h ↦ hon.not_above hnwH (hfixH _ hF) h hp)
  have hkm6 : Kept m.dmem st6.data.dmem := fun p hp ↦ hk6 p (hk p hp)
  have hrbx6 : reg st6.data .rbx = BitVec.ofNat 64 (len + 1) := (hm6'.regs .rbx _ hbx6).trans hrbx6v
  have hr13_6 : reg st6.data .r14 = o'.ptr := (hm6'.regs .r14 _ h13_6).trans hptr
  -- The row's walks, into the new chunk.
  have hF6 : FrameAt c sb L st6.data := FrameAt.of_keptJ hon hrsp6' hkm6 hfk6
  have hoff6 : ∀ {o n' : Nat}, 1624 + o + n' ≤ frameBytes → 0 < n' → (o + n' ≤ 16 ∨ 24 ≤ o) →
      ∀ p, InRange (tbl4 c + BitVec.ofNat 64 o) n' p → st6.data.dmem.get? p = x.dmem.get? p :=
    fun hle hn' hout p hp ↦ hin6 p
      (fun h ↦ by
        have h1 := (tbl4_range hnw hle hn').1 hp
        have h2 := (tbl4_range hnw (o := 16) (n := 8) (by decide) (by decide)).1 h
        omega)
      (fun h ↦ tH h (tT hle hn' hp))
  have hcnt6 : WordAt st6.data.dmem (c.slot 1640) 8 n := by
    have e : c.slot 1640 = tbl4 c + BitVec.ofNat 64 24 := c.slot_shift 1616 24
    rw [e]
    exact wordAt_keep hcnt (hoff6 (by decide) (by decide) (by decide))
  have hslot6 : ∀ {o n' v : Nat}, o + 8 + n' ≤ frameBytes → 0 < n' → o + n' ≤ 1616 →
      WordAt x.dmem (c.slot o) n' v → WordAt st6.data.dmem (c.slot o) n' v := by
    intro o n' v hle hn' hout hw
    refine wordAt_keep hw fun p hp ↦ hin6 p (fun h ↦ ?_) (fun h ↦ ?_)
    · have h1 := slot_range hnw hle hn' hp
      have h2 := (tbl4_range hnw (o := 16) (n := 8) (by decide) (by decide)).1 h
      omega
    · have h1 := slot_range hnw hle hn' hp
      have hf : InRange (c.R - 8#64) frameBytes p := by
        rw [inRange_nw_iff hnw]; omega
      exact tH h hf
  have hpc6 := hslot6 (o := 20) (by decide) (by decide) (by decide) hpcW
  have hfp6 := hslot6 (o := 92) (by decide) (by decide) (by decide) hfpW
  obtain ⟨hEins, hepc, hefp⟩ := emit_jump (c := c) (s0 := s0) (oc := oc) (od := od) (of := of)
    hins (E1.wordAt_lt hpcW) (E1.wordAt_lt hfpW)
  have h24 : cp + BitVec.ofNat 64 (24 * 0) = cp := by simp
  rw [state_eta hpc6']
  refine rowWalk hpl hon hF6 hdf6 (P := o'.ptr) (Q := cp) (kk := len) (r := 0) (n := n) hk64 hn1 (by decide) hnwH
    (fun i hi ↦ hk6 _ (hmapH i hi)) hfixH (by rw [h24]; exact hnwR)
    (by rw [h24]; exact fun i hi ↦ hk6 _ (hmapR i hi)) (by rw [h24]; exact hfixR)
    (by rw [h24]; exact hHR) hcap6 hcp6 hz6 hcnt6 hpc6 hfp6 hr13_6 hrbx6
    hEins hepc hefp fun st3 hpc3 hrsp3 hdf3 hk3 hW5 hcntW hclenW hrow hrdi hrbp3 ↦ ?_
  obtain ⟨cs, br, hcs, hfs⟩ := hrow
  rw [h24] at hW5 hfs
  have hkx3 : Kept x.dmem st3.data.dmem := fun p hp ↦ hk3 p (hk6 p hp)
  -- Where the push wrote: the `Drow` table, the new header, the new chunk.
  have hchunk : ∀ {p : BitVec 64}, InRange cp 24 p → InRange cp (rowBytes.getD 4 0 * chunkRows) p :=
    fun hp ↦ inRange_mono (by decide) hp
  have hTsub : ∀ {o n' : Nat} {p : BitVec 64}, o + n' ≤ 32 → InRange (tbl4 c + BitVec.ofNat 64 o) n' p →
      InRange (tableAddr c 4) 32 p := by
    intro o n' p h hp; rw [hTab]; exact Hints.inRange_sub h hp
  have e1640 : c.slot 1640 = tbl4 c + BitVec.ofNat 64 24 := c.slot_shift 1616 24
  have hkeep3 : ∀ p, ¬ InRange (tbl4 c + BitVec.ofNat 64 24) 8 p →
      ¬ InRange (tbl4 c + 16#64) 8 p → ¬ InRange hdr 24 p → ¬ InRange cp 24 p →
      st3.data.dmem.get? p = x.dmem.get? p := fun p h1 h2 h3 h4 ↦
    (hW5 p (by rw [e1640]; exact h1) (fun h ↦ h3 (hHin (o := 16) (n' := 8) (by decide) h)) h4).trans
      (hin6 p h2 h3)
  have hsame3 : ∀ p, ¬ InRange (tableAddr c 4) 32 p → ¬ InRange hdr 24 p →
      ¬ InRange cp (rowBytes.getD 4 0 * chunkRows) p → st3.data.dmem.get? p = x.dmem.get? p :=
    fun p h1 h2 h3 ↦ hkeep3 p (fun h ↦ h1 (hTsub (by decide) h))
      (fun h ↦ h1 (hTsub (o := 16) (n' := 8) (by decide) h)) h2 (fun h ↦ h3 (hchunk h))
  have hkeepT : ∀ {o n' : Nat} {v : Nat}, o + n' ≤ 16 → 0 < n' →
      WordAt x.dmem (tbl4 c + BitVec.ofNat 64 o) n' v →
      WordAt st3.data.dmem (tbl4 c + BitVec.ofNat 64 o) n' v := by
    intro o n' v hle hn' hw
    refine wordAt_keep hw fun p hp ↦ ?_
    · have h0 := (tbl4_range hnw (o := o) (n := n') (by omega) hn').1 hp
      refine hkeep3 p (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ tH h (tT (by omega) hn' hp))
        (fun h ↦ tR h (tT (by omega) hn' hp))
      · have := (tbl4_range hnw (o := 24) (n := 8) (by decide) (by decide)).1 h; omega
      · have := (tbl4_range hnw (o := 16) (n := 8) (by decide) (by decide)).1 h; omega
  have hcap3 := hkeepT (o := 0) (n' := 8) (by decide) (by decide) (by simpa using hraw.1)
  have hptr3 := hkeepT (o := 8) (n' := 8) (by decide) (by decide) hraw.2
  -- The `Drow` table's chunks' `Vec`: `o'`, one more chunk.
  have hlen3 : WordAt st3.data.dmem (tbl4 c + 16#64) 8 (len + 1) := wordAt_keep hlen6 fun p hp ↦
    (hW5 p (fun h ↦ by
        have h1 := (tbl4_range hnw (o := 16) (n := 8) (by decide) (by decide)).1 hp
        rw [e1640] at h
        have h2 := (tbl4_range hnw (o := 24) (n := 8) (by decide) (by decide)).1 h
        omega)
      (fun h ↦ tH (hHin (o := 16) (n' := 8) (by decide) h) (tT (o := 16) (by decide) (by decide) hp))
      (fun h ↦ tR h (tT (o := 16) (by decide) (by decide) hp)))
  have hvec : VecHdrAt st3.data.dmem (tableAddr c 4) o' (len + 1) := by
    rw [hTab]
    exact ⟨by simpa using hcap3, hptr3, hlen3, by omega⟩
  have hagT : ∀ i < 16, st3.data.dmem.get? (tableAddr c 4 + BitVec.ofNat 64 i) =
      x.dmem.get? (tableAddr c 4 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hTab]
    have hp : InRange (tbl4 c + BitVec.ofNat 64 0) 16 (tbl4 c + BitVec.ofNat 64 i) := by
      simpa using Hints.inRange_off0 (b := tbl4 c) hi
    have h0 := (tbl4_range hnw (o := 0) (n := 16) (by decide) (by decide)).1 hp
    refine hkeep3 _ (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ tH h (tT (by decide) (by decide) hp))
      (fun h ↦ tR h (tT (by decide) (by decide) hp))
    · have := (tbl4_range hnw (o := 24) (n := 8) (by decide) (by decide)).1 h; omega
    · have := (tbl4_range hnw (o := 16) (n := 8) (by decide) (by decide)).1 h; omega
  -- The new chunk's header: `(CHUNK, cp, 1)`.
  have hhdrK : ∀ {o n' v : Nat}, o + n' ≤ 16 → WordAt st6.data.dmem (hdr + BitVec.ofNat 64 o) n' v →
      WordAt st3.data.dmem (hdr + BitVec.ofNat 64 o) n' v := by
    intro o n' v hle hw
    exact wordAt_keep hw fun p hp ↦ hW5 p
      (fun h ↦ tH (hHin (by omega) hp) (by rw [e1640] at h; exact tT (by decide) (by decide) h))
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
  have hcnt3 : WordAt st3.data.dmem (tableAddr c 4 + 24#64) 8 (n + 1) := by
    rw [hTab, show tbl4 c + 24#64 = c.slot 1640 from e1640.symm]; exact hcntW
  have hchg : ∀ p, st3.data.dmem.get? p ≠ x.dmem.get? p → OpScratch c sb p ∨
      InRange (tableAddr c 4) 32 p ∨ InRange hdr 24 p ∨
      InRange cp (rowBytes.getD 4 0 * chunkRows) p := fun p hne ↦ by
    by_contra hc
    simp only [not_or] at hc
    exact hne (hsame3 p hc.2.1 hc.2.2.1 hc.2.2.2)
  obtain ⟨σ', hon', hst', hloc⟩ := fin cs br st3.data hcs hrsp3 hdf3 hkx3 hvec hagT hnewH hcnt3
    (by simpa using hfs) hchg
  have hfk3 : FrameKeptJ c m st3.data := hfk.trans fun p hp ht ↦ hkeep3 p
    (fun h ↦ ht (Hints.inRange_sub (o := 24) (N := 8) (M := 32) (by decide) h))
    (fun h ↦ ht (Hints.inRange_sub (o := 16) (N := 8) (M := 32) (by decide) h))
    (fun h ↦ hon.not_above hnwH (hfixH _ hF) h hp) (fun h ↦ hon.not_above hnwR (hfixR _ hF) h hp)
  obtain ⟨sr, sks, ses, -, shk⟩ := hrun.same
  refine .done _ (.inl ⟨hpc3, fun p hp ↦ (hloc p (.inl hp)).trans (hrun.keeps p hp), hfk3,
    hrbp3.trans ((reg_kept hm6' hrbp6).trans hrbpx),
    sb.withChunk σ' e 4 o' cp, hon', Step.trans h0 hon hrun.step hst', rfl, sr, sks,
    by simp only [LS.withChunk]; rw [ses], shk, hrdi,
    wordAt_keep hrun.steps fun p hp ↦ hloc p (.inr (.inl (.inr (.inr (.inr (.inl hp))))))⟩)

/-- **From the new chunk's header, after the calls** (`4015`): after `malloc`'s return `m2` (a
chunk `cp ≠ 0`) and, the chunks' `Vec` full, `grow_one`'s (`M5`, `newChunkPushOk`'s
alternatives), at `x` (`M5`'s memory, RSP `R`, the frame above `R` as at `m` but the `Drow`
table): the table's `RawVecInner` `o'`, of room for one more chunk, its block mapped, not wrapping,
apart from the fixed regions and the chunk; the row count `n`, RBX the chunks' count, R15 the
chunk. The branch with the row pushed (`RowPost`), or a stop. -/
theorem hdrFinish (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0)
    (hrun : JRun c s0 L m0 s' m) {oc od of : Nat}
    (hins : OpIns (.jump oc od of) (ProverAsm.Model.Trace.insAt c.prog s0.r.pc)) {n : Nat}
    (hn : RowsAt m.dmem (tableAddr c 4) (tableHdr s'.rh 4) n) (hmod : n % chunkRows = 0)
    {m1 m2 M5 x : MachineData} (hsl1 : SpillLeaf c s' m m1) (hce1 : CallEntry c m1)
    (hrdi1 : reg m1 .rdi = BitVec.ofNat 64 (rowBytes.getD 4 0 * chunkRows)) {σ1 : RtState}
    (hal : Allocated c.rt c.S s'.σ σ1 m1 m2 (reg m2 .rax) (rowBytes.getD 4 0 * chunkRows)
      (MallocAligned (rowBytes.getD 4 0 * chunkRows)))
    (hrax : reg m2 .rax ≠ 0) (hrsp2 : rspOf m2 = c.R) (hdf2 : m2.df = false)
    (hM5 : M5 = m2 ∨ ∃ m3 : MachineData, SpillLeaf c s' m2 m3 ∧ CallEntry c m3 ∧
      reg m3 .rdi = tableAddr c 4 ∧
      (tableHdr s'.rh 4).outer.cap.toNat = (tableHdr s'.rh 4).chunks.length ∧
      GrowOnePostFor 24 8 c.rt c.S σ1 (tableHdr s'.rh 4).outer m3 M5 ∧ rspOf M5 = c.R)
    (hd : x.dmem = M5.dmem) (hk2 : Kept m2.dmem x.dmem) (hk : Kept m.dmem x.dmem)
    (hfk : FrameKeptJ c m x) (hcnt : WordAt x.dmem (tbl4 c + 24#64) 8 n)
    (hrsp : rspOf x = c.R) (hdf : x.df = false) {o' : VecHdr} (hraw : RawVecAt x.dmem (tbl4 c) o')
    (hlt : (tableHdr s'.rh 4).chunks.length < o'.cap.toNat)
    (hO : Mapped x.dmem o'.ptr (24 * o'.cap.toNat) ∧ NoWrap o'.ptr (24 * o'.cap.toNat) ∧
      (∀ r ∈ c.fixedRegs, Apart o'.ptr (24 * o'.cap.toNat) r.1 r.2) ∧
      Apart o'.ptr (24 * o'.cap.toNat) (reg m2 .rax) (rowBytes.getD 4 0 * chunkRows))
    (hbx : reg x .rbx = BitVec.ofNat 64 (tableHdr s'.rh 4).chunks.length)
    (h15 : reg x .r15 = reg m2 .rax) (hrbpx : reg x .rbp = reg m .rbp) :
    Eventually (step1 Host.exe) (fun st ↦
      RowPost c k s0 L m0 m (emitOf c.prog s0.mem s0.r (.jump oc od of)) s'.mem st ∨
        AtStop st) ⟨x, Host.addrOf (k + 4015)⟩ := by
  set e := emitOf c.prog s0.mem s0.r (.jump oc od of) with he
  have hon := hrun.on
  have hnw := hon.frame_noWrap
  have hr : s'.r = s0.r := hrun.same.1
  obtain ⟨-, -, hCm, hCnw, hCap, -⟩ := hon.malloc_ret hsl1 hce1 hal hrax (by decide)
  have hfpW : WordAt m.dmem (c.slot 92) 4 s0.r.fp := hr ▸ hon.held.fp
  obtain ⟨⟨i1, i2, i3, hI⟩, -, -⟩ := emit_jump (c := c) (s0 := s0) hins (E1.wordAt_lt hrun.pc)
    (E1.wordAt_lt hfpW)
  have htabOf : tableOf e.ins = 4 := by rw [hI]; rfl
  refine at4015 hpl h0 hrun hins (by rw [← tableAddr_four]; exact hn) hrsp hdf hk
    hfk hraw hcnt hlt hO.1 hO.2.1 hO.2.2.1 (fun i hi ↦ hk2 _ (hCm i hi)) hCnw
    (fun r hr ↦ hCap r (List.mem_append_left _ hr)) hO.2.2.2 hbx h15 hrbpx
    (hfk.slotWord hnw (o := 20) (by decide) (by decide) (by decide) hrun.pc)
    (hfk.slotWord hnw (o := 92) (by decide) (by decide) (by decide) hfpW)
    fun cs br m' hcs hrsp' hdf' hk' hvec hag hnewH hcnt' hfs hchg ↦ ?_
  obtain ⟨-, hNC⟩ := newChunkPushOk c.rt c.S c s' L m m1 4 n e cs br rfl rfl hon (by decide) htabOf
    (by rw [hI]; exact hcs) hn hmod hsl1 hce1 hrdi1
  exact (hNC σ1 m2 hal hrax hrsp2 hdf2).2 M5 m' hM5 hrsp' hdf' (by rw [← hd]; exact hk') o' hvec
    (fun i hi ↦ by rw [← hd]; exact hag i hi) hnewH hcnt' hfs (fun p hp ↦ hchg p (by rwa [hd]))

/-- **The push into a new chunk** (`4002`), from `malloc`'s and `grow_one`'s contracts:
`malloc`, `grow_one` if the chunks' `Vec` is full, the header and the row; the branch
(`RowPost`), or a stop (`malloc`'s null result, `grow_one`'s). -/
theorem newChunk (hpl : Placed ExecuteMem.code k) (hmal : MallocSpec c.rt c.S)
    (hgo : GrowOneSpecFor drowVecGrowOneSym 24 8 c.rt c.S) (h0 : On c s0 L m0)
    (hrun : JRun c s0 L m0 s' m) {n : Nat} (hrows : RowsAt m.dmem (c.slot 1616) (tableHdr s0.rh 4) n)
    (hmod : n % chunkRows = 0) {oc od of : Nat}
    (hins : OpIns (.jump oc od of) (ProverAsm.Model.Trace.insAt c.prog s0.r.pc)) :
    Eventually (step1 Host.exe) (fun st ↦
      RowPost c k s0 L m0 m (emitOf c.prog s0.mem s0.r (.jump oc od of)) s'.mem st ∨ AtStop st)
      ⟨m, Host.addrOf (k + 4002)⟩ := by
  set e := emitOf c.prog s0.mem s0.r (.jump oc od of) with he
  have hon := hrun.on
  have H := hon.held
  have hnw := hon.frame_noWrap
  obtain ⟨hr, -, -, hrh, -⟩ := hrun.same
  have hn : RowsAt m.dmem (tableAddr c 4) (tableHdr s'.rh 4) n := by
    rw [hrh, tableAddr_four]; exact hrows
  set T := tableHdr s'.rh 4 with hT
  set len := T.chunks.length with hlen
  have hfpW : WordAt m.dmem (c.slot 92) 4 s0.r.fp := hr ▸ H.fp
  obtain ⟨⟨i1, i2, i3, hI⟩, -, -⟩ := emit_jump (c := c) (s0 := s0) hins (E1.wordAt_lt hrun.pc)
    (E1.wordAt_lt hfpW)
  have htabOf : tableOf e.ins = 4 := by rw [hI]; rfl
  -- `4002`: `malloc`'s call, through its GOT slot.
  have hmS : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hgw, hgnw, -⟩ := hon.rt.2.2.2.2.1.1 "malloc" hmS
  set ret1 := (Host.addrOf (k + 4007)).toBitVec
  have hwf : (c.env m [(gotAddr "malloc", 8)] [5] ret1).WFRo := hon.env_wf
    (fun e he ↦ by simp only [List.mem_singleton] at he; subst he; exact ⟨hgw.1, hgnw⟩)
    (fun e he r hr ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact (Hints.apart_of_notIn (c.fixedRegs_pos r hr) (by decide) (hon.fixed_noWrap hr)
        (H.got r (List.mem_append_left _ hr) "malloc" hmS)).symm)
    (fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at he he' hj)
  have hm : Match (c.env m [(gotAddr "malloc", 8)] [5] ret1) s5309 m := hon.handler_match
    (fun l hl ↦ by simp only [List.mem_singleton] at hl; subst hl; exact E1.env_base5)
    (by simp) (by simp)
    (fun w hw i hi ↦ by
      simp only [List.mem_singleton] at hw; subst hw
      show m.dmem.get? ((c.env m [(gotAddr "malloc", 8)] [5] ret1).base 5 + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (Kraken.Labels.label! "malloc").toBitVec i)
      rw [E1.env_base5, Nat.zero_add]
      dsimp only
      rw [Hints.get?_of_wordAt hgw hi, Hints.byteOf_eq'])
    (by simp)
  obtain ⟨hw1, hrsp1, hrdi1, hrbp1⟩ := l4002
  refine walk_then hpl w4002 hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  obtain ⟨hsl1, hce1⟩ := hon.spillLeaf_of_match hwf hm1 hrsp1 hw1 (by decide)
    (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; decide) (hm1.df.trans hon.df)
  have hrdi1' : reg st1.data .rdi = BitVec.ofNat 64 (rowBytes.getD 4 0 * chunkRows) := by
    show st1.data.regs.get64 .rdi = _
    rw [hm1.regs .rdi _ hrdi1, jump_chunkBytes]
    rfl
  have hs1 : SameOutside m.dmem st1.data.dmem
      (LeafW c m [(gotAddr "malloc", 8)] [5] ret1 [(0, 0, 8)]) :=
    hm1.sameOutside_within hwf hw1
  -- `newChunkPushOk`'s call premises; its row's counts are the push's, `[0, 0, 0]` stands in.
  obtain ⟨hpre, hNC⟩ := newChunkPushOk c.rt c.S c s' L m st1.data 4 n e [0, 0, 0] 0 rfl rfl hon
    (by decide) htabOf (by rw [hI]; rfl) hn hmod hsl1 hce1 hrdi1'
  refine call_leaf hpc1 (hmal s'.σ) hpre fun st2 hpc2 hrsp2 ⟨⟨σ1, hal⟩, hdf2⟩ ↦ ?_
  have hrbp2 : reg st2.data .rbp = reg m .rbp :=
    (hal.1.1.1 .rbp rfl).trans (hm1.regs .rbp _ hrbp1)
  have hN : (reg st1.data .rdi).toNat = rowBytes.getD 4 0 * chunkRows := by rw [hrdi1']; decide
  rw [hN] at hal
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hce1.1]; exact BitVec.sub_add_cancel _ _
  obtain ⟨hk2, hfr21⟩ := hon.malloc_frame hsl1 hce1 hal.1
  have hfrA : ∀ p, InRange c.R walkFrame p → st2.data.dmem.get? p = m.dmem.get? p := fun p hp ↦
    (hfr21 p hp).trans (hs1 p (not_leafW_ret hnw hp))
  -- A machine of `st2`'s memory, RSP `R`: a walk's environment from it.
  have mk : ∀ (x : MachineData) (rt : BitVec 64), x.dmem = st2.data.dmem → rspOf x = c.R →
      (c.env x [] [] rt).WFRo ∧ Match (c.env x [] [] rt) sNone x := fun x rt hd hrx ↦ by
    have hF : FrameAt c s' L x :=
      FrameAt.of_keptJ hon hrx (by rw [hd]; exact hk2) fun p hp _ ↦ by rw [hd]; exact hfrA p hp
    exact ⟨hon.env_wf_mapped hF.mapped (by simp) (by simp) (by simp),
      hF.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)⟩
  -- The table's words at `st2`, as at `m`.
  have wk2 : ∀ {q N v : Nat}, q + 8 + N ≤ frameBytes → 0 < N →
      WordAt m.dmem (c.slot q) N v → WordAt st2.data.dmem (c.slot q) N v := fun hle hN hw ↦
    wordAt_keep hw fun p hp ↦ hfrA p (slot_above hnw hle hN hp)
  have hvO := hn.1
  rw [tableAddr_four] at hvO
  have hcapW := wk2 (q := 1616) (by decide) (by decide) hvO.1
  have hlenW := wk2 (q := 1632) (N := 8) (by decide) (by decide)
    (by rw [show (1632 : Nat) = 1616 + 16 from rfl, c.slot_shift]; exact hvO.2.2.1)
  have hptrW : WordAt st2.data.dmem (tbl4 c + 8#64) 8 T.outer.ptr.toNat := by
    have h1 := wk2 (q := 1624) (N := 8) (by decide) (by decide)
      (by rw [show (1624 : Nat) = 1616 + 8 from rfl, c.slot_shift]; exact hvO.2.1)
    rwa [show (1624 : Nat) = 1616 + 8 from rfl, c.slot_shift] at h1
  have e1640 : tbl4 c + 24#64 = c.slot 1640 := (c.slot_shift 1616 24).symm
  have hcntW : WordAt st2.data.dmem (tbl4 c + 24#64) 8 n := by
    rw [e1640]
    exact wk2 (q := 1640) (by decide) (by decide) (by rw [← e1640, ← tableAddr_four]; exact hn.2.1)
  have hcap64 : T.outer.cap.toNat < 2 ^ 64 := T.outer.cap.isLt
  have hlen64 : len < 2 ^ 64 := by have := E1.wordAt_lt hlenW; simpa using this
  -- `4007`: `malloc`'s result.
  set ret2 := (Host.addrOf (k + 4015)).toBitVec
  obtain ⟨hwf2, hm2⟩ := mk st2.data ret2 rfl hrsp2'
  obtain ⟨hmem0, hrsp0, hmemB, hrspB, hbxB, h15B, hrbpB, hwA, hrspA, hrdiA, hbxA, h15A, hrbpA⟩ := l4007
  have hl1640 : (c.env st2.data [] [] ret2).load 0 1640 8 = BitVec.ofNat 64 len :=
    slot_load (o := 1632) hlenW
  have hl1624 : (c.env st2.data [] [] ret2).load 0 1624 8 = BitVec.ofNat 64 T.outer.cap.toNat :=
    slot_load (o := 1616) hcapW
  have hfull := full_evalJ hl1640 hl1624 hlen64 hcap64
  have hfrB : ∀ {x : MachineData}, x.dmem = st2.data.dmem → FrameKeptJ c m x := fun hd p hp _ ↦ by
    rw [hd]; exact hfrA p hp
  refine walk_then hpl w4007 hwf2 ⟨trivial, trivial, rfl, trivial⟩ hpc2 hm2
    ⟨fun sN ⟨hmN, _, hpcN⟩ ↦ ?_, fun sB ⟨hmB, hcB, hpcB⟩ ↦ ?_, fun sA ⟨hmA, hcA, hpcA⟩ ↦ ?_,
      trivial⟩
  · -- Null: `handle_error`, a stop.
    obtain ⟨hwfN, hmN'⟩ := mk sN.data (Host.addrOf (k + 8309)).toBitVec
      (hmN.dmem_eq_ro hwf2 hmem0) (rsp_R hmN hrsp0)
    refine walk_then hpl Set.wNull hwfN ⟨rfl, trivial⟩ hpcN hmN' ⟨fun st ⟨_, _, hpc⟩ ↦ ?_, trivial⟩
    exact .done _ (.inr (hpc.call_stop fun st h ↦ ⟨_, by simp [stopEntries], h⟩))
  · -- The chunks' `Vec` has room: the header.
    have hrax : reg st2.data .rax ≠ 0 := null_evalJ hcB.2.1
    have hne : len ≠ T.outer.cap.toNat := by
      have h1 := hfull.symm.trans hcB.1
      simpa using h1
    have hdB : sB.data.dmem = st2.data.dmem := hmB.dmem_eq_ro hwf2 hmemB
    have hcapB : len < T.outer.cap.toNat := lt_of_le_of_ne hvO.2.2.2 hne
    have hc0 : T.outer.cap ≠ 0 := fun h0 ↦ by rw [h0] at hcapB; simp at hcapB
    have hOb : (T.outer.ptr, 24 * T.outer.cap.toNat) ∈ s'.blocks := by
      have hj : 4 < s'.rh.length := by rw [H.rows.1]; decide
      have hT3 : T = s'.rh[4] := by simp [hT, tableHdr, List.getD_eq_getElem?_getD, hj]
      exact LS.mem_blocks.2.2.2.1 (mem_rowSetBlocks H.rows.1 (j := 4) (by decide)
        (by rw [← hT3]; exact List.mem_append_left _ (by
          rw [VecHdr.block, ite_eq_right_of_eq_false _ _ (eq_false hc0)]
          exact List.mem_singleton_self _)))
    have hliveO := H.live _ hOb
    obtain ⟨-, -, -, -, hCap, -⟩ := hon.malloc_ret hsl1 hce1 hal hrax (by decide)
    have hfixO : ∀ r ∈ c.fixedRegs, Apart T.outer.ptr (24 * T.outer.cap.toNat) r.1 r.2 := by
      intro r hr
      have hp := H.disj.2
      unfold LS.regions at hp
      exact ((List.pairwise_append.mp hp).2.2 r hr _ hOb).symm
    rw [state_eta hpcB]
    exact hdrFinish hpl h0 hrun hins hn hmod hsl1 hce1 hrdi1' hal hrax hrsp2' hdf2 (M5 := st2.data)
      (.inl rfl) hdB (fun p hp ↦ by rw [hdB]; exact hp) (fun p hp ↦ by rw [hdB]; exact hk2 p hp)
      (hfrB hdB) (by rw [hdB]; exact hcntW) (rsp_R hmB hrspB) (hmB.df.trans hdf2) (o' := T.outer)
      (by rw [hdB]; exact ⟨hcapW, hptrW⟩) hcapB
      ⟨fun i hi ↦ by rw [hdB]; exact hk2 _ (hliveO.2.1 i hi), hliveO.2.2, hfixO,
        (hCap _ (List.mem_append_right _ hOb)).symm⟩
      ((hmB.regs .rbx _ hbxB).trans hl1640) (hmB.regs .r15 _ h15B)
      ((hmB.regs .rbp _ hrbpB).trans hrbp2)
  · -- The chunks' `Vec` full: `grow_one`.
    have hrax : reg st2.data .rax ≠ 0 := null_evalJ hcA.2.1
    have heq : T.outer.cap.toNat = len := by
      have h1 := hfull.symm.trans hcA.1
      have h2 : len = T.outer.cap.toNat := by simpa using h1
      exact h2.symm
    obtain ⟨hsl3, hce3⟩ := hon.spillLeaf_of_match hwf2 hmA hrspA hwA (by decide)
      (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; decide) (hmA.df.trans hdf2)
    have hb0 : (c.env st2.data [] [] ret2).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
    have hrdi3 : reg sA.data .rdi = tableAddr c 4 := by
      rw [tableAddr_four]
      exact (hmA.regs .rdi _ hrdiA).trans ((eval_ptr hb0 (1616 + 8)).trans (slot_eq c 1616))
    have hs3 : SameOutside st2.data.dmem sA.data.dmem (LeafW c st2.data [] [] ret2 [(0, 0, 8)]) :=
      hmA.sameOutside_within hwf2 hwA
    have hgpre := (hNC σ1 st2.data hal hrax hrsp2' hdf2).1 sA.data hsl3 hce3 hrdi3 heq
    refine call_leafS hpcA (hgo σ1 T.outer) hgpre (fun st4 hpc4 hrsp4 hpost ↦ ?_)
      fun st h ↦ .done _ (.inr h)
    have hrsp4' : rspOf st4.data = c.R := by rw [hrsp4, hce3.1]; exact BitVec.sub_add_cancel _ _
    obtain ⟨hfr43, o', hraw, hcap', hOm, hOnw, hOfix, hOC⟩ :=
      hon.grow_ret hsl1 hal hrax (by decide) hsl3 hce3 hrdi3 hpost
    have hpost' := hpost
    obtain ⟨_, _, hrt2, -, -, -, -, -, -, -, -, -, -, hdf4⟩ := hpost'
    have hsv : ∀ r : Reg64, calleeSaved r = true → reg st4.data r = reg sA.data r :=
      fun r hr ↦ hrt2.1.1 r hr
    have hk24 : Kept st2.data.dmem st4.data.dmem := fun p hp ↦ hrt2.1.2 p (hmA.kept_ro hwf2 p hp)
    -- The frame above `R`: `grow_one` wrote only the table's first 16 bytes there.
    have hfr4 : ∀ p, InRange c.R walkFrame p → ¬ InRange (tableAddr c 4) 16 p →
        st4.data.dmem.get? p = m.dmem.get? p := fun p hp ht ↦
      (hfr43 p hp ht).trans ((hs3 p (not_leafW_ret hnw hp)).trans (hfrA p hp))
    have hcnt4 : WordAt st4.data.dmem (tbl4 c + 24#64) 8 n := by
      rw [e1640]
      refine wordAt_keep (by rw [← e1640, ← tableAddr_four]; exact hn.2.1) fun p hp ↦
        hfr4 p (slot_above hnw (o := 1640) (by decide) (by decide) hp) fun ht ↦ ?_
      rw [tableAddr_four] at ht
      have h1 := slot_range hnw (o := 1640) (n := 8) (by decide) (by decide) hp
      have h2 := slot_range hnw (o := 1616) (n := 16) (by decide) (by decide) ht
      omega
    rw [state_eta hpc4]
    exact hdrFinish hpl h0 hrun hins hn hmod hsl1 hce1 hrdi1' hal hrax hrsp2' hdf2 (M5 := st4.data)
      (.inr ⟨sA.data, hsl3, hce3, hrdi3, heq, hpost, hrsp4'⟩) rfl hk24
      (fun p hp ↦ hk24 p (hk2 p hp))
      (fun p hp ht ↦ hfr4 p hp fun h ↦ ht (by rw [tableAddr_four] at h; exact inRange_mono (by decide) h))
      hcnt4 hrsp4' hdf4 (by rw [← tableAddr_four]; exact hraw)
      (by
        rw [hcap']
        show len < max (2 * T.outer.cap.toNat) 4
        rw [heq]; exact lt_max_iff.mpr (by omega)) ⟨hOm, hOnw, hOfix, hOC⟩
      ((hsv .rbx rfl).trans ((hmA.regs .rbx _ hbxA).trans hl1640))
      ((hsv .r15 rfl).trans (hmA.regs .r15 _ h15A))
      ((hsv .rbp rfl).trans ((hmA.regs .rbp _ hrbpA).trans hrbp2))

end

#guard_axioms newChunk

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
