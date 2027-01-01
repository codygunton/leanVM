module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Row.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.MatchAt

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the row's walks, from the frame

From `6596` (`.LBB484_967`) to the back edge `5720`, at a machine of the frame (`FrameAt`): the last
chunk's header (`hdr`, `24 kk` past R14, RBX `kk + 1` chunks), its length `r` below `CHUNK` (no
`grow_one<Krow>`), the `Krow` at `row` (`176 r` past the chunk's pointer): the 152 bytes staged at
`464(%rsp)`, the fill, the pc and `fp`; the chunk's length and the row count one more
(`krowWalk`). It is `Deref`'s `rowWalk` for `KECCAK`'s 176-byte rows; both pushes use it, in place
and into a new chunk.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Row

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3 (slot_load wordAt_of_write)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (s5335)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (FrameAt lastHdr_eval endA_eval reg_kept rsp_R
  chunkRoomC)

@[expose] public section

section
variable [Kraken.Labels] {env : Env}

/-- The row (`rowS`): the chunk's pointer `Q` plus `176` its length `r`. -/
theorem rowS_eval {Q : BitVec 64} {r : Nat} (hq : env.load 5 8 8 = Q)
    (h15 : env.regs .r15 = BitVec.ofNat 64 r) :
    rowS.eval env = Q + BitVec.ofNat 64 (176 * r) + BitVec.ofInt 64 0 := by
  simp only [rowS, Sym.eval, BinOp.apply, low_W64, ext_W64, hq, h15]
  have e : BitVec.ofNat 64 (176 * r) = BitVec.ofNat 64 r * BitVec.ofNat 64 176 := by
    rw [Nat.mul_comm, BitVec.ofNat_mul]
  rw [e, show BitVec.ofInt 64 0 = 0#64 by decide]
  exact (BitVec.add_zero _).symm

end

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m y : MachineData}

/-- **The row's walks** (`6596` to `5720`, or to the jump at `6631`) at a machine `y` of the frame. The last chunk's header
`hdr = P + 24 kk` (R14 `P`, RBX `kk + 1`): capacity `CHUNK`, pointer `Q`, length `r < CHUNK`; the
row at `Q + 176 r`; the row count `n` at `1672(%rsp)`; `hdr` and the row mapped, apart from each
other and from the fixed regions; the staged words `g k` at `464(%rsp) + 8 k`. At the end: memory
changed only in the row count, the chunk's length and the row; they hold `n + 1`, `r + 1`, and
the staged words, the fill, the pc and `fp`; EDI the pc; RSP `R`; R13 kept. -/
theorem krowWalk {iE : Nat} (hE : RowEnd iE) (hpl : Placed ExecuteMem.code k) (h : On c s L m) (hF : FrameAt c s L y)
    (hdf : y.df = false) {P Q : BitVec 64} {kk r n : Nat} (hk64 : kk + 1 < 2 ^ 64)
    (hn1 : n + 1 < 2 ^ 64) (hr : r < chunkRows)
    (hnwH : NoWrap (P + BitVec.ofNat 64 (24 * kk)) 24)
    (hmapH : Mapped y.dmem (P + BitVec.ofNat 64 (24 * kk)) 24)
    (hfixH : ∀ x ∈ c.fixedRegs, Apart (P + BitVec.ofNat 64 (24 * kk)) 24 x.1 x.2)
    (hnwR : NoWrap (Q + BitVec.ofNat 64 (176 * r)) 176)
    (hmapR : Mapped y.dmem (Q + BitVec.ofNat 64 (176 * r)) 176)
    (hfixR : ∀ x ∈ c.fixedRegs, Apart (Q + BitVec.ofNat 64 (176 * r)) 176 x.1 x.2)
    (hHR : Apart (P + BitVec.ofNat 64 (24 * kk)) 24 (Q + BitVec.ofNat 64 (176 * r)) 176)
    (hcap : WordAt y.dmem (P + BitVec.ofNat 64 (24 * kk)) 8 chunkRows)
    (hptr : WordAt y.dmem (P + BitVec.ofNat 64 (24 * kk) + 8#64) 8 Q.toNat)
    (hlen : WordAt y.dmem (P + BitVec.ofNat 64 (24 * kk) + 16#64) 8 r)
    (hcnt : WordAt y.dmem (c.slot 1672) 8 n)
    {pc fp fv : Nat} (hpc : WordAt y.dmem (c.slot 20) 4 pc) (hfp : WordAt y.dmem (c.slot 92) 4 fp)
    (hfill : WordAt y.dmem (c.slot 2072) 8 fv) {ub : Nat}
    (hbc : WordAt y.dmem (c.slot 1264) 8 ub) (hub : ub < 2 ^ 32)
    {g : Nat → Nat} (hst : ∀ i < 19, WordAt y.dmem (c.slot (464 + 8 * i)) 8 (g i))
    (h14 : reg y .r14 = P) (hbx : reg y .rbx = BitVec.ofNat 64 (kk + 1)) {R : MachineState → Prop}
    (cont : ∀ st : MachineState, st.pc = Host.addrOf (k + iE) → rspOf st.data = c.R →
      st.data.df = false → Kept y.dmem st.data.dmem →
      (∀ p, ¬ InRange (c.slot 1672) 8 p → ¬ InRange (P + BitVec.ofNat 64 (24 * kk) + 16#64) 8 p →
        ¬ InRange (Q + BitVec.ofNat 64 (176 * r)) 176 p → st.data.dmem.get? p = y.dmem.get? p) →
      WordAt st.data.dmem (c.slot 1672) 8 (n + 1) →
      WordAt st.data.dmem (P + BitVec.ofNat 64 (24 * kk) + 16#64) 8 (r + 1) →
      (∀ i < 19, WordAt st.data.dmem (Q + BitVec.ofNat 64 (176 * r) + BitVec.ofNat 64 (8 * i)) 8
        (g i)) →
      WordAt st.data.dmem (Q + BitVec.ofNat 64 (176 * r) + BitVec.ofNat 64 152) 8 fv →
      WordAt st.data.dmem (Q + BitVec.ofNat 64 (176 * r) + BitVec.ofNat 64 160) 4 pc →
      WordAt st.data.dmem (Q + BitVec.ofNat 64 (176 * r) + BitVec.ofNat 64 164) 4 fp →
      WordAt st.data.dmem (Q + BitVec.ofNat 64 (176 * r) + BitVec.ofNat 64 168) 4 ub →
      reg st.data .rdi = BitVec.ofNat 64 pc → reg st.data .r13 = reg y .r13 →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨y, Host.addrOf (k + 6596)⟩ := by
  obtain ⟨S0, w0, hmem1, hrsp1, hbx1, hbp1, h14a, hK1⟩ := k0_ok
  obtain ⟨S1, S1', l, w1, hmem2, hrsp2, h15b, hbxb, h14b, hbpb, hK2⟩ := k1_ok
  obtain ⟨S2, w2, hrow⟩ := hE
  simp only [rowOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw8, hw152⟩, hw160⟩, hw164⟩, hwc⟩, hwl⟩, hw3⟩, hrsp3⟩, hrdi3⟩, hK3⟩, hw168⟩ := hrow
  have spec8 : ∀ {r o : Nat} {v : Sym}, wordAtR S2 r o v = true →
      ∀ i < 8, findWrite r (o + i) S2.mem = some (v, i) := fun hw i hi ↦ by
    have := List.all_eq_true.mp hw i (List.mem_range.mpr hi); simpa using this
  have spec4 : ∀ {r o : Nat} {v : Sym}, word4AtR S2 r o v = true →
      ∀ i < 4, findWrite r (o + i) S2.mem = some (v, i) := fun hw i hi ↦ by
    have := List.all_eq_true.mp hw i (List.mem_range.mpr hi); simpa using this
  set hdr := P + BitVec.ofNat 64 (24 * kk) with hhdr
  set row := Q + BitVec.ofNat 64 (176 * r) with hrow
  -- `6596`: the last chunk's header.
  have hwf0 : (c.env y [] [] 0).WFRo := h.env_wf_mapped hF.mapped (by simp) (by simp) (by simp)
  have hm0 : Match (c.env y [] [] 0) E4.Deref.sNone y :=
    hF.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  refine walk_then hpl w0 hwf0 ⟨trivial, trivial⟩ rfl hm0
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hd1 : st1.data.dmem = y.dmem := hm1.dmem_eq_ro hwf0 hmem1
  have hF1 : FrameAt c s L st1.data :=
    ⟨rsp_R hm1 hrsp1, fun x hx ↦ hd1 ▸ hF.mapped x hx, fun w hw ↦ hd1 ▸ hF.slots w hw⟩
  have hx : (c.env y [] [] 0).regs .rbx = BitVec.ofNat 64 (kk + 1) := hbx
  have hrbx1 : reg st1.data .rbx = hdr :=
    (hm1.regs .rbx _ hbx1).trans (lastHdr_eval hk64 h14 hbx)
  have hrbp1 : reg st1.data .r12 =
      BitVec.ofNat 64 (kk + 1) + BitVec.ofNat 64 (kk + 1) * BitVec.ofNat 64 2 := by
    refine (hm1.regs .r12 _ hbp1).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx]
  have h14_1 : reg st1.data .r14 = P := (reg_kept hm1 h14a).trans h14
  -- `6601`: the last chunk's length against its capacity.
  set env1 := c.env st1.data [(hdr, 24)] [] (Host.addrOf (k + 6606)).toBitVec with henv1
  have hwf1 : env1.WFRo := h.env_wf_mapped hF1.mapped
    (fun x hx ↦ by
      simp only [List.mem_singleton] at hx; subst hx
      exact ⟨by rw [hd1]; exact hmapH, hnwH⟩)
    (fun x hx r' hr' ↦ by simp only [List.mem_singleton] at hx; subst hx; exact hfixH r' hr')
    (fun j j' x x' hj _ hx hx' ↦ by
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at hx hx' hj)
  have hb5 : env1.base 5 = hdr := E1.env_base5
  have hm1' : Match env1 (s5335 .r14 .r12) st1.data := hF1.handler_match (by simp) (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show reg st1.data .rbx = env1.base 5 + BitVec.ofInt 64 0
      rw [hb5, hrbx1]; simp)
    (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show (E4.Deref.endA .r14 .r12).eval env1 = env1.base 5 + BitVec.ofInt 64 24
      rw [hb5]; exact endA_eval h14_1 hrbp1)
  have hlen5 : env1.load 5 16 8 = BitVec.ofNat 64 r := by
    apply E1.load_of_wordAt
    rw [hb5]; show WordAt st1.data.dmem _ _ _; rw [hd1]; exact hlen
  have hcap5 : env1.load 5 0 8 = BitVec.ofNat 64 chunkRows := by
    apply E1.load_of_wordAt
    rw [hb5]; show WordAt st1.data.dmem _ _ _; rw [hd1]; simpa using hcap
  have hne5 : chunkRoomC.eval env1 = true := by
    simp only [chunkRoomC, SBool.eval, CmpOp.apply, Sym.eval, low_W64, hlen5, hcap5,
      Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    intro h'
    have := congrArg BitVec.toNat h'
    rw [E1.toNat_ofNat_lt (by unfold chunkRows at *; omega),
      E1.toNat_ofNat_lt (by unfold chunkRows; omega)] at this
    omega
  refine walk_then hpl w1 hwf1 ⟨trivial, rfl, trivial⟩ hpc1 hm1'
    ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, fun st2 ⟨_, hc, _⟩ ↦ Bool.noConfusion (hne5.symm.trans hc.1),
      trivial⟩
  -- `6606`: the row.
  have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq_ro hwf1 hmem2
  have hdm : st2.data.dmem = y.dmem := hd2.trans hd1
  have hF2 : FrameAt c s L st2.data :=
    ⟨rsp_R hm2 hrsp2, fun x hx ↦ hdm ▸ hF.mapped x hx, fun w hw ↦ hdm ▸ hF.slots w hw⟩
  set env2 := c.env st2.data [(hdr, 24), (row, 176)] [] 0 with henv2
  have hwf2 : env2.WFRo := h.env_wf_mapped hF2.mapped
    (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨by rw [hdm]; exact hmapH, hnwH⟩
      · exact ⟨by rw [hdm]; exact hmapR, hnwR⟩)
    (fun x hx r' hr' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hfixH r' hr'
      · exact hfixR r' hr')
    (fun j j' x x' hj _ hx hx' ↦ by
      rcases j with _ | _ | j <;> rcases j' with _ | _ | j' <;> simp at hx hx' hj
      · subst hx; subst hx'; exact hHR
      · subst hx; subst hx'; exact hHR.symm)
  have hb5' : env2.base 5 = hdr := E1.env_base5
  have hb6' : env2.base 6 = row :=
    Env.base_eq (show (c.fixedRegs ++ [(hdr, 24), (row, 176)])[6]? = some (row, 176) from rfl)
  have h14_2 : reg st2.data .r14 = P := (reg_kept hm2 h14b).trans h14_1
  have hrbp2 := (reg_kept hm2 hbpb).trans hrbp1
  have hrbx2 : reg st2.data .rbx = hdr := by
    refine (hm2.regs .rbx _ hbxb).trans ?_
    show env1.base 5 + BitVec.ofInt 64 0 = hdr
    rw [hb5]; simp
  have hr15 : reg st2.data .r15 = BitVec.ofNat 64 r := (hm2.regs .r15 _ h15b).trans hlen5
  have hptr6 : env2.load 5 8 8 = Q := by
    rw [E1.load_of_wordAt (v := Q.toNat) (by
      rw [hb5']; show WordAt st2.data.dmem _ _ _; rw [hdm]; exact hptr)]
    simp
  have hm2' : Match env2 s6606 st2.data := hF2.handler_match (by simp) (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show reg st2.data .rbx = env2.base 5 + BitVec.ofInt 64 0
      rw [hb5', hrbx2]; simp)
    (by simp)
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show (E4.Deref.endA .r14 .r12).eval env2 = env2.base 5 + BitVec.ofInt 64 24
        rw [hb5']; exact endA_eval h14_2 hrbp2
      · show rowS.eval env2 = env2.base 6 + BitVec.ofInt 64 0
        rw [hb6']; exact rowS_eval hptr6 hr15)
  refine walk_then hpl w2 hwf2 ⟨trivial, trivial⟩ hpc2 hm2'
    ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  have hnwF : NoWrap (c.R - 8#64) frameBytes := h.frame_noWrap
  have hb0r : env2.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5r : env2.regions[5]? = some (hdr, 24) := rfl
  have hb6r : env2.regions[6]? = some (row, 176) := rfl
  have hA1 : c.slot 1672 = c.R - 8#64 + BitVec.ofNat 64 1680 := by
    simpa using c.slot_add 1672 0
  -- The row count, the chunk's length.
  have hcntv : (Sym.bin .add .W64 (.load 0 1680 8) (.lit 1)).eval env2 =
      BitVec.ofNat 64 (n + 1) := by
    have hl : env2.load 0 1680 8 = BitVec.ofNat 64 n := slot_load (o := 1672) (hdm ▸ hcnt)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hl]
    rw [BitVec.ofNat_add]
  have hcntW : WordAt st3.data.dmem (c.slot 1672) 8 (n + 1) := by
    have := wordAt_of_write hm3 hb0r (o := 1680) (n := 8) (by decide) (spec8 hwc)
      (by rw [hcntv, E1.toNat_ofNat_lt hn1]; exact hn1)
    rwa [hcntv, E1.toNat_ofNat_lt hn1, ← hA1] at this
  have hr15' : env2.regs .r15 = BitVec.ofNat 64 r := hr15
  have hlv : (Sym.bin .add .W64 (.reg .r15) (.lit 1)).eval env2 = BitVec.ofNat 64 (r + 1) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hr15']
    rw [BitVec.ofNat_add]
  have hl64 : r + 1 < 2 ^ 64 := by unfold chunkRows at *; omega
  have hclenW : WordAt st3.data.dmem (hdr + 16#64) 8 (r + 1) := by
    have := wordAt_of_write hm3 hb5r (o := 16) (n := 8) (by decide) (spec8 hwl)
      (by rw [hlv, E1.toNat_ofNat_lt hl64]; exact hl64)
    rwa [hlv, E1.toNat_ofNat_lt hl64] at this
  -- The row's fields.
  have hpc32 : pc < 2 ^ 32 := E1.wordAt_lt hpc
  have hfp32 : fp < 2 ^ 32 := E1.wordAt_lt hfp
  have hv0 : (Sym.load 0 28 4).eval env2 = BitVec.ofNat 64 pc := slot_load (o := 20) (hdm ▸ hpc)
  have hv4 : (Sym.load 0 100 4).eval env2 = BitVec.ofNat 64 fp := slot_load (o := 92) (hdm ▸ hfp)
  have hfill64 : fv < 2 ^ 64 := E1.wordAt_lt hfill
  have hvf : (Sym.load 0 2080 8).eval env2 = BitVec.ofNat 64 fv := slot_load (o := 2072) (hdm ▸ hfill)
  have hrows : ∀ i < 19, WordAt st3.data.dmem (row + BitVec.ofNat 64 (8 * i)) 8 (g i) := by
    intro i hi
    have hg64 : g i < 2 ^ 64 := E1.wordAt_lt (hst i hi)
    have hvi : (Sym.load 0 (472 + 8 * i) 8).eval env2 = BitVec.ofNat 64 (g i) := by
      have := slot_load (c := c) (m := st2.data) (ex := [(hdr, 24), (row, 176)]) (ro := [])
        (ret := 0) (o := 464 + 8 * i) (hdm ▸ hst i hi)
      rwa [show 464 + 8 * i + 8 = 472 + 8 * i by omega] at this
    have := wordAt_of_write hm3 hb6r (o := 8 * i) (n := 8) (by omega) (spec8 (hw8 i hi))
      (by rw [hvi, E1.toNat_ofNat_lt hg64]; exact hg64)
    rwa [hvi, E1.toNat_ofNat_lt hg64] at this
  have hfW : WordAt st3.data.dmem (row + BitVec.ofNat 64 152) 8 fv := by
    have := wordAt_of_write hm3 hb6r (o := 152) (n := 8) (by decide) (spec8 hw152)
      (by rw [hvf, E1.toNat_ofNat_lt hfill64]; exact hfill64)
    rwa [hvf, E1.toNat_ofNat_lt hfill64] at this
  have hpcW : WordAt st3.data.dmem (row + BitVec.ofNat 64 160) 4 pc := by
    have := wordAt_of_write hm3 hb6r (o := 160) (n := 4) (by decide) (spec4 hw160)
      (by rw [hv0, E1.toNat_ofNat_lt (by omega)]; exact hpc32)
    rwa [hv0, E1.toNat_ofNat_lt (by omega)] at this
  have hfpW : WordAt st3.data.dmem (row + BitVec.ofNat 64 164) 4 fp := by
    have := wordAt_of_write hm3 hb6r (o := 164) (n := 4) (by decide) (spec4 hw164)
      (by rw [hv4, E1.toNat_ofNat_lt (by omega)]; exact hfp32)
    rwa [hv4, E1.toNat_ofNat_lt (by omega)] at this
  have hbcW : WordAt st3.data.dmem (row + BitVec.ofNat 64 168) 4 ub := by
    have hl : (Sym.load 0 1272 8).eval env2 = BitVec.ofNat 64 ub := slot_load (o := 1264) (hdm ▸ hbc)
    have hv : ((Sym.un .trunc .W32 (.load 0 1272 8)).eval env2).toNat = ub := by
      rw [E3.Set.trunc_eval, hl, E1.toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hub]
    have := wordAt_of_write hm3 hb6r (o := 168) (n := 4) (by decide) (spec4 hw168)
      (by rw [hv]; exact hub)
    rwa [hv] at this
  -- What the leaf wrote.
  have hs3 := hm3.sameOutside_within hwf2 hw3
  have hsame : ∀ p, ¬ InRange (c.slot 1672) 8 p → ¬ InRange (hdr + 16#64) 8 p →
      ¬ InRange row 176 p → st3.data.dmem.get? p = y.dmem.get? p := fun p h1 h2 h3 ↦ by
    rw [← hdm]
    refine hs3 p fun hw ↦ ?_
    obtain ⟨q, hq, b, sz, hbq, hq1, hq2⟩ := hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only at hq1 hq2
    · rw [hb0r, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact h1 (by rw [hA1]; exact (inRange_off_iff hnwF (by decide)).2 ⟨hq1, by omega⟩)
    · rw [hb5r, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact h2 ((inRange_off_iff hnwH (by decide)).2 ⟨hq1, by omega⟩)
    · rw [hb6r, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact h3 ((inRange_nw_iff hnwR).2 ⟨by omega, by omega⟩)
  exact cont st3 hpc3 (rsp_R hm3 hrsp3) (hm3.df.trans (hm2.df.trans (hm1'.df.trans
      (hm1.df.trans hdf))))
    (fun p hp ↦ hm3.kept_ro hwf2 p (show (st2.data.dmem.get? p).isSome by rw [hdm]; exact hp))
    hsame hcntW hclenW hrows hfW hpcW hfpW hbcW ((hm3.regs .rdi _ hrdi3).trans hv0)
    ((reg_kept hm3 hK3).trans ((reg_kept hm2 hK2).trans (reg_kept hm1 hK1)))

end

end ProverX64V3Clmul.Execute.WalkMem.E5.Row
