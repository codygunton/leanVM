module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.Row.Frame
public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.RowWalks

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the row's walks, from the frame

From `4023` to the branch `4051`, at a machine of the frame (`FrameAt`): the last chunk's header
(`hdr`, `24 kk` past R13, RBX `kk + 1` chunks), its length `r` below `CHUNK` (no `grow_one`), the
`Drow`'s six `u32`s at `row` (`24 r` past the chunk's pointer), the chunk's length and the row
count one more (`rowWalk`). Both pushes use it: in place (`Push.lean`) and into a new chunk
(`NewChunk.lean`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (rowA)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (FrameAt reg_kept rsp_R rowA_eval)

@[expose] public section

section
variable [Kraken.Labels] {env : Env}

/-- **The last chunk's header** (`4023`): with `kk + 1` chunks at `P`, RBX `P + 24 kk`. -/
theorem lastHdrJ_eval {P : BitVec 64} {kk : Nat} (hk : kk + 1 < 2 ^ 64)
    (h13 : env.regs .r14 = P) (hbx : env.regs .rbx = BitVec.ofNat 64 (kk + 1)) :
    (Sym.ite (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0))) lastHdrJ
      (.reg .rbx)).eval env = P + BitVec.ofNat 64 (24 * kk) := by
  have hne : BitVec.ofNat 64 (kk + 1) ≠ 0#64 := by
    intro h0
    have := congrArg BitVec.toNat h0
    rw [E1.toNat_ofNat_lt hk] at this
    simp at this
  have hc : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0))).eval env =
      true := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hbx,
      BitVec.and_self]
    simpa using hne
  show (if _ then _ else _) = _
  simp only [hc, ↓reduceIte]
  simp only [lastHdrJ, Sym.eval, BinOp.apply, low_W64, ext_W64, h13, hbx]
  rw [Set.ofNat_24, Set.ofNat_succ, show BitVec.ofNat 64 18446744073709551592 = -24 by decide,
    show BitVec.ofNat 64 2 = 2 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
  ring

/-- The end of the chunks' headers (`endJ`): `P + 24 (kk + 1)`, `24` past the last. -/
theorem endJ_eval {P : BitVec 64} {kk : Nat} (h13 : env.regs .r14 = P)
    (hbp : env.regs .r13 = BitVec.ofNat 64 (kk + 1) + BitVec.ofNat 64 (kk + 1) * BitVec.ofNat 64 2) :
    endJ.eval env = P + BitVec.ofNat 64 (24 * kk) + BitVec.ofInt 64 24 := by
  simp only [endJ, Sym.eval, BinOp.apply, low_W64, ext_W64, h13, hbp]
  rw [Set.ofNat_24, Set.ofNat_succ, show BitVec.ofInt 64 24 = 24 by decide,
    show BitVec.ofNat 64 2 = 2 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
  ring

end

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m y : MachineData}

/-- **The row's walks** (`4023`–`4051`) at a machine `y` of the frame. The last chunk's header
`hdr = P + 24 kk` (R13 `P`, RBX `kk + 1`): capacity `CHUNK`, pointer `Q`, length `r < CHUNK`; the
row at `Q + 24 r`; the row count `n` at `1640(%rsp)`; `hdr` and the row mapped, apart from each
other and from the fixed regions. At `4051`: memory changed only in the row count, the chunk's
length and the row; they hold `n + 1`, `r + 1` and the step `e`'s fields (`rowFields`, three
counts); EDI the pc; RSP `R`. -/
theorem rowWalk (hpl : Placed ExecuteMem.code k) (h : On c s L m) (hF : FrameAt c s L y)
    (hdf : y.df = false) {P Q : BitVec 64} {kk r n : Nat} (hk64 : kk + 1 < 2 ^ 64)
    (hn1 : n + 1 < 2 ^ 64) (hr : r < chunkRows)
    (hnwH : NoWrap (P + BitVec.ofNat 64 (24 * kk)) 24)
    (hmapH : Mapped y.dmem (P + BitVec.ofNat 64 (24 * kk)) 24)
    (hfixH : ∀ x ∈ c.fixedRegs, Apart (P + BitVec.ofNat 64 (24 * kk)) 24 x.1 x.2)
    (hnwR : NoWrap (Q + BitVec.ofNat 64 (24 * r)) 24)
    (hmapR : Mapped y.dmem (Q + BitVec.ofNat 64 (24 * r)) 24)
    (hfixR : ∀ x ∈ c.fixedRegs, Apart (Q + BitVec.ofNat 64 (24 * r)) 24 x.1 x.2)
    (hHR : Apart (P + BitVec.ofNat 64 (24 * kk)) 24 (Q + BitVec.ofNat 64 (24 * r)) 24)
    (hcap : WordAt y.dmem (P + BitVec.ofNat 64 (24 * kk)) 8 chunkRows)
    (hptr : WordAt y.dmem (P + BitVec.ofNat 64 (24 * kk) + 8#64) 8 Q.toNat)
    (hlen : WordAt y.dmem (P + BitVec.ofNat 64 (24 * kk) + 16#64) 8 r)
    (hcnt : WordAt y.dmem (c.slot 1640) 8 n)
    {pc fp : Nat} (hpc : WordAt y.dmem (c.slot 20) 4 pc) (hfp : WordAt y.dmem (c.slot 92) 4 fp)
    (h13 : reg y .r14 = P) (hbx : reg y .rbx = BitVec.ofNat 64 (kk + 1))
    {e : ProverAsm.Model.Trace.Emit} (hEins : ∃ a b c', e.ins = .jump a b c')
    (hepc : e.pc.toNat = pc) (hefp : e.fp.toNat = fp) {R : MachineState → Prop}
    (cont : ∀ st : MachineState, st.pc = Host.addrOf (k + 4051) → rspOf st.data = c.R →
      st.data.df = false → Kept y.dmem st.data.dmem →
      (∀ p, ¬ InRange (c.slot 1640) 8 p → ¬ InRange (P + BitVec.ofNat 64 (24 * kk) + 16#64) 8 p →
        ¬ InRange (Q + BitVec.ofNat 64 (24 * r)) 24 p → st.data.dmem.get? p = y.dmem.get? p) →
      WordAt st.data.dmem (c.slot 1640) 8 (n + 1) →
      WordAt st.data.dmem (P + BitVec.ofNat 64 (24 * kk) + 16#64) 8 (r + 1) →
      (∃ cs br, cs.length = 3 ∧ ∀ f ∈ rowFields e cs br,
        WordAt st.data.dmem (Q + BitVec.ofNat 64 (24 * r) + BitVec.ofNat 64 f.1) f.2.1 f.2.2) →
      reg st.data .rdi = BitVec.ofNat 64 pc → reg st.data .rbp = reg y .rbp →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨y, Host.addrOf (k + 4023)⟩ := by
  set hdr := P + BitVec.ofNat 64 (24 * kk) with hhdr
  set row := Q + BitVec.ofNat 64 (24 * r) with hrow
  -- `4023`: the last chunk's header.
  have hwf0 : (c.env y [] [] 0).WFRo := h.env_wf_mapped hF.mapped (by simp) (by simp) (by simp)
  have hm0 : Match (c.env y [] [] 0) sNone y :=
    hF.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨hmem1, hrsp1, hbx1, hbp1, h13a, hrbpA⟩ := l4023
  refine walk_then hpl w4023 hwf0 ⟨trivial, trivial⟩ rfl hm0
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hd1 : st1.data.dmem = y.dmem := hm1.dmem_eq_ro hwf0 hmem1
  have hF1 : FrameAt c s L st1.data :=
    ⟨rsp_R hm1 hrsp1, fun x hx ↦ hd1 ▸ hF.mapped x hx, fun w hw ↦ hd1 ▸ hF.slots w hw⟩
  have hx : (c.env y [] [] 0).regs .rbx = BitVec.ofNat 64 (kk + 1) := hbx
  have hrbx1 : reg st1.data .rbx = hdr :=
    (hm1.regs .rbx _ hbx1).trans (lastHdrJ_eval hk64 h13 hbx)
  have hrbp1 : reg st1.data .r13 =
      BitVec.ofNat 64 (kk + 1) + BitVec.ofNat 64 (kk + 1) * BitVec.ofNat 64 2 := by
    refine (hm1.regs .r13 _ hbp1).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx]
  have h13_1 : reg st1.data .r14 = P := (reg_kept hm1 h13a).trans h13
  -- `4028`: the last chunk's length against its capacity.
  set env1 := c.env st1.data [(hdr, 24)] [] (Host.addrOf (k + 4033)).toBitVec with henv1
  have hwf1 : env1.WFRo := h.env_wf_mapped hF1.mapped
    (fun x hx ↦ by
      simp only [List.mem_singleton] at hx; subst hx
      exact ⟨by rw [hd1]; exact hmapH, hnwH⟩)
    (fun x hx r' hr' ↦ by simp only [List.mem_singleton] at hx; subst hx; exact hfixH r' hr')
    (fun j j' x x' hj _ hx hx' ↦ by
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at hx hx' hj)
  have hb5 : env1.base 5 = hdr := E1.env_base5
  have hm1' : Match env1 s4028 st1.data := hF1.handler_match (by simp) (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show reg st1.data .rbx = env1.base 5 + BitVec.ofInt 64 0
      rw [hb5, hrbx1]; simp)
    (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show endJ.eval env1 = env1.base 5 + BitVec.ofInt 64 24
      rw [hb5]; exact endJ_eval h13_1 hrbp1)
  have hlen5 : env1.load 5 16 8 = BitVec.ofNat 64 r := by
    apply E1.load_of_wordAt
    rw [hb5]; show WordAt st1.data.dmem _ _ _; rw [hd1]; exact hlen
  have hcap5 : env1.load 5 0 8 = BitVec.ofNat 64 chunkRows := by
    apply E1.load_of_wordAt
    rw [hb5]; show WordAt st1.data.dmem _ _ _; rw [hd1]; simpa using hcap
  have hne5 : (SBool.not (.cmp .eq .W64 (.load 5 16 8) (.load 5 0 8))).eval env1 = true := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hlen5, hcap5, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq]
    intro h'
    have := congrArg BitVec.toNat h'
    rw [E1.toNat_ofNat_lt (by unfold chunkRows at *; omega),
      E1.toNat_ofNat_lt (by unfold chunkRows; omega)] at this
    omega
  obtain ⟨hmem2, hrsp2, h15b, hbxb, h13b, hbpb, hrbpB⟩ := l4028
  refine walk_then hpl w4028 hwf1 ⟨trivial, rfl, trivial⟩ hpc1 hm1'
    ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, fun st2 ⟨_, hc, _⟩ ↦ Bool.noConfusion (hne5.symm.trans hc.1),
      trivial⟩
  -- `4033`: the row.
  have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq_ro hwf1 hmem2
  have hdm : st2.data.dmem = y.dmem := hd2.trans hd1
  have hF2 : FrameAt c s L st2.data :=
    ⟨rsp_R hm2 hrsp2, fun x hx ↦ hdm ▸ hF.mapped x hx, fun w hw ↦ hdm ▸ hF.slots w hw⟩
  set env2 := c.env st2.data [(hdr, 24), (row, 24)] [] 0 with henv2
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
    Env.base_eq (show (c.fixedRegs ++ [(hdr, 24), (row, 24)])[6]? = some (row, 24) from rfl)
  have h13_2 : reg st2.data .r14 = P := (reg_kept hm2 h13b).trans h13_1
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
  have hm2' : Match env2 s4033 st2.data := hF2.handler_match (by simp) (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show reg st2.data .rbx = env2.base 5 + BitVec.ofInt 64 0
      rw [hb5', hrbx2]; simp)
    (by simp)
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show endJ.eval env2 = env2.base 5 + BitVec.ofInt 64 24
        rw [hb5']; exact endJ_eval h13_2 hrbp2
      · show rowA.eval env2 = env2.base 6 + BitVec.ofInt 64 0
        rw [hb6']; exact rowA_eval hptr6 hr15)
  obtain ⟨hw3, hrsp3, hrdi3, hwc, hwl, hw0, hw4, hw8, hw12, hw16, hw20, hrbpC⟩ := l4033
  refine walk_then hpl w4033 hwf2 ⟨trivial, trivial⟩ hpc2 hm2'
    ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  have hnwF : NoWrap (c.R - 8#64) frameBytes := h.frame_noWrap
  have hb0r : env2.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5r : env2.regions[5]? = some (hdr, 24) := rfl
  have hb6r : env2.regions[6]? = some (row, 24) := rfl
  have hA1 : c.slot 1640 = c.R - 8#64 + BitVec.ofNat 64 1648 := by
    simpa using c.slot_add 1640 0
  -- The row count, the chunk's length.
  have hcntv : (Sym.bin .add .W64 (.load 0 1648 8) (.lit 1)).eval env2 = BitVec.ofNat 64 (n + 1) := by
    have hl : env2.load 0 1648 8 = BitVec.ofNat 64 n := slot_load (o := 1640) (hdm ▸ hcnt)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hl]
    rw [BitVec.ofNat_add]
  have hcntW : WordAt st3.data.dmem (c.slot 1640) 8 (n + 1) := by
    have := wordAt_of_write hm3 hb0r (o := 1648) (n := 8) (by decide) hwc
      (by rw [hcntv, E1.toNat_ofNat_lt hn1]; exact hn1)
    rwa [hcntv, E1.toNat_ofNat_lt hn1, ← hA1] at this
  have hr15' : env2.regs .r15 = BitVec.ofNat 64 r := hr15
  have hlv : (Sym.bin .add .W64 (.reg .r15) (.lit 1)).eval env2 = BitVec.ofNat 64 (r + 1) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hr15']
    rw [BitVec.ofNat_add]
  have hl64 : r + 1 < 2 ^ 64 := by unfold chunkRows at *; omega
  have hclenW : WordAt st3.data.dmem (hdr + 16#64) 8 (r + 1) := by
    have := wordAt_of_write hm3 hb5r (o := 16) (n := 8) (by decide) hwl
      (by rw [hlv, E1.toNat_ofNat_lt hl64]; exact hl64)
    rwa [hlv, E1.toNat_ofNat_lt hl64] at this
  -- The row's fields.
  obtain ⟨i1, i2, i3, hI⟩ := hEins
  have hpc32 : pc < 2 ^ 32 := E1.wordAt_lt hpc
  have hfp32 : fp < 2 ^ 32 := E1.wordAt_lt hfp
  have hv0 : (Sym.load 0 28 4).eval env2 = BitVec.ofNat 64 pc := slot_load (o := 20) (hdm ▸ hpc)
  have hv4 : (Sym.load 0 100 4).eval env2 = BitVec.ofNat 64 fp := slot_load (o := 92) (hdm ▸ hfp)
  let v8 : Sym := .un .trunc .W32 (.load 0 56 8)
  let v12 : Sym := .un .trunc .W32 (.load 0 456 8)
  let v16 : Sym := .un .trunc .W32 (.reg .r12)
  let v20 : Sym := .un .trunc .W32 (.load 0 1272 8)
  let cs : List Nat := [(v8.eval env2).toNat, (v12.eval env2).toNat, (v16.eval env2).toNat]
  let br : Nat := (v20.eval env2).toNat
  have hrf : rowFields e cs br = [(0, 4, e.pc.toNat), (4, 4, e.fp.toNat), (8, 4, cs.getD 0 0),
      (12, 4, cs.getD 1 0), (16, 4, cs.getD 2 0), (20, 4, br)] := by
    simp only [rowFields, hI]; rfl
  have hfs : ∀ f ∈ rowFields e cs br,
      WordAt st3.data.dmem (row + BitVec.ofNat 64 f.1) f.2.1 f.2.2 := by
    rw [hrf]
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · have := wordAt_of_write hm3 hb6r (o := 0) (n := 4) (by decide)
        (fun i hi ↦ by rw [Nat.zero_add]; exact hw0 i hi)
        (by rw [hv0, E1.toNat_ofNat_lt (by omega)]; exact hpc32)
      rwa [hv0, E1.toNat_ofNat_lt (by omega), ← hepc] at this
    · have := wordAt_of_write hm3 hb6r (o := 4) (n := 4) (by decide) hw4
        (by rw [hv4, E1.toNat_ofNat_lt (by omega)]; exact hfp32)
      rwa [hv4, E1.toNat_ofNat_lt (by omega), ← hefp] at this
    · exact wordAt_of_write hm3 hb6r (o := 8) (n := 4) (by decide) hw8 (Set.trunc_lt _)
    · exact wordAt_of_write hm3 hb6r (o := 12) (n := 4) (by decide) hw12 (Set.trunc_lt _)
    · exact wordAt_of_write hm3 hb6r (o := 16) (n := 4) (by decide) hw16 (Set.trunc_lt _)
    · exact wordAt_of_write hm3 hb6r (o := 20) (n := 4) (by decide) hw20 (Set.trunc_lt _)
  -- What the leaf wrote.
  have hs3 := hm3.sameOutside_within hwf2 hw3
  have hsame : ∀ p, ¬ InRange (c.slot 1640) 8 p → ¬ InRange (hdr + 16#64) 8 p →
      ¬ InRange row 24 p → st3.data.dmem.get? p = y.dmem.get? p := fun p h1 h2 h3 ↦ by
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
    hsame hcntW hclenW
    ⟨cs, br, rfl, hfs⟩ ((hm3.regs .rdi _ hrdi3).trans hv0)
    ((reg_kept hm3 hrbpC).trans ((reg_kept hm2 hrbpB).trans (reg_kept hm1 hrbpA)))

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
