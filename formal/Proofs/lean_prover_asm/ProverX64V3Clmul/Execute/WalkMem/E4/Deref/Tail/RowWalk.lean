module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.MatchAt
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Walks

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the row's walks, from the frame

From `5330` (a copy's `i0`, `PushCode`) to the back edge `5720` (its `iE`), at a machine of the frame
(`FrameAt`): the last chunk's header (`hdr`, `24 kk` past `rP`, RBX `kk + 1` chunks), its length `r` below `CHUNK` (no `grow_one`), the
`Drow`'s six `u32`s at `row` (`24 r` past the chunk's pointer), the chunk's length and the row
count one more (`rowWalk`). Both pushes use it: in place (`Push.lean`) and into a new chunk
(`NewChunk.lean`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m y : MachineData}

/-- **The row that a copy `D` of the push writes**: table `D.j` had `n` rows at `m`; at `st` it counts `n + 1`, and row `n` has the step `e`'s fields, with the counts of the steps before it. -/
def RowOut (c : Ctx) (D : PushCode) (s0 : LS) (m : MachineData) (e : ProverAsm.Model.Trace.Emit) (rh : List RowsHdr) (st : MachineData) : Prop :=
  ∀ n, WordAt m.dmem (c.rows + BitVec.ofNat 64 (32 * D.j) + 24#64) 8 n → WordAt st.dmem (c.rows + BitVec.ofNat 64 (32 * D.j) + 24#64) 8 (n + 1) ∧
    ∀ f ∈ rowFields e (ProverAsm.Model.Trace.rowCounts e (ProverAsm.Model.Trace.esCnt s0.es)) (ProverAsm.Model.Trace.esBc s0.es e.pc.toNat),
      WordAt st.dmem (rowAddr (tableHdr rh D.j) (rowBytes.getD D.j 0) n + BitVec.ofNat 64 f.1) f.2.1 f.2.2

/-- **Past a copy `D` of the push**, at its end `D.iE`, from the push's start `m`: the fixed locals
kept since the entry `m0`, the frame above `R` as at `m` off table `D.j`, `D.rK` as at `m`; the
loop at `s'` with the `Mem` `x`, a step from the entry, the run, the Keccak states and the hints the
entry's, the step `e` appended; EDI the pc, the step count's slot; the row (`RowOut`). -/
def PushOut (c : Ctx) (k : Nat) (D : PushCode) (s0 : LS) (L : Nat) (m0 m : MachineData)
    (e : ProverAsm.Model.Trace.Emit) (x : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + D.iE) ∧ KeepsSlots c m0 st.data ∧ FrameKept c D.j m st.data ∧
    reg st.data D.rK = reg m D.rK ∧
    ∃ s' : LS, On c s' L st.data ∧ Step c s0 s' [] m0 st.data ∧ s'.mem = x ∧ s'.r = s0.r ∧
      s'.ks = s0.ks ∧ s'.es = s0.es ++ [e] ∧ s'.hk = s0.hk ∧
      reg st.data .rdi = BitVec.ofNat 64 s0.r.pc ∧ WordAt st.data.dmem (c.slot 1232) 8 s0.r.steps ∧
      RowOut c D s0 m e s'.rh st.data

/-- **`PushOut` at the back edge is `PushPost`**, the run's pc one more. -/
theorem PushOut.post {D : PushCode} (hE : D.iE = 5720) {s0 : LS} {m0 : MachineData}
    {e : ProverAsm.Model.Trace.Emit} {x : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow}
    {st : MachineState} (h : PushOut c k D s0 L m0 m e x st) : PushPost c k s0 L m0 e x st := by
  obtain ⟨hpc, hks, -, -, s', hon, hst, hx, hr, hkk, hes, -, hrdi, hsteps, -⟩ := h
  exact ⟨hE ▸ hpc, hks, { s' with r := { s'.r with pc := s0.r.pc + 1 } }, hon.withPc _,
    hst.withR _, hx, by rw [hr], hkk, hes, hrdi, hsteps⟩

omit [Host] in
/-- **The row's counts' sources at `y`**: the frame's word at `D.c0` `u0`, the frame's at `D.c1`
(`D.rK` where `none`) `u1`, R12 `u2`, the bytecode count's (`1264`) `ub`, each below `2^32`. -/
def PushCode.CountsAt (D : PushCode) (c : Ctx) (y : MachineData) (u0 u1 u2 ub : Nat) : Prop :=
  WordAt y.dmem (c.slot D.c0) 8 u0 ∧ (D.c1 = none → reg y D.rK = BitVec.ofNat 64 u1) ∧
    (∀ o, D.c1 = some o → WordAt y.dmem (c.slot o) 8 u1) ∧
    reg y .r12 = BitVec.ofNat 64 u2 ∧ WordAt y.dmem (c.slot 1264) 8 ub ∧
    u0 < 2 ^ 32 ∧ u1 < 2 ^ 32 ∧ u2 < 2 ^ 32 ∧ ub < 2 ^ 32

/-- The row's counts' frame words lie below the `RowSet` (as a push's frame kept off its table
carries them). -/
def PushCode.Low (D : PushCode) : Prop := D.c0 + 16 ≤ 1488 ∧ ∀ o, D.c1 = some o → o + 16 ≤ 1488

omit [Host] in
/-- **The counts' sources carried** from `x` to `y`: the frame's words below the `RowSet` kept,
`rK` and R12 kept. -/
theorem PushCode.CountsAt.of_frame {D : PushCode} {x y : MachineData} {u0 u1 u2 ub : Nat}
    (hC : D.CountsAt c x u0 u1 u2 ub)
    (hw : ∀ {o v : Nat}, o + 16 ≤ 1488 → WordAt x.dmem (c.slot o) 8 v → WordAt y.dmem (c.slot o) 8 v)
    (hK : reg y D.rK = reg x D.rK) (h12 : reg y .r12 = reg x .r12) (hL : D.Low) :
    D.CountsAt c y u0 u1 u2 ub := by
  obtain ⟨h0, h1n, h1s, h2, hb, hu⟩ := hC
  exact ⟨hw hL.1 h0, fun hn ↦ hK.trans (h1n hn), fun o ho ↦ hw (hL.2 o ho) (h1s o ho),
    h12.trans h2, hw (by decide) hb, hu⟩

/-- **The row's walks** (`i0`–`iE`, `RowWalksAt D`) at a machine `y` of the frame. The last
chunk's header `hdr = P + 24 kk` (`rP` `P`, RBX `kk + 1`): capacity `CHUNK`, pointer `Q`, length
`r < CHUNK`; the row at `Q + 24 r`; the row count `n` at the table's `24` (`1608(%rsp)` for
`Deref`); `hdr` and the row mapped, apart from each
other and from the fixed regions; the counts' sources `D.CountsAt`. At `iE`: memory changed only in
the row count, the chunk's length and the row; they hold `n + 1`, `r + 1` and the step `e`'s
fields (`rowFields`, the counts `u0`, `u1`, `u2`, the bytecode count `ub`); EDI the pc; RSP `R`;
`rK` kept. -/
theorem rowWalk {D : PushCode} (hW : RowWalksAt D) (hj : D.j < 6) (hpl : Placed ExecuteMem.code k)
    (h : On c s L m) (hF : FrameAt c s L y)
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
    (hcnt : WordAt y.dmem (c.slot (D.t + 24)) 8 n)
    {pc fp : Nat} (hpc : WordAt y.dmem (c.slot 20) 4 pc) (hfp : WordAt y.dmem (c.slot 92) 4 fp)
    (h13 : reg y D.rP = P) (hbx : reg y .rbx = BitVec.ofNat 64 (kk + 1))
    {e : ProverAsm.Model.Trace.Emit}
    (hrf : ∀ (cs : List Nat) br, cs.length = 3 → rowFields e cs br = [(0, 4, e.pc.toNat),
      (4, 4, e.fp.toNat), (8, 4, cs.getD 0 0), (12, 4, cs.getD 1 0), (16, 4, cs.getD 2 0),
      (20, 4, br)])
    (hepc : e.pc.toNat = pc) (hefp : e.fp.toNat = fp) {u0 u1 u2 ub : Nat}
    (hC : D.CountsAt c y u0 u1 u2 ub) {R : MachineState → Prop}
    (cont : ∀ st : MachineState, st.pc = Host.addrOf (k + D.iE) → rspOf st.data = c.R →
      st.data.df = false → Kept y.dmem st.data.dmem →
      (∀ p, ¬ InRange (c.slot (D.t + 24)) 8 p → ¬ InRange (P + BitVec.ofNat 64 (24 * kk) + 16#64) 8 p →
        ¬ InRange (Q + BitVec.ofNat 64 (24 * r)) 24 p → st.data.dmem.get? p = y.dmem.get? p) →
      WordAt st.data.dmem (c.slot (D.t + 24)) 8 (n + 1) →
      WordAt st.data.dmem (P + BitVec.ofNat 64 (24 * kk) + 16#64) 8 (r + 1) →
      (∀ f ∈ rowFields e [u0, u1, u2] ub,
        WordAt st.data.dmem (Q + BitVec.ofNat 64 (24 * r) + BitVec.ofNat 64 f.1) f.2.1 f.2.2) →
      reg st.data .rdi = BitVec.ofNat 64 pc → reg st.data D.rK = reg y D.rK →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨y, Host.addrOf (k + D.i0)⟩ := by
  obtain ⟨⟨S0, w5330, hmem1, hrsp1, hbx1, hbp1, h13a, hK1, h12a⟩,
    ⟨S1, S1', l, w5335, hmem2, hrsp2, h15b, hbxb, h13b, hbpb, hK2, h12b⟩,
    ⟨S2, w5340, hw3, hrsp3, hrdi3, hK3, hwc, hwl, hw0, hw4, hw8, hw12, hw16, hw20⟩⟩ := hW
  have htF : D.t + 24 + 16 ≤ frameBytes := by
    have : frameBytes = 2696 := rfl
    unfold PushCode.t; omega
  set hdr := P + BitVec.ofNat 64 (24 * kk) with hhdr
  set row := Q + BitVec.ofNat 64 (24 * r) with hrow
  -- `i0`: the last chunk's header.
  have hwf0 : (c.env y [] [] 0).WFRo := h.env_wf_mapped hF.mapped (by simp) (by simp) (by simp)
  have hm0 : Match (c.env y [] [] 0) sNone y :=
    hF.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  refine walk_then hpl w5330 hwf0 ⟨trivial, trivial⟩ rfl hm0
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hd1 : st1.data.dmem = y.dmem := hm1.dmem_eq_ro hwf0 hmem1
  have hF1 : FrameAt c s L st1.data :=
    ⟨rsp_R hm1 hrsp1, fun x hx ↦ hd1 ▸ hF.mapped x hx, fun w hw ↦ hd1 ▸ hF.slots w hw⟩
  have hx : (c.env y [] [] 0).regs .rbx = BitVec.ofNat 64 (kk + 1) := hbx
  have hrbx1 : reg st1.data .rbx = hdr :=
    (hm1.regs .rbx _ hbx1).trans (lastHdr_eval hk64 h13 hbx)
  have hrbp1 : reg st1.data D.rN =
      BitVec.ofNat 64 (kk + 1) + BitVec.ofNat 64 (kk + 1) * BitVec.ofNat 64 2 := by
    refine (hm1.regs D.rN _ hbp1).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx]
  have h13_1 : reg st1.data D.rP = P := (reg_kept hm1 h13a).trans h13
  -- `i1`: the last chunk's length against its capacity.
  set env1 := c.env st1.data [(hdr, 24)] [] (Host.addrOf (k + D.i2)).toBitVec with henv1
  have hwf1 : env1.WFRo := h.env_wf_mapped hF1.mapped
    (fun x hx ↦ by
      simp only [List.mem_singleton] at hx; subst hx
      exact ⟨by rw [hd1]; exact hmapH, hnwH⟩)
    (fun x hx r' hr' ↦ by simp only [List.mem_singleton] at hx; subst hx; exact hfixH r' hr')
    (fun j j' x x' hj _ hx hx' ↦ by
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at hx hx' hj)
  have hb5 : env1.base 5 = hdr := E1.env_base5
  have hm1' : Match env1 (s5335 D.rP D.rN) st1.data := hF1.handler_match (by simp) (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show reg st1.data .rbx = env1.base 5 + BitVec.ofInt 64 0
      rw [hb5, hrbx1]; simp)
    (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show (endA D.rP D.rN).eval env1 = env1.base 5 + BitVec.ofInt 64 24
      rw [hb5]; exact endA_eval h13_1 hrbp1)
  have hlen5 : env1.load 5 16 8 = BitVec.ofNat 64 r := by
    apply E1.load_of_wordAt
    rw [hb5]; show WordAt st1.data.dmem _ _ _; rw [hd1]; exact hlen
  have hcap5 : env1.load 5 0 8 = BitVec.ofNat 64 chunkRows := by
    apply E1.load_of_wordAt
    rw [hb5]; show WordAt st1.data.dmem _ _ _; rw [hd1]; simpa using hcap
  have hne5 : chunkRoomC.eval env1 = true := by
    simp only [chunkRoomC, SBool.eval, CmpOp.apply, Sym.eval, low_W64, hlen5, hcap5, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq]
    intro h'
    have := congrArg BitVec.toNat h'
    rw [E1.toNat_ofNat_lt (by unfold chunkRows at *; omega),
      E1.toNat_ofNat_lt (by unfold chunkRows; omega)] at this
    omega
  refine walk_then hpl w5335 hwf1 ⟨trivial, rfl, trivial⟩ hpc1 hm1'
    ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, fun st2 ⟨_, hc, _⟩ ↦ Bool.noConfusion (hne5.symm.trans hc.1),
      trivial⟩
  -- `i2`: the row.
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
  have h13_2 : reg st2.data D.rP = P := (reg_kept hm2 h13b).trans h13_1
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
  have hm2' : Match env2 (s5340 D.rP D.rN) st2.data := hF2.handler_match (by simp) (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp
      show reg st2.data .rbx = env2.base 5 + BitVec.ofInt 64 0
      rw [hb5', hrbx2]; simp)
    (by simp)
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show (endA D.rP D.rN).eval env2 = env2.base 5 + BitVec.ofInt 64 24
        rw [hb5']; exact endA_eval h13_2 hrbp2
      · show rowA.eval env2 = env2.base 6 + BitVec.ofInt 64 0
        rw [hb6']; exact rowA_eval hptr6 hr15)
  refine walk_then hpl w5340 hwf2 ⟨trivial, trivial⟩ hpc2 hm2'
    ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  have hnwF : NoWrap (c.R - 8#64) frameBytes := h.frame_noWrap
  have hb0r : env2.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5r : env2.regions[5]? = some (hdr, 24) := rfl
  have hb6r : env2.regions[6]? = some (row, 24) := rfl
  have hA1 : c.slot (D.t + 24) = c.R - 8#64 + BitVec.ofNat 64 (D.t + 24 + 8) := by
    simpa using c.slot_add (D.t + 24) 0
  -- The row count, the chunk's length.
  have hcntv : (Sym.bin .add .W64 (.load 0 (D.t + 24 + 8) 8) (.lit 1)).eval env2 =
      BitVec.ofNat 64 (n + 1) := by
    have hl : env2.load 0 (D.t + 24 + 8) 8 = BitVec.ofNat 64 n :=
      slot_load (o := D.t + 24) (hdm ▸ hcnt)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hl]
    rw [BitVec.ofNat_add]
  have hcntW : WordAt st3.data.dmem (c.slot (D.t + 24)) 8 (n + 1) := by
    have := wordAt_of_write hm3 hb0r (o := D.t + 24 + 8) (n := 8) htF hwc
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
  -- The counts: their sources at `y`, the frame and `rK`, R12 kept by `i0` and `i1`.
  obtain ⟨hc0, hc1n, hc1s, hc2, hcb, hu0, hu1, hu2, hub⟩ := hC
  have tr : ∀ {v : Sym} {u : Nat}, v.eval env2 = BitVec.ofNat 64 u → u < 2 ^ 32 →
      ((Sym.un .trunc .W32 v).eval env2).toNat = u := fun h hu ↦ by
    rw [Set.trunc_eval, h, E1.toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hu]
  have hv8 : (Sym.load 0 (D.c0 + 8) 8).eval env2 = BitVec.ofNat 64 u0 :=
    slot_load (o := D.c0) (hdm ▸ hc0)
  have hv12 : D.v1.eval env2 = BitVec.ofNat 64 u1 := by
    rcases hd : D.c1 with _ | o
    · have h1 : reg y D.rK = BitVec.ofNat 64 u1 := hc1n hd
      have e : D.v1 = .reg D.rK := by unfold PushCode.v1; rw [hd]
      rw [e]
      exact ((reg_kept hm2 hK2).trans (reg_kept hm1 hK1)).trans h1
    · have h1 : WordAt y.dmem (c.slot o) 8 u1 := hc1s o hd
      have e : D.v1 = .load 0 (o + 8) 8 := by unfold PushCode.v1; rw [hd]
      rw [e]
      exact slot_load (o := o) (hdm ▸ h1)
  have hv16 : (Sym.reg .r12).eval env2 = BitVec.ofNat 64 u2 :=
    ((reg_kept hm2 h12b).trans (reg_kept hm1 h12a)).trans hc2
  have hv20 : (Sym.load 0 1272 8).eval env2 = BitVec.ofNat 64 ub :=
    slot_load (o := 1264) (hdm ▸ hcb)
  have hpc32 : pc < 2 ^ 32 := E1.wordAt_lt hpc
  have hfp32 : fp < 2 ^ 32 := E1.wordAt_lt hfp
  have hv0 : (Sym.load 0 28 4).eval env2 = BitVec.ofNat 64 pc := slot_load (o := 20) (hdm ▸ hpc)
  have hv4 : (Sym.load 0 100 4).eval env2 = BitVec.ofNat 64 fp := slot_load (o := 92) (hdm ▸ hfp)
  have hfs : ∀ f ∈ rowFields e [u0, u1, u2] ub,
      WordAt st3.data.dmem (row + BitVec.ofNat 64 f.1) f.2.1 f.2.2 := by
    rw [hrf [u0, u1, u2] ub rfl]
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
    · have := wordAt_of_write hm3 hb6r (o := 8) (n := 4) (by decide) hw8 (Set.trunc_lt _)
      rwa [tr hv8 hu0] at this
    · have := wordAt_of_write hm3 hb6r (o := 12) (n := 4) (by decide) hw12 (Set.trunc_lt _)
      rwa [tr hv12 hu1] at this
    · have := wordAt_of_write hm3 hb6r (o := 16) (n := 4) (by decide) hw16 (Set.trunc_lt _)
      rwa [tr hv16 hu2] at this
    · have := wordAt_of_write hm3 hb6r (o := 20) (n := 4) (by decide) hw20 (Set.trunc_lt _)
      rwa [tr hv20 hub] at this
  -- What the leaf wrote.
  have hs3 := hm3.sameOutside_within hwf2 hw3
  have hsame : ∀ p, ¬ InRange (c.slot (D.t + 24)) 8 p → ¬ InRange (hdr + 16#64) 8 p →
      ¬ InRange row 24 p → st3.data.dmem.get? p = y.dmem.get? p := fun p h1 h2 h3 ↦ by
    rw [← hdm]
    refine hs3 p fun hw ↦ ?_
    obtain ⟨q, hq, b, sz, hbq, hq1, hq2⟩ := hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only at hq1 hq2
    · rw [hb0r, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact h1 (by rw [hA1]; exact (inRange_off_iff hnwF (by omega)).2 ⟨hq1, by omega⟩)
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
    hfs ((hm3.regs .rdi _ hrdi3).trans hv0)
    ((reg_kept hm3 hK3).trans ((reg_kept hm2 hK2).trans (reg_kept hm1 hK1)))

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
