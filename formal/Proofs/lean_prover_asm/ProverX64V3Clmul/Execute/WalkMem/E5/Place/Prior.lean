module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Place.Alloc
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the prior words' loop

From `6362` (`PriorAt i`), cell `a = base + i` of the cells' block (`priorAOk`): below `used`, at
`6366` (`priorLOk`) its first 16 bytes, read through the page table, go to the prior words' block at
`16 i` (the page past the table, a panic, and a null cell are dead); at or past `used`, at `6379`
(`priorZOk`) `Cell::UNWRITTEN`'s 16 zero bytes. Either way the prior word is `Mem::word`'s low
limbs: `prior_step`. `prior_run`: the loop to `6391`, all `n` words, RDX `n`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Place

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (hasC isStop ev_at stopLeaf pageLtC)
open ProverX64V3Clmul.Execute.WalkMem.E5.Out (walkOk_spec)
open ProverX64V3Clmul.Execute.SegRun (cellAddr pageCells cellBytes)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {L : Nat}

/-- **A temporary block is apart from a region whose bytes `Held` reads.** -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.TempSafe.apart_reads {s : LS} {m : MachineData}
    {b : Region} (hT : TempSafe c s m b) (hnw : NoWrap b.1 b.2) {e : Region} (he : 0 < e.2)
    (hin : ∀ i < e.2, HeldReads c s (e.1 + BitVec.ofNat 64 i)) : Apart b.1 b.2 e.1 e.2 :=
  Hints.apart_of_notIn hT.1 he hnw fun i hi hp ↦ (hT.2 _ hp).2.2.1 (hin i hi)

omit [Host] in
/-- A byte past an offset into a region. -/
theorem inRange_shift {b : BitVec 64} {N o i : Nat} (h : o + i < N) :
    InRange b N (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Hints.inRange_off0 h

/-- **`Held` reads the cells' regions**: the page table's entry and the cell, of a cell of the
pages. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.cellEx_reads {s : LS} {m : MachineData}
    (h : On c s L m) {a : Nat} (ha : a < pageCells * s.mem.pages) :
    ∀ e ∈ E3.cellEx s.hm a, ∀ i < e.2, HeldReads c s (e.1 + BitVec.ofNat 64 i) := by
  have H := h.held
  obtain ⟨hpt, hcap⟩ := E3.pt_block H ha
  have hpg := E3.page_block (s := s) ha
  intro e he i hi
  refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))
  simp only [E3.cellEx, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨_, hpt, inRange_shift (by dsimp only at hi; omega)⟩
  · have hle := E3.cell_le a
    refine ⟨_, hpg, ?_⟩
    show InRange _ _ (cellAddr s.hm.pg a + BitVec.ofNat 64 i)
    rw [E3.cell_off]
    exact inRange_shift (by dsimp only at hi; omega)

/-- **`Held` reads `Cell::UNWRITTEN`.** -/
theorem zeroWord_reads {s : LS} {i : Nat} (hi : i < 24) :
    HeldReads c s (addrOf zeroWordLabel + BitVec.ofNat 64 i) :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
    ⟨_, zeroWord_mem_roData, Hints.inRange_off0 hi⟩)))))))))))

omit [Host] in
/-- A condition `condIs` took holds. -/
theorem condIs_eval [Kraken.Labels] {env : Env} {lf : Leaf} (hcs : CondsOk env lf.conds)
    {cnd : SBool} {b : Bool} (h : condIs lf cnd b = true) : cnd.eval env = b := by
  simp only [condIs, hasC, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact E2.cond_of hcs h
  · have := E2.cond_of hcs h
    simp only [SBool.eval] at this
    cases b <;> simpa using this

omit [Host] in
theorem wordAtR_spec {S : SState} {r o : Nat} {v : Sym} (h : Row.wordAtR S r o v = true) :
    ∀ t < 8, findWrite r (o + t) S.mem = some (v, t) := fun t ht ↦ by
  have := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simpa using this

omit [Host] in
/-- **The prior words' leaf** (`priorNext`, after a copy of 16 bytes to `pw + 16 i`): its
registers and continuation. -/
theorem priorNext_spec {lf : Leaf} {n i r : Nat}
    (h : priorNext n i r lf = true) :
    (if i + 1 < n then lf.stop = .at 6362 else lf.stop = .at 6391 ∧ lf.S.reg .rdx = some (.lit n)) ∧
      lf.S.reg .rsp = some (.ptr 0 8) ∧ lf.S.reg .rcx = some (.lit (i + 1)) ∧
      lf.S.reg .rax = some (.ptr r ((16 * i + 16 : Nat) : Int)) ∧ lf.S.reg .r13 = some (.lit n) ∧
      lf.S.reg .r8 = some (.reg .r8) ∧ lf.S.reg .rbp = some (.reg .rbp) ∧
      lf.S.reg .rbx = some (.ptr 2 0) := by
  simp only [priorNext, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hif, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨?_, h1, h2, h3, h4, h5, h6, h7⟩
  split at hif
  · rename_i hlt; simpa [hlt, isStop] using hif
  · rename_i hlt
    simp only [hlt, ↓reduceIte, isStop, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hif ⊢
    exact hif

omit [Host] in
/-- Two regions of a walk's two extra ones, apart. -/
theorem pair2 {p z : Region} (h : Apart p.1 p.2 z.1 z.2) {j j' : Nat} {e e' : Region}
    (hne : j ≠ j') (he : [p, z][j]? = some e) (he' : [p, z][j']? = some e') :
    Apart e.1 e.2 e'.1 e'.2 := by
  rcases j with _ | _ | j <;> rcases j' with _ | _ | j' <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.some.injEq, reduceCtorEq] at he he' hne
  all_goals first
    | exact absurd rfl hne
    | (subst he; subst he'; exact h)
    | (subst he; subst he'; exact h.symm)

omit [Host] in
/-- A walk's four extra regions `a, b, p, z` (regions `5` to `8`), all but `p` read-only: the pairs
with `p` apart. -/
theorem pair4 {a b p z : Region} (ha : Apart p.1 p.2 a.1 a.2) (hb : Apart p.1 p.2 b.1 b.2)
    (hz : Apart p.1 p.2 z.1 z.2) {j j' : Nat} {e e' : Region} (hne : j ≠ j')
    (hro : 5 + j ∉ [5, 6, 8] ∨ 5 + j' ∉ [5, 6, 8]) (he : [a, b, p, z][j]? = some e)
    (he' : [a, b, p, z][j']? = some e') : Apart e.1 e.2 e'.1 e'.2 := by
  rcases j with _ | _ | _ | _ | j <;> rcases j' with _ | _ | _ | _ | j' <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.some.injEq, reduceCtorEq] at he he' hne
  all_goals first
    | exact absurd rfl hne
    | (simp at hro; done)
    | (subst he; subst he'; exact ha)
    | (subst he; subst he'; exact ha.symm)
    | (subst he; subst he'; exact hb)
    | (subst he; subst he'; exact hb.symm)
    | (subst he; subst he'; exact hz)
    | (subst he; subst he'; exact hz.symm)

/-- The continuation of the prior words' loop: at 6362 with cell `i + 1` next, or at 6391 past the
last, RDX `n`. -/
abbrev PriorGo (c : Ctx) (k : Nat) (s0 : LS) (L : Nat) (m0 md : MachineData) (sP : LS)
    (base n pb i : Nat) (cb pw : BitVec 64) (R : MachineState → Prop) : Prop :=
  ∀ (st' : MachineState) (s' : LS),
    (st'.pc = Host.addrOf (k + 6362) ∧ i + 1 < n ∨
      st'.pc = Host.addrOf (k + 6391) ∧ i + 1 = n ∧ reg st'.data .rdx = BitVec.ofNat 64 n) →
    PriorAt c s0 L m0 md sP base n pb (i + 1) cb pw s' st'.data → Eventually (step1 Host.exe) R st'

/-- **The next state of the prior words' loop**, from a leaf at `st2` that wrote the 16 bytes of
the word `w` (`sP`'s word of cell `i`) at `pw + 16 i`, past `st1` (`st`'s memory). -/
theorem prior_next {s0 : LS} {m0 md : MachineData} {sP : LS} {base n pb i : Nat}
    {cb pw : BitVec 64} {s : LS} {st st1 st2 : MachineState}
    (P : PriorAt c s0 L m0 md sP base n pb i cb pw s st.data) (hi : i < n)
    (hd1 : st1.data.dmem = st.data.dmem) {w : LeanVM.Parameters.E}
    (hr2 : PRun c s0 L m0 [(cb, 16), (pw, 16 * n)] s st2.data)
    (keep2 : ∀ {o n' v : Nat}, o + 8 + n' ≤ frameBytes → 0 < n' →
      ([] : List (Nat × Nat × Nat)).all (fun q ↦ decide (q.2.2 ≤ o + 8) ||
        decide (o + 8 + n' ≤ q.2.1)) = true →
      WordAt st1.data.dmem (c.slot o) n' v → WordAt st2.data.dmem (c.slot o) n' v)
    (hoth : ∀ b' ∈ [(cb, 16), (pw, 16 * n)], b' ≠ (pw, 16 * n) → ∀ p, InRange b'.1 b'.2 p →
      st2.data.dmem.get? p = st1.data.dmem.get? p)
    (hself : ∀ p, InRange pw (16 * n) p → ¬ (pw.toNat + 16 * i ≤ p.toNat ∧
      p.toNat < pw.toNat + (16 * i + 16)) → st2.data.dmem.get? p = st1.data.dmem.get? p)
    (h0w : WordAt st2.data.dmem (pw + BitVec.ofNat 64 (16 * i)) 8 w.c0.lane.toNat)
    (h8w : WordAt st2.data.dmem (pw + BitVec.ofNat 64 (16 * i + 8)) 8 w.c1.lane.toNat)
    (hw' : sP.mem.word (base + i) = w)
    (hpc2 : st2.pc = Host.addrOf (k + 6362) ∧ i + 1 < n ∨
      st2.pc = Host.addrOf (k + 6391) ∧ i + 1 = n ∧ reg st2.data .rdx = BitVec.ofNat 64 n)
    (hrcx2 : reg st2.data .rcx = BitVec.ofNat 64 (i + 1))
    (hrax2 : reg st2.data .rax = pw + BitVec.ofNat 64 (16 * (i + 1)))
    (hr132 : reg st2.data .r13 = BitVec.ofNat 64 n) (hr82 : reg st2.data .r8 = BitVec.ofNat 64 pb)
    (hrbp2 : reg st2.data .rbp = cb) (hrbx2 : reg st2.data .rbx = c.ma) {R : MachineState → Prop}
    (hgo : PriorGo c k s0 L m0 md sP base n pb i cb pw R) :
    Eventually (step1 Host.exe) R st2 := by
  have hnc := P.run.nowrap _ List.mem_cons_self
  have hnp : NoWrap pw (16 * n) := P.run.nowrap _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hne : (cb, 16) ≠ (pw, 16 * n) := fun h ↦ by
    have := congrArg Prod.snd h; dsimp only at this; have := P.le; omega
  have kf : ∀ {o n' v : Nat}, o + 8 + n' ≤ frameBytes → 0 < n' →
      WordAt st.data.dmem (c.slot o) n' v → WordAt st2.data.dmem (c.slot o) n' v :=
    fun hle hn' hw ↦ keep2 hle hn' rfl (by rw [hd1]; exact hw)
  have hkp : KeepsP c md st2.data :=
    P.keep.trans fun w hw v hv ↦ kf (keepOffs_frame w hw).1 (keepOffs_frame w hw).2 hv
  have hPle := P.le
  have kpw : ∀ {o n' v : Nat}, o + n' ≤ 16 * i → 0 < n' →
      WordAt st.data.dmem (pw + BitVec.ofNat 64 o) n' v →
      WordAt st2.data.dmem (pw + BitVec.ofNat 64 o) n' v := fun {o n' v} hle hn' hw ↦
    wordAt_keep hw fun p hp ↦ by
      obtain ⟨h1, h2, h3⟩ := inRange_sub hnp (N := 16 * n) (o := o) (n := n') (by omega) hn' hp
      rw [hself p h1 (fun ⟨h4, _⟩ ↦ by omega), hd1]
  refine hgo st2 s hpc2 ⟨hr2, P.same, hkp, ⟨by omega, P.le.2⟩, P.hb, fun i' hi' ↦ ?_,
    fun i' hi' ↦ ?_, kf (by decide) (by decide) P.w424, kf (by decide) (by decide) P.w448,
    kf (by decide) (by decide) P.w744, hrcx2, hrbp2, hrbx2, hr132, hrax2, hr82⟩
  · refine wordAt_keep (P.cells i' hi') fun p hp ↦ ?_
    rw [hoth _ List.mem_cons_self hne p (inRange_sub hnc (N := 16) (o := 4 * i') (n := 4)
      (by omega) (by decide) hp).1, hd1]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi' | rfl
    · exact ⟨kpw (by omega) (by decide) (P.prior i' hi').1,
        kpw (by omega) (by decide) (P.prior i' hi').2⟩
    · rw [hw']; exact ⟨h0w, h8w⟩

/-- **A `priorNext` leaf's registers and continuation**, region `r` the prior words' block, the
walk from `st1`'s registers. -/
theorem prior_regs {n i pb : Nat} {cb pw : BitVec 64} {e : Env} {r : Nat} {S : SState}
    {st1 st2 : MachineState} {lf : Leaf}
    (he0 : e.regions[0]? = some (c.R - 8#64, frameBytes))
    (hbr : e.regions[r]? = some (pw, 16 * n)) (hb2 : e.regions[2]? = some (c.ma, memBytes))
    (hi : i < n) (hregs : ∀ x, e.regs x = reg st1.data x)
    (hr8' : reg st1.data .r8 = BitVec.ofNat 64 pb)
    (hrbp' : reg st1.data .rbp = cb) (hm2 : Match e S st2.data) (hS : lf.S = S)
    (hN : priorNext n i r lf = true) (hpc2 : Stop.Ok e k st2 lf.stop) :
    (st2.pc = Host.addrOf (k + 6362) ∧ i + 1 < n ∨
      st2.pc = Host.addrOf (k + 6391) ∧ i + 1 = n ∧ reg st2.data .rdx = BitVec.ofNat 64 n) ∧
    rspOf st2.data = c.R ∧ reg st2.data .rcx = BitVec.ofNat 64 (i + 1) ∧
    reg st2.data .rax = pw + BitVec.ofNat 64 (16 * (i + 1)) ∧
    reg st2.data .r13 = BitVec.ofNat 64 n ∧ reg st2.data .r8 = BitVec.ofNat 64 pb ∧
    reg st2.data .rbp = cb ∧ reg st2.data .rbx = c.ma := by
  subst hS
  obtain ⟨hif, hrsp, hrcx, hrax, hr13, hr8, hrbp, hrbx⟩ := priorNext_spec hN
  have hrg := hregs
  refine ⟨?_, ?_, hm2.regs .rcx _ hrcx, ?_, hm2.regs .r13 _ hr13,
    (hm2.regs .r8 _ hr8).trans ((hrg .r8).trans hr8'),
    (hm2.regs .rbp _ hrbp).trans ((hrg .rbp).trans hrbp'), ?_⟩
  · by_cases hlt : i + 1 < n
    · simp only [hlt, ↓reduceIte] at hif
      rw [hif] at hpc2; exact .inl ⟨hpc2, hlt⟩
    · simp only [hlt, ↓reduceIte] at hif
      rw [hif.1] at hpc2
      exact .inr ⟨hpc2, by omega, hm2.regs .rdx _ hif.2⟩
  · show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ hrsp]
    exact (eval_ptr he0 8).trans (BitVec.sub_add_cancel _ _)
  · show st2.data.regs.get64 .rax = _
    rw [hm2.regs .rax _ hrax, eval_ptr hbr, show 16 * (i + 1) = 16 * i + 16 by ring]
  · exact (hm2.regs .rbx _ hrbx).trans ((eval_ptr hb2 0).trans (BitVec.add_zero _))

/-- The state at 6366 or 6379, past 6362's walk (`priorAOk`): `PriorAt i`'s at `st`, the run at
`st1` of `st`'s memory, cell `base + i` in RDX. -/
structure PriorMid (c : Ctx) (s0 : LS) (L : Nat) (m0 md : MachineData) (sP : LS)
    (base n pb i : Nat) (cb pw : BitVec 64) (s : LS) (st st1 : MachineState) : Prop where
  P : PriorAt c s0 L m0 md sP base n pb i cb pw s st.data
  hi : i < n
  hd1 : st1.data.dmem = st.data.dmem
  hr1 : PRun c s0 L m0 [(cb, 16), (pw, 16 * n)] s st1.data
  rdx : reg st1.data .rdx = BitVec.ofNat 64 (base + i)
  rcx : reg st1.data .rcx = BitVec.ofNat 64 i
  rbx : reg st1.data .rbx = c.ma
  r13 : reg st1.data .r13 = BitVec.ofNat 64 n
  rbp : reg st1.data .rbp = cb
  rax : reg st1.data .rax = pw + BitVec.ofNat 64 (16 * i)
  r8 : reg st1.data .r8 = BitVec.ofNat 64 pb

/-- **Cell `base + i` at or past `used`** (6379): `Cell::UNWRITTEN`'s 16 zero bytes to the prior
words' block, `Mem::word`'s `0`. -/
theorem prior_z (hpl : Placed ExecuteMem.code k) {s0 : LS} {m0 md : MachineData} {sP : LS}
    {base n pb i : Nat} {cb pw : BitVec 64} {s : LS} {st st1 : MachineState}
    (M : PriorMid c s0 L m0 md sP base n pb i cb pw s st st1)
    (hge : s.mem.used ≤ base + i) (hpc1 : st1.pc = Host.addrOf (k + 6379))
    {R : MachineState → Prop} (hgo : PriorGo c k s0 L m0 md sP base n pb i cb pw R) :
    Eventually (step1 Host.exe) R st1 := by
  have P := M.P
  have hi := M.hi
  have hr1 := M.hr1
  have hon1 := hr1.on
  have H1 := hon1.held
  have hpwm : (pw, 16 * n) ∈ [(cb, 16), (pw, 16 * n)] :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have hTp1 := hr1.temp _ hpwm
  have hnp := hr1.nowrap _ hpwm
  have hn4 : n < 4 := by have := P.le; omega
  have hmem : s.mem = sP.mem := P.same.1
  have hapZ : Apart pw (16 * n) (addrOf zeroWordLabel) 24 :=
    hTp1.apart_reads (e := (addrOf zeroWordLabel, 24)) hnp (show 0 < 24 by decide)
      fun j hj ↦ zeroWord_reads hj
  set env3 := c.env st1.data [(pw, 16 * n), (addrOf zeroWordLabel, 24)] [6] 0 with henv3
  have hb5 : env3.regions[5]? = some (pw, 16 * n) := rfl
  have hb6 : env3.regions[6]? = some (addrOf zeroWordLabel, 24) := rfl
  have hwf3 : env3.WFRo := hon1.env_wf (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨fun j hj ↦ (hTp1.2 _ (Hints.inRange_off0 hj)).1, hnp⟩
      · exact (hon1.roData_ok zeroWord_mem_roData).1)
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact TempSafe.fixed_apart hon1 hTp1
      · exact (hon1.roData_ok zeroWord_mem_roData).2)
    fun j j' e e' hj _ he he' ↦ pair2 hapZ hj he he'
  have hm3 : Match env3 (sPZ n i) st1.data := by
    refine hon1.handler_match (fun l hl ↦ ?_) (by simp) (fun p hp ↦ ?_) (by simp) (by simp)
    · simp only [List.mem_singleton] at hl; subst hl; exact Env.base_eq hb6
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact M.rcx
      · exact M.rax.trans (eval_ptr hb5 _).symm
      · exact M.rbx.trans ((eval_ptr (show env3.regions[2]? = some (c.ma, memBytes) from rfl)
          0).trans (BitVec.add_zero _)).symm
      · exact M.r13
  have hZ : ∀ j < 3, env3.load 6 (8 * j) 8 = BitVec.ofNat 64 0 := fun j hj ↦
    E1.load_of_wordAt (by
      rw [Env.base_eq hb6]; show WordAt st1.data.dmem _ _ _; exact H1.wconsts.2.2.2.2.1.2.2.1 j hj)
  have z0 : ((Sym.load 6 0 8).eval env3).toNat = (0 : LeanVM.Parameters.E).c0.lane.toNat := by
    rw [show (Sym.load 6 0 8).eval env3 = _ from hZ 0 (by decide)]; simp
  have z1 : ((Sym.load 6 8 8).eval env3).toNat = (0 : LeanVM.Parameters.E).c1.lane.toNat := by
    rw [show (Sym.load 6 8 8).eval env3 = _ from hZ 1 (by decide)]; simp
  obtain ⟨lv3, hw3, hok3⟩ := walkOk_spec (priorZ_ok n hn4 P.le.2.1 i hi)
  have hokL3 : ∀ lf ∈ lv3, priorZOk n i lf = true := fun lf hlf ↦ List.all_eq_true.mp hok3 lf hlf
  refine walk_cases hpl hw3 hwf3 (fun lf hlf ↦ ?_) hpc1 hm3
    fun lf hlf st2 ⟨hm2, _, hpc2⟩ ↦ ?_
  · have h := hokL3 lf hlf
    simp only [priorZOk, Bool.and_eq_true] at h
    have := (priorNext_spec h.2).1
    split at this
    · rw [this]; trivial
    · rw [this.1]; trivial
  have h := hokL3 lf hlf
  simp only [priorZOk, copy16, Bool.and_eq_true] at h
  obtain ⟨⟨hww, hc0, hc8⟩, hN⟩ := h
  obtain ⟨hpc2', hrsp2, hrcx2, hrax2, hr132, hr82, hrbp2, hrbx2⟩ :=
    prior_regs rfl hb5 rfl hi (fun _ ↦ rfl) M.r8 M.rbp hm2 rfl hN hpc2
  obtain ⟨hr2, keep2, hoth2, hself2⟩ := hr1.tempLeaf hwf3 hm2 (x := st2.data) rfl hrsp2 rfl
    (lim := []) (i := 0) (a := 16 * i) (z := 16 * i + 16) hpwm rfl (by dsimp only; omega) hww
    (by decide) (by decide) (by decide)
  have w0 := E3.wordAt_of_write hm2 hb5 (o := 16 * i) (n := 8) (by omega) (wordAtR_spec hc0)
    (by rw [z0]; simp)
  have w8 := E3.wordAt_of_write hm2 hb5 (o := 16 * i + 8) (n := 8) (by omega) (wordAtR_spec hc8)
    (by rw [z1]; simp)
  rw [z0] at w0
  rw [z1] at w8
  exact prior_next P hi M.hd1 hr2 keep2 hoth2 hself2 w0 w8
    (by rw [← hmem]; exact E2.FieldLimbs.word_of_ge hge) hpc2' hrcx2 hrax2 hr132 hr82 hrbp2 hrbx2
    hgo

/-- **Cell `base + i` below `used`** (6366): its first 16 bytes, read through the page table, to
the prior words' block; the page's panic and a null cell dead. -/
theorem prior_l (hpl : Placed ExecuteMem.code k) {s0 : LS} {m0 md : MachineData} {sP : LS}
    {base n pb i : Nat} {cb pw : BitVec 64} {s : LS} {st st1 : MachineState}
    (M : PriorMid c s0 L m0 md sP base n pb i cb pw s st st1)
    (hlt : base + i < s.mem.used) (hpc1 : st1.pc = Host.addrOf (k + 6366))
    {R : MachineState → Prop} (hgo : PriorGo c k s0 L m0 md sP base n pb i cb pw R) :
    Eventually (step1 Host.exe) R st1 := by
  have P := M.P
  have hi := M.hi
  have hr1 := M.hr1
  have hon1 := hr1.on
  have H1 := hon1.held
  have hpwm : (pw, 16 * n) ∈ [(cb, 16), (pw, 16 * n)] :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have hTp1 := hr1.temp _ hpwm
  have hnp := hr1.nowrap _ hpwm
  have hn4 : n < 4 := by have := P.le; omega
  have hb := P.hb
  have hmc : maxCells = 2 ^ 28 := rfl
  have ha32 : base + i < 2 ^ 32 := by omega
  have hmem : s.mem = sP.mem := P.same.1
  have hapZ : Apart pw (16 * n) (addrOf zeroWordLabel) 24 :=
    hTp1.apart_reads (e := (addrOf zeroWordLabel, 24)) hnp (show 0 < 24 by decide)
      fun j hj ↦ zeroWord_reads hj
  have hrdx' := M.rdx
  set a := base + i with ha
  have hpg : a < pageCells * s.mem.pages := Nat.lt_of_lt_of_le hlt H1.mem.mem.usedLe
  have hpgi : a / pageCells < s.mem.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
  obtain ⟨hok, -, hnz⟩ := E3.On.cellEx_ok hon1 hpg
  have hrd := hon1.cellEx_reads hpg
  have hapE : Apart pw (16 * n) (s.hm.pt.ptr + BitVec.ofNat 64 (8 * (a / pageCells))) 8 :=
    hTp1.apart_reads (e := (s.hm.pt.ptr + BitVec.ofNat 64 (8 * (a / pageCells)), 8)) hnp
      (show 0 < 8 by decide) (hrd _ (by simp [E3.cellEx]))
  have hapC : Apart pw (16 * n) (cellAddr s.hm.pg a) 32 :=
    hTp1.apart_reads (e := (cellAddr s.hm.pg a, 32)) hnp (show 0 < 32 by decide)
      (hrd _ (by simp [E3.cellEx]))
  set ret3 := (Host.addrOf (k + 8362)).toBitVec with hret3
  set env3 := c.env st1.data (E3.cellEx s.hm a ++ [(pw, 16 * n), (addrOf zeroWordLabel, 24)])
    [5, 6, 8] ret3 with henv3
  have hb5 : env3.regions[5]? =
      some (s.hm.pt.ptr + BitVec.ofNat 64 (8 * (a / pageCells)), 8) := rfl
  have hb6 : env3.regions[6]? = some (cellAddr s.hm.pg a, 32) := rfl
  have hb7 : env3.regions[7]? = some (pw, 16 * n) := rfl
  have hb8 : env3.regions[8]? = some (addrOf zeroWordLabel, 24) := rfl
  have hwf3 : env3.WFRo := hon1.env_wf (fun e he ↦ by
      rcases List.mem_append.1 he with he | he
      · exact (hok e he).1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨fun j hj ↦ (hTp1.2 _ (Hints.inRange_off0 hj)).1, hnp⟩
        · exact (hon1.roData_ok zeroWord_mem_roData).1)
    (fun e he ↦ by
      rcases List.mem_append.1 he with he | he
      · exact (hok e he).2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact TempSafe.fixed_apart hon1 hTp1
        · exact (hon1.roData_ok zeroWord_mem_roData).2)
    fun j j' e e' hj hro he he' ↦ pair4 hapE hapC hapZ hj hro
      (by simpa only [E3.cellEx, List.cons_append, List.nil_append] using he)
      (by simpa only [E3.cellEx, List.cons_append, List.nil_append] using he')
  have hptr : env3.load 2 8 8 = s.hm.pt.ptr :=
    (E3.mem_load (o := 8) H1.mem.mem.pages.hdr.2).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hpgp : env3.load 5 0 8 = s.hm.pg (a / pageCells) := by
    refine (E1.load_of_wordAt (v := (s.hm.pg (a / pageCells)).toNat) ?_).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [Env.base_eq hb5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact H1.mem.mem.pages.ptr _ hpgi
  have hrdx3 : (Sym.reg .rdx).eval env3 = BitVec.ofNat 64 a := hrdx'
  have hcellA : (E2.cellAS 5 (.reg .rdx)).eval env3 = cellAddr s.hm.pg a :=
    E3.cell_eval hpgp (E2.low16_evalS hrdx3) (Nat.mod_lt _ (by decide))
  have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
  have hm3 : Match env3 (sPL n i) st1.data := by
    refine hon1.handler_match (fun l hl ↦ ?_) (by simp) (fun p hp ↦ ?_) (by simp)
      (fun p hp ↦ ?_)
    · simp only [List.mem_singleton] at hl; subst hl; exact Env.base_eq hb8
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact M.rcx
      · exact M.rax.trans (eval_ptr hb7 _).symm
      · exact M.rbx.trans ((eval_ptr (show env3.regions[2]? = some (c.ma, memBytes) from rfl)
          0).trans (BitVec.add_zero _)).symm
      · exact M.r13
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show (E2.ptAS (.reg .rdx)).eval env3 = env3.base 5 + BitVec.ofInt 64 0
        rw [Env.base_eq hb5, hz]
        exact E3.entry_eval hptr (E2.pageS_evalS hrdx3 ha32)
      · show (E2.cellAS 5 (.reg .rdx)).eval env3 = env3.base 6 + BitVec.ofInt 64 0
        rw [Env.base_eq hb6, hz]
        exact hcellA
  obtain ⟨lv3, hw3, hok3⟩ := walkOk_spec (priorL_ok n hn4 P.le.2.1 i hi)
  have hokL3 : ∀ lf ∈ lv3, priorLOk n i lf = true := fun lf hlf ↦ List.all_eq_true.mp hok3 lf hlf
  refine walk_cases hpl hw3 hwf3 (fun lf hlf ↦ ?_) hpc1 hm3
    fun lf hlf st2 ⟨hm2, hcs2, hpc2⟩ ↦ ?_
  · have h := hokL3 lf hlf
    simp only [priorLOk, Bool.or_eq_true, Bool.and_eq_true, isStop, decide_eq_true_eq] at h
    rcases h with (⟨h1, -⟩ | ⟨-, h1 | h1⟩) | ⟨-, hN⟩
    · unfold stopLeaf at h1
      split at h1
      · rename_i l j' he
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        rw [he, h1.2]; rfl
      · cases h1
    · rw [h1]; trivial
    · rw [h1]; trivial
    · have := (priorNext_spec hN).1
      split at this
      · rw [this]; trivial
      · rw [this.1]; trivial
  have h := hokL3 lf hlf
  simp only [priorLOk, copy16, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨-, hpgc⟩ | ⟨hnul, -⟩) | ⟨⟨⟨-, hww⟩, hc0, hc8⟩, hN⟩
  · -- The page past the table: dead, the cell below `used`.
    exfalso
    have hlen : env3.load 2 16 8 = BitVec.ofNat 64 s.mem.pages :=
      E3.mem_load (o := 16) H1.mem.mem.pages.len
    have hp64 : s.mem.pages < 2 ^ 64 := by
      have := E1.wordAt_lt H1.mem.mem.pages.len; simpa using this
    have hpq : a / pageCells < 2 ^ 64 := by unfold pageCells; omega
    have hlt' : (pageLtC (.reg .rdx)).eval env3 = true := by
      show CmpOp.apply .ult .W64 (Sym.eval env3 (.bin .shr .W32 (.un .trunc .W32 (.reg .rdx))
        (.lit 16))) (env3.load 2 16 8) = true
      rw [E2.pageS_evalS hrdx3 ha32, hlen]
      simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult,
        E1.toNat_ofNat_lt hpq, E1.toNat_ofNat_lt hp64]
      simpa using hpgi
    have := condIs_eval hcs2 hpgc
    rw [hlt'] at this
    cases this
  · -- A null cell: dead.
    exfalso
    have := condIs_eval hcs2 hnul
    have hf : nullD.eval env3 = false := by
      show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((E2.cellAS 5 (.reg .rdx)).eval env3)
        ((E2.cellAS 5 (.reg .rdx)).eval env3)) (BitVec.ofNat 64 0) = false
      rw [hcellA]
      simp [CmpOp.apply, BinOp.apply]
      exact hnz
    rw [hf] at this
    cases this
  -- The copy.
  obtain ⟨hpc2', hrsp2, hrcx2, hrax2, hr132, hr82, hrbp2, hrbx2⟩ :=
    prior_regs rfl hb7 rfl hi (fun _ ↦ rfl) M.r8 M.rbp hm2 rfl hN hpc2
  obtain ⟨hr2, keep2, hoth2, hself2⟩ := hr1.tempLeaf hwf3 hm2 (x := st2.data) rfl hrsp2 rfl
    (lim := []) (i := 2) (a := 16 * i) (z := 16 * i + 16) hpwm rfl (by dsimp only; omega) hww
    (by decide) (by decide) (by decide)
  have hcell := H1.mem.mem.pages.cell a hpg
  have hl0 : env3.load 6 0 8 = BitVec.ofNat 64 (s.mem.cells a).word.c0.lane.toNat :=
    E1.load_of_wordAt (by
      rw [Env.base_eq hb6, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hcell.c0)
  have hl8 : env3.load 6 8 8 = BitVec.ofNat 64 (s.mem.cells a).word.c1.lane.toNat :=
    E1.load_of_wordAt (by rw [Env.base_eq hb6]; exact hcell.c1)
  have hL : ∀ q : LeanVM.Parameters.K, q.lane.toNat < 2 ^ 64 := fun q ↦ q.lane.toNat_lt
  have w0 := E3.wordAt_of_write hm2 hb7 (o := 16 * i) (n := 8) (by omega) (wordAtR_spec hc0)
    (by show (env3.load 6 0 8).toNat < _; rw [hl0, E1.toNat_ofNat_lt (hL _)]; exact hL _)
  have w8 := E3.wordAt_of_write hm2 hb7 (o := 16 * i + 8) (n := 8) (by omega) (wordAtR_spec hc8)
    (by show (env3.load 6 8 8).toNat < _; rw [hl8, E1.toNat_ofNat_lt (hL _)]; exact hL _)
  rw [show (Sym.load 6 0 8).eval env3 = _ from hl0, E1.toNat_ofNat_lt (hL _)] at w0
  rw [show (Sym.load 6 8 8).eval env3 = _ from hl8, E1.toNat_ofNat_lt (hL _)] at w8
  exact prior_next P hi M.hd1 hr2 keep2 hoth2 hself2 w0 w8
    (by rw [← hmem]; exact E2.FieldLimbs.word_of_lt hlt) hpc2' hrcx2 hrax2 hr132 hr82 hrbp2
    hrbx2 hgo

/-- **One cell of the prior words' loop** (6362): from `PriorAt i`, `i < n`, `PriorAt (i + 1)` at
6362 (`i + 1 < n`) or at 6391 (`i + 1 = n`, RDX `n`). -/
theorem prior_step (hpl : Placed ExecuteMem.code k) {s0 : LS} {m0 : MachineData}
    {md : MachineData} {sP : LS} {base n pb i : Nat} {cb pw : BitVec 64}
    {s : LS} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 6362))
    (P : PriorAt c s0 L m0 md sP base n pb i cb pw s st.data) (hi : i < n)
    {R : MachineState → Prop}
    (hgo : PriorGo c k s0 L m0 md sP base n pb i cb pw R) :
    Eventually (step1 Host.exe) R st := by
  have hr := P.run
  have hon := hr.on
  have H := hon.held
  have hcbm : (cb, 16) ∈ [(cb, 16), (pw, 16 * n)] := List.mem_cons_self
  have hpwm : (pw, 16 * n) ∈ [(cb, 16), (pw, 16 * n)] :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have hTc := hr.temp _ hcbm
  have hnc := hr.nowrap _ hcbm
  have hnp := hr.nowrap _ hpwm
  have hne : (cb, 16) ≠ (pw, 16 * n) := fun h ↦ by
    have := congrArg Prod.snd h; dsimp only at this; have := P.le; omega
  have hn4 : n < 4 := by have := P.le; omega
  have hb := P.hb
  have hmc : maxCells = 2 ^ 28 := rfl
  have ha32 : base + i < 2 ^ 32 := by omega
  have hmem : s.mem = sP.mem := P.same.1
  -- 6362: cell `i` to EDX, against `used`.
  set env := c.env st.data [(cb, 16)] [5] 0 with henv
  have hwf : env.WFRo := hon.env_wf (fun e he ↦ by
      rw [List.mem_singleton.1 he]
      exact ⟨fun j hj ↦ (hTc.2 _ (Hints.inRange_off0 hj)).1, hnc⟩)
    (fun e he ↦ by rw [List.mem_singleton.1 he]; exact TempSafe.fixed_apart hon hTc)
    fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at he he' hj
  have hm : Match env (sPA n i) st.data := by
    refine hon.handler_match (by simp) (by simp) (fun p hp ↦ ?_) (by simp) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact P.rcx
    · show reg st.data .rbp = _
      rw [P.rbp]
      show cb = env.base 5 + BitVec.ofInt 64 0
      rw [E1.env_base5]; simp
    · exact P.rbx.trans ((eval_ptr (c.env_base_fixed st.data [(cb, 16)] [5] 0 (j := 2) rfl)
        0).trans (BitVec.add_zero _)).symm
    · exact P.r13
  have hcl : (cellLd 5 i).eval env = BitVec.ofNat 64 (base + i) :=
    E1.load_of_wordAt (by rw [E1.env_base5]; exact P.cells i hi)
  have hu : env.load 2 736 8 = BitVec.ofNat 64 s.mem.used := E3.mem_load (o := 736) H.mem.mem.used
  have hu64 : s.mem.used < 2 ^ 64 := by have := E1.wordAt_lt H.mem.mem.used; simpa using this
  have hus : (usedS (cellLd 5 i)).eval env = decide (s.mem.used ≤ base + i) :=
    E4.Deref.Modes.usedLe_eval hu hcl hu64 (by omega)
  obtain ⟨lv, hw, hok⟩ := walkOk_spec (priorA_ok n hn4 P.le.2.1 i hi)
  have hokL : ∀ lf ∈ lv, priorAOk n i lf = true := fun lf hlf ↦ List.all_eq_true.mp hok lf hlf
  refine walk_cases hpl hw hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st1 ⟨hm1, hcs, hpc1⟩ ↦ ?_
  · have h := hokL lf hlf
    simp only [priorAOk, Bool.or_eq_true, Bool.and_eq_true, isStop, decide_eq_true_eq] at h
    rcases h.1.1.1.1.1.1.1.1.1 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> trivial
  have h := hokL lf hlf
  simp only [priorAOk, Bool.or_eq_true, Bool.and_eq_true, isStop, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hbr, hmem1⟩, hrsp1⟩, hrdx1⟩, hrcx1⟩, hrbx1⟩, hr131⟩, hrbp1⟩, hrax1⟩, hr81⟩ := h
  obtain ⟨hd1, hrs1, hdf1, hon1⟩ := hon.leaf_quiet hwf hm1 hmem1 hrsp1
  have H1 := hon1.held
  have hr1 := hr.congr hd1 (hrs1.trans hon.rsp) hdf1
  have hTp1 := hr1.temp _ hpwm
  have hrdx' : reg st1.data .rdx = BitVec.ofNat 64 (base + i) := (hm1.regs .rdx _ hrdx1).trans hcl
  have hrcx' : reg st1.data .rcx = BitVec.ofNat 64 i := hm1.regs .rcx _ hrcx1
  have hrbx' : reg st1.data .rbx = c.ma := E4.Deref.Tail.reg_ma hm1 hrbx1
  have hr13' : reg st1.data .r13 = BitVec.ofNat 64 n := hm1.regs .r13 _ hr131
  have hrbp' : reg st1.data .rbp = cb := by
    refine (hm1.regs .rbp _ hrbp1).trans ?_
    show env.base 5 + BitVec.ofInt 64 0 = cb
    rw [E1.env_base5]; simp
  have hrax' : reg st1.data .rax = pw + BitVec.ofNat 64 (16 * i) :=
    (hm1.regs .rax _ hrax1).trans P.rax
  have hr8' : reg st1.data .r8 = BitVec.ofNat 64 pb := (hm1.regs .r8 _ hr81).trans P.r8
  have M : PriorMid c s0 L m0 md sP base n pb i cb pw s st st1 :=
    ⟨P, hi, hd1, hr1, hrdx', hrcx', hrbx', hr13', hrbp', hrax', hr8'⟩
  rcases hbr with ⟨hs1, hc1⟩ | ⟨hs1, hc1⟩
  · rw [hs1] at hpc1
    have hge : s.mem.used ≤ base + i := by
      have := (condIs_eval hcs hc1).symm.trans hus
      exact of_decide_eq_true this.symm
    exact prior_z hpl M hge hpc1 hgo
  · rw [hs1] at hpc1
    have hlt : base + i < s.mem.used := by
      have := (condIs_eval hcs hc1).symm.trans hus
      exact Nat.lt_of_not_le (of_decide_eq_false this.symm)
    exact prior_l hpl M hlt hpc1 hgo

/-- **The prior words' loop to its end** (6362 to 6391): `PriorAt n`, RDX `n`. -/
theorem prior_run (hpl : Placed ExecuteMem.code k) {s0 : LS} {m0 : MachineData}
    {md : MachineData} {sP : LS} {base n pb : Nat} {cb pw : BitVec 64}
    {R : MachineState → Prop}
    (hgo : ∀ (st' : MachineState) (s' : LS), st'.pc = Host.addrOf (k + 6391) →
      reg st'.data .rdx = BitVec.ofNat 64 n →
      PriorAt c s0 L m0 md sP base n pb n cb pw s' st'.data → Eventually (step1 Host.exe) R st') :
    ∀ d i, n - i = d + 1 → ∀ {s : LS} {st : MachineState}, st.pc = Host.addrOf (k + 6362) →
      PriorAt c s0 L m0 md sP base n pb i cb pw s st.data → Eventually (step1 Host.exe) R st := by
  intro d
  induction d with
  | zero =>
    intro i hi s st hpc P
    refine prior_step hpl hpc P (by omega) (fun st' s' hc P' ↦ ?_)
    rcases hc with ⟨-, hlt⟩ | ⟨hpc', heq, hrdx⟩
    · omega
    · rw [heq] at P'; exact hgo st' s' hpc' hrdx P'
  | succ d ih =>
    intro i hi s st hpc P
    refine prior_step hpl hpc P (by omega) (fun st' s' hc P' ↦ ?_)
    rcases hc with ⟨hpc', -⟩ | ⟨-, heq, -⟩
    · exact ih (i + 1) (by omega) hpc' P'
    · omega

end

#guard_axioms prior_step
#guard_axioms prior_z
#guard_axioms prior_l
#guard_axioms prior_run

end ProverX64V3Clmul.Execute.WalkMem.E5.Place
