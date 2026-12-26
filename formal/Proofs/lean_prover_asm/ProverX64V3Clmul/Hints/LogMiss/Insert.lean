module

public import ProverX64V3Clmul.Hints.LogMiss.Probe

/-!
# `GPow::log_miss`: the insertion (`b12`, `b13`) and the found exponent (`b14`)

- `GPowAt.of_index`: a `GPow` with its `index` replaced, from the new `index` at `+24` and the rest
  of its bytes and blocks unchanged.
- `callInsert`: `b12` calls `Index::insert(&self.index, g^k, k)` (by `InsertAllocSpec`), `b13` restores
  EDX, on to `b14`, the table `t` with `g^k` announced.
- `step14`: EAX `1`, on to `b15`.
-/

namespace ProverX64V3Clmul.Hints.LogMissProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr LeanVM.Parameters ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.GPowLogMiss ProverX64V3Clmul.Calib ProverX64V3Clmul.Runtime
open ProverAsm.Statement (AtAllocFailure)

public section

/-- **A `GPow` with its `index` replaced**: the new `index` at `+24`, the other bytes of the `GPow`
and the strides' and `coarse`'s blocks unchanged. -/
theorem GPowAt.of_index {d d' : DataMem} {a : BitVec 64} {h : GPowHdr} {t : GPow} {hi : IndexHdr}
    {ti : Index} (hg : GPowAt d a h t) (hix : IndexAt d' (a + BitVec.ofNat 64 indexOff) hi ti)
    (hag : ∀ p, (InRange a gpowBytes p ∧ ¬ InRange (a + BitVec.ofNat 64 indexOff) indexBytes p) ∨
      InRegions ((h.strides, 8 * h.cap.toNat) :: h.coarse.blocks t.coarse.slots.size) p →
      d'.get? p = d.get? p) (hnw : NoWrap a gpowBytes) :
    GPowAt d' a { h with index := hi } { t with index := ti } := by
  obtain ⟨hv, hc, hs, -, hco, hf, hfw⟩ := hg
  unfold NoWrap at hnw
  have h648 : gpowBytes = 648 := rfl
  have h24 : indexOff = 24 := rfl
  have h56 : indexBytes = 56 := rfl
  have hA : ∀ o n, (o + n ≤ indexOff ∨ indexOff + indexBytes ≤ o) → o + n ≤ gpowBytes → 0 < n →
      ∀ p, InRange (a + BitVec.ofNat 64 o) n p → d'.get? p = d.get? p := fun o n ho hn hn0 p hp ↦ by
    refine hag p (.inl ⟨inRange_sub hn hp, fun h' ↦ ?_⟩)
    have e24 : (a + BitVec.ofNat 64 indexOff).toNat = a.toNat + 24 :=
      toNat_add_of_lt (by omega)
    have eo : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_of_lt (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e24]; omega), e24] at h'
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [eo]; omega), eo] at hp
    omega
  have e0 : a = a + BitVec.ofNat 64 0 := by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨VecHdrAt.of_agree hv fun p hp ↦ hA 0 24 (.inl (by simp [indexOff])) (by decide) (by decide) p
      (by rw [← e0]; exact hp), hc, fun j hj ↦ ?_, hix,
    IndexAt.of_agree hco fun p hp ↦ ?_, hf, fun i hi ↦ ?_⟩
  · have hlc := hv.2.2.2
    have hj' : j < t.strides.size := hj
    simp only at hlc
    exact (hs j hj').of_agree fun i hi ↦ hag _ (.inr (InRegions.of_mem
      (r := (h.strides, 8 * h.cap.toNat)) List.mem_cons_self (inRange_off (by omega))))
  · rcases hp with hp | ⟨r, hr, hp⟩
    · exact hA coarseOff indexBytes (.inr (by decide)) (by decide) (by decide) p hp
    · exact hag p (.inr ⟨r, List.mem_cons_of_mem _ hr, hp⟩)
  · have hi' : i < 64 := hf ▸ hi
    have hw := hfw i hi
    rw [← FindProof.add_ofNat_add'] at hw ⊢
    exact WordAt.of_agreeIn (N := 8 * 64) hw (by omega)
      (hA firstOff (8 * 64) (.inr (by decide)) (by decide) (by decide))

/-- A disjoint list with its second region shrunk and a sublist of the rest. -/
theorem Disjoint.restrict {x y y' : Region} {L L' : List Region} (hd : Disjoint (x :: y :: L))
    (hL : L'.Sublist L) (h1 : y.1.toNat ≤ y'.1.toNat) (h2 : y'.1.toNat + y'.2 ≤ y.1.toNat + y.2) :
    Disjoint (x :: y' :: L') := by
  obtain ⟨hw, hp⟩ := hd
  simp only [List.pairwise_cons, List.mem_cons] at hp
  obtain ⟨hx, hy, hL0⟩ := hp
  have hyw := hw y (by simp)
  unfold NoWrap at hyw
  refine ⟨fun b hb ↦ ?_, ?_⟩
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · exact hw _ List.mem_cons_self
    · unfold NoWrap; omega
    · exact hw b (by simp [hL.subset hb])
  simp only [List.pairwise_cons, List.mem_cons]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, hL0.sublist hL⟩
  · rcases hb with rfl | hb
    · have := hx y (.inl rfl)
      unfold Apart at this ⊢; omega
    · exact hx b (.inr (hL.subset hb))
  · have := hy b (hL.subset hb)
    unfold Apart at this ⊢; omega

variable [Host] {k : Nat} {c : Call}

omit [Host] in
theorem n_ins : c.S + 32 + insertFrame = c.n := by simp only [Call.n, insertFrame, extendFrame]

/-- **`b12` to `b14`**: `Index::insert(&self.index, y, k)` with `y` missed, `b13` restores EDX: the
table with `y` announced at `k`. -/
theorem callInsert (hp : Placed code k) (hdk : DfKept) (C : Ctx c) (hins : InsertAllocSpec c.rt (c.S + 32))
    {σ : RtState} {h : GPowHdr} {t : GPow} {tb : Option GPowHdr} {R : MachineState → Prop}
    (hstop : ∀ st, AtAllocFailure st → R st) {y dx : BitVec 64} {kk : Nat} {st : MachineState}
    (hst : At k c σ h t tb b12Offset st) (P : PRegs c h t y dx st.data)
    (hy0 : FindProof.kOf y ≠ 0) (hfind : t.index.find (FindProof.kOf y) = none)
    (hdx : dx.setWidth 32 = BitVec.ofNat 32 kk) (hk32 : kk < 2 ^ 32)
    (hinv : ({ t with index := t.index.insert (FindProof.kOf y) kk } : GPow).Inv)
    (cont : ∀ st' σ' hi, AtT k c σ' { h with index := hi }
      { t with index := t.index.insert (FindProof.kOf y) kk } tb b14Offset st' →
      (reg st'.data .rdx).setWidth 32 = BitVec.ofNat 32 kk → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hT := C.T48
  have htop := C.top
  have hF := C.F_toNat
  have h648 : gpowBytes = 648 := rfl
  have hanw := C.a_noWrap
  unfold NoWrap at hanw
  set ret := (Host.addrOf (k + b12Offset + b12.length)).toBitVec with hret
  set env := Env.ofMachine st.data [(c.F, 56), (c.a, 136)] (fun _ ↦ 0) ret with henv
  have hfrS : ∀ i < 56, scratchRet c.m0 c.N (c.F + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [C.stk_iff, F_add c i hi hT htop]
    have := C.T; simp only [Call.N, extendFrame, logMissFrame] at this ⊢; omega
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ (hst.cr.stk C (hfrS i hi)).2.2,
        by show c.F.toNat + 56 ≤ 2 ^ 64; rw [hF]; omega⟩,
      ⟨fun i hi ↦ hst.cr.fr.1 _ (C.heap.2.1 i (by omega)), by show c.a.toNat + 136 ≤ 2 ^ 64; omega⟩,
      trivial⟩ (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    rw [List.mem_singleton] at he; subst he
    exact apart_of_notIn (by show 0 < 56; decide) (by show 0 < 136; decide)
      (by show c.F.toNat + 56 ≤ 2 ^ 64; rw [hF]; omega) fun i hi hin ↦ by
        obtain ⟨j, hj, he⟩ := inRange_elim hin
        exact (C.stk (he ▸ hfrS j hj)).2.2.1 (inRange_sub (o := 0) (N := 136) (M := gpowBytes)
          (by decide) (by rw [add_zero']; exact inRange_off0 hi))
  have hm : Match env call12S st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = c.F + BitVec.ofInt 64 8
      rw [show BitVec.ofInt 64 8 = 8#64 from rfl]
      exact hst.rsp
    · show reg st.data .rbx = c.a + BitVec.ofInt 64 0
      rw [hst.rbx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine FindProof.run_block hdk (b12_in_code.trans hp.1 (List.cons_ne_nil _ _)) p12.run hwf
    (fun _ _ ↦ rfl) hst.pc hm fun st1 hm1 hpc1 hdf1 ↦ ?_
  rw [p12_exit] at hpc1
  obtain ⟨hpc1, hret1⟩ := hpc1
  obtain ⟨hrbx1, hrdi1, hrsp1, hk1⟩ := p12_regs
  have hb0 : env.regions[0]? = some (c.F, 56) := rfl
  have hk01 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hs01 : SameOutside st.data.dmem st1.data.dmem (InRange c.F 8) := by
    intro q hq
    refine hm1.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [p12_mem, List.mem_singleton] at hw'
    subst hw'
    rw [hb0] at hbs
    cases hbs
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF]; omega)]
    simp only at h1 h2
    omega
  have cr1 := hst.cr.write C hk01 hs01
  have hk1' : ∀ r ∈ [Reg64.rsi, .rdx, .r12, .r13], reg st1.data r = reg st.data r :=
    fun r hr ↦ hm1.regs _ _ (hk1 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact mem_rm (by simp [regs16]) rfl))
  have e_rsp : rspOf st1.data = c.F := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs _ _ hrsp1]
    show c.F + BitVec.ofInt 64 0 = c.F
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  set a24 := c.a + BitVec.ofNat 64 indexOff with ha24
  have e_rdi : reg st1.data .rdi = a24 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm1.regs _ _ hrdi1]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (reg st.data .rbx) = _
    rw [hst.rbx]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _
  have e_rsi : reg st1.data .rsi = y := (hk1' .rsi (by simp)).trans P.rsi
  have e_rdx : reg st1.data .rdx = dx := (hk1' .rdx (by simp)).trans P.rdx
  have e_rbx : reg st1.data .rbx = BitVec.ofNat 64 kk := by
    show st1.data.regs.get64 .rbx = _
    rw [hm1.regs _ _ hrbx1]
    show UnOp.apply .trunc .W32 (reg st.data .rdx) = _
    rw [P.rdx]
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat hdx
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hkk : ((reg st1.data .rdx).setWidth 32).toNat = kk := by
    rw [e_rdx, hdx, BitVec.toNat_ofNat]; omega
  -- `insert`'s precondition.
  have cr := cr1
  have hheap := cr.heapOk C e_rsp
  have hixb : (h.index.blocks t.index.slots.size).Sublist (h.blocks t) := by
    simp only [GPowHdr.blocks, IndexHdr.blocks, List.cons_append, List.nil_append]
    exact (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))).cons _
  have h24 : a24.toNat = c.a.toNat + 24 := toNat_add_of_lt (by simp [indexOff]; omega)
  have hsub : ∀ q, InRange a24 indexBytes q → InRange c.a gpowBytes q := fun q hq ↦
    inRange_sub (o := indexOff) (by decide) hq
  have hpre : InsertPre c.rt (c.S + 32) σ h.index t.index st1.data := by
    rw [InsertPre, e_rdi, e_rsi, n_ins]
    refine ⟨cr.rtpre C e_rsp, hdf1.trans hst.df, by simp only [insertFrame]; have := C.hS; omega,
      cr.gp.2.2.2.1, cr.inv.index_wf,
      ⟨fun b hb ↦ cr.live b (hixb.subset hb), fun i hi ↦ cr.fr.1 _ (by
          have := C.heap.2.1 (24 + i) (by simp [indexBytes] at hi; omega)
          rwa [← FindProof.add_ofNat_add'] at this),
        Disjoint.restrict hheap.2.2.1 hixb (by show c.a.toNat ≤ a24.toNat; rw [h24]; omega)
          (by show a24.toNat + indexBytes ≤ c.a.toNat + gpowBytes
              simp only [indexBytes, gpowBytes]; rw [h24]; omega),
        fun q ⟨r, hr, hq⟩ ↦ by
          rw [List.mem_singleton] at hr; subst hr
          exact cr.own q ⟨_, List.mem_singleton_self _, hsub q hq⟩,
        fun l hl i hi hq ↦ C.heap.2.2.2.2 l hl i hi (hsub _ hq)⟩, hy0,
      (Index.find_eq_none_iff cr.inv.index_wf).mp hfind⟩
  have hlab : Kraken.label! insertL = Kraken.label! indexInsertLabel := rfl
  rw [hlab] at hpc1
  refine Init.eventually_at hpc1 (Eventually.bind (hins σ h.index t.index
    (Nat.lt_of_le_of_lt cr.inv.index_size (by decide)) st1.data hpre)
    fun st2 h2 ↦ ?_)
  rcases h2 with ⟨hpc2, hrsp2, hpost⟩ | hs
  swap
  · exact .done _ (hstop _ hs)
  rw [InsertPost, e_rdi, e_rsi, hkk, n_ins] at hpost
  obtain ⟨hdf2, σ', hi, hrp, hown24, hix', hswap, -, hmv, hhk⟩ := hpost
  set ti := t.index.insert (FindProof.kOf y) kk with hti
  -- The blocks: the strides' (`P`), the index's (`O`), the coarse index's (`Q`).
  have hbl : h.blocks t = [(h.strides, 8 * h.cap.toNat)] ++ h.index.blocks t.index.slots.size ++
      h.coarse.blocks t.coarse.slots.size := rfl
  have hbl' : ({ h with index := hi } : GPowHdr).blocks { t with index := ti } =
      [(h.strides, 8 * h.cap.toNat)] ++ hi.blocks ti.slots.size ++
      h.coarse.blocks t.coarse.slots.size := rfl
  have hdisj := cr.disj
  rw [hbl] at hdisj
  have hdp := hdisj.2
  simp only [List.pairwise_cons, List.pairwise_append, List.mem_append, List.mem_cons] at hdp
  obtain ⟨-, ⟨hy', ⟨⟨-, -, hPO⟩, -, hPOQ⟩⟩⟩ := hdp
  have hnwO : ∀ b ∈ h.index.blocks t.index.slots.size, NoWrap b.1 b.2 := fun b hb ↦
    hdisj.1 b (by simp [hb])
  -- A byte of the `GPow`, of the strides' or of the coarse index's blocks: none of the index's
  -- blocks'.
  have hnotO : ∀ q, (InRange c.a gpowBytes q ∨
      InRegions ((h.strides, 8 * h.cap.toNat) :: h.coarse.blocks t.coarse.slots.size) q) →
      ¬ InRegions (h.index.blocks t.index.slots.size) q := by
    rintro q hq ⟨b, hb, hqb⟩
    rcases hq with hq | ⟨r, hr, hqr⟩
    · exact not_in_of_apart (hy' b (.inl (.inr hb))) C.a_noWrap (hnwO b hb) hqb hq
    · have hrnw : NoWrap r.1 r.2 := hdisj.1 r (by
        rcases List.mem_cons.mp hr with rfl | hr <;> simp [*])
      rcases List.mem_cons.mp hr with rfl | hr
      · exact not_in_of_apart (hPO _ (.inl rfl) b hb) hrnw (hnwO b hb) hqb hqr
      · exact not_in_of_apart (hPOQ b (.inr hb) r hr).symm hrnw (hnwO b hb) hqb hqr
  have hobj : ∀ q, (InRange c.a gpowBytes q ∨
      InRegions ((h.strides, 8 * h.cap.toNat) :: h.coarse.blocks t.coarse.slots.size) q) →
      ¬ σ.own q ∧ (st1.data.dmem.get? q).isSome ∧ ¬ scratchRet c.m0 c.N q := fun q hq ↦
    cr.obj_solid C (hq.imp_right fun ⟨r, hr, hqr⟩ ↦ ⟨r, by
      rcases List.mem_cons.mp hr with rfl | hr <;> simp [GPowHdr.blocks, *], hqr⟩)
  have hsc : ∀ q, scratch st1.data c.n q → scratchRet c.m0 c.N q := fun q hq ↦
    C.in_stk e_rsp (scratchRet_of_scratch hq)
  have hgp : GPowAt st2.data.dmem c.a { h with index := hi } { t with index := ti } := by
    refine GPowAt.of_index cr.gp hix' (fun q hq ↦ ?_) C.a_noWrap
    have hq' : InRange c.a gpowBytes q ∨
        InRegions ((h.strides, 8 * h.cap.toNat) :: h.coarse.blocks t.coarse.slots.size) q :=
      hq.imp_left And.left
    obtain ⟨ho, hm, hs⟩ := hobj q hq'
    refine hrp.2.2.2.1 q fun h' ↦ ?_
    rcases h' with h' | h' | h' | h'
    · exact ho h'
    · exact hs (hsc q h')
    · rcases h' with h' | h'
      · rcases hq with ⟨-, hq⟩ | ⟨r, hr, hqr⟩
        · exact hq h'
        · have hrm : r ∈ [(h.strides, 8 * h.cap.toNat)] ++ h.index.blocks t.index.slots.size ++
              h.coarse.blocks t.coarse.slots.size := by
            rcases List.mem_cons.mp hr with rfl | hr <;> simp [*]
          exact not_in_of_apart (List.rel_of_pairwise_cons hdisj.2.of_cons hrm) C.a_noWrap
            (hdisj.1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrm))) hqr (hsub q h')
      · exact hnotO q hq' h'
    · exact not_isNone_of_isSome hm h'
  -- The `GPow`'s bytes: none the runtime's after the call.
  have hown : NotOwned σ' [(c.a, gpowBytes)] := fun q ⟨r, hr, hq⟩ ho ↦ by
    rw [List.mem_singleton] at hr; subst hr
    by_cases h24q : InRange a24 indexBytes q
    · exact hown24 q ⟨_, List.mem_singleton_self _, h24q⟩ ho
    · obtain ⟨ho', hm, -⟩ := hobj q (.inl hq)
      rcases hrp.2.2.2.2.1 q ho with h' | h' | h' | h'
      · exact ho' h'
      · exact not_isNone_of_isSome hm h'
      · exact h24q h'
      · exact hnotO q (.inl hq) h'
  -- The new blocks: live, so apart; each byte the runtime's, unmapped, or an old one's.
  have hN : ∀ b ∈ hi.blocks ti.slots.size, b ∈ σ'.live := fun b hb ↦ (hswap b).2 (.inr hb)
  have hwf' : ti.WF := ((cr.inv.index_wf).insert hy0
    ((Index.find_eq_none_iff cr.inv.index_wf).mp hfind) kk).1
  have hn2 : 2 ≤ ti.slots.size := FindProof.two_le_of_pow hwf'.pow
  have hNd : Disjoint (hi.blocks ti.slots.size) := by
    refine ⟨fun b hb ↦ (hrp.2.2.1.2.2 b (hN b hb)).2.1,
      .cons (fun b hb ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)⟩
    rw [List.mem_singleton] at hb
    subst hb
    refine apart_of_live hrp.2.2.1.2.1 (hN _ (by simp [IndexHdr.blocks]))
      (hN _ (by simp [IndexHdr.blocks])) fun he ↦ ?_
    have := congrArg Prod.snd he
    simp only at this
    omega
  have hNfresh : ∀ b ∈ hi.blocks ti.slots.size, ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨
      InRegions (h.index.blocks t.index.slots.size) (b.1 + BitVec.ofNat 64 i) := by
    intro b hb i hi'
    rcases hmv with he | hmv
    · rw [he] at hb; exact .inr (.inr ⟨b, hb, inRange_off0 hi'⟩)
    · exact ((hmv b hb).2.2 i hi').1
  have hcoffN : ConstsOff (hi.blocks ti.slots.size) := by
    intro b hb
    have hbpos : 0 < b.2 := by
      simp only [IndexHdr.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · show 0 < 16 * ti.slots.size; omega
      · show 0 < ti.slots.size; omega
    have hnot : ∀ q, ConstByte q →
        ¬ (σ.own q ∨ (st1.data.dmem.get? q).isNone ∨
          InRegions (h.index.blocks t.index.slots.size) q) := by
      rintro q hq (h' | h' | ⟨o, ho, hqo⟩)
      · exact (cr.cst C hq).2.1 h'
      · exact not_isNone_of_isSome (cr.fr.1 q (cr.cst C hq).2.2.1) h'
      · have hoc := cr.coff o (hixb.subset ho)
        obtain ⟨hl, -, hfa⟩ := C.consts
        rcases hq with ⟨l, hlm, hql⟩ | hqf
        · exact not_in_of_apart (hoc.1 l hlm) (hl l hlm).2.2.1 (hnwO o ho) hqo hql
        · exact not_in_of_apart hoc.2 hfa.1 (hnwO o ho) hqo hqf
    obtain ⟨hl, -, hfa⟩ := C.consts
    refine ⟨fun l hlm ↦ apart_of_pred (P := fun q ↦ σ.own q ∨ (st1.data.dmem.get? q).isNone ∨
        InRegions (h.index.blocks t.index.slots.size) q) (by decide) hbpos (hl l hlm).2.2.1
      (fun i hi' ↦ hnot _ (.inl ⟨l, hlm, inRange_off0 hi'⟩)) (hNfresh b hb),
      apart_of_pred (P := fun q ↦ σ.own q ∨ (st1.data.dmem.get? q).isNone ∨
        InRegions (h.index.blocks t.index.slots.size) q) (by decide) hbpos hfa.1
        (fun i hi' ↦ hnot _ (.inr (inRange_off0 hi')))
        (hNfresh b hb)⟩
  have cr2 : Carry c σ' { h with index := hi } { t with index := ti } tb st2.data :=
    cr.callBlocks C e_rsp hrp (fun q hq ↦ hq.imp_left (hsub q)) hown hbl hbl' hgp hinv hswap hmv
      hNd hcoffN hhk
  have hsv := hrp.1
  -- `b13`: EDX from EBX, on to `b14`.
  have hpc2' : st2.pc = Host.addrOf (k + b13Offset) := by
    rw [hpc2, hret1, Nat.add_assoc, b12_next]
  have hwf13 : (Env.ofMachine st2.data []).WF := Env.wf_of trivial .nil
  refine FindProof.run_block hdk (b13_in_code.trans hp.1 (List.cons_ne_nil _ _)) p13.run hwf13
    (fun _ h ↦ by rw [p13_exit] at h; cases h) hpc2'
    (match_ofMachine trivial trivial trivial trivial trivial) fun st3 hm3 hpc3 hdf3 ↦ ?_
  obtain ⟨hrdx3, hk3⟩ := p13_regs
  have hk3' : ∀ r ∈ regs16.removeAll [.rdx], reg st3.data r = reg st2.data r :=
    fun r hr ↦ hm3.regs _ _ (hk3 r hr)
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf13 p13_mem
  rw [p13_exit] at hpc3
  simp only [PcOk] at hpc3
  have hrsp3 : rspOf st3.data = c.F + 8#64 := by
    show reg st3.data .rsp = _
    rw [hk3' .rsp (mem_rm (by simp [regs16]) rfl)]
    exact hrsp2.trans (by rw [e_rsp])
  refine cont st3 σ' hi ⟨by rw [hpc3, Nat.add_assoc, b13_next], hrsp3,
    by rw [hk3' .r12 (mem_rm (by simp [regs16]) rfl), show reg st2.data .r12 = st2.data.regs.get64 .r12
      from rfl, hsv.1 .r12 rfl]; exact (hk1' .r12 (by simp)).trans hst.r12,
    by rw [hk3' .r13 (mem_rm (by simp [regs16]) rfl), show reg st2.data .r13 = st2.data.regs.get64 .r13
      from rfl, hsv.1 .r13 rfl]; exact (hk1' .r13 (by simp)).trans hst.r13,
    hdf3.trans hdf2,
    cr2.frameWrite C (W := fun _ ↦ False) (fun _ h ↦ by rw [hd3]; exact h) (fun q _ ↦ by rw [hd3])
      (fun _ h ↦ h.elim) (hd3 ▸ cr2.pu)⟩ ?_
  rw [show reg st3.data .rdx = st3.data.regs.get64 .rdx from rfl, hm3.regs _ _ hrdx3]
  show (UnOp.apply .trunc .W32 (st2.data.regs.get64 .rbx)).setWidth 32 = _
  rw [hsv.1 .rbx rfl, show st1.data.regs.get64 .rbx = reg st1.data .rbx from rfl, e_rbx]
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- **`b14`**: EAX `1`, on to `b15`. -/
theorem step14 (hp : Placed code k) (hdk : DfKept) (C : Ctx c) {σ : RtState} {h : GPowHdr}
    {t : GPow} {tb : Option GPowHdr} {R : MachineState → Prop} {st : MachineState}
    (hst : AtT k c σ h t tb b14Offset st)
    (cont : ∀ st', AtT k c σ h t tb b15Offset st' → (reg st'.data .rax).setWidth 32 = 1#32 →
      reg st'.data .rdx = reg st.data .rdx → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hwf : (Env.ofMachine st.data []).WF := Env.wf_of trivial .nil
  refine FindProof.run_block hdk (b14_in_code.trans hp.1 (List.cons_ne_nil _ _)) p14.run hwf
    (fun _ h ↦ by rw [p14_exit] at h; cases h) hst.pc
    (match_ofMachine trivial trivial trivial trivial trivial) fun st1 hm1 hpc1 hdf1 ↦ ?_
  obtain ⟨hrax1, hk1⟩ := p14_regs
  have hk1' : ∀ r ∈ regs16.removeAll [.rax], reg st1.data r = reg st.data r :=
    fun r hr ↦ hm1.regs _ _ (hk1 r hr)
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf p14_mem
  rw [p14_exit] at hpc1
  simp only [PcOk] at hpc1
  refine cont st1 ⟨by rw [hpc1, Nat.add_assoc, b14_next],
    (show reg st1.data .rsp = _ from (hk1' .rsp (mem_rm (by simp [regs16]) rfl))).trans hst.rsp,
    (hk1' .r12 (mem_rm (by simp [regs16]) rfl)).trans hst.r12,
    (hk1' .r13 (mem_rm (by simp [regs16]) rfl)).trans hst.r13, hdf1.trans hst.df,
    hst.cr.frameWrite C (W := fun _ ↦ False) (fun _ h ↦ by rw [hd1]; exact h) (fun q _ ↦ by rw [hd1])
      (fun _ h ↦ h.elim) (hd1 ▸ hst.cr.pu)⟩ ?_ (hk1' .rdx (mem_rm (by simp [regs16]) rfl))
  rw [show reg st1.data .rax = st1.data.regs.get64 .rax from rfl, hm1.regs _ _ hrax1]
  rfl

end

end ProverX64V3Clmul.Hints.LogMissProof
